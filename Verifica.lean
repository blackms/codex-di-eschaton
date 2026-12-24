import Lean
import Eschaton

/-!
Controlla le dipendenze logiche nel risultato della compilazione.
Si esaminano anche i lemmi generati da Lean. Eseguire dalla radice del progetto.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let concessi : List Name := [`propext, `Classical.choice, `Quot.sound]
  for file in ← System.FilePath.readDir "Eschaton" do
    if file.path.extension == some "lean" then
      let mod := Name.str `Eschaton (file.fileName.dropEnd 5).toString
      if (env.getModuleIdx? mod).isNone then throwError "Import assente per {mod}"
  let mut moduli : Nat := 0
  for mod in env.header.moduleNames do
    unless (`Eschaton).isPrefixOf mod do continue
    let some idx := env.getModuleIdx? mod | throwError "Modulo mancante {mod}"
    let mut contati : Nat := 0
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? n | continue
      if let .axiomInfo _ := ci then
        throwError "Assioma aggiunto in {mod}, {n}"
      unless ci.isTheorem do continue
      for ax in ← collectAxioms n do
        unless concessi.contains ax do
          throwError "Dipendenza non ammessa in {n}, {ax}"
      if !n.isInternal && mod.isPrefixOf n then contati := contati + 1
    if mod != `Eschaton then
      if contati == 0 then throwError "Nessun teorema trovato in {mod}"
      moduli := moduli + 1
      logInfo m!"{mod} · dipendenze verificate"
  if moduli == 0 then throwError "Nessun modulo esaminato"
  logInfo m!"Verifica completata · {moduli} moduli"
