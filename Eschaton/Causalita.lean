module

public import Std

@[expose] public section

/-!
# Causalità fra registri di eventi

Gli archi rappresentano dipendenze orientate. Si distinguono i cammini
non vuoti dalla raggiungibilità che ammette l'identità. Tutti i risultati
generali valgono anche per tipi infiniti di eventi e relazioni non decidibili.
-/

namespace Eschaton.Causalita

universe u

abbrev Rete (E : Type u) := E → E → Prop

variable {E : Type u} {R S : Rete E} {x y z p q : E}

/-- Un evento può essere raggiunto con un solo arco o prolungando un cammino. -/
inductive Cammino (R : Rete E) : E → E → Prop where
  | passo {x y : E} : R x y → Cammino R x y
  | estendi {x y z : E} : Cammino R x y → R y z → Cammino R x z

def Raggiunge (R : Rete E) (x y : E) : Prop := x = y ∨ Cammino R x y

def Aciclica (R : Rete E) : Prop := ∀ x, ¬ Cammino R x x

def Inclusa (R S : Rete E) : Prop := ∀ ⦃x y⦄, R x y → S x y

theorem Cammino.concatena (h : Cammino R x y) (k : Cammino R y z) :
    Cammino R x z := by
  induction k with
  | passo e => exact .estendi h e
  | estendi _ e ih => exact .estendi ih e

theorem Cammino.mono (h : Cammino R x y) (inc : Inclusa R S) :
    Cammino S x y := by
  induction h with
  | passo e => exact .passo (inc e)
  | estendi _ e ih => exact .estendi ih (inc e)

theorem Raggiunge.trans (h : Raggiunge R x y) (k : Raggiunge R y z) :
    Raggiunge R x z := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  · exact .inr (h.concatena k)

theorem Raggiunge.mono (h : Raggiunge R x y) (inc : Inclusa R S) :
    Raggiunge S x y := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (h.mono inc)

theorem Aciclica.sottorete (h : Aciclica S) (inc : Inclusa R S) :
    Aciclica R :=
  fun x c => h x (c.mono inc)

/-- Un ordine parziale stretto che rispetta ogni arco. Sono ammessi
eventi incomparabili. Non si postula l'esistenza di una funzione tempo. -/
structure Ordine (R : Rete E) where
  prima : Rete E
  irrefl : ∀ x, ¬ prima x x
  trans : ∀ ⦃x y z⦄, prima x y → prima y z → prima x z
  rispetta : Inclusa R prima

theorem Ordine.lungo (o : Ordine R) (h : Cammino R x y) : o.prima x y := by
  induction h with
  | passo e => exact o.rispetta e
  | estendi _ e ih => exact o.trans ih (o.rispetta e)

theorem Ordine.aciclica (o : Ordine R) : Aciclica R :=
  fun x c => o.irrefl x (o.lungo c)

/-- La chiusura transitiva di una rete aciclica è l'ordine stretto
più piccolo che ne rispetta gli archi, per 'Ordine.lungo'. -/
def ordineCanonico (h : Aciclica R) : Ordine R where
  prima := Cammino R
  irrefl := h
  trans := fun ⦃_ _ _⦄ a b => a.concatena b
  rispetta := fun ⦃_ _⦄ e => .passo e

theorem aciclica_iff_ordine : Aciclica R ↔ Nonempty (Ordine R) := by
  constructor
  · exact fun h => ⟨ordineCanonico h⟩
  · rintro ⟨o⟩
    exact o.aciclica

/-- Certificato sufficiente, comodo per controllare un registro finito. -/
theorem aciclica_di_rango (r : E → Nat) (sale : ∀ ⦃x y⦄, R x y → r x < r y) :
    Aciclica R :=
  Ordine.aciclica {
    prima := fun x y => r x < r y
    irrefl := fun x => Nat.lt_irrefl (r x)
    trans := fun ⦃_ _ _⦄ a b => Nat.lt_trans a b
    rispetta := sale
  }

/-! ## Aggiunta di una dipendenza singola -/

def Aggiunta (R : Rete E) (p q : E) : Rete E :=
  fun x y => R x y ∨ (x = p ∧ y = q)

theorem inclusa_aggiunta : Inclusa R (Aggiunta R p q) :=
  fun ⦃_ _⦄ e => .inl e

/-- Si conservano solo il tratto precedente il primo uso di p → q e
il tratto successivo all'ultimo uso. Entrambi possono essere vuoti. -/
theorem cammino_aggiunta_iff :
    Cammino (Aggiunta R p q) x y ↔
      Cammino R x y ∨ (Raggiunge R x p ∧ Raggiunge R q y) := by
  constructor
  · intro h
    induction h with
    | passo e =>
      rcases e with e | ⟨hx, hy⟩
      · exact .inl (.passo e)
      · exact .inr ⟨.inl hx, .inl hy.symm⟩
    | estendi _ e ih =>
      rcases e with e | ⟨hp, hq⟩
      · rcases ih with c | ⟨a, b⟩
        · exact .inl (.estendi c e)
        · exact .inr ⟨a, b.trans (.inr (.passo e))⟩
      · rcases ih with c | ⟨a, _⟩
        · exact .inr ⟨Raggiunge.trans (.inr c) (.inl hp), .inl hq.symm⟩
        · exact .inr ⟨a, .inl hq.symm⟩
  · rintro (c | ⟨a, b⟩)
    · exact c.mono inclusa_aggiunta
    · have nuovo : Cammino (Aggiunta R p q) p q := .passo (.inr ⟨rfl, rfl⟩)
      have inizio : Cammino (Aggiunta R p q) x q := by
        rcases a with rfl | a
        · exact nuovo
        · exact (a.mono inclusa_aggiunta).concatena nuovo
      rcases b with rfl | b
      · exact inizio
      · exact inizio.concatena (b.mono inclusa_aggiunta)

/-- La versione positiva conserva un testimone costruttivo del ciclo. -/
theorem ciclo_aggiunta_iff :
    (∃ x, Cammino (Aggiunta R p q) x x) ↔
      (∃ x, Cammino R x x) ∨ Raggiunge R q p := by
  constructor
  · rintro ⟨x, c⟩
    rcases cammino_aggiunta_iff.mp c with c | ⟨a, b⟩
    · exact .inl ⟨x, c⟩
    · exact .inr (b.trans a)
  · rintro (⟨x, c⟩ | b)
    · exact ⟨x, c.mono inclusa_aggiunta⟩
    · exact ⟨p, cammino_aggiunta_iff.mpr (.inr ⟨.inl rfl, b⟩)⟩

/-- Il caso p = q è respinto anche in una rete inizialmente vuota. -/
theorem aciclica_aggiunta_iff :
    Aciclica (Aggiunta R p q) ↔ Aciclica R ∧ ¬ Raggiunge R q p := by
  constructor
  · intro h
    refine ⟨h.sottorete inclusa_aggiunta, ?_⟩
    intro b
    exact h p (cammino_aggiunta_iff.mpr (.inr ⟨.inl rfl, b⟩))
  · rintro ⟨h, vietato⟩ x c
    rcases ciclo_aggiunta_iff.mp ⟨x, c⟩ with ⟨y, k⟩ | b
    · exact h y k
    · exact vietato b

/-! ## Registro incompleto. L contiene gli archi certi, U tutti i possibili. -/

variable {L U : Rete E}

/-- Se l'ipotesi massima è ammissibile, il controllo in U è necessario e
sufficiente a garantire la sicurezza in ogni rete intermedia. -/
theorem sicura_in_ogni_rete (lu : Inclusa L U) (hu : Aciclica U) :
    (∀ S : Rete E, Inclusa L S → Inclusa S U → Aciclica (Aggiunta S p q)) ↔
      ¬ Raggiunge U q p := by
  constructor
  · intro tutte
    exact (aciclica_aggiunta_iff.mp (tutte U lu (fun ⦃_ _⦄ e => e))).2
  · intro assente S _ su
    exact aciclica_aggiunta_iff.mpr
      ⟨hu.sottorete su, fun c => assente (c.mono su)⟩

/-- Nel caso indeciso le due reti estreme danno davvero esiti opposti. -/
theorem esiti_opposti (lu : Inclusa L U) (hu : Aciclica U)
    (basso : ¬ Raggiunge L q p) (alto : Raggiunge U q p) :
    Aciclica (Aggiunta L p q) ∧ Cammino (Aggiunta U p q) p p :=
  ⟨aciclica_aggiunta_iff.mpr ⟨hu.sottorete lu, basso⟩,
   cammino_aggiunta_iff.mpr (.inr ⟨.inl rfl, alto⟩)⟩

/-! ## Il disegno del ponte. Sei eventi, tre ordini locali. -/
namespace TreMondi

inductive Mondo where
  | A | B | C

open Mondo

/-- La seconda componente distingue il primo e il secondo evento locale. -/
abbrev Evento := Mondo × Bool

inductive Prima : Rete Evento where
  | interno (m : Mondo) : Prima (m, false) (m, true)
  | ab : Prima (A, true) (B, false)
  | bc : Prima (B, true) (C, false)

def Completa := Aggiunta Prima (C, true) (A, false)

def livello : Mondo → Nat
  | A => 0
  | B => 2
  | C => 4

def rango (e : Evento) := livello e.1 + e.2.toNat

theorem prima_aciclica : Aciclica Prima := by
  apply aciclica_di_rango rango
  intro x y h
  cases h with
  | interno m => exact Nat.lt_succ_self (livello m)
  | ab => decide
  | bc => decide

theorem percorso_inverso : Cammino Prima (A, false) (C, true) :=
  .estendi (.estendi (.estendi (.estendi (.passo (.interno A))
    .ab) (.interno B)) .bc) (.interno C)

theorem ciclo : Cammino Completa (A, false) (A, false) :=
  .estendi (percorso_inverso.mono inclusa_aggiunta) (.inr ⟨rfl, rfl⟩)

/-- Cancellando tutti gli archi incidenti a un mondo restano due mondi. -/
def Senza (m : Mondo) : Rete Evento :=
  fun x y => Completa x y ∧ x.1 ≠ m ∧ y.1 ≠ m

/-- Il primo mondo dopo quello omesso ha rango di base zero. -/
def base (m w : Mondo) : Nat :=
  match m with
  | A => match w with | A => 2 | B => 0 | C => 2
  | B => match w with | A => 2 | B => 2 | C => 0
  | C => match w with | A => 0 | B => 2 | C => 2

def rangoDue (m : Mondo) (e : Evento) := base m e.1 + e.2.toNat

theorem ogni_coppia_aciclica (m : Mondo) : Aciclica (Senza m) := by
  apply aciclica_di_rango (rangoDue m)
  intro x y h
  rcases h with ⟨h, hx, hy⟩
  rcases h with h | ⟨rfl, rfl⟩
  · cases h with
    | interno w => exact Nat.lt_succ_self (base m w)
    | ab =>
      cases m with
      | A => exact False.elim (hx rfl)
      | B => exact False.elim (hy rfl)
      | C => decide
    | bc =>
      cases m with
      | A => decide
      | B => exact False.elim (hx rfl)
      | C => exact False.elim (hy rfl)
  · cases m with
    | A => exact False.elim (hy rfl)
    | B => decide
    | C => exact False.elim (hx rfl)

theorem coppie_non_bastano :
    (∀ m, Aciclica (Senza m)) ∧ ¬ Aciclica Completa :=
  ⟨ogni_coppia_aciclica, fun h => h _ ciclo⟩

end TreMondi
end Eschaton.Causalita
