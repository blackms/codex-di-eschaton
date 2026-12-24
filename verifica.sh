#!/usr/bin/env bash
# Dalla copia di lavoro, usando il toolchain in lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")"
export MATHLIB_NO_CACHE_ON_UPDATE=1

# Scarica solo le dipendenze matematiche effettivamente importate.
if [[ "${1:-}" != "--locale" ]]; then
  imports=()
  while IFS= read -r mod; do
    imports+=("$mod")
  done < <(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib[.]/ {print $3}' Eschaton/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${imports[@]}"
fi

lake build
lake env lean Verifica.lean
lake env leanchecker -v Eschaton

# Conteggio editoriale. Il controllo logico include anche i lemmi generati.
awk '$1 == "theorem" || $1 == "lemma" {n++} END {print "Enunciati espliciti verificati", n}' Eschaton/*.lean
