module

public import Eschaton.Campo
public import Eschaton.Termodinamica

@[expose] public section

/-!
Un unico bilancio contabile per i due sottosistemi.
Il campo è esterno al dispositivo isotermo. Non si postula qui
una dinamica microscopica dell'interfaccia.
-/
namespace Eschaton.Scambio

open Campo Termodinamica
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Tutte le tappe usano lo stesso operatore e la stessa scala energetica. -/
structure Protocollo (ι : Type*) where
  K : ι → ι → ℝ
  simm : ∀ i j, K i j = K j i
  g : ℝ
  scala : ℝ
  positiva : 0 < scala
  z : ℕ → Stato ι
  comando : ℕ → Stato ι
  durata : ℕ → ℝ
  esterno : ℕ → ℝ
  dispositivo : Registro

def apporto (b : Protocollo ι) (i : ℕ) : ℝ :=
  b.durata i * ∑ j,
    (dq b.K b.g (b.z i) (b.z (i+1)) j * (b.comando i).q j +
     dp b.K b.g (b.z i) (b.z (i+1)) j * (b.comando i).p j)

/-- La potenza integrata data al campo viene sottratta alla sorgente del dispositivo. -/
structure Collegato (b : Protocollo ι) (n : ℕ) : Prop where
  termico : Ammissibile b.dispositivo n
  durata : ∀ i < n, 0 < b.durata i
  dinamica : ∀ i < n, Passo b.K b.g (b.durata i) (b.comando i) (b.z i) (b.z (i+1))
  scambio : ∀ i < n, b.dispositivo.reintegro i = b.esterno i - b.scala * apporto b i

def riserva (b : Protocollo ι) (i : ℕ) : ℝ :=
  b.scala * energia b.K b.g (b.z i) + libera b.dispositivo i

variable {b : Protocollo ι} {n : ℕ}

theorem bilancio_comune (c : Collegato b n) :
    totale n b.dispositivo.lavoro + b.dispositivo.T * totale n b.dispositivo.produzione =
    totale n b.esterno + riserva b 0 - riserva b n := by
  have accumulo : totale n b.dispositivo.reintegro = totale n b.esterno -
      b.scala * (energia b.K b.g (b.z n) - energia b.K b.g (b.z 0)) := by
    have aux (m : ℕ) (hm : m ≤ n) : totale m b.dispositivo.reintegro = totale m b.esterno -
        b.scala * (energia b.K b.g (b.z m) - energia b.K b.g (b.z 0)) := by
      induction m with
      | zero => simp [totale]
      | succ k ih =>
        have hk : k < n := hm
        have prev := ih (Nat.le_of_lt hk)
        have eq : energia b.K b.g (b.z (k+1)) - energia b.K b.g (b.z k) = apporto b k :=
          Campo.lavoro b.K b.simm b.g _ _ _ _ (c.dinamica k hk)
        simp only [totale, Finset.sum_range_succ] at prev ⊢
        rw [prev, c.scambio k hk, ← eq]
        ring
    exact aux n le_rfl
  rw [Termodinamica.bilancio c.termico]
  unfold disponibile riserva
  rw [accumulo]
  ring

theorem limite (c : Collegato b n) :
    totale n b.dispositivo.lavoro ≤ totale n b.esterno + riserva b 0 - riserva b n := by
  rw [← bilancio_comune c]
  have hs : 0 ≤ totale n b.dispositivo.produzione :=
    Finset.sum_nonneg fun i hi => c.termico.irreversibilita i (Finset.mem_range.mp hi)
  exact le_add_of_nonneg_right (mul_nonneg c.termico.temperatura.le hs)

theorem senza_apporti (c : Collegato b n) (chiuso : totale n b.esterno = 0)
    (periodico : riserva b n = riserva b 0) : totale n b.dispositivo.lavoro ≤ 0 := by
  simpa only [chiuso, periodico, zero_add, sub_self] using limite c

end
end Eschaton.Scambio
