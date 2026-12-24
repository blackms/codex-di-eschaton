module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Risonanza e comunicazione

Identità di traccia parziale in dimensione finita e modello binario ipotetico
del capitolo XI. Le due costruzioni si incontrano nell'ultimo teorema.
-/

namespace Eschaton.Risonanza

open scoped ComplexConjugate

noncomputable section

/-- Elementi di matrice nell'ordine degli indici di riga e poi di colonna. -/
abbrev Joint (A B : Type) := A → B → A → B → ℂ

/-- `B` è lo spazio di ingresso, `C` quello di uscita, `E` indicizza gli esiti
ignorati. L'uguaglianza è la completezza di Kraus scritta per componenti. -/
structure Kraus (B C E : Type) [DecidableEq B] [Fintype C] [Fintype E] where
  K : E → C → B → ℂ
  complete : ∀ i j : B, (∑ c : C, ∑ e : E, conj (K e c i) * K e c j) =
    if i = j then 1 else 0

section Local

variable {A B C E D F : Type}
variable [Fintype B] [Fintype C] [Fintype E] [Fintype D] [Fintype F] [DecidableEq B]

/-- Traccia parziale sul secondo fattore. -/
def marginal (ρ : Joint A B) : A → A → ℂ :=
  fun a a' => ∑ b : B, ρ a b a' b

/-- Azione locale su B con tutti gli esiti sommati. -/
def onB (L : Kraus B C E) (ρ : Joint A B) : Joint A C :=
  fun a c a' c' => ∑ i : B, ∑ j : B,
    ρ a i a' j * (∑ e : E, conj (L.K e c' j) * L.K e c i)

/-- L'identità vale anche sulle entrate fuori diagonale del marginale. -/
theorem marginal_invariant (L : Kraus B C E) (ρ : Joint A B) :
    marginal (onB L ρ) = marginal ρ := by
  funext a a'
  unfold marginal onB
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, L.complete]
  simp

/-- Anche la traccia complessiva si conserva. -/
theorem trace_preserved [Fintype A] (L : Kraus B C E) (ρ : Joint A B) :
    (∑ a : A, ∑ c : C, onB L ρ a c a c) = ∑ a : A, ∑ b : B, ρ a b a b := by
  exact congrArg (fun M : A → A → ℂ => ∑ a : A, M a a) (marginal_invariant L ρ)

/-- Qualunque lettura fissa su A dà lo stesso risultato per due scelte locali
su B, anche quando le due uscite o le famiglie di Kraus hanno taglie diverse. -/
theorem no_communication {T : Type} (readout : (A → A → ℂ) → T)
    (L : Kraus B C E) (M : Kraus B D F) (ρ : Joint A B) :
    readout (marginal (onB L ρ)) = readout (marginal (onB M ρ)) := by
  rw [marginal_invariant, marginal_invariant]

end Local

/-- Intervallo delle probabilità ammissibili. -/
def Prob (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- Probabilità di leggere uno dopo un'inversione con probabilità p. -/
def flipBit (p x : ℝ) : ℝ := p * (1 - x) + (1 - p) * x

theorem flipBit_prob {p x : ℝ} (hp : Prob p) (hx : Prob x) : Prob (flipBit p x) := by
  constructor
  · exact add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hx.2))
      (mul_nonneg (sub_nonneg.mpr hp.2) hx.1)
  · apply sub_nonneg.mp
    rw [show 1 - flipBit p x = p * x + (1 - p) * (1 - x) by unfold flipBit; ring]
    exact add_nonneg (mul_nonneg hp.1 hx.1)
      (mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hx.2))

theorem flipBit_comp (p q x : ℝ) :
    flipBit q (flipBit p x) = flipBit (p + q - 2 * p * q) x := by
  unfold flipBit
  ring

/-- Gli stadi sono elencati nell'ordine del passaggio del segnale. -/
def cascade : List ℝ → ℝ → ℝ
  | [], x => x
  | p :: ps, x => cascade ps (flipBit p x)

/-- Prodotto dei fattori di attenuazione con il loro segno. -/
def gain : List ℝ → ℝ
  | [] => 1
  | p :: ps => (1 - 2 * p) * gain ps

theorem cascade_prob (ps : List ℝ) (hps : ∀ p ∈ ps, Prob p)
    {x : ℝ} (hx : Prob x) : Prob (cascade ps x) := by
  induction ps generalizing x with
  | nil => exact hx
  | cons p ps ih =>
    exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      (flipBit_prob (hps p (by simp)) hx)

theorem cascade_sub (ps : List ℝ) (x y : ℝ) :
    cascade ps x - cascade ps y = gain ps * (x - y) := by
  induction ps generalizing x y with
  | nil => simp [cascade, gain]
  | cons p ps ih =>
    rw [cascade, cascade, ih, gain]
    unfold flipBit
    ring

/-- La variazione totale tra due leggi di Bernoulli si calcola esattamente. -/
theorem cascade_variation (ps : List ℝ) (x y : ℝ) :
    |cascade ps x - cascade ps y| = |gain ps| * |x - y| := by
  rw [cascade_sub, abs_mul]

theorem gain_bound (ps : List ℝ) (hps : ∀ p ∈ ps, Prob p) : |gain ps| ≤ 1 := by
  induction ps with
  | nil => simp [gain]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have h : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    rw [gain, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans
      (ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)))

theorem cascade_contracts (ps : List ℝ) (hps : ∀ p ∈ ps, Prob p) (x y : ℝ) :
    |cascade ps x - cascade ps y| ≤ |x - y| := by
  rw [cascade_variation]
  exact mul_le_of_le_one_left (abs_nonneg _) (gain_bound ps hps)

theorem gain_zero_iff (ps : List ℝ) : gain ps = 0 ↔ (1 / 2 : ℝ) ∈ ps := by
  induction ps with
  | nil => simp [gain]
  | cons p ps ih =>
    have h : 1 - 2 * p = 0 ↔ (1 / 2 : ℝ) = p := by constructor <;> intro he <;> linarith
    rw [gain, mul_eq_zero, h, ih, List.mem_cons]

/-- Si identificano distribuzioni d'ingresso, senza pretendere di ricostruire
il valore di un singolo bit rumoroso. -/
theorem cascade_injective_iff (ps : List ℝ) :
    Function.Injective (cascade ps) ↔ (1 / 2 : ℝ) ∉ ps := by
  constructor
  · intro hinj hmem
    have h := cascade_sub ps 1 0
    rw [(gain_zero_iff ps).mpr hmem, zero_mul] at h
    exact one_ne_zero (hinj (sub_eq_zero.mp h))
  · intro hmem x y hxy
    have h := cascade_sub ps x y
    rw [hxy, sub_self] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (fun he => hmem ((gain_zero_iff ps).mp he)))

/-- Con ingressi equiprobabili, u e v sono le probabilità di rispondere uno
quando si osserva rispettivamente zero e uno. -/
def accuracy (ps : List ℝ) (u v : ℝ) : ℝ :=
  ((1 - cascade ps 0) * (1 - u) + cascade ps 0 * (1 - v) +
    (1 - cascade ps 1) * u + cascade ps 1 * v) / 2

theorem accuracy_eq (ps : List ℝ) (u v : ℝ) :
    accuracy ps u v = (1 + gain ps * (v - u)) / 2 := by
  have h := cascade_sub ps 1 0
  rw [sub_zero, mul_one] at h
  rw [← h]
  unfold accuracy
  ring

theorem accuracy_le (ps : List ℝ) {u v : ℝ} (hu : Prob u) (hv : Prob v) :
    accuracy ps u v ≤ (1 + |gain ps|) / 2 := by
  have hd : |v - u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hv.1, hu.2], by linarith [hu.1, hv.2]⟩
  have h := le_abs_self (gain ps * (v - u))
  rw [abs_mul] at h
  have h' := h.trans (mul_le_of_le_one_right (abs_nonneg _) hd)
  rw [accuracy_eq]
  linarith

theorem accuracy_attained (ps : List ℝ) :
    ∃ u v, Prob u ∧ Prob v ∧ accuracy ps u v = (1 + |gain ps|) / 2 := by
  rcases le_total 0 (gain ps) with h | h
  · refine ⟨0, 1, by simp [Prob], by simp [Prob], ?_⟩
    rw [accuracy_eq, abs_of_nonneg h]
    ring
  · refine ⟨1, 0, by simp [Prob], by simp [Prob], ?_⟩
    rw [accuracy_eq, abs_of_nonpos h]
    ring

/-- Due stadi di errore al dieci e al venti per cento, senza invertire la lettura. -/
theorem bridge_example : accuracy [1 / 10, 1 / 5] 0 1 = 37 / 50 := by
  rw [accuracy_eq]
  simp only [gain]
  ring

/-- Se ogni lettura locale approssima la rispettiva uscita del modello binario,
l'errore uniforme deve coprire almeno metà della distanza fra le due uscite. -/
theorem local_error_floor {A B C E D F : Type} [Fintype B] [Fintype C] [Fintype E]
    [Fintype D] [Fintype F] [DecidableEq B]
    (readout : (A → A → ℂ) → ℝ) (L : Kraus B C E) (M : Kraus B D F)
    (ρ : Joint A B) (ps : List ℝ) (δ : ℝ)
    (h₀ : |cascade ps 0 - readout (marginal (onB L ρ))| ≤ δ)
    (h₁ : |cascade ps 1 - readout (marginal (onB M ρ))| ≤ δ) :
    |gain ps| / 2 ≤ δ := by
  rw [no_communication readout L M ρ] at h₀
  rcases abs_le.mp h₀ with ⟨h₀l, h₀r⟩
  rcases abs_le.mp h₁ with ⟨h₁l, h₁r⟩
  have h : |cascade ps 1 - cascade ps 0| ≤ 2 * δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [cascade_variation, sub_zero, abs_one, mul_one] at h
  linarith

/-- Una cascata distinguibile richiede qualcosa oltre due scelte di canale
locale sul medesimo stato iniziale e una lettura fissa sull'altro lato. -/
theorem no_local_signal {A B C E D F : Type} [Fintype B] [Fintype C] [Fintype E]
    [Fintype D] [Fintype F] [DecidableEq B]
    (readout : (A → A → ℂ) → ℝ) (L : Kraus B C E) (M : Kraus B D F)
    (ρ : Joint A B) (ps : List ℝ) (hps : (1 / 2 : ℝ) ∉ ps)
    (h₀ : readout (marginal (onB L ρ)) = cascade ps 0)
    (h₁ : readout (marginal (onB M ρ)) = cascade ps 1) : False := by
  have he := no_communication readout L M ρ
  rw [h₀, h₁] at he
  exact zero_ne_one ((cascade_injective_iff ps).mpr hps he)

end

end Eschaton.Risonanza
