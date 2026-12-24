module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Un campo complesso su un insieme finito di celle. Le due componenti sono
reali, così il lavoro e l'azione hanno valori reali per costruzione.
Le identità valgono per ogni soluzione del passo implicito.
-/

noncomputable section
namespace Eschaton.Campo

variable {ι : Type*} [Fintype ι]

structure Stato (ι : Type*) where
  q : ι → ℝ
  p : ι → ℝ

def dens (z : Stato ι) (i : ι) : ℝ := z.q i ^ 2 + z.p i ^ 2

def azione (z : Stato ι) : ℝ := ∑ i, dens z i

def medio (u v : ι → ℝ) (i : ι) : ℝ := (u i + v i) / 2

def op (K : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ := ∑ j, K i j * v j

def quad (K : ι → ι → ℝ) (u : ι → ℝ) : ℝ := ∑ i, u i * op K u i / 2

def energia (K : ι → ι → ℝ) (g : ℝ) (z : Stato ι) : ℝ :=
  quad K z.q + quad K z.p + ∑ i, g * dens z i ^ 2 / 4

def dq (K : ι → ι → ℝ) (g : ℝ) (x y : Stato ι) (i : ι) : ℝ :=
  op K (medio x.q y.q) i + g * (dens x i + dens y i) / 2 * medio x.q y.q i

def dp (K : ι → ι → ℝ) (g : ℝ) (x y : Stato ι) (i : ι) : ℝ :=
  op K (medio x.p y.p) i + g * (dens x i + dens y i) / 2 * medio x.p y.p i

/-- Il comando f agisce sulle due quadrature. Nessun bilancio è assunto. -/
def Passo (K : ι → ι → ℝ) (g h : ℝ) (f x y : Stato ι) : Prop :=
  ∀ i, y.q i - x.q i = h * (dp K g x y i + f.q i) ∧
       y.p i - x.p i = h * (-dq K g x y i + f.p i)

def nullo (ι : Type*) : Stato ι := ⟨fun _ => 0, fun _ => 0⟩

theorem simmetria (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (u v : ι → ℝ) :
    ∑ i, u i * op K v i = ∑ i, v i * op K u i := by
  simp only [op, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs i j]
  ring

theorem op_medio (K : ι → ι → ℝ) (u v : ι → ℝ) (i : ι) :
    op K (medio u v) i = (op K u i + op K v i) / 2 := by
  unfold op
  rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold medio
  ring

/-- Polarizzazione del termine cinetico discreto. -/
theorem diff_quad (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (u v : ι → ℝ) :
    quad K v - quad K u = ∑ i, op K (medio u v) i * (v i - u i) := by
  have zero : ∑ i, (v i * op K u i - u i * op K v i) / 2 = 0 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, simmetria K hs v u, sub_self, zero_mul]
  calc
    _ = (quad K v - quad K u) + ∑ i, (v i * op K u i - u i * op K v i) / 2 := by
      rw [zero, add_zero]
    _ = _ := by
      unfold quad
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [op_medio]
      ring

/-- Regola della catena esatta, compreso il termine quartico. -/
theorem differenza_energia (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (g : ℝ) (x y : Stato ι) :
    energia K g y - energia K g x =
    ∑ i, (dq K g x y i * (y.q i - x.q i) + dp K g x y i * (y.p i - x.p i)) := by
  unfold energia
  rw [add_sub_add_comm, add_sub_add_comm, diff_quad K hs, diff_quad K hs,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold dq dp dens medio
  ring

/-- L'energia varia precisamente del lavoro discreto del comando. -/
theorem lavoro (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (g h : ℝ) (f x y : Stato ι) (step : Passo K g h f x y) :
    energia K g y - energia K g x =
    h * ∑ i, (dq K g x y i * f.q i + dp K g x y i * f.p i) := by
  rw [differenza_energia K hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(step i).1, (step i).2]
  ring

def flusso (K : ι → ι → ℝ) (x y : Stato ι) (i : ι) : ℝ :=
  medio x.q y.q i * op K (medio x.p y.p) i -
  medio x.p y.p i * op K (medio x.q y.q) i

/-- Continuità locale. La non linearità in sito non trasporta azione. -/
theorem continuita (K : ι → ι → ℝ) (g h : ℝ) (f x y : Stato ι)
    (step : Passo K g h f x y) (i : ι) :
    dens y i - dens x i = 2 * h * (flusso K x y i +
    (medio x.q y.q i * f.q i + medio x.p y.p i * f.p i)) := by
  calc
    _ = 2 * (medio x.q y.q i * (y.q i - x.q i) +
             medio x.p y.p i * (y.p i - x.p i)) := by unfold dens medio; ring
    _ = _ := by
      rw [(step i).1, (step i).2]
      unfold dp dq flusso
      ring

theorem bilancio_azione (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (g h : ℝ) (f x y : Stato ι) (step : Passo K g h f x y) :
    azione y - azione x =
    2 * h * ∑ i, (medio x.q y.q i * f.q i + medio x.p y.p i * f.p i) := by
  have zero : ∑ i, flusso K x y i = 0 := by
    unfold flusso
    rw [Finset.sum_sub_distrib, simmetria K hs, sub_self]
  unfold azione
  rw [← Finset.sum_sub_distrib]
  simp_rw [continuita K g h f x y step]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, zero, zero_add]

theorem invarianti (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (g h : ℝ) (x y : Stato ι) (step : Passo K g h (nullo ι) x y) :
    energia K g y = energia K g x ∧ azione y = azione x := by
  constructor
  · apply sub_eq_zero.mp
    simpa [nullo] using lavoro K hs g h (nullo ι) x y step
  · apply sub_eq_zero.mp
    simpa [nullo] using bilancio_azione K hs g h (nullo ι) x y step


/-- Il comando che interpola due misure. Non si presume che la sorgente
    sia abbastanza potente da fornirlo. -/
def ricostruisci (K : ι → ι → ℝ) (g h : ℝ) (x y : Stato ι) : Stato ι :=
  ⟨fun i => (y.q i - x.q i) / h - dp K g x y i,
   fun i => (y.p i - x.p i) / h + dq K g x y i⟩

theorem comando_unico (K : ι → ι → ℝ) (g h : ℝ) (hh : h ≠ 0) (f x y : Stato ι) :
    Passo K g h f x y ↔ f = ricostruisci K g h x y := by
  constructor
  · intro step
    have compQ : f.q = (ricostruisci K g h x y).q := by
      funext i
      change f.q i = _ / h - _
      rw [(step i).1, mul_div_cancel_left₀ _ hh]
      ring
    have compP : f.p = (ricostruisci K g h x y).p := by
      funext i
      change f.p i = _ / h + _
      rw [(step i).2, mul_div_cancel_left₀ _ hh]
      ring
    cases f
    cases e : ricostruisci K g h x y
    rw [e] at compQ compP
    simp only [Stato.mk.injEq]
    exact ⟨compQ, compP⟩
  · rintro rfl i
    simp only [ricostruisci]
    constructor <;> field_simp <;> ring

/-- Iterazione su una traiettoria a passo variabile. -/
theorem traiettoria (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i)
    (g : ℝ) (h : ℕ → ℝ) (z : ℕ → Stato ι) (n : ℕ)
    (steps : ∀ k < n, Passo K g (h k) (nullo ι) (z k) (z (k+1))) :
    energia K g (z n) = energia K g (z 0) ∧ azione (z n) = azione (z 0) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨he, hn⟩ := ih (fun k hk => steps k (Nat.lt_succ_of_lt hk))
    obtain ⟨a,b⟩ := invarianti K hs g (h n) _ _ (steps n (Nat.lt_succ_self n))
    exact ⟨a.trans he, b.trans hn⟩

namespace DueCelle

def k : Bool → Bool → ℝ := fun _ _ => -1
def sinistra : Stato Bool := ⟨fun i => if i then 0 else 1, fun _ => 0⟩
def destra (s : ℝ) : Stato Bool := ⟨fun _ => 0, fun i => if i then s else 0⟩

/-- Il termine cubico è attivo. Due soluzioni effettive, a tempo positivo. -/
theorem trasferimento :
    Passo k 2 2 (nullo Bool) sinistra (destra 1) ∧
    Passo k 2 2 (nullo Bool) (destra (-1)) sinistra := by
  constructor <;> intro i <;> cases i <;>
    norm_num [dq, dp, dens, medio, op, k, sinistra, destra, nullo, Fintype.sum_bool]

theorem stesso_conto :
    energia k 2 sinistra = energia k 2 (destra 1) ∧
    azione sinistra = azione (destra 1) ∧
    dens sinistra false = 1 ∧ dens (destra 1) false = 0 := by
  obtain ⟨he, ha⟩ := invarianti k (fun _ _ => rfl) 2 2 _ _ trasferimento.1
  exact ⟨he.symm, ha.symm, by norm_num [dens, sinistra], by norm_num [dens, destra]⟩

end DueCelle
end Eschaton.Campo
