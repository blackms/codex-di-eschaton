module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sutura su una sezione spaziale tridimensionale

Algebra puntuale dopo aver identificato le metriche indotte in un riferimento
ortonormale comune. La normale è temporale unitaria e punta da meno a più.
La tensione ridotta è il coefficiente tangente dello strato moltiplicato per κ.
La parte sul costo assume una legge di gioco indipendente dall'equazione di Einstein.
-/

namespace Eschaton.Sutura

open Finset

/-- Componenti indipendenti di una forma bilineare simmetrica. -/
structure Sim3 where
  xx : ℝ
  yy : ℝ
  zz : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ

def nullo : Sim3 := ⟨0, 0, 0, 0, 0, 0⟩

def traccia (x : Sim3) : ℝ := x.xx + x.yy + x.zz

/-- Sottrazione di una parte isotropa a I. -/
def sottrai (x : Sim3) (a : ℝ) : Sim3 :=
  ⟨x.xx - a, x.yy - a, x.zz - a, x.xy, x.xz, x.yz⟩

noncomputable def deviatore (x : Sim3) : Sim3 := sottrai x (traccia x / 3)

def tensione (x : Sim3) : Sim3 := sottrai x (traccia x)

noncomputable def ricostruisci (y : Sim3) : Sim3 := sottrai y (traccia y / 2)

theorem traccia_deviatore (x : Sim3) : traccia (deviatore x) = 0 := by
  simp only [deviatore, sottrai, traccia]
  ring

theorem traccia_tensione (x : Sim3) : traccia (tensione x) = -2 * traccia x := by
  simp only [tensione, sottrai, traccia]
  ring

theorem deviatore_invariato (x : Sim3) : deviatore (tensione x) = deviatore x := by
  unfold deviatore
  rw [traccia_tensione]
  simp only [tensione, sottrai]
  congr 1 <;> ring

theorem inversa_sinistra (x : Sim3) : ricostruisci (tensione x) = x := by
  unfold ricostruisci
  rw [traccia_tensione]
  cases x
  simp only [tensione, sottrai]
  congr 1 <;> ring

theorem inversa_destra (y : Sim3) : tensione (ricostruisci y) = y := by
  cases y
  simp only [tensione, ricostruisci, sottrai, traccia]
  congr 1 <;> ring

theorem soluzione_unica (y : Sim3) : ∃! x, tensione x = y := by
  refine ⟨ricostruisci y, inversa_destra y, ?_⟩
  intro x hx
  rw [← hx, inversa_sinistra]

theorem senza_strato_iff (x : Sim3) : tensione x = nullo ↔ x = nullo := by
  have h0 : tensione nullo = nullo := by
    simp [nullo, tensione, sottrai, traccia]
  have inj : Function.Injective tensione := Function.LeftInverse.injective inversa_sinistra
  exact ⟨fun h => inj (h.trans h0.symm), fun h => (congrArg tensione h).trans h0⟩

/-- Il quadrato della norma di Frobenius conta entrambe le posizioni fuori diagonale. -/
def q (x : Sim3) : ℝ :=
  x.xx^2 + x.yy^2 + x.zz^2 + 2 * (x.xy^2 + x.xz^2 + x.yz^2)

noncomputable def norma (x : Sim3) : ℝ := Real.sqrt (q x)

theorem q_nonneg (x : Sim3) : 0 ≤ q x := by
  unfold q
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))

theorem q_zero_iff (x : Sim3) : q x = 0 ↔ x = nullo := by
  constructor
  · intro h
    unfold q at h
    have h1 := sq_nonneg x.xx
    have h2 := sq_nonneg x.yy
    have h3 := sq_nonneg x.zz
    have h4 := sq_nonneg x.xy
    have h5 := sq_nonneg x.xz
    have h6 := sq_nonneg x.yz
    have hx : x.xx = 0 := sq_eq_zero_iff.mp (by linarith)
    have hy : x.yy = 0 := sq_eq_zero_iff.mp (by linarith)
    have hz : x.zz = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu : x.xy = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv : x.xz = 0 := sq_eq_zero_iff.mp (by linarith)
    have hw : x.yz = 0 := sq_eq_zero_iff.mp (by linarith)
    change Sim3.mk x.xx x.yy x.zz x.xy x.xz x.yz = nullo
    rw [hx, hy, hz, hu, hv, hw]
    rfl
  · rintro rfl
    norm_num [q, nullo]

theorem scomposizione (x : Sim3) :
    q x = q (deviatore x) + (traccia x)^2 / 3 := by
  simp only [q, deviatore, sottrai, traccia]
  ring

theorem q_tensione (x : Sim3) : q (tensione x) = q x + (traccia x)^2 := by
  rw [scomposizione (tensione x), deviatore_invariato, traccia_tensione, scomposizione x]
  ring

theorem stima_quadratica (x : Sim3) :
    q x ≤ q (tensione x) ∧ q (tensione x) ≤ 4 * q x := by
  rw [q_tensione]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),
    by linarith only [scomposizione x, q_nonneg (deviatore x)]⟩

theorem stima_norma (x : Sim3) :
    norma x ≤ norma (tensione x) ∧ norma (tensione x) ≤ 2 * norma x := by
  refine ⟨Real.sqrt_le_sqrt (stima_quadratica x).1, ?_⟩
  unfold norma
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (q_nonneg _), Real.sq_sqrt (q_nonneg _)]
  linarith only [(stima_quadratica x).2]

theorem estremi (x : Sim3) :
    (q (tensione x) = q x ↔ traccia x = 0) ∧
    (q (tensione x) = 4 * q x ↔ deviatore x = nullo) := by
  rw [q_tensione, ← q_zero_iff]
  constructor
  · rw [← sq_eq_zero_iff (a := traccia x)]
    constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h, scomposizione x]

/-! ## Una legge di costo condizionale su una partizione finita -/

/-- Il peso di una cella incorpora volume e coefficiente di taratura. -/
def peso (n : ℕ) (a : ℕ → ℝ) (x : ℕ → Sim3) : ℝ :=
  ∑ i ∈ range n, a i * q (x i)

/-- Costo di base più contributo ipotetico del salto di curvatura. -/
def costo (n : ℕ) (a : ℕ → ℝ) (x : ℕ → Sim3) (base : ℝ) : ℝ :=
  base + peso n a (fun i => tensione (x i))

def Ammissibile (n : ℕ) (a : ℕ → ℝ) (x : ℕ → Sim3) (base mana : ℝ) : Prop :=
  0 ≤ base ∧ (∀ i < n, 0 < a i) ∧ costo n a x base ≤ mana

variable {n : ℕ} {a : ℕ → ℝ} {x : ℕ → Sim3} {base mana : ℝ}

theorem costo_esatto (n : ℕ) (a : ℕ → ℝ) (x : ℕ → Sim3) (base : ℝ) :
    costo n a x base =
      base + peso n a x + ∑ i ∈ range n, a i * (traccia (x i))^2 := by
  simp only [costo, peso, q_tensione, mul_add, sum_add_distrib, add_assoc]

theorem costo_base_iff (ha : ∀ i < n, 0 < a i) :
    costo n a x base = base ↔ ∀ i < n, x i = nullo := by
  have hp : ∀ i ∈ range n, 0 ≤ a i * q (tensione (x i)) :=
    fun i hi => mul_nonneg (ha i (mem_range.mp hi)).le (q_nonneg _)
  simp only [costo, peso, add_eq_left, sum_eq_zero_iff_of_nonneg hp, mem_range]
  constructor
  · intro h i hi
    have hz := (mul_eq_zero.mp (h i hi)).resolve_left (ha i hi).ne'
    exact (senza_strato_iff _).mp ((q_zero_iff _).mp hz)
  · intro h i hi
    exact mul_eq_zero_of_right _ ((q_zero_iff _).mpr ((senza_strato_iff _).mpr (h i hi)))

theorem costo_stime (ha : ∀ i < n, 0 < a i) :
    base + peso n a x ≤ costo n a x base ∧ costo n a x base ≤ base + 4 * peso n a x := by
  unfold costo peso
  rw [mul_sum]
  constructor
  · exact add_le_add_right (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (stima_quadratica (x i)).1 (ha i (mem_range.mp hi)).le) _
  · apply add_le_add_right
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (stima_quadratica (x i)).2 (ha i (mem_range.mp hi)).le

theorem ammissibile_iff (hb : 0 ≤ base) (ha : ∀ i < n, 0 < a i) :
    Ammissibile n a x base mana ↔
      (∑ i ∈ range n, a i * (traccia (x i))^2) ≤ mana - base - peso n a x := by
  constructor
  · intro h
    have hc := h.2.2
    rw [costo_esatto] at hc
    linarith only [hc]
  · intro h
    refine ⟨hb, ha, ?_⟩
    rw [costo_esatto]
    linarith only [h]

theorem necessario (h : Ammissibile n a x base mana) : base + peso n a x ≤ mana :=
  (costo_stime h.2.1).1.trans h.2.2

theorem sufficiente (hb : 0 ≤ base) (ha : ∀ i < n, 0 < a i)
    (h : base + 4 * peso n a x ≤ mana) : Ammissibile n a x base mana :=
  ⟨hb, ha, (costo_stime ha).2.trans h⟩

/-- A parità di quadrato del salto, la traccia può cambiare il verdetto. -/
theorem due_celle :
    ∃ u v : Sim3, q u = q v ∧
      Ammissibile 1 (fun _ => 1) (fun _ => u) 2 8 ∧
      ¬ Ammissibile 1 (fun _ => 1) (fun _ => v) 2 8 := by
  refine ⟨⟨0, 0, 0, 1, 1, 1⟩, ⟨1, 1, 2, 0, 0, 0⟩, ?_⟩
  norm_num [Ammissibile, costo, peso, tensione, q, traccia, sottrai]

end Eschaton.Sutura
