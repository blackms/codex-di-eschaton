module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Astrometria differenziale a tre epoche

Modello scalare lineare del quaderno collegato ai capitoli I, IV e VII.
Il tempo si misura in intervalli fra due osservazioni consecutive.
-/

namespace Eschaton.Astrometria

noncomputable section

/-- Tre letture oppure tre fattori di parallasse, ai tempi −1, 0 e 1. -/
structure Triple where
  early : ℝ
  mid : ℝ
  late : ℝ

/-- Posizione all'epoca centrale al netto della parallasse, moto e parallasse. -/
structure Star where
  pos : ℝ
  rate : ℝ
  par : ℝ

def add (a b : Triple) : Triple :=
  ⟨a.early + b.early, a.mid + b.mid, a.late + b.late⟩

def sub (a b : Triple) : Triple :=
  ⟨a.early - b.early, a.mid - b.mid, a.late - b.late⟩

/-- Tre proiezioni sulla stessa coordinata angolare. -/
def scan (P : Triple) (s : Star) : Triple :=
  ⟨s.pos - s.rate + s.par * P.early,
   s.pos + s.par * P.mid,
   s.pos + s.rate + s.par * P.late⟩

/-- La differenza seconda elimina posizione e moto uniforme. -/
def bend (v : Triple) : ℝ := v.early - 2 * v.mid + v.late

theorem bend_scan (P : Triple) (s : Star) : bend (scan P s) = s.par * bend P := by
  unfold bend scan
  dsimp
  ring

/-- La divisione ha significato osservativo solo per una base efficace non nulla. -/
def estimate (P y : Triple) : ℝ := bend y / bend P

theorem estimate_exact {P : Triple} (h : bend P ≠ 0) (s : Star) :
    estimate P (scan P s) = s.par := by
  unfold estimate
  rw [bend_scan, mul_div_cancel_right₀ _ h]

def recover (P y : Triple) : Star :=
  let p := estimate P y
  ⟨y.mid - p * P.mid, (y.late - y.early - p * (P.late - P.early)) / 2, p⟩

theorem recover_exact {P : Triple} (h : bend P ≠ 0) (s : Star) :
    recover P (scan P s) = s := by
  unfold recover
  rw [estimate_exact h]
  cases s
  simp only [scan]
  congr 1 <;> ring

/-- Con fattori affini nel tempo qualunque variazione della parallasse può
essere assorbita da una variazione di posizione e moto. -/
def shift (P : Triple) (s : Star) (d : ℝ) : Star :=
  ⟨s.pos - d * P.mid, s.rate - d * (P.late - P.mid), s.par + d⟩

theorem affine_ambiguity {P : Triple} (h : bend P = 0) (s : Star) (d : ℝ) :
    scan P (shift P s d) = scan P s := by
  unfold bend at h
  have he : P.early = 2 * P.mid - P.late := by linarith
  simp only [scan, shift, he]
  congr 1 <;> ring

theorem scan_injective_iff (P : Triple) :
    Function.Injective (scan P) ↔ bend P ≠ 0 := by
  constructor
  · intro hinj hz
    let s : Star := ⟨0, 0, 1⟩
    have h := congrArg Star.par (hinj (affine_ambiguity hz s 1))
    simp [shift] at h
  · intro h s t he
    have hr := congrArg (recover P) he
    rwa [recover_exact h, recover_exact h] at hr

/-- Un errore che segue esattamente il fattore di parallasse ne sposta lo zero. -/
def pattern (P : Triple) (b : ℝ) : Triple :=
  ⟨b * P.early, b * P.mid, b * P.late⟩

theorem instrument_ambiguity (P : Triple) (s : Star) (b : ℝ) :
    add (scan P s) (pattern P b) = scan P {s with par := s.par + b} := by
  simp only [add, scan, pattern]
  congr 1 <;> ring

/-- A dieci e venti parsec, le due parallassi in secondi d'arco producono
le stesse letture se l'errore del secondo strumento ha ampiezza 0,05. -/
theorem two_distances (P : Triple) (x m : ℝ) :
    add (scan P ⟨x, m, 1 / 20⟩) (pattern P (1 / 20)) =
    scan P ⟨x, m, 1 / 10⟩ := by
  rw [instrument_ambiguity]
  norm_num

/-- Il riferimento può avere un proprio moto e una propria parallasse. -/
theorem differential (P : Triple) (s r : Star) (z : Triple) :
    sub (add (scan P s) z) (add (scan P r) z) =
    scan P ⟨s.pos - r.pos, s.rate - r.rate, s.par - r.par⟩ := by
  simp only [sub, add, scan]
  congr 1 <;> ring

theorem calibrated {P : Triple} (h : bend P ≠ 0) (s r : Star) (z : Triple) :
    estimate P (sub (add (scan P s) z) (add (scan P r) z)) + r.par = s.par := by
  rw [differential, estimate_exact h]
  exact sub_add_cancel _ _

/-- Limite deterministico per ogni singola componente. -/
def Bounded (v : Triple) (ε : ℝ) : Prop :=
  |v.early| ≤ ε ∧ |v.mid| ≤ ε ∧ |v.late| ≤ ε

theorem bend_bound {v : Triple} {ε : ℝ} (h : Bounded v ε) :
    |bend v| ≤ 4 * ε := by
  rcases abs_le.mp h.1 with ⟨hl, hr⟩
  rcases abs_le.mp h.2.1 with ⟨ml, mr⟩
  rcases abs_le.mp h.2.2 with ⟨ll, lr⟩
  unfold bend
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem estimate_error {P : Triple} (h : bend P ≠ 0) (s : Star) (e : Triple) :
    estimate P (add (scan P s) e) - s.par = bend e / bend P := by
  have hsum : bend (add (scan P s) e) = bend (scan P s) + bend e := by
    simp only [bend, add]
    ring
  unfold estimate
  rw [hsum, add_div, bend_scan, mul_div_cancel_right₀ _ h]
  ring

theorem error_bound {P : Triple} (h : bend P ≠ 0) (s : Star)
    {e : Triple} {ε : ℝ} (he : Bounded e ε) :
    |estimate P (add (scan P s) e) - s.par| ≤ 4 * ε / |bend P| := by
  rw [estimate_error h, abs_div]
  exact div_le_div_of_nonneg_right (bend_bound he) (abs_nonneg _)

/-- La sequenza alternata satura il limite sia per la geometria di misura
sia per l'errore avverso. -/
def alternate (a : ℝ) : Triple := ⟨a, -a, a⟩

theorem alternate_bounded {a : ℝ} (ha : 0 ≤ a) : Bounded (alternate a) a := by
  simp [Bounded, alternate, abs_of_nonneg ha]

theorem bend_alternate (a : ℝ) : bend (alternate a) = 4 * a := by
  simp only [alternate, bend]
  ring

theorem error_attained {P : Triple} (h : bend P ≠ 0) (s : Star)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ e, Bounded e ε ∧
      |estimate P (add (scan P s) e) - s.par| = 4 * ε / |bend P| := by
  refine ⟨alternate ε, alternate_bounded hε, ?_⟩
  rw [estimate_error h, abs_div, bend_alternate, abs_of_nonneg (by linarith : 0 ≤ 4 * ε)]

/-- A parità di estensione massima, lo schema alternato minimizza il peggior
errore di parallasse fra le sequenze non degeneri. -/
theorem optimal_baseline {P : Triple} {R ε : ℝ} (h : bend P ≠ 0)
    (hP : Bounded P R) (hε : 0 ≤ ε) :
    4 * ε / |bend (alternate R)| ≤ 4 * ε / |bend P| := by
  apply div_le_div_of_nonneg_left (by linarith) (abs_pos.mpr h)
  rw [bend_alternate]
  exact (bend_bound hP).trans (le_abs_self _)

/-- Esempio a bordo di AXIOM, con angoli in secondi d'arco e riferimento
senza moto né parallasse nel modello. -/
theorem deck_observations :
    let P := alternate 1
    let s : Star := ⟨0, 1 / 50, 1 / 20⟩
    let z := pattern P (1 / 20)
    let y := add (scan P s) z
    y = ⟨8 / 100, -10 / 100, 12 / 100⟩ ∧
      estimate P y = 1 / 10 ∧ estimate P (sub y z) = 1 / 20 := by
  norm_num [alternate, pattern, scan, add, sub, estimate, bend]

/-- Le distanze ricavate per inversione restano entro questo intervallo quando il
limite inferiore della parallasse misurata è strettamente positivo. -/
theorem distance_interval {p a δ : ℝ} (h : |a - p| ≤ δ) (hp : δ < a) :
    1 / (a + δ) ≤ 1 / p ∧ 1 / p ≤ 1 / (a - δ) := by
  rcases abs_le.mp h with ⟨hl, hr⟩
  have hpos : 0 < a - δ := by linarith
  have hlow : a - δ ≤ p := by linarith
  exact ⟨one_div_le_one_div_of_le (hpos.trans_le hlow) (by linarith),
    one_div_le_one_div_of_le hpos hlow⟩

/-- Si può superare qualunque distanza positiva quando l'intervallo
comprende zero e si estende a parallassi positive. -/
theorem unbounded_distance {a δ : ℝ} (hlo : a ≤ δ) (hhi : 0 < a + δ)
    (D : ℝ) (hD : 0 < D) : ∃ p : ℝ, 0 < p ∧ |a - p| ≤ δ ∧ D < 1 / p := by
  let p := min (a + δ) (1 / (D + 1))
  have hp : 0 < p := lt_min hhi (one_div_pos.mpr (by linarith))
  have hsmall : p ≤ a + δ := min_le_left _ _
  have hd : p ≤ 1 / (D + 1) := min_le_right _ _
  refine ⟨p, hp, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have h := one_div_le_one_div_of_le hp hd
  rw [one_div_one_div] at h
  linarith

end

end Eschaton.Astrometria
