module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Il margine di rientro

Nello spazio tangente lorentziano si misura la coordinata temporale
in unità di lunghezza, s = c Δt. Le tre coordinate spaziali e il limite
sull'errore hanno la stessa unità. Nessuna ipotesi sull'esistenza della
sutura o sulla dinamica del transito è usata nelle dimostrazioni.
-/

namespace Eschaton.Rientro

noncomputable section

structure Vettore where
  x : ℝ
  y : ℝ
  z : ℝ

def somma (u v : Vettore) : Vettore := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def scala (k : ℝ) (v : Vettore) : Vettore := ⟨k * v.x, k * v.y, k * v.z⟩
def quadrato (v : Vettore) : ℝ := v.x^2 + v.y^2 + v.z^2
def norma (v : Vettore) : ℝ := Real.sqrt (quadrato v)
def prodotto (u v : Vettore) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

theorem quadrato_nonneg (v : Vettore) : 0 ≤ quadrato v := by
  unfold quadrato
  positivity

theorem norma_nonneg (v : Vettore) : 0 ≤ norma v := Real.sqrt_nonneg _

theorem norma_sq (v : Vettore) : norma v ^ 2 = quadrato v :=
  Real.sq_sqrt (quadrato_nonneg v)

/-- Identità di Lagrange in dimensione tre. -/
theorem lagrange (u v : Vettore) :
    quadrato u * quadrato v - prodotto u v ^ 2 =
      (u.x*v.y - u.y*v.x)^2 + (u.y*v.z - u.z*v.y)^2 + (u.z*v.x - u.x*v.z)^2 := by
  unfold quadrato prodotto
  ring

theorem prodotto_le (u v : Vettore) : prodotto u v ≤ norma u * norma v := by
  have h : prodotto u v ^ 2 ≤ (norma u * norma v)^2 := by
    rw [mul_pow, norma_sq, norma_sq, ← sub_nonneg, lagrange]
    positivity
  nlinarith only [h, mul_nonneg (norma_nonneg u) (norma_nonneg v)]

theorem triangolare (u v : Vettore) : norma (somma u v) ≤ norma u + norma v := by
  have espandi : quadrato (somma u v) = quadrato u + quadrato v + 2 * prodotto u v := by
    unfold quadrato prodotto somma
    dsimp
    ring
  have h : norma (somma u v)^2 ≤ (norma u + norma v)^2 := by
    rw [norma_sq, espandi, add_sq, norma_sq, norma_sq]
    linarith only [prodotto_le u v]
  nlinarith only [h, add_nonneg (norma_nonneg u) (norma_nonneg v)]

theorem norma_scala (v : Vettore) {k : ℝ} (hk : 0 ≤ k) :
    norma (scala k v) = k * norma v := by
  have eq : quadrato (scala k v) = k^2 * quadrato v := by
    unfold quadrato scala
    dsimp
    ring
  unfold norma
  rw [eq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- L'errore allineato al vettore nominale realizza il massimo.
Per uno scarto nominale nullo si sceglie il primo asse. -/
theorem errore_estremo (v : Vettore) {ρ : ℝ} (hr : 0 ≤ ρ) :
    ∃ e, norma e = ρ ∧ norma (somma v e) = norma v + ρ := by
  rcases (norma_nonneg v).eq_or_lt with h | h
  · have hq : v.x^2 + v.y^2 + v.z^2 = 0 := by
      change quadrato v = 0
      rw [← norma_sq, ← h]
      norm_num
    have hx : v.x = 0 := by nlinarith only [hq, sq_nonneg v.y, sq_nonneg v.z]
    have hy : v.y = 0 := by nlinarith only [hq, sq_nonneg v.x, sq_nonneg v.z]
    have hz : v.z = 0 := by nlinarith only [hq, sq_nonneg v.x, sq_nonneg v.y]
    refine ⟨⟨ρ, 0, 0⟩, ?_, ?_⟩
    · simp [norma, quadrato, Real.sqrt_sq hr]
    · rw [← h]
      simp [norma, quadrato, somma, hx, hy, hz, Real.sqrt_sq hr]
  · let k := ρ / norma v
    have hk : 0 ≤ k := div_nonneg hr h.le
    have hkρ : k * norma v = ρ := div_mul_cancel₀ _ h.ne'
    have totale : somma v (scala k v) = scala (1 + k) v := by
      simp only [somma, scala, add_mul, one_mul]
    refine ⟨scala k v, (norma_scala v hk).trans hkρ, ?_⟩
    rw [totale, norma_scala v (add_nonneg zero_le_one hk), add_mul, one_mul, hkρ]

/-! ## Cono temporale futuro e incertezza sulla posizione -/

def intervallo (s : ℝ) (v : Vettore) := -s^2 + quadrato v
def Futuro (s : ℝ) (v : Vettore) : Prop := norma v < s
def Garantito (s : ℝ) (v : Vettore) (ρ : ℝ) : Prop :=
  ∀ e, norma e ≤ ρ → Futuro s (somma v e)

theorem futuro_iff_intervallo (s : ℝ) (v : Vettore) :
    Futuro s v ↔ 0 < s ∧ intervallo s v < 0 := by
  unfold Futuro intervallo
  rw [← norma_sq]
  constructor
  · intro h
    exact ⟨(norma_nonneg v).trans_lt h, by nlinarith only [h, norma_nonneg v]⟩
  · rintro ⟨hs, h⟩
    nlinarith only [hs, h]

theorem garantito_iff (s : ℝ) (v : Vettore) {ρ : ℝ} (hr : 0 ≤ ρ) :
    Garantito s v ρ ↔ norma v + ρ < s := by
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := errore_estremo v hr
    rw [← heq]
    exact h e he.le
  · intro h e he
    exact ((triangolare v e).trans (add_le_add le_rfl he)).trans_lt h

theorem soglia_tempo {c ρ : ℝ} (hc : 0 < c) (hr : 0 ≤ ρ) (ε : ℝ) (v : Vettore) :
    Garantito (c * ε) v ρ ↔ (norma v + ρ) / c < ε := by
  rw [garantito_iff _ _ hr, div_lt_iff₀ hc, mul_comm c]

theorem futuro_somma {s t : ℝ} {u v : Vettore} (h : Futuro s u) (k : Futuro t v) :
    Futuro (s + t) (somma u v) :=
  (triangolare u v).trans_lt (add_lt_add h k)

theorem garantito_somma {s t ρ σ : ℝ} {u v : Vettore} (hr : 0 ≤ ρ) (hp : 0 ≤ σ)
    (h : Garantito s u ρ) (k : Garantito t v σ) :
    Garantito (s + t) (somma u v) (ρ + σ) := by
  rw [garantito_iff _ _ (add_nonneg hr hp)]
  linarith only [(garantito_iff s u hr).mp h, (garantito_iff t v hp).mp k, triangolare u v]

/-! ## Boost di Lorentz lungo il primo asse, con a² − b² = 1 e a positivo -/

def spazioBoost (a b s : ℝ) (v : Vettore) : Vettore := ⟨a * v.x - b * s, v.y, v.z⟩

theorem intervallo_boost {a b : ℝ} (hab : a^2 - b^2 = 1) (s : ℝ) (v : Vettore) :
    intervallo (a * s - b * v.x) (spazioBoost a b s v) = intervallo s v := by
  simp only [intervallo, spazioBoost, quadrato]
  linear_combination (v.x^2 - s^2) * hab

theorem futuro_boost {a b s : ℝ} {v : Vettore} (ha : 0 < a) (hab : a^2 - b^2 = 1)
    (h : Futuro s v) : Futuro (a * s - b * v.x) (spazioBoost a b s v) := by
  obtain ⟨hs, hi⟩ := (futuro_iff_intervallo s v).mp h
  rw [futuro_iff_intervallo, intervallo_boost hab]
  refine ⟨?_, hi⟩
  have h1 : 0 < a + b := by nlinarith only [ha, hab]
  have h2 : 0 < a - b := by nlinarith only [ha, hab]
  unfold intervallo quadrato at hi
  have h3 : 0 < s - v.x := by nlinarith only [hs, hi, sq_nonneg v.y, sq_nonneg v.z]
  have h4 : 0 < s + v.x := by nlinarith only [hs, hi, sq_nonneg v.y, sq_nonneg v.z]
  linarith only [mul_pos h1 h3, mul_pos h2 h4]

/-! ## Verifiche numeriche esatte, in metri e secondi -/

def cSI : ℝ := 299792458
def picosecondo : ℝ := 1 / 1000000000000
def micrometro : ℝ := 1 / 1000000

theorem luce_un_ps : cSI * picosecondo = (299792458 / 1000000) * micrometro := by
  norm_num [cSI, picosecondo, micrometro]

def scarto : Vettore := ⟨60 * micrometro, 80 * micrometro, 240 * micrometro⟩

theorem norma_scarto : norma scarto = 260 * micrometro := by
  apply (Real.sqrt_eq_iff_eq_sq (quadrato_nonneg scarto)
    (show 0 ≤ 260 * micrometro by norm_num [micrometro])).mpr
  norm_num [scarto, quadrato, micrometro]

theorem margine_canonico {ρ : ℝ} (hr : 0 ≤ ρ) :
    Garantito (cSI * picosecondo) scarto ρ ↔ ρ < (39792458 / 1000000) * micrometro := by
  rw [garantito_iff _ _ hr, norma_scarto, luce_un_ps]
  constructor <;> intro h <;> linarith only [h]

theorem due_tolleranze :
    Garantito (cSI * picosecondo) scarto (39 * micrometro) ∧
    ¬ Garantito (cSI * picosecondo) scarto (40 * micrometro) := by
  rw [margine_canonico (by norm_num [micrometro]), margine_canonico (by norm_num [micrometro])]
  norm_num [micrometro]

end
end Eschaton.Rientro
