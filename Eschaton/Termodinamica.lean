module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Termodinamica del mana

Registro isotermo a passi finiti. Il reintegro è lavoro fornito al dispositivo.
Il calore è positivo in entrata e il lavoro utile in uscita.
Le ipotesi costitutive sul trasporto compaiono solo nella parte finale.
-/

namespace Eschaton.Termodinamica

open Finset

/-- Gli stati hanno indici da 0 a n. I flussi integrati hanno indici da 0 a n−1. -/
structure Registro where
  T : ℝ
  energia : ℕ → ℝ
  entropia : ℕ → ℝ
  calore : ℕ → ℝ
  reintegro : ℕ → ℝ
  lavoro : ℕ → ℝ
  produzione : ℕ → ℝ

/-- Le leggi valgono soltanto negli intervalli effettivamente osservati. -/
structure Ammissibile (r : Registro) (n : ℕ) : Prop where
  temperatura : 0 < r.T
  primo : ∀ i < n, r.energia (i + 1) - r.energia i =
    r.calore i + r.reintegro i - r.lavoro i
  secondo : ∀ i < n, r.T * (r.entropia (i + 1) - r.entropia i) =
    r.calore i + r.T * r.produzione i
  irreversibilita : ∀ i < n, 0 ≤ r.produzione i

def libera (r : Registro) (i : ℕ) : ℝ := r.energia i - r.T * r.entropia i

def totale (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ i ∈ range n, f i

/-- Riserva di lavoro prima della sottrazione delle perdite. -/
def disponibile (r : Registro) (n : ℕ) : ℝ :=
  totale n r.reintegro + libera r 0 - libera r n

variable {r : Registro} {n : ℕ}

theorem Ammissibile.restringi (a : Ammissibile r n) {k : ℕ} (hk : k ≤ n) :
    Ammissibile r k where
  temperatura := a.temperatura
  primo i hi := a.primo i (lt_of_lt_of_le hi hk)
  secondo i hi := a.secondo i (lt_of_lt_of_le hi hk)
  irreversibilita i hi := a.irreversibilita i (lt_of_lt_of_le hi hk)

/-- Il calore si elimina combinando i due bilanci locali. -/
theorem passo (a : Ammissibile r n) {i : ℕ} (hi : i < n) :
    r.lavoro i + r.T * r.produzione i =
      r.reintegro i + libera r i - libera r (i + 1) := by
  unfold libera
  linarith only [a.primo i hi, a.secondo i hi]

/-- Il bilancio di tutte le tappe dipende dalle energie libere ai soli estremi. -/
theorem bilancio (a : Ammissibile r n) :
    totale n r.lavoro + r.T * totale n r.produzione = disponibile r n := by
  induction n with
  | zero => simp [disponibile, totale]
  | succ k ih =>
    have precedente := ih (a.restringi (Nat.le_succ k))
    have ultimo := passo a (Nat.lt_succ_self k)
    simp only [disponibile, totale, sum_range_succ] at precedente ⊢
    linarith only [precedente, ultimo]

theorem lavoro_le (a : Ammissibile r n) :
    totale n r.lavoro ≤ disponibile r n := by
  have hp : 0 ≤ totale n r.produzione :=
    sum_nonneg fun i hi => a.irreversibilita i (mem_range.mp hi)
  rw [← bilancio a]
  exact le_add_of_nonneg_right (mul_nonneg a.temperatura.le hp)

/-- La saturazione richiede produzione nulla in ogni singolo passo. -/
theorem saturazione_iff (a : Ammissibile r n) :
    totale n r.lavoro = disponibile r n ↔ ∀ i < n, r.produzione i = 0 := by
  have hp : ∀ i ∈ range n, 0 ≤ r.produzione i :=
    fun i hi => a.irreversibilita i (mem_range.mp hi)
  have hz : totale n r.produzione = 0 ↔ ∀ i < n, r.produzione i = 0 := by
    simpa only [totale, mem_range] using sum_eq_zero_iff_of_nonneg hp
  rw [← hz]
  constructor
  · intro h
    have he : r.T * totale n r.produzione = 0 := by
      linarith only [bilancio a, h]
    exact (mul_eq_zero.mp he).resolve_left a.temperatura.ne'
  · intro h
    simpa only [h, mul_zero, add_zero] using bilancio a

theorem ciclo (a : Ammissibile r n) (hc : libera r n = libera r 0) :
    totale n r.lavoro ≤ totale n r.reintegro := by
  simpa only [disponibile, hc, add_sub_cancel_right] using lavoro_le a

theorem ciclo_senza_reintegro (a : Ammissibile r n) (hc : libera r n = libera r 0)
    (hr : totale n r.reintegro = 0) : totale n r.lavoro ≤ 0 :=
  (ciclo a hc).trans_eq hr

/-- Il ritorno allo stato iniziale può accompagnarsi a un lavoro positivo.
Il primo passo carica il dispositivo, il secondo lo scarica. -/
theorem ciclo_alimentato :
    ∃ b : Registro, Ammissibile b 2 ∧ b.energia 2 = b.energia 0 ∧
      b.entropia 2 = b.entropia 0 ∧ totale 2 b.reintegro = 4 ∧
      totale 2 b.lavoro = 2 ∧ totale 2 b.produzione = 2 := by
  let b : Registro := {
    T := 1
    energia := fun i => if i = 1 then 2 else 0
    entropia := fun _ => 0
    calore := fun _ => -1
    reintegro := fun i => if i = 0 then 4 else 0
    lavoro := fun _ => 1
    produzione := fun _ => 1 }
  refine ⟨b, ?_, ?_⟩
  · constructor
    · norm_num [b]
    · intro i hi
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> norm_num [b]
    · intro i _
      norm_num [b]
    · intro i _
      norm_num [b]
  · norm_num [b, totale, sum_range_succ]

/-! ## Moto a tratti e tempo finito -/

/-- d è la durata del movimento nel passo, v la velocità media con segno. -/
def dislivello (n : ℕ) (d v : ℕ → ℝ) : ℝ := totale n fun i => d i * v i

def azione (n : ℕ) (d v : ℕ → ℝ) : ℝ := totale n fun i => d i * (v i)^2

/-- Identità di completamento del quadrato per una qualsiasi velocità di confronto. -/
theorem scarto (n : ℕ) (d v : ℕ → ℝ) (u : ℝ) :
    totale n (fun i => d i * (v i - u)^2) =
      azione n d v - 2 * u * dislivello n d v + u^2 * totale n d := by
  induction n with
  | zero => simp [totale, azione, dislivello]
  | succ k ih =>
    simp only [azione, dislivello, totale, sum_range_succ] at ih ⊢
    rw [ih]
    ring

variable {d v : ℕ → ℝ} {h τ : ℝ}

/-- Il difetto rispetto al minimo è esattamente la somma degli scarti quadratici. -/
theorem eccesso (ht : 0 < τ) (hd : totale n d = τ) (hv : dislivello n d v = h) :
    azione n d v - h^2 / τ = totale n (fun i => d i * (v i - h / τ)^2) := by
  rw [scarto, hd, hv]
  have hcancel := div_mul_cancel₀ h ht.ne'
  have hsq : h^2 / τ = (h / τ) * h := by rw [div_mul_eq_mul_div, sq]
  rw [hsq]
  have h₂ := congrArg (fun x : ℝ => h / τ * x) hcancel
  linarith only [h₂]

theorem azione_minima (ht : 0 < τ) (hd : totale n d = τ) (hv : dislivello n d v = h)
    (hd0 : ∀ i < n, 0 ≤ d i) : h^2 / τ ≤ azione n d v := by
  rw [← sub_nonneg, eccesso ht hd hv]
  exact sum_nonneg fun i hi => mul_nonneg (hd0 i (mem_range.mp hi)) (sq_nonneg _)

/-- La velocità dei passi di sola sosta è irrilevante. -/
theorem minimo_iff (ht : 0 < τ) (hd : totale n d = τ) (hv : dislivello n d v = h)
    (hd0 : ∀ i < n, 0 ≤ d i) :
    azione n d v = h^2 / τ ↔ ∀ i < n, d i = 0 ∨ v i = h / τ := by
  rw [← sub_eq_zero, eccesso ht hd hv]
  have hp : ∀ i ∈ range n, 0 ≤ d i * (v i - h / τ)^2 :=
    fun i hi => mul_nonneg (hd0 i (mem_range.mp hi)) (sq_nonneg _)
  simpa only [totale, mem_range, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] using
    sum_eq_zero_iff_of_nonneg hp

/-- s misura il tempo in sosta. Sono ipotesi fisiche aggiuntive, distinte
dai due principi e dalla geometria del moto. -/
structure Trasporto (r : Registro) (n : ℕ) (d v s : ℕ → ℝ) (γ p : ℝ) : Prop where
  durate : ∀ i < n, 0 ≤ d i
  soste : ∀ i < n, 0 ≤ s i
  attrito : 0 ≤ γ
  potenza : 0 ≤ p
  perdita : ∀ i < n, γ * (d i * (v i)^2) + p * s i ≤ r.T * r.produzione i

variable {s : ℕ → ℝ} {γ p m g : ℝ}

theorem dissipazione (b : Trasporto r n d v s γ p) :
    γ * azione n d v + p * totale n s ≤ r.T * totale n r.produzione := by
  simp only [azione, totale, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi => b.perdita i (mem_range.mp hi)

/-- Si include nel lavoro utile almeno l'aumento dell'energia potenziale. -/
theorem costo_goccia (a : Ammissibile r n) (b : Trasporto r n d v s γ p)
    (ht : 0 < τ) (hd : totale n d = τ) (hv : dislivello n d v = h)
    (hw : m * g * h ≤ totale n r.lavoro) :
    m * g * h + γ * (h^2 / τ) + p * totale n s ≤ disponibile r n := by
  have hm := mul_le_mul_of_nonneg_left (azione_minima ht hd hv b.durate) b.attrito
  linarith only [hm, hw, dissipazione b, bilancio a]

theorem sosta_massima (a : Ammissibile r n) (b : Trasporto r n d v s γ p)
    (ht : 0 < τ) (hd : totale n d = τ) (hv : dislivello n d v = h)
    (hw : m * g * h ≤ totale n r.lavoro) (hp : 0 < p) :
    totale n s ≤ (disponibile r n - m * g * h - γ * (h^2 / τ)) / p := by
  apply (le_div_iff₀ hp).mpr
  linarith only [costo_goccia a b ht hd hv hw]

/-- Dati di prova del quaderno in unità SI. -/
theorem esempio_fontana :
    ((0.0013 : ℝ) - 0.001 * 9.8 * 0.1 - 0.004 * (0.1^2 / 2)) / 0.00005 = 6 := by
  norm_num

/-- Il tetto di spesa limita ogni protocollo che rispetti i dati della prima riga. -/
theorem sosta_fontana_le_sei (a : Ammissibile r n)
    (b : Trasporto r n d v s 0.004 0.00005)
    (hd : totale n d = 2) (hv : dislivello n d v = 0.1)
    (hw : 0.001 * 9.8 * 0.1 ≤ totale n r.lavoro)
    (hb : disponibile r n ≤ 0.0013) : totale n s ≤ 6 := by
  refine (sosta_massima a b (by norm_num) hd hv hw (by norm_num)).trans ?_
  rw [← esempio_fontana]
  apply div_le_div_of_nonneg_right _ b.potenza
  linarith only [hb]

/-- Con lo stesso tetto nemmeno una sosta nulla consente la salita in un decimo. -/
theorem salita_rapida_esclusa (a : Ammissibile r n)
    (b : Trasporto r n d v s 0.004 0.00005)
    (hd : totale n d = 0.1) (hv : dislivello n d v = 0.1)
    (hw : 0.001 * 9.8 * 0.1 ≤ totale n r.lavoro) : 0.0013 < disponibile r n := by
  have hs : 0 ≤ totale n s := sum_nonneg fun i hi => b.soste i (mem_range.mp hi)
  have hl := costo_goccia a b (by norm_num) hd hv hw
  linarith only [hs, hl]

end Eschaton.Termodinamica
