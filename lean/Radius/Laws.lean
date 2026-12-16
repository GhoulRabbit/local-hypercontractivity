import Radius.Moments

/-! Finite probability laws, their products and the exact conditional expectation for erasure. -/
namespace Radius
noncomputable section
open Finset

variable {ι κ : Type} [Fintype ι] {n : ℕ}

def avg (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

def Law (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def tensor (n : ℕ) (f : ι → ℝ) (x : Fin n → ι) : ℝ := ∏ i, f (x i)

lemma avg_mono {w f g : ι → ℝ} (hw : Law w) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw.1 i)

lemma avg_const {w : ι → ℝ} (hw : Law w) (c : ℝ) : avg w (fun _ => c) = c := by
  simp only [avg, ← sum_mul, hw.2, one_mul]

lemma avg_add (w f g : ι → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_scale (w f : ι → ℝ) (c : ℝ) :
    avg w (fun i => c * f i) = c * avg w f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma avg_div (w f : ι → ℝ) (c : ℝ) :
    avg w (fun i => f i / c) = avg w f / c := by
  simp only [avg, sum_div, mul_div_assoc]

lemma avg_nonneg {w f : ι → ℝ} (hw : Law w) (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg w f :=
  sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hf i)

omit [Fintype ι] in
lemma tensor_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (x : Fin n → ι) :
    0 ≤ tensor n f x := prod_nonneg fun i _ => hf (x i)

lemma total_tensor (n : ℕ) (f : ι → ℝ) : ∑ x, tensor n f x = (∑ i, f i)^n := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ i => f i)
  simpa only [tensor, prod_const, card_univ, Fintype.card_fin] using h.symm

lemma tensor_law {w : ι → ℝ} (hw : Law w) (n : ℕ) : Law (tensor n w) :=
  ⟨tensor_nonneg hw.1, by rw [total_tensor, hw.2, one_pow]⟩

lemma avg_tensor (w f : ι → ℝ) (n : ℕ) :
    avg (tensor n w) (tensor n f) = (avg w f)^n := by
  simpa only [avg, tensor, prod_mul_distrib] using total_tensor n (fun i => w i * f i)

omit [Fintype ι] in
lemma M_tensor {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (x : Fin n → ι) :
    M (tensor n f x) = tensor n (fun i => M (f i)) x := by
  have aux (s : Finset (Fin n)) : M (∏ i ∈ s, f (x i)) = ∏ i ∈ s, M (f (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp [M]
    | @insert i s hi ih => rw [prod_insert hi, prod_insert hi, M_mul (hf _), ih]
  exact aux univ

def kernel (K : κ → ι → ℝ) (n : ℕ) (y : Fin n → κ) (x : Fin n → ι) : ℝ :=
  ∏ i, K (y i) (x i)

lemma kernel_law {K : κ → ι → ℝ} (hK : ∀ j, Law (K j)) (y : Fin n → κ) :
    Law (kernel K n y) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hK (y i)).1 (x i), ?_⟩
  have h := Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun i j => K (y i) j)
  have e (i : Fin n) : (∑ j, K (y i) j) = 1 := (hK _).2
  simpa only [kernel, e, prod_const_one] using h.symm

lemma kernel_tensor (K : κ → ι → ℝ) (f : ι → ℝ) (y : Fin n → κ) :
    avg (kernel K n y) (tensor n f) = tensor n (fun j => avg (K j) f) y := by
  have h := Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun i j => K (y i) j * f j)
  simpa only [avg, kernel, tensor, prod_mul_distrib] using h.symm

/-- Uniform input on a bit. -/
def fair (_ : Bool) : ℝ := 1/2

/-- The erased symbol is none. A revealed bit of either value has mass 99/2000. -/
def flags : Option Bool → ℝ
  | none => 901/1000
  | some _ => 99/2000

/-- Conditional distribution of a bit given an observation. -/
def cond : Option Bool → Bool → ℝ
  | none => fair
  | some i => fun j => if j = i then 1 else 0

def bit : Bool → ℝ
  | false => 1
  | true => 9

def revealed (y : Option Bool) : ℝ := avg (cond y) bit

def erase (n : ℕ) (f : (Fin n → Bool) → ℝ) (y : Fin n → Option Bool) : ℝ :=
  avg (kernel cond n y) f

lemma fair_law : Law fair :=
  ⟨fun _ => by norm_num [fair], by norm_num [Fintype.sum_bool, fair]⟩

lemma flags_law : Law flags := by
  constructor
  · intro y
    cases y <;> norm_num [flags]
  · norm_num [Fintype.sum_option, Fintype.sum_bool, flags]

lemma cond_law (y : Option Bool) : Law (cond y) := by
  cases y with
  | none => exact fair_law
  | some i =>
    constructor
    · intro j
      simp only [cond]
      split <;> norm_num
    · cases i <;> norm_num [Fintype.sum_bool, cond]

lemma bit_nn (i : Bool) : 0 ≤ bit i := by cases i <;> norm_num [bit]

lemma revealed_nn (i : Option Bool) : 0 ≤ revealed i :=
  avg_nonneg (cond_law i) bit_nn

lemma mean_bit : avg fair bit = 5 := by norm_num [avg, Fintype.sum_bool, fair, bit]

lemma mean_revealed : avg flags revealed = 5 := by
  norm_num [avg, Fintype.sum_option, Fintype.sum_bool, flags, revealed, cond, bit, fair]

lemma moment_bit : avg fair (fun i => M (bit i)) = 14 := by
  have h : Real.sqrt 9 = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [avg, Fintype.sum_bool, fair, bit, M, h]

lemma moment_revealed : avg flags (fun i => (revealed i)^6) = 5048063/125 := by
  norm_num [avg, Fintype.sum_option, Fintype.sum_bool, flags, revealed, cond, bit, fair]

lemma erase_shift (n : ℕ) (a : ℝ) (y : Fin n → Option Bool) :
    erase n (fun x => 1 + a * tensor n bit x) y = 1 + a * tensor n revealed y := by
  unfold erase
  rw [avg_add, avg_const (kernel_law cond_law y), avg_scale, kernel_tensor]
  rfl

lemma mean_tensor_M (n : ℕ) :
    avg (tensor n fair) (fun x => M (tensor n bit x)) = 14^n := by
  simp_rw [M_tensor bit_nn]
  rw [avg_tensor, moment_bit]

lemma mean_tensor_six (n : ℕ) :
    avg (tensor n flags) (fun y => (tensor n revealed y)^6) = (5048063/125)^n := by
  have h (y : Fin n → Option Bool) :
      (tensor n revealed y)^6 = tensor n (fun i => (revealed i)^6) y := by
    simp only [tensor, Finset.prod_pow]
  simp_rw [h]
  rw [avg_tensor, moment_revealed]

end
end Radius
