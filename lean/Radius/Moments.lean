import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-!
The three-halves moment x * √x, and inequalities used after normalization.
All functions we put into M are nonnegative on the relevant event.
-/
namespace Radius

noncomputable section

def M (x : ℝ) : ℝ := x * Real.sqrt x

lemma M_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M x := by
  unfold M
  positivity

lemma M_sq {x : ℝ} (hx : 0 ≤ x) : M x ^ 2 = x ^ 3 := by
  rw [M, mul_pow, Real.sq_sqrt hx]
  ring

lemma M_mul {x y : ℝ} (hx : 0 ≤ x) : M (x * y) = M x * M y := by
  rw [M, Real.sqrt_mul hx, M, M]
  ring

lemma M_div {x y : ℝ} (hx : 0 ≤ x) : M (x / y) = M x / M y := by
  rw [M, Real.sqrt_div hx, M, M]
  ring

lemma M_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : M x ≤ M y := by
  unfold M
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (hx.trans hxy)

lemma M_add_one {x : ℝ} (hx : 0 ≤ x) :
    M (1 + x) ≤ 1 + 3*x/2 + M x := by
  have hs : (Real.sqrt x)^2 = x := Real.sq_sqrt hx
  have hp : 0 ≤ 2 - 3*Real.sqrt x/4 + 3*x := by
    nlinarith [sq_nonneg (Real.sqrt x - 1/8)]
  have hc : M (1+x)^2 ≤ (1 + 3*x/2 + M x)^2 := by
    rw [M_sq (by positivity), add_sq (1 + 3*x/2), M_sq hx]
    rw [M]
    nlinarith [mul_nonneg (mul_nonneg hx (Real.sqrt_nonneg x)) hp, congrArg (fun t => x*t) hs]
  have hm := M_nonneg hx
  nlinarith [M_nonneg (show 0 ≤ 1+x by positivity)]

lemma M_powers (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : M (x ^ n) = M x ^ n := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [pow_succ, M_mul (by positivity), ih, pow_succ]

lemma M_deviation {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hbound : y ≤ h) :
    M |(1+x)/(1+y)-1| ≤ M x + M h := by
  have ha : |(1+x)/(1+y)-1| ≤ max x h := by
    rw [show (1+x)/(1+y)-1 = (x-y)/(1+y) by field_simp, abs_div, abs_of_pos (by positivity : 0 < 1+y)]
    apply (div_le_iff₀ (by positivity : 0 < 1+y)).mpr
    have hd := le_max_left x h
    have he := le_max_right x h
    have hf := mul_nonneg (hx.trans hd) hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine (M_mono (abs_nonneg _) ha).trans ?_
  rcases le_total x h with hu|hu
  · rw [max_eq_right hu]
    exact le_add_of_nonneg_left (M_nonneg hx)
  · rw [max_eq_left hu]
    exact le_add_of_nonneg_right (M_nonneg (hy.trans hbound))

lemma sixth_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + 6*x + x^6 ≤ (1+x)^6 := by
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]

end
end Radius
