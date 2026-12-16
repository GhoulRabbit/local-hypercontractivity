import Radius.Laws

namespace Radius
noncomputable section

def perturb (n : ℕ) (a : ℝ) (x : Fin n → Bool) : ℝ :=
  (1 + a * tensor n bit x) / (1 + a * 5^n)

lemma perturb_positive (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : Fin n → Bool) :
    0 < perturb n a x := by
  have h := tensor_nonneg bit_nn x
  unfold perturb
  positivity

lemma perturb_mean (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    avg (tensor n fair) (perturb n a) = 1 := by
  unfold perturb
  rw [avg_div,avg_add,avg_const (tensor_law fair_law n),avg_scale,
    avg_tensor,mean_bit, div_self (by positivity)]

lemma perturb_distance (n : ℕ) {a h : ℝ} (ha : 0 ≤ a) (hm : a * 5^n ≤ h)
    (hs : M a * 14^n = M h) :
    avg (tensor n fair) (fun x => M |perturb n a x - 1|) ≤ M (2*h) := by
  have hw := tensor_law fair_law n
  have hh : 0 ≤ h := le_trans (by positivity) hm
  have he : (2:ℝ) ≤ M 2 := by
    have hs' := M_sq (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [M_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ avg (tensor n fair) (fun x => M (a * tensor n bit x) + M h) :=
      avg_mono hw (fun x => M_deviation (mul_nonneg ha (tensor_nonneg bit_nn x)) (by positivity) hm)
    _ = M h + M h := by
      rw [avg_add, avg_const hw]
      simp_rw [M_mul ha]
      rw [avg_scale, mean_tensor_M, hs]
    _ ≤ M (2*h) := by
      rw [M_mul (by norm_num : (0:ℝ) ≤ 2), ← two_mul]
      exact mul_le_mul_of_nonneg_right he (M_nonneg hh)

lemma perturb_input (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    avg (tensor n fair) (fun x => M (perturb n a x)) ≤
       (1 + 3*(a*5^n)/2 + M a * 14^n) / M (1+a*5^n) := by
  have hw := tensor_law fair_law n
  have hM : 0 < M (1+a*5^n) := by unfold M; positivity
  have hn (x : Fin n → Bool) : 0 ≤ 1 + a * tensor n bit x := by
    have hx := tensor_nonneg bit_nn x
    positivity
  unfold perturb
  simp_rw [fun x => M_div (y:=1+a*5^n) (hn x)]
  rw [avg_div]
  apply div_le_div_of_nonneg_right _ hM.le
  calc
    _ ≤ avg (tensor n fair) (fun x => 1 + 3*(a*tensor n bit x)/2 + M (a * tensor n bit x)) :=
      avg_mono hw (fun x => M_add_one (mul_nonneg ha (tensor_nonneg bit_nn x)))
    _ = _ := by
      simp_rw [M_mul ha]
      rw [avg_add, avg_add, avg_const hw, avg_div, avg_scale, avg_scale, avg_tensor, mean_bit,
          avg_scale, mean_tensor_M]

lemma perturb_output (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (1 + 6*(a*5^n) + a^6 * (5048063/125)^n) / (1+a*5^n)^6 ≤
    avg (tensor n flags) (fun y => (erase n (perturb n a) y)^6) := by
  have hw := tensor_law flags_law n
  have hs (y : Fin n → Option Bool) : erase n (perturb n a) y =
      (1+a*tensor n revealed y)/(1+a*5^n) := by
    unfold perturb erase
    rw [avg_div]
    exact congrArg (fun t => t / (1+a*5^n)) (erase_shift n a y)
  simp_rw [hs, div_pow]
  rw [avg_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = avg (tensor n flags) (fun y =>
          1 + 6*(a*tensor n revealed y) + (a*tensor n revealed y)^6) := by
      simp_rw [mul_pow]
      rw [avg_add, avg_add, avg_const hw, avg_scale, avg_scale, avg_tensor, mean_revealed,
          avg_scale, mean_tensor_six, div_pow]
    _ ≤ _ := avg_mono hw (fun y => sixth_lower (mul_nonneg ha (tensor_nonneg revealed_nn y)))

end
end Radius
