import Radius.Moments

/-! The exact growth estimate in the explicit witness. -/
namespace Radius
noncomputable section

def gain : ℝ := 5048063/4802000

def stepSize (k : ℕ) : ℝ := (1/32768 : ℝ)^k

def amp (n : ℕ) (h : ℝ) : ℝ := ((M h / 14^n) ^ ((3 : ℝ)⁻¹))^2

lemma step_pos (k : ℕ) : 0 < stepSize k := by unfold stepSize; positivity

lemma step_le (k : ℕ) (hk : 0 < k) : stepSize k ≤ 1/32768 := by
  simpa only [stepSize, pow_one] using
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/32768) (by norm_num) (show 1 ≤ k from hk)

lemma amp_nn (n : ℕ) (h : ℝ) : 0 ≤ amp n h := sq_nonneg _

lemma amp_eq (n : ℕ) {h : ℝ} (hh : 0 ≤ h) : M (amp n h) * 14^n = M h := by
  have hm := M_nonneg hh
  have hv : 0 ≤ M h / 14^n := by positivity
  have he := Real.rpow_inv_natCast_pow hv (show (3:ℕ) ≠ 0 by decide)
  norm_num only [Nat.cast_ofNat] at he
  rw [one_div] at he
  conv_lhs =>
    rw [M, amp, Real.sqrt_sq (by positivity), ← pow_succ, he, div_mul_cancel₀ _ (by positivity)]
    
lemma mean_le (n : ℕ) {h : ℝ} (hh : 0 ≤ h) : amp n h * 5^n ≤ h := by
  have h0 := amp_nn n h
  have ht := congrArg (fun x : ℝ => x^2) (amp_eq n hh)
  change (M (amp n h) * 14^n)^2 = M h ^2 at ht
  rw [mul_pow, M_sq h0, M_sq hh, ← pow_mul, Nat.mul_comm n, pow_mul] at ht
  apply (pow_le_pow_iff_left₀ (by positivity) hh (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul, ← ht]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

lemma gain_pos : 0 < gain := by norm_num [gain]

lemma gain_125 : (512:ℝ) < gain^125 := by
  norm_num [gain]

lemma gain_block : (256:ℝ) < gain^2000 * (1/32768)^9 := by
  calc
    (256:ℝ) < 512^16 * (1/32768)^9 := by norm_num
    _ < (gain^125)^16 * (1/32768)^9 :=
      mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ gain_125 (by norm_num) (by decide)) (by norm_num)
    _ = _ := by rw [← pow_mul]

lemma tail_gain (k : ℕ) (hk : 0 < k) :
    (16:ℝ)^k < gain^(1000*k) * (M (stepSize k))^3 := by
  have he : (gain^(1000*k)*(M (stepSize k))^3)^2 =
      (gain^2000 * (1/32768)^9)^k := by
    rw [mul_pow, ← pow_mul, show 1000*k*2=2000*k by omega, pow_mul gain 2000 k]
    rw [← pow_mul (M (stepSize k)), Nat.mul_comm 3 2, pow_mul (M (stepSize k)), M_sq (step_pos k).le, ← pow_mul (stepSize k), stepSize]
    rw [show 3*3=9 by decide, ← pow_mul (1/32768:ℝ), Nat.mul_comm k 9, pow_mul (1/32768:ℝ), mul_pow]
  have hp := gain_pos
  have hm := M_nonneg (step_pos k).le
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [he, ← pow_mul, Nat.mul_comm k 2, pow_mul, show (16:ℝ)^2=256 by norm_num]
  exact pow_lt_pow_left₀ gain_block (by norm_num) hk.ne'

lemma scale_six (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (amp n h)^6 * (5048063/125)^n = gain^n * M h ^ 4 := by
  have he : (5048063:ℝ)/125 = gain * 14^4 := by norm_num [gain]
  have ht := congrArg (fun x : ℝ => x^4) (amp_eq n hh)
  change (M (amp n h) * 14^n)^4 = M h ^4 at ht
  rw [mul_pow, show M (amp n h)^4 = (amp n h)^6 from
    calc M (amp n h)^4 = (M (amp n h)^2)^2 := by ring
         _ = _ := by rw [M_sq (amp_nn _ _)]; ring] at ht
  rw [he, mul_pow, ← ht, ← pow_mul, Nat.mul_comm 4 n, pow_mul]
  ring

lemma dominance (k : ℕ) (hk : 0 < k) :
    5 * M (stepSize k) < (amp (1000*k) (stepSize k))^6 * (5048063/125)^(1000*k) := by
  have h := step_pos k
  have hm : 0 < M (stepSize k) := by unfold M; positivity
  have hpow : (16:ℝ) ≤ 16^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (show 1 ≤ k from hk)
  have hg := tail_gain k hk
  rw [scale_six (1000*k) h.le, pow_succ (M (stepSize k)) 3, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (lt_trans (by linarith : (5:ℝ)<16^k) hg) hm

end
end Radius
