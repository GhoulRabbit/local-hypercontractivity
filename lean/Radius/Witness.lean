import Radius.Scale
import Radius.Averages

/-!
Actual positive inputs of mean one for the n-fold conditional expectation. The sort of
an input is (Fin n → Bool) → ℝ. The domain of its output is Fin n → Option Bool.
The inequalities concern raw moments. The fourth power of the three-halves input
moment is the sixth power of the three-halves norm.
-/
namespace Radius
noncomputable section

lemma fourth_cost {u h : ℝ} (hh : 0 < h) (hb : h ≤ 1/32768) (hu : 0 ≤ u) (hm : u ≤ h) :
    (1 + 3*u/2 + M h)^4 < 1 + 6*u + 5*M h := by
  have hr := Real.sq_sqrt hh.le
  have hr' := Real.sqrt_nonneg h
  have hq : Real.sqrt h ≤ 1/100 := by nlinarith
  have hp : 0 < M h := by unfold M; positivity
  have ht : M h ≤ h := by
    unfold M
    nlinarith
  have hs : h^2 = M h * Real.sqrt h := by
    rw [M, mul_assoc, Real.mul_self_sqrt hh.le]
    ring
  let d := 3*u/2 + M h
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 5*h/2 := by unfold d; linarith
  have h1 : d ≤ 1 := hd'.trans (by linarith only [hb])
  have ha : d^2 ≤ (5*h/2)^2 := pow_le_pow_left₀ hd hd' 2
  have hc : 11*d^2 < M h := by
    have hv := mul_le_mul_of_nonneg_left hq hp.le
    calc
      11*d^2 ≤ 11*(5*h/2)^2 := mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = 275/4 * (M h * Real.sqrt h) := by rw [← hs]; ring
      _ < M h := by linarith only [hp,hv]
  have hw : d^3 ≤ d^2 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg d)]
  have hx : d^4 ≤ d^3 := by nlinarith [mul_le_mul_of_nonneg_left h1 (pow_nonneg hd 3)]
  calc
    _ = (1+d)^4 := by unfold d; ring
    _ ≤ 1 + 4*d + 11*d^2 := by linarith
    _ < _ := by unfold d at *; linarith

lemma M_four {x : ℝ} (hx : 0 ≤ x) : M x ^ 4 = x^6 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, M_sq hx, ← pow_mul]

def witness (k : ℕ) : (Fin (1000*k) → Bool) → ℝ :=
  perturb (1000*k) (amp (1000*k) (stepSize k))

theorem witness_failure (k : ℕ) (hk : 0 < k) :
    (avg (tensor (1000*k) fair) (fun x => M (witness k x)))^4 <
    avg (tensor (1000*k) flags) (fun y => (erase (1000*k) (witness k) y)^6) := by
  let n := 1000*k
  let h := stepSize k
  let a := amp n h
  have hh : 0 < h := step_pos k
  have ha : 0 ≤ a := amp_nn _ _
  have hm : a * 5^n ≤ h := mean_le n hh.le
  have hs : M a * 14^n = M h := amp_eq n hh.le
  have hb := perturb_input n ha
  rw [hs] at hb
  have ht : 0 ≤ avg (tensor n fair) (fun x => M (perturb n a x)) :=
    avg_nonneg (tensor_law fair_law n) (fun x => M_nonneg (perturb_positive n ha x).le)
  refine lt_of_lt_of_le ?_ (perturb_output n ha)
  refine lt_of_le_of_lt (pow_le_pow_left₀ ht hb 4) ?_
  rw [div_pow, M_four (by positivity)]
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  have hc := fourth_cost hh (step_le k hk) (by positivity : 0 ≤ a*5^n) hm
  have hg : 5 * M h < a^6 * (5048063/125)^n := dominance k hk
  exact lt_trans hc (by linarith)

theorem witness_family (k : ℕ) (hk : 0 < k) :
    (∀ x, 0 < witness k x) ∧
    avg (tensor (1000*k) fair) (witness k) = 1 ∧
    avg (tensor (1000*k) fair) (fun x => M |witness k x - 1|) ≤ M (2 * stepSize k) ∧
    (avg (tensor (1000*k) fair) (fun x => M (witness k x)))^4 <
      avg (tensor (1000*k) flags) (fun y => (erase (1000*k) (witness k) y)^6) := by
  exact ⟨perturb_positive _ (amp_nn _ _), perturb_mean _ (amp_nn _ _),
    perturb_distance _ (amp_nn _ _) (mean_le _ (step_pos k).le) (amp_eq _ (step_pos k).le),
    witness_failure k hk⟩

/-- For every positive radius, a positive mean-one input inside the three-halves ball
    violates the three-halves to six contraction of the actual product erasure map. -/
theorem arbitrarily_small_failure (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : (Fin n → Bool) → ℝ,
      (∀ x, 0 < f x) ∧ avg (tensor n fair) f = 1 ∧
      avg (tensor n fair) (fun x => M |f x - 1|) ≤ M ε ∧
      (avg (tensor n fair) (fun x => M (f x)))^4 <
        avg (tensor n flags) (fun y => (erase n f y)^6) := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < ε/2 by positivity) (show (1/32768:ℝ) < 1 by norm_num)
  have hstep : 2 * stepSize (j+1) ≤ ε := by
    unfold stepSize
    rw [pow_succ]
    have h0 : (0:ℝ) ≤ (1/32768:ℝ)^j := by positivity
    linarith
  obtain ⟨hp,hm,hd,hf⟩ := witness_family (j+1) (by omega)
  exact ⟨1000*(j+1), by omega, witness (j+1), hp, hm,
    hd.trans (M_mono (mul_nonneg (by norm_num) (step_pos _).le) hstep), hf⟩

end
end Radius
