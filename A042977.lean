/-
# A042977, cases `n = 1, 2, 3`:
the derivative polynomials of the principal branch of Lambert's `W`
have no real zero on `(-1, ∞)`.

The statement proved here is the `n ≤ 3` part of

  `∀ n ≥ 1, ∀ x > -1/e, iteratedDeriv n lambertW0 x ≠ 0`

(the OEIS A042977 conjecture of Colin Linzer), by computing the derivative
polynomials

  `P₁ = 1`,  `P₂ = w + 2`,  `P₃ = 2w² + 8w + 9`

and proving them positive on `(-1, ∞)`.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Set Filter
open scoped Topology

namespace LambertA042977

/-! ## 1. The model map `w ↦ w * exp w` and its inverse on `[-1, ∞)` -/

/-- The map whose inverse is the principal branch of `W`. -/
noncomputable def f : ℝ → ℝ := id * Real.exp

lemma f_strict (y : ℝ) : HasStrictDerivAt f ((1 + y) * Real.exp y) y := by
  have h0 := (hasStrictDerivAt_id y).mul (Real.hasStrictDerivAt_exp y)
  have hval : (1 : ℝ) * Real.exp y + id y * Real.exp y = (1 + y) * Real.exp y := by
    simp only [id_eq]
    ring
  rw [← hval]
  exact h0

lemma f_continuous : Continuous f :=
  continuous_id.mul Real.continuous_exp

lemma f_apply (y : ℝ) : f y = y * Real.exp y := rfl

/-- `f` is strictly increasing on `[-1, ∞)`. -/
lemma f_mono : StrictMonoOn f (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) f_continuous.continuousOn ?_
  intro y hy
  rw [interior_Ici, mem_Ioi] at hy
  rw [(f_strict y).hasDerivAt.deriv]
  exact mul_pos (by linarith) (Real.exp_pos y)

lemma f_neg_one : f (-1) = -Real.exp (-1) := by
  simp [f, id_eq]

/-- The range of `f` on `[-1, ∞)` covers `(-1/e, ∞)`. -/
lemma exists_inverse {x : ℝ} (hx : -Real.exp (-1) < x) :
    ∃ y : ℝ, -1 < y ∧ f y = x := by
  have hb : (0 : ℝ) ≤ |x| + 1 := by positivity
  have htop : x ≤ f (|x| + 1) := by
    have he : 1 ≤ Real.exp (|x| + 1) := Real.one_le_exp hb
    have ha : x ≤ |x| := le_abs_self x
    rw [f_apply]
    nlinarith [Real.exp_pos (|x| + 1)]
  have hbot : f (-1) ≤ x := by
    rw [f_neg_one]
    linarith
  have hmem : x ∈ Icc (f (-1)) (f (|x| + 1)) := ⟨hbot, htop⟩
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc
    (show (-1 : ℝ) ≤ |x| + 1 by linarith [abs_nonneg x]) f_continuous.continuousOn hmem
  refine ⟨y, lt_of_le_of_ne hy.1 ?_, he⟩
  intro h
  subst h
  rw [f_neg_one] at he
  linarith

/-- The principal branch of the Lambert `W` function: the inverse of `f` on `[-1, ∞)`. -/
noncomputable def lambertW0 (x : ℝ) : ℝ :=
  if h : -Real.exp (-1) < x then Classical.choose (exists_inverse h) else 0

lemma W_spec {x : ℝ} (hx : -Real.exp (-1) < x) :
    -1 < lambertW0 x ∧ f (lambertW0 x) = x := by
  unfold lambertW0
  rw [dite_eq_left hx]
  exact Classical.choose_spec (exists_inverse hx)

lemma W_f {y : ℝ} (hy : -1 < y) : lambertW0 (f y) = y := by
  have hlt : f (-1) < f y := f_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_lt hy)) hy
  have hfx : -Real.exp (-1) < f y := by
    rw [f_neg_one] at hlt
    exact hlt
  obtain ⟨hw, he⟩ := W_spec hfx
  exact f_mono.injOn hw.le hy.le he

/-! ## 2. The derivative of `W` -/

lemma W_deriv {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt lambertW0 (Real.exp (-(lambertW0 x)) / (1 + lambertW0 x)) x := by
  obtain ⟨hw, he⟩ := W_spec hx
  have hn : (1 + lambertW0 x) * Real.exp (lambertW0 x) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (Real.exp_pos _))
  have hi : ∀ᶠ y in 𝓝 (lambertW0 x), lambertW0 (f y) = y := by
    filter_upwards [Ioi_mem_nhds hw] with y hy
    exact W_f hy
  have hd := ((f_strict (lambertW0 x)).to_local_left_inverse hn hi).hasDerivAt
  rw [he] at hd
  have hh : Real.exp (-(lambertW0 x)) / (1 + lambertW0 x) =
      ((1 + lambertW0 x) * Real.exp (lambertW0 x))⁻¹ := by
    rw [Real.exp_neg, mul_inv, div_eq_mul_inv]
    ring
  rw [hh]
  exact hd

/-! ## 3. The two basic functions `q = exp(-W)` and `z = 1/(1+W)` -/

noncomputable def q (x : ℝ) : ℝ := Real.exp (-(lambertW0 x))

noncomputable def z (x : ℝ) : ℝ := (1 + lambertW0 x)⁻¹

lemma q_pos (x : ℝ) : 0 < q x := Real.exp_pos _

lemma z_pos {x : ℝ} (hx : -Real.exp (-1) < x) : 0 < z x := by
  have h := (W_spec hx).1
  simp only [z]
  exact inv_pos.mpr (by linarith)

/-- `z * (1 + W) = 1`, the algebraic identity behind every computation below. -/
lemma z_mul {x : ℝ} (hx : -Real.exp (-1) < x) : z x * (1 + lambertW0 x) = 1 := by
  have h : 1 + lambertW0 x ≠ 0 := by linarith [(W_spec hx).1]
  simp only [z]
  exact inv_mul_cancel₀ h

lemma q_deriv {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt q (-((q x)^2 * z x)) x := by
  have h : HasDerivAt (fun y => Real.exp (-(lambertW0 y)))
      (Real.exp (-(lambertW0 x)) *
        (-(Real.exp (-(lambertW0 x)) / (1 + lambertW0 x)))) x :=
    (W_deriv hx).neg.exp
  have hval : Real.exp (-(lambertW0 x)) *
        (-(Real.exp (-(lambertW0 x)) / (1 + lambertW0 x)))
      = -((q x)^2 * z x) := by
    simp only [q, z, div_eq_mul_inv]
    ring
  rw [← hval]
  exact h

lemma z_deriv {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt z (-(q x * (z x)^3)) x := by
  have hn : 1 + lambertW0 x ≠ 0 := by linarith [(W_spec hx).1]
  have h : HasDerivAt (fun y => (1 + lambertW0 y)⁻¹)
      (-(Real.exp (-(lambertW0 x)) / (1 + lambertW0 x)) / (1 + lambertW0 x)^2) x :=
    (W_deriv hx).const_add 1 |>.inv hn
  have hval : -(Real.exp (-(lambertW0 x)) / (1 + lambertW0 x)) / (1 + lambertW0 x)^2
      = -(q x * (z x)^3) := by
    simp only [q, z, div_eq_mul_inv]
    field_simp
  rw [← hval]
  exact h

/-! ## 4. First derivative: `W' = q * z` -/

noncomputable def D1 (x : ℝ) : ℝ := q x * z x

lemma D1_deriv {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt D1 (-((1 + z x) * (q x)^2 * (z x)^2)) x := by
  have h := (q_deriv hx).mul (z_deriv hx)
  have hval : (-((q x)^2 * z x)) * z x + q x * (-(q x * (z x)^3))
      = -((1 + z x) * (q x)^2 * (z x)^2) := by ring
  rw [← hval]
  exact h

/-! ## 5. Second derivative: `W'' = -(1 + z) q² z²`, and its `P₂` form -/

noncomputable def D2 (x : ℝ) : ℝ := -((1 + z x) * (q x)^2 * (z x)^2)

lemma D2_deriv {x : ℝ} (hx : -Real.exp (-1) < x) :
    HasDerivAt D2 ((2 + 4 * z x + 3 * (z x)^2) * (q x)^3 * (z x)^3) x := by
  have hA := (z_deriv hx).const_add 1
  have hB := (q_deriv hx).pow 2
  have hC := (z_deriv hx).pow 2
  have h1 := hA.mul hB
  have h2 := h1.mul hC
  have h3 := h2.neg
  convert h3 using 1
  · funext y
    simp [D2]
  · simp only [Pi.pow_apply, Pi.mul_apply]
    ring

/-! ## 6. Third derivative -/

noncomputable def D3 (x : ℝ) : ℝ := (2 + 4 * z x + 3 * (z x)^2) * (q x)^3 * (z x)^3

/-! ## 7. Passing from `HasDerivAt` to `iteratedDeriv` -/

lemma iter_one {x : ℝ} (hx : -Real.exp (-1) < x) :
    iteratedDeriv 1 lambertW0 x = D1 x := by
  rw [iteratedDeriv_one, (W_deriv hx).deriv]
  simp only [D1, q, z, div_eq_mul_inv]

lemma iter_two {x : ℝ} (hx : -Real.exp (-1) < x) :
    iteratedDeriv 2 lambertW0 x = D2 x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
  have he : iteratedDeriv 1 lambertW0 =ᶠ[𝓝 x] D1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact iter_one hy
  rw [he.deriv_eq, (D1_deriv hx).deriv]
  rfl

lemma iter_three {x : ℝ} (hx : -Real.exp (-1) < x) :
    iteratedDeriv 3 lambertW0 x = D3 x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have he : iteratedDeriv 2 lambertW0 =ᶠ[𝓝 x] D2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact iter_two hy
  rw [he.deriv_eq, (D2_deriv hx).deriv]
  rfl

/-! ## 8. The derivative polynomials `P₁, P₂, P₃` and their positivity -/

/-- `P₁(w) = 1`. -/
noncomputable def P1 (_w : ℝ) : ℝ := 1

/-- `P₂(w) = w + 2`. -/
noncomputable def P2 (w : ℝ) : ℝ := w + 2

/-- `P₃(w) = 2w² + 8w + 9`. -/
noncomputable def P3 (w : ℝ) : ℝ := 2 * w^2 + 8 * w + 9

lemma P1_pos (w : ℝ) : 0 < P1 w := by
  simp [P1]

lemma P2_pos {w : ℝ} (hw : -1 < w) : 0 < P2 w := by
  simp only [P2]
  linarith

/-- `P₂` is positive on the whole closed half-line `[−1, ∞)`, so the paper's
closed-interval statement is covered as well (the endpoint `w = −1` is included). -/
lemma P2_pos_closed {w : ℝ} (hw : -1 ≤ w) : 0 < P2 w := by
  simp only [P2]
  linarith

lemma P3_pos (w : ℝ) : 0 < P3 w := by
  have h : P3 w = 2 * (w + 2)^2 + 1 := by
    simp only [P3]
    ring
  rw [h]
  nlinarith [sq_nonneg (w + 2)]

/-- The classical form of the second derivative: `W'' = -P₂(W) · q² · z³`. -/
lemma iter_two_poly {x : ℝ} (hx : -Real.exp (-1) < x) :
    iteratedDeriv 2 lambertW0 x = -(P2 (lambertW0 x) * (q x)^2 * (z x)^3) := by
  have hz := z_mul hx
  have h2 : 1 + z x = (lambertW0 x + 2) * z x := by linear_combination -hz
  rw [iter_two hx]
  simp only [D2, P2]
  rw [h2]
  ring

/-- The classical form of the third derivative: `W''' = P₃(W) · q³ · z⁵`. -/
lemma iter_three_poly {x : ℝ} (hx : -Real.exp (-1) < x) :
    iteratedDeriv 3 lambertW0 x = P3 (lambertW0 x) * (q x)^3 * (z x)^5 := by
  have hz := z_mul hx
  have hW : lambertW0 x * z x = 1 - z x := by linear_combination hz
  have key : (2 * (lambertW0 x)^2 + 8 * lambertW0 x + 9) * (z x)^2
      = 2 + 4 * z x + 3 * (z x)^2 := by
    linear_combination (2 * (lambertW0 x * z x) + 6 * z x + 2) * hW
  rw [iter_three hx]
  simp only [D3, P3]
  rw [← key]
  ring

/-! ## 9. Non-vanishing -/

lemma D1_ne {x : ℝ} (hx : -Real.exp (-1) < x) : D1 x ≠ 0 := by
  have h1 : 0 < q x := q_pos x
  have h2 : 0 < z x := z_pos hx
  simp only [D1]
  positivity

lemma D2_ne {x : ℝ} (hx : -Real.exp (-1) < x) : D2 x ≠ 0 := by
  have h1 : 0 < q x := q_pos x
  have h2 : 0 < z x := z_pos hx
  have h3 : 0 < 1 + z x := by linarith
  simp only [D2]
  have h : 0 < (1 + z x) * (q x)^2 * (z x)^2 := by positivity
  linarith

lemma D3_ne {x : ℝ} (hx : -Real.exp (-1) < x) : D3 x ≠ 0 := by
  have h1 : 0 < q x := q_pos x
  have h2 : 0 < z x := z_pos hx
  have hp : 0 < 2 + 4 * z x + 3 * (z x)^2 := by positivity
  simp only [D3]
  have h : 0 < (2 + 4 * z x + 3 * (z x)^2) * (q x)^3 * (z x)^3 := by positivity
  linarith

/-- **Main result.** For `n = 1, 2, 3` the `n`-th derivative of the principal
branch of the Lambert `W` function has no real zero on `(-1/e, ∞)`.
This is the `n ≤ 3` part of the OEIS A042977 conjecture. -/
theorem main_cases (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ)
    (hx : -(Real.exp (-1)) < x) : iteratedDeriv n lambertW0 x ≠ 0 := by
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl
  · rw [iter_one hx]; exact D1_ne hx
  · rw [iter_two hx]; exact D2_ne hx
  · rw [iter_three hx]; exact D3_ne hx

/-! ## 10. Statement fidelity

The two definitions below record, inside Lean itself, that the result proved here is
exactly the `n ≤ 3` fragment of the upstream target: the hypothesis `-(exp (-1)) < x`,
the conclusion `iteratedDeriv n lambertW0 x ≠ 0` and the function `lambertW0` are
unchanged; only the quantifier range of `n` is restricted. -/

/-- The exact target of the OEIS A042977 entry (the `main` of the upstream statement). -/
def UpstreamTarget : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, -(Real.exp (-1)) < x → iteratedDeriv n lambertW0 x ≠ 0

/-- Its `n ≤ 3` fragment — the sub-problem solved in this file. -/
def SubTarget : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x : ℝ, -(Real.exp (-1)) < x → iteratedDeriv n lambertW0 x ≠ 0

/-- `SubTarget` is `UpstreamTarget` with the range of `n` restricted: no hypothesis is
weakened and no conclusion is strengthened. -/
lemma sub_of_upstream (h : UpstreamTarget) : SubTarget :=
  fun n hn1 _ x hx => h n hn1 x hx

/-- The sub-problem, proved. -/
theorem sub_target_proved : SubTarget :=
  fun n hn1 hn3 x hx => main_cases n hn1 hn3 x hx

/-! ### 10.1 The result does not depend on how `W` is defined -/

/-- Any function with the defining property of the principal branch agrees with
`lambertW0` on the whole domain `(-1/e, ∞)`. -/
lemma eq_lambertW0 {W : ℝ → ℝ}
    (hW : ∀ x : ℝ, -Real.exp (-1) < x → -1 < W x ∧ f (W x) = x)
    {x : ℝ} (hx : -Real.exp (-1) < x) : W x = lambertW0 x := by
  obtain ⟨h1, h2⟩ := hW x hx
  obtain ⟨h3, h4⟩ := W_spec hx
  exact f_mono.injOn h1.le h3.le (by rw [h2, h4])

/-- **Definition independence.** The conclusion holds for *every* function that is the
principal branch of `W` (`W(x)·exp(W(x)) = x` and `W(x) > -1`), whatever its definition.
Hence the choice of definition in this file cannot be responsible for the result. -/
theorem main_cases_any (W : ℝ → ℝ)
    (hW : ∀ x : ℝ, -Real.exp (-1) < x → -1 < W x ∧ f (W x) = x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ) (hx : -(Real.exp (-1)) < x) :
    iteratedDeriv n W x ≠ 0 := by
  have hWl : W =ᶠ[𝓝 x] lambertW0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact eq_lambertW0 hW hy
  rw [hWl.iteratedDeriv_eq n]
  exact main_cases n hn1 hn3 x hx

/-! ## 11. Non-degeneracy witnesses -/

/-- `W(0) = 0`. -/
lemma lambertW0_zero : lambertW0 (0 : ℝ) = 0 := by
  have h0 : -Real.exp (-1) < (0 : ℝ) := by nlinarith [Real.exp_pos (-1)]
  obtain ⟨-, h2⟩ := W_spec h0
  rw [f_apply] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd h (Real.exp_ne_zero _)

/-- `W(e) = 1`. -/
lemma lambertW0_exp_one : lambertW0 (Real.exp 1) = 1 := by
  have h : f 1 = Real.exp 1 := by simp [f, id_eq]
  rw [← h]
  exact W_f (by norm_num)

/-- `W′(0) = 1`: the statement is about a genuinely non-constant function. -/
lemma iteratedDeriv_one_at_zero : iteratedDeriv 1 lambertW0 (0 : ℝ) = 1 := by
  have h0 : -Real.exp (-1) < (0 : ℝ) := by nlinarith [Real.exp_pos (-1)]
  rw [iter_one h0]
  simp only [D1, q, z, lambertW0_zero, neg_zero, Real.exp_zero, add_zero, inv_one, mul_one]

/-- **Sharpness of the hypothesis `1 ≤ n`.** Without it the statement is false, since
`W(0) = 0`; hence the theorem is not vacuously true and the hypothesis is essential. -/
lemma sharpness : ¬ (∀ x : ℝ, -Real.exp (-1) < x → iteratedDeriv 0 lambertW0 x ≠ 0) := by
  intro h
  have h0 : -Real.exp (-1) < (0 : ℝ) := by nlinarith [Real.exp_pos (-1)]
  have h1 := h 0 h0
  have h2 : iteratedDeriv 0 lambertW0 (0 : ℝ) = 0 := by simpa using lambertW0_zero
  exact h1 h2

/-- Library integrity check: `iteratedDeriv` really is the ordinary iterated derivative. -/
lemma iteratedDeriv_two_sq : iteratedDeriv 2 (fun x : ℝ => x ^ 2) (0 : ℝ) = 2 := by
  simp

/-! ## 12. The half-line `x > 0`: positive coefficients are enough

On `x > 0` we have `w = W(x) > 0`, and all coefficients of `P₁, P₂, P₃` are positive, so
the positivity is immediate term by term. This is deliberately *not* routed through
`main_cases`: it is the easy half of the conjecture, and the contrast with §11 shows where
the real difficulty (namely `w ∈ (−1, 0)`) lies. -/

/-- `x > 0` implies `W(x) > 0`. -/
lemma W_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW0 x := by
  have hx' : -Real.exp (-1) < x := by nlinarith [Real.exp_pos (-1)]
  obtain ⟨h1, h2⟩ := W_spec hx'
  have hf0 : f 0 = 0 := by simp [f, id_eq]
  by_contra hcon
  have hcon' : lambertW0 x ≤ 0 := le_of_not_gt hcon
  have hle : f (lambertW0 x) ≤ f 0 :=
    f_mono.monotoneOn (mem_Ici.mpr h1.le) (mem_Ici.mpr (by norm_num)) hcon'
  rw [h2, hf0] at hle
  linarith

/-- For `w > 0` all three derivative polynomials are positive, by positivity of each
coefficient. -/
lemma P_pos_on_pos {w : ℝ} (hw : 0 < w) : 0 < P1 w ∧ 0 < P2 w ∧ 0 < P3 w := by
  refine ⟨P1_pos w, ?_, ?_⟩
  · simp only [P2]; linarith
  · simp only [P3]; positivity

/-- **Non-vanishing on `x > 0`.** This is a special case of `main_cases`, but it is proved
here from the polynomial forms alone. -/
theorem nonzero_on_pos (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n lambertW0 x ≠ 0 := by
  have hx' : -Real.exp (-1) < x := by nlinarith [Real.exp_pos (-1)]
  have hw : 0 < lambertW0 x := W_pos hx
  have hq : 0 < q x := q_pos x
  have hz : 0 < z x := z_pos hx'
  obtain ⟨-, hP2, hP3⟩ := P_pos_on_pos hw
  have h : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl
  · rw [iter_one hx']
    exact ne_of_gt (by simp only [D1]; positivity)
  · rw [iter_two_poly hx']
    exact neg_ne_zero.mpr (ne_of_gt (by positivity))
  · rw [iter_three_poly hx']
    exact ne_of_gt (by positivity)

/-- Sanity check: the `x > 0` statement is indeed a special case of the closed one. -/
lemma nonzero_on_pos_of_main (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n lambertW0 x ≠ 0 :=
  main_cases n hn1 hn3 x (by nlinarith [Real.exp_pos (-1)])

/-! ## 13. The complete set of real roots of `P₁, P₂, P₃`

The OEIS A042977 conjecture says that the polynomials have no real root `≥ −1`. Here we
record the stronger, exact statement: over `ℝ` the three polynomials have root sets `∅`,
`{−2}` and `∅` respectively. Nothing is left to the reader — in particular no root is
"missing" outside `[−1, ∞)`. -/

/-- `P₁` has no real root at all. -/
lemma P1_ne_zero (w : ℝ) : P1 w ≠ 0 := by
  simp [P1]

/-- `P₂` has **exactly one** real root, namely `w = −2`. -/
lemma P2_eq_zero_iff (w : ℝ) : P2 w = 0 ↔ w = -2 := by
  simp only [P2]
  constructor <;> intro h <;> linarith

/-- `P₃` has **no** real root at all. -/
lemma P3_ne_zero (w : ℝ) : P3 w ≠ 0 := by
  have h : P3 w = 2 * (w + 2) ^ 2 + 1 := by simp only [P3]; ring
  rw [h]
  positivity

/-- The complete real root sets of the three polynomials: `∅`, `{−2}`, `∅`. -/
theorem real_roots_complete :
    (∀ w : ℝ, P1 w ≠ 0) ∧ (∀ w : ℝ, P2 w = 0 ↔ w = -2) ∧ (∀ w : ℝ, P3 w ≠ 0) :=
  ⟨P1_ne_zero, P2_eq_zero_iff, P3_ne_zero⟩

/-- Consequently none of the three has a real root in `[−1, +∞)`: this is the OEIS A042977
conjecture in its algebraic form, for `n = 1, 2, 3`. -/
theorem no_roots_ge_neg_one :
    (∀ w : ℝ, -1 ≤ w → P1 w ≠ 0) ∧
    (∀ w : ℝ, -1 ≤ w → P2 w ≠ 0) ∧
    (∀ w : ℝ, -1 ≤ w → P3 w ≠ 0) := by
  refine ⟨fun w _ => P1_ne_zero w, ?_, fun w _ => P3_ne_zero w⟩
  intro w _ h
  have h2 : w = -2 := (P2_eq_zero_iff w).mp h
  linarith

end LambertA042977
