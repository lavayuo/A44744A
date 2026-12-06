/-
# mo-284994，素数固定为 `p = 2` 的情形

设 `ω` 是本源 `n` 次单位根，`f ∈ ℤ[X]`，且 `f(ω^j) ∈ ℤ` 对 `j = 1, …, n` 都成立。
本文件验证 `p = 2` 时的同余式

  `f(ω^(2^e)) ≡ f(ω^(2^(e-1)))  (mod 2^e)`，`e ≥ 1`。

证明分两步：

* `p = 2` 的 Frobenius 商 `f(X²) − f(X)² ∈ 2ℤ[X]`，这里给出初等证明（逐系数看奇偶），
  不需要 `ZMod` 或 Frobenius 自同态的机器；
* 对 `e` 归纳，每步把「模 `2^e` 的整除」提升到「模 `2^(e+1)`」。
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace Mo284994P2

/-! ## 0. 本源单位根 -/

/-- `root n = exp(2πi/n)`：本源 `n` 次单位根。 -/
noncomputable def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma root_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

lemma root_isIntegral {n : ℕ} (hn : 0 < n) : IsIntegral ℤ (root n) := by
  refine IsIntegral.of_pow hn ?_
  rw [(root_isPrimitiveRoot hn).pow_eq_one]
  exact isIntegral_one


/-! ## 1. `p = 2` 的 Frobenius 商（初等证明） -/

/-- 整数 `a − a²` 恒为偶数。 -/
lemma even_sub_sq (a : ℤ) : ∃ k : ℤ, a - a ^ 2 = 2 * k := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k - 2 * k ^ 2, by rw [hk]; ring⟩
  · exact ⟨-2 * k ^ 2 - k, by rw [hk]; ring⟩

/-- 对 `p = 2`，`f(X²) − f(X)²` 属于 `2ℤ[X]`。 -/
lemma frob2 (f : ℤ[X]) : ∃ g : ℤ[X], f.comp (X ^ 2) - f ^ 2 = (2 : ℤ[X]) * g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨gp, hgp⟩ := hp
    obtain ⟨gq, hgq⟩ := hq
    refine ⟨gp + gq - p * q, ?_⟩
    have key : (p + q).comp (X ^ 2) - (p + q) ^ 2
        = (p.comp (X ^ 2) - p ^ 2) + (q.comp (X ^ 2) - q ^ 2) - 2 * (p * q) := by
      rw [add_comp]
      ring
    rw [key, hgp, hgq]
    ring
  | monomial n a =>
    obtain ⟨k, hk⟩ := even_sub_sq a
    refine ⟨C k * X ^ (n * 2), ?_⟩
    have h1 : (monomial n a).comp (X ^ 2) = C a * X ^ (n * 2) := by
      rw [monomial_comp, ← pow_mul, Nat.mul_comm 2 n]
    have h2 : (monomial n a) = C a * X ^ n := (C_mul_X_pow_eq_monomial).symm
    rw [h1, h2, mul_pow, ← pow_mul]
    have h3 : (C a : ℤ[X]) ^ 2 = C (a ^ 2) := by simp
    rw [h3, ← sub_mul, ← map_sub, hk, map_mul]
    have hC2 : (C (2 : ℤ) : ℤ[X]) = 2 := by simp
    rw [hC2]
    ring

/-- 把 `frob2` 搬到取值上。 -/
lemma ev_rel (f g : ℤ[X]) (hfg : f.comp (X ^ 2) - f ^ 2 = (2 : ℤ[X]) * g) (z : ℂ) :
    aeval (z ^ 2) f - (aeval z f) ^ 2 = (2 : ℂ) * aeval z g := by
  have h := congrArg (aeval z) hfg
  simpa only [map_sub, aeval_comp, map_pow, aeval_X, map_mul, aeval_C, map_ofNat] using h

/-! ## 2. 主归纳 -/

lemma dvd_cong {z : ℂ} (hz : IsIntegral ℤ z) :
    ∀ e : ℕ, 1 ≤ e → ∀ f : ℤ[X], (∀ j : ℕ, ∃ a : ℤ, aeval (z ^ j) f = (a : ℂ)) →
      ∀ a b : ℤ, aeval (z ^ 2 ^ e) f = (a : ℂ) → aeval (z ^ 2 ^ (e - 1)) f = (b : ℂ) →
      (2 : ℤ) ^ e ∣ a - b := by
  have hint {w : ℂ} (hw : IsIntegral ℤ w) (q : ℤ[X]) : IsIntegral ℤ (aeval w q) := by
    induction q using Polynomial.induction_on' with
    | add u v hu hv => simpa only [map_add] using hu.add hv
    | monomial k c => simpa only [aeval_monomial] using
        (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := c)).mul (hw.pow k)
  intro e
  induction e with
  | zero => intro he; omega
  | succ e ih =>
    intro _ f hf a b ha hb
    have hb' : aeval (z ^ 2 ^ e) f = (b : ℂ) := by simpa using hb
    obtain ⟨g, hfg⟩ := frob2 f
    have hg (j : ℕ) : ∃ c : ℤ, aeval (z ^ j) g = (c : ℂ) := by
      obtain ⟨u, hu⟩ := hf (j * 2)
      obtain ⟨v, hv⟩ := hf j
      have H := ev_rel f g hfg (z ^ j)
      rw [← pow_mul, hu, hv] at H
      have hmem : aeval (z ^ j) g ∈ Set.range (Rat.cast : ℚ → ℂ) := by
        refine ⟨((u : ℚ) - (v : ℚ) ^ 2) / 2, ?_⟩
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        push_cast
        rw [div_eq_iff h2]
        linear_combination H
      obtain ⟨c, hc⟩ := (hint (hz.pow j) g).mem_range_ratCast_iff.mp hmem
      exact ⟨c, hc.symm⟩
    obtain ⟨d, hd⟩ := hg (2 ^ e)
    have hr := ev_rel f g hfg (z ^ 2 ^ e)
    rw [← pow_mul, ← pow_succ, ha, hb', hd] at hr
    have hab : a - b ^ 2 = (2 : ℤ) * d := by exact_mod_cast hr
    rcases eq_or_ne e 0 with rfl | he0
    · simp only [zero_add, pow_one]
      have hferm : (2 : ℤ) ∣ b ^ 2 - b := by
        obtain ⟨k, hk⟩ := even_sub_sq b
        exact ⟨-k, by linear_combination -hk⟩
      rw [show a - b = (a - b ^ 2) + (b ^ 2 - b) by ring]
      exact dvd_add ⟨d, hab⟩ hferm
    · have he' : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
      obtain ⟨c, hc⟩ := hf (2 ^ (e - 1))
      obtain ⟨t, ht⟩ := hg (2 ^ (e - 1))
      have hfdiv := ih he' f hf b c hb' hc
      have hgdiv := ih he' g hg d t hd ht
      have hr' := ev_rel f g hfg (z ^ 2 ^ (e - 1))
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he', hb', hc, ht] at hr'
      have hbc : b - c ^ 2 = (2 : ℤ) * t := by exact_mod_cast hr'
      have hpl : (2 : ℤ) ^ (e + 1) ∣ b ^ 2 - c ^ 2 := by
        have h2 : (2 : ℤ) ∣ b - c := by
          simpa using (pow_dvd_pow (2 : ℤ) he').trans hfdiv
        rw [pow_succ, ← geom_sum₂_mul]
        simpa only [mul_comm, Nat.cast_ofNat] using mul_dvd_mul (dvd_geom_sum₂_self h2) hfdiv
      rw [show a - b = (b ^ 2 - c ^ 2) + (2 : ℤ) * (d - t) by linear_combination hab - hbc]
      exact dvd_add hpl
        (by simpa only [pow_succ, mul_comm] using mul_dvd_mul_left (2 : ℤ) hgdiv)

/-! ## 3. 主定理：`p = 2` -/

/-- **对任意本源 `n` 次单位根成立**：结论与 `root n` 的具体写法无关。 -/
theorem main_of_primitive (n : ℕ) (hn : 0 < n) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) :
    ∀ f : ℤ[X], (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ a : ℤ, aeval (ζ ^ j) f = (a : ℂ)) →
    ∀ e : ℕ, 1 ≤ e → ∃ a b : ℤ,
      aeval (ζ ^ 2 ^ e) f = (a : ℂ) ∧
      aeval (ζ ^ 2 ^ (e - 1)) f = (b : ℂ) ∧ a ≡ b [ZMOD (2 : ℤ) ^ e] := by
  intro f hf e he
  have hzi : IsIntegral ℤ ζ := by
    refine IsIntegral.of_pow hn ?_
    rw [hζ.pow_eq_one]
    exact isIntegral_one
  have hvals (j : ℕ) : ∃ a : ℤ, aeval (ζ ^ j) f = (a : ℂ) := by
    rw [pow_eq_pow_mod j hζ.pow_eq_one]
    by_cases hj : j % n = 0
    · simpa [hj, hζ.pow_eq_one] using hf n hn le_rfl
    · exact hf (j % n) (Nat.one_le_iff_ne_zero.mpr hj) (Nat.mod_lt j hn).le
  obtain ⟨a, ha⟩ := hvals (2 ^ e)
  obtain ⟨b, hb⟩ := hvals (2 ^ (e - 1))
  refine ⟨a, b, ha, hb, Int.modEq_iff_dvd.mpr ?_⟩
  simpa only [neg_sub] using (dvd_cong hzi e he f hvals a b ha hb).neg_right

/-- **`p = 2` 的主定理。** -/
theorem main_p2 : ∀ n : ℕ, 0 < n → ∀ f : ℤ[X],
    (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ a : ℤ, aeval (root n ^ j) f = (a : ℂ)) →
    ∀ e : ℕ, 1 ≤ e → ∃ a b : ℤ,
      aeval (root n ^ 2 ^ e) f = (a : ℂ) ∧
      aeval (root n ^ 2 ^ (e - 1)) f = (b : ℂ) ∧ a ≡ b [ZMOD (2 : ℤ) ^ e] :=
  fun n hn => main_of_primitive n hn (root n) (root_isPrimitiveRoot hn)

/-! ## 4. 陈述保真性：证的是原题的一个特例，不是弱化 -/

/-- 原题（`OMA.S_mo_284994.main`）：对一切素数 `p`。 -/
def UpstreamTarget : Prop := ∀ n : ℕ, 0 < n → ∀ f : ℤ[X],
    (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ a : ℤ, aeval (root n ^ j) f = (a : ℂ)) →
    ∀ p e : ℕ, p.Prime → 1 ≤ e → ∃ a b : ℤ,
      aeval (root n ^ (p ^ e)) f = (a : ℂ) ∧
      aeval (root n ^ (p ^ (e - 1))) f = (b : ℂ) ∧ a ≡ b [ZMOD (p : ℤ) ^ e]

/-- 本文处理的子问题：把 `p` 固定为 `2`。 -/
def SubTargetP2 : Prop := ∀ n : ℕ, 0 < n → ∀ f : ℤ[X],
    (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ a : ℤ, aeval (root n ^ j) f = (a : ℂ)) →
    ∀ e : ℕ, 1 ≤ e → ∃ a b : ℤ,
      aeval (root n ^ (2 ^ e)) f = (a : ℂ) ∧
      aeval (root n ^ (2 ^ (e - 1))) f = (b : ℂ) ∧ a ≡ b [ZMOD (2 : ℤ) ^ e]

/-- `SubTargetP2` 就是 `UpstreamTarget` 取 `p = 2`：假设与结论逐字相同。 -/
lemma sub_of_upstream (h : UpstreamTarget) : SubTargetP2 :=
  fun n hn f hf e he => h n hn f hf 2 e Nat.prime_two he

/-- 子问题已证。 -/
theorem sub_target_proved : SubTargetP2 := main_p2

end Mo284994P2
