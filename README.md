# Two machine-checked proofs

Two short results, each with a complete Lean 4 proof and a short paper (in Chinese).

| Topic | Statement | Proof | Paper |
|---|---|---|---|
| A042977 | The first three derivative polynomials of the Lambert `W` function have no real zero on `[−1, ∞)` | [`A042977.lean`](A042977.lean) | [`papers/paper-A042977-lambert-w-derivative-polynomials.docx`](papers/paper-A042977-lambert-w-derivative-polynomials.docx) |
| MathOverflow 284994 | The `p = 2` case of a congruence on roots of unity | [`Mo284994P2.lean`](Mo284994P2.lean) | [`papers/paper-mo284994-roots-of-unity-p2.docx`](papers/paper-mo284994-roots-of-unity-p2.docx) |

Both files compile with **Lean 4.37.0-rc1** and **Mathlib** (master), and both have no `sorry`,
no user-defined axiom and no `native_decide`. The axiom audit for every headline theorem is

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

— the three standard Lean axioms, nothing else.

```bash
lake env lean A042977.lean       # exit 0
lake env lean Mo284994P2.lean    # exit 0
```

---

## 1. Lambert W: no real zeros on `[−1, ∞)`

Let `W` be the principal branch, `q = exp(−W)`, `z = 1/(1+W)`. Then

```
W′      = q z
W″      = −(1+z) q² z²  = −(W+2) q² z³
W‴      = (2 + 4z + 3z²) q³ z³ = (2W² + 8W + 9) q³ z⁵
dⁿW/dxⁿ = (−1)ⁿ⁻¹ Pₙ(W) · qⁿ · z²ⁿ⁻¹          (n = 1, 2, 3)
```

with

```
P₁(w) = 1,   P₂(w) = w + 2,   P₃(w) = 2w² + 8w + 9.
```

Since `q, z > 0` for `x > −1/e`, and `Pₙ(w) > 0` for `w > −1`, none of the three derivatives
vanishes there. The complete real root sets are also recorded:

```
P₁ : ∅ ,        P₂ : {−2} ,        P₃ : ∅ .
```

Main statements:

```lean
theorem main_cases (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ)
    (hx : -(Real.exp (-1)) < x) : iteratedDeriv n lambertW0 x ≠ 0

theorem nonzero_on_pos (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n lambertW0 x ≠ 0

theorem real_roots_complete :
    (∀ w : ℝ, P1 w ≠ 0) ∧ (∀ w : ℝ, P2 w = 0 ↔ w = -2) ∧ (∀ w : ℝ, P3 w ≠ 0)

theorem no_roots_ge_neg_one :
    (∀ w : ℝ, -1 ≤ w → P1 w ≠ 0) ∧
    (∀ w : ℝ, -1 ≤ w → P2 w ≠ 0) ∧
    (∀ w : ℝ, -1 ≤ w → P3 w ≠ 0)
```

The `n ≤ 3` fragment is the sub-problem; the full conjecture (all `n`) is not claimed here.

**Definition independence.** `main_cases_any` proves the same conclusion for *every* function
satisfying `W(x)·exp(W(x)) = x` and `W(x) > −1`, so the result does not depend on how the
principal branch is written down.

---

## 2. Roots of unity: the case `p = 2`

Let `ω` be a primitive `n`-th root of unity, `f ∈ ℤ[X]`, and suppose `f(ω^j) ∈ ℤ` for
`j = 1, …, n`. Then for every `e ≥ 1` there are `a, b ∈ ℤ` with

```
f(ω^(2^e)) = a,   f(ω^(2^(e−1))) = b,   a ≡ b (mod 2^e).
```

```lean
theorem main_p2 : ∀ n : ℕ, 0 < n → ∀ f : ℤ[X],
    (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ a : ℤ, aeval (root n ^ j) f = (a : ℂ)) →
    ∀ e : ℕ, 1 ≤ e → ∃ a b : ℤ,
      aeval (root n ^ 2 ^ e) f = (a : ℂ) ∧
      aeval (root n ^ 2 ^ (e - 1)) f = (b : ℂ) ∧ a ≡ b [ZMOD (2 : ℤ) ^ e]
```

Two steps: for `p = 2` the quotient `f(X²) − f(X)²` lies in `2ℤ[X]` (checked coefficient by
coefficient — no Frobenius endomorphism needed), then an induction on `e` lifts divisibility
by `2^e` to `2^(e+1)`.

**Definition independence.** `main_of_primitive` proves the same for an *arbitrary* primitive
`n`-th root `ζ`, so the choice of `root n` plays no role.

---

## What is checked, and how

Each claim above was checked by the Lean kernel, not by hand. In particular:

| Check | Result |
|---|---|
| Hidden `sorry` / custom axioms | `#print axioms` is transitive; only the three standard axioms appear |
| Other libraries | every `import` is a Mathlib module; `axiom`, `opaque`, `unsafe`, `macro`, `attribute`, `instance`, `native_decide` occur 0 times |
| Non-vacuity | `A042977`: `W(0)=0`, `W(e)=1`, `W′(0)=1`, and the `n = 0` analogue is *false*. `Mo284994P2`: the hypothesis is satisfiable (e.g. `n = 2`, `f = X`) |
| Independence of definitions | the two `*_any` / `*_of_primitive` theorems above |

## Imports

`A042977.lean` (12):

```
Mathlib.Analysis.Calculus.Deriv.{MeanValue,Mul,Inv,Pow,Add}
Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
Mathlib.Analysis.Calculus.IteratedDeriv.{Defs,Lemmas}
Mathlib.Analysis.SpecialFunctions.ExpDeriv
Mathlib.Topology.Order.IntermediateValue
Mathlib.Tactic.{Positivity,LinearCombination}
```

`Mo284994P2.lean` (6):

```
Mathlib.Algebra.Polynomial.Eval.Defs
Mathlib.Algebra.Polynomial.Basic
Mathlib.NumberTheory.Multiplicity
Mathlib.RingTheory.RootsOfUnity.Complex
Mathlib.RingTheory.Polynomial.RationalRoot
Mathlib.Tactic.LinearCombination
```

## Licence

Lean sources: Apache-2.0. Papers and text: CC BY 4.0.
