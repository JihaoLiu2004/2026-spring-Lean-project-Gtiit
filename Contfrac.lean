/-
Following the exposition from https://arxiv.org/pdf/math/0601660.pdf
-/

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open Real
open scoped Nat
open Real MeasureTheory Filter Topology

set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.cases false
set_option linter.style.multiGoal false
set_option linter.style.emptyLine false
set_option linter.unnecessarySimpa false

/-
Step 1: continued fractions
-/
def ContFrac := ℕ → ℕ

--i-th convergent, as a list
def list_of_CF (a : ContFrac) : ℕ → List ℚ
  | 0 => [a 0]
  | (n+1) => (list_of_CF a n) ++ [(a (n+1) : ℚ)]

--from a finite continued fraction to a rational
def conv_of_list : List ℚ → ℚ
| [] => 0
| [n] => n
| (n :: l) => n + 1/(conv_of_list l)

@[simp]
lemma conv_of_list_singleton (n : ℚ) : conv_of_list [n] = n := rfl

@[simp]
lemma conv_of_list_cons (n : ℚ) (l : List ℚ) : conv_of_list (n :: l) = n + 1/(conv_of_list l) := by
  cases' l
  simp; rfl; rfl

lemma conv_concat (l : List ℚ) (n₁ n₂ : ℚ) : conv_of_list (l ++ [n₁, n₂]) = conv_of_list (l ++ [n₁ + 1/n₂]) := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [ih]

section basics

variable (a : ContFrac) (i : ℕ)

def conv : ℚ := conv_of_list (list_of_CF a i)

def p (a : ContFrac) : ℕ → ℕ
| 0 => a 0
| 1 => (a 0)*(a 1) + 1
| (n + 2) => (a (n + 2))*(p a (n + 1)) + p a n

def q (a : ContFrac) : ℕ → ℕ
| 0 => 1
| 1 => a 1
| (n + 2) => (a (n + 2))*(q a (n + 1)) + q a n

lemma conv_rec_p : p a (i+2) = (a (i+2))*(p a (i+1)) + p a (i) := rfl
lemma conv_rec_q : q a (i+2) = (a (i+2))*(q a (i+1)) + q a (i) := rfl

lemma p_zero : p a 0 = a 0 := rfl
lemma p_one : p a 1 = (a 0)*(a 1) + 1 := rfl

lemma q_zero : q a 0 = 1 := rfl
lemma q_one : q a 1 = a 1 := rfl

end basics



lemma q_no_two_zeros (a : ContFrac) : ∀ k, ¬ (q a k = 0 ∧ q a (k+1) = 0) := by
  intro k
  induction k with
  | zero => rintro ⟨h0, _⟩; rw [q_zero] at h0; exact one_ne_zero h0
  | succ m ih =>
      rintro ⟨h1, h2⟩
      rw [conv_rec_q, h1, mul_zero, zero_add] at h2
      exact ih ⟨h2, h1⟩

-- Convergent denominator is strictly positive for t > 0.
lemma q_den_pos (a : ContFrac) (n : ℕ) (t : ℚ) (ht : 0 < t) :
    0 < t * (q a (n+1) : ℚ) + (q a n : ℚ) := by
  rcases Nat.eq_zero_or_pos (q a n) with h0 | hpos
  · have hne : q a (n+1) ≠ 0 := fun hz => q_no_two_zeros a n ⟨h0, hz⟩
    have hpos1 : 0 < (q a (n+1) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    rw [h0]; push_cast; nlinarith [mul_pos ht hpos1]
  · have hpos0 : 0 < (q a n : ℚ) := by exact_mod_cast hpos
    have hnn : 0 ≤ t * (q a (n+1) : ℚ) := by positivity
    linarith

-- Tail identity: value of [a₀,…,a_{n+1}, t] = (t·p_{n+1}+p_n)/(t·q_{n+1}+q_n).
lemma conv_tail (a : ContFrac) :
    ∀ (n : ℕ) (t : ℚ), 0 < t →
      conv_of_list (list_of_CF a (n+1) ++ [t])
        = (t * (p a (n+1) : ℚ) + (p a n : ℚ))
          / (t * (q a (n+1) : ℚ) + (q a n : ℚ)) := by
  intro n
  induction n with
  | zero =>
      intro t ht
      have htne : t ≠ 0 := ne_of_gt ht
      have hcat :
          conv_of_list (list_of_CF a 1 ++ [t])
            = conv_of_list (list_of_CF a 0 ++ [(a 1 : ℚ) + 1/t]) := by
        have hsplit : list_of_CF a 1 ++ [t]
                    = list_of_CF a 0 ++ [(a 1 : ℚ), t] := by
          show (list_of_CF a 0 ++ [(a 1 : ℚ)]) ++ [t]
             = list_of_CF a 0 ++ [(a 1 : ℚ), t]
          simp
        rw [hsplit, conv_concat]
      rw [hcat]
      have hl0 : list_of_CF a 0 = [(a 0 : ℚ)] := rfl
      rw [hl0, show ([(a 0:ℚ)] ++ [(a 1:ℚ)+1/t]) = [(a 0:ℚ), (a 1:ℚ)+1/t] from rfl,
          conv_of_list_cons, conv_of_list_singleton]
      have hden : t * (q a 1 : ℚ) + (q a 0 : ℚ) ≠ 0 :=
        ne_of_gt (q_den_pos a 0 t ht)
      have htailpos : 0 < (a 1 : ℚ) + 1/t := by positivity
      have htail : (a 1 : ℚ) + 1/t ≠ 0 := ne_of_gt htailpos
      rw [p_one, p_zero, q_one, q_zero]
      push_cast
      field_simp
      ring
  | succ m ih =>
      intro t ht
      have htne : t ≠ 0 := ne_of_gt ht
      have ht'pos : 0 < (a (m+2) : ℚ) + 1/t := by positivity
      have hcat :
          conv_of_list (list_of_CF a (m+2) ++ [t])
            = conv_of_list (list_of_CF a (m+1) ++ [(a (m+2) : ℚ) + 1/t]) := by
        have hsplit : list_of_CF a (m+2) ++ [t]
                    = list_of_CF a (m+1) ++ [(a (m+2) : ℚ), t] := by
          show (list_of_CF a (m+1) ++ [(a (m+2) : ℚ)]) ++ [t]
             = list_of_CF a (m+1) ++ [(a (m+2) : ℚ), t]
          simp
        rw [hsplit, conv_concat]
      rw [hcat, ih ((a (m+2) : ℚ) + 1/t) ht'pos]
      have hden1 : ((a (m+2):ℚ) + 1/t) * (q a (m+1) : ℚ) + (q a m : ℚ) ≠ 0 :=
        ne_of_gt (q_den_pos a m ((a (m+2):ℚ) + 1/t) ht'pos)
      have hden2 : t * (q a (m+2) : ℚ) + (q a (m+1) : ℚ) ≠ 0 :=
        ne_of_gt (q_den_pos a (m+1) t ht)
      rw [conv_rec_p, conv_rec_q]
      push_cast
      field_simp
      ring

lemma conv_eq_p_div_q (i : ℕ) : ∀ (a : ContFrac), a i ≠ 0 →
    conv a i = (p a i : ℚ) / q a i := by
  intro a hi
  match i, hi with
  | 0, _ =>
      unfold conv
      simp [list_of_CF, conv_of_list, p_zero, q_zero]
  | 1, hi =>
      unfold conv
      have ha1 : (a 1 : ℚ) ≠ 0 := by exact_mod_cast hi
      show conv_of_list [(a 0 : ℚ), (a 1 : ℚ)] = _
      rw [conv_of_list_cons, conv_of_list_singleton, p_one, q_one]
      push_cast
      field_simp
  | (m+2), hi =>
      have htpos : 0 < ((a (m+2) : ℕ) : ℚ) := by
        exact_mod_cast Nat.pos_of_ne_zero hi
      unfold conv
      have hsplit : list_of_CF a (m+2)
                  = list_of_CF a (m+1) ++ [(a (m+2) : ℚ)] := rfl
      rw [hsplit, conv_tail a m ((a (m+2):ℚ)) htpos,
          conv_rec_p, conv_rec_q]
      push_cast
      ring



--TODO: define the sequence [1,0,1,1,2,1,1,4,1,1,6,1,...] for e
def e_seq : ContFrac := fun x => if x % 3 = 1 then 2*(x-1)/3 else 1
def P := p e_seq
def Q := q e_seq
noncomputable def e := Real.exp 1


@[simp]
lemma e_seq_0_mod_3 (n : ℕ) : e_seq (3*n) = 1 := by simp [e_seq]
@[simp]
lemma e_seq_1_mod_3 (n : ℕ) : e_seq (3*n + 1) = 2*n := by
  have H : (3*n + 1) % 3 = 1 := by simp [Nat.add_mod]
  simp only [e_seq, H, ↓reduceIte, add_tsub_cancel_right]
  rw [mul_comm 3, ←mul_assoc, Nat.mul_div_cancel]
  norm_num
@[simp]
lemma e_seq_2_mod_3 (n : ℕ) : e_seq (3*n + 2) = 1 := by
  have H : (3*n + 2) % 3 = 2 := by simp [Nat.add_mod]
  simp [e_seq, H]


--have a bunch of recurrence relations for the p_i and q_i
lemma P0 (n : ℕ) : P (3*n+3) = P (3*n + 2) + P (3*n + 1) := by
  rw[P, conv_rec_p]
  have H : 3*n + 1 + 2 = 3*(n + 1) := by simp [mul_add]
  simp [H]

lemma P1 (n : ℕ) : P (3*n+4) = (2*(n+1))*(P (3*n + 3)) + P (3*n + 2) := by
  have H : 3*n + 4 = 3*(n + 1) + 1 := by simp[mul_add]
  have H₁ : P (3*n + 4) = e_seq (3*n + 4)* P (3*n + 3) + P (3*n + 2) := by rw [P, conv_rec_p]
  convert H₁ using 3
  rw [H, e_seq_1_mod_3]

lemma P2 (n : ℕ) : P (3*n+2) = P (3*n + 1) + P (3*n) := by
  rw[P, conv_rec_p]
  have H : 3*n + 1 + 2 = 3*(n + 1) := by simp [mul_add]
  simp

lemma Q0 (n : ℕ) : Q (3*n+3) = Q (3*n + 2) + Q (3*n + 1) := by
  rw[Q, conv_rec_q]
  have H : 3*n + 1 + 2 = 3*(n + 1) := by simp [mul_add]
  simp [H]

lemma Q1 (n : ℕ) : Q (3*n+4) = (2*(n+1))*(Q (3*n + 3)) + Q (3*n + 2) := by
  have H : 3*n + 4 = 3*(n + 1) + 1 := by simp[mul_add]
  have H₁ : Q (3*n + 4) = e_seq (3*n + 4)* Q (3*n + 3) + Q (3*n + 2) := by rw [Q, conv_rec_q]
  convert H₁ using 3
  rw [H, e_seq_1_mod_3]

lemma Q2 (n : ℕ) : Q (3*n+2) = Q (3*n + 1) + Q (3*n) := by
  rw[Q, conv_rec_q]
  have H : 3*n + 1 + 2 = 3*(n + 1) := by simp [mul_add]
  simp

/-
Step 2: integrals
-/

local macro_rules | `($x ^ $y) => `(HPow.hPow $x $y)
open intervalIntegral Real

--just some examples
example (a b : ℝ) : (∫ x in a..b, x) = (b ^ 2 - a ^ 2) / 2 :=
  integral_id

example (a b : ℝ) : (∫ x in a..b, exp x) = exp b - exp a := integral_exp

-- #check integral_mul_deriv_eq_deriv_mul

theorem integration_by_parts_left (a b : ℝ) : (∫ x in a..b, x*(exp x)) = (b*(exp b) - exp b) - (a*(exp a) - exp a) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (v := exp) (u' := 1)]
  simp [one_mul]
  ring
  · exact fun x _ => hasDerivAt_id' x
  · exact fun x _ => hasDerivAt_exp x
  · apply Continuous.intervalIntegrable
    exact continuous_one
  · apply Continuous.intervalIntegrable
    exact continuous_exp

--magical integrals
noncomputable def A (n : ℕ) := ∫ x in (0 : ℝ)..1, x^n*(x-1)^n/n.factorial * (exp x)
noncomputable def B (n : ℕ) := ∫ x in (0 : ℝ)..1, x^(n+1)*(x-1)^n/n.factorial * (exp x)
noncomputable def C (n : ℕ) := ∫ x in (0 : ℝ)..1, x^n*(x-1)^(n+1)/n.factorial * (exp x)


--facts about these integrals
lemma A0 : A 0 = e - 1 := by
  rw [A]
  simp
  rfl

lemma B0 : B 0 = 1 := by
  rw[B]
  simp only [zero_add, pow_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [integration_by_parts_left 0 1]
  ring_nf
  simp

lemma C0 : C 0 = 2 - e := by
  rw[C]
  simp only [pow_zero, zero_add, pow_one, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
  have H : ∫ (x : ℝ) in (0: ℝ)..1, (x - 1) * Real.exp x = (∫ (x : ℝ) in (0: ℝ)..1, x * Real.exp x)
            - ∫ (x : ℝ) in (0: ℝ)..1, Real.exp x
  · rw [←intervalIntegral.integral_sub]
    congr
    funext
    ring
    · apply Continuous.intervalIntegrable
      · apply Continuous.mul
        · exact continuous_id
        · exact continuous_exp
    · apply Continuous.intervalIntegrable
      · apply continuous_exp
  rw[H]
  rw [integration_by_parts_left 0 1]
  simp only [one_mul, sub_self, exp_zero, mul_one, zero_sub, sub_neg_eq_add, zero_add, integral_exp]
  rw[e]
  ring


noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x

lemma f_der_help (n : ℕ) : ∀ x : ℝ, HasDerivAt (f n) (
    (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
    (x^(n + 1) * (x - 1)^n / (n.factorial : ℝ)) * exp x +
    (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x
  ) x := by
  intro x
  unfold f

  -- 1. Derivative of (x - 1)
  have h_sub : HasDerivAt (fun x : ℝ => x - 1) 1 x := by
    convert (hasDerivAt_id x).sub_const 1

  -- 2. Derivative of (x - 1)^(n + 1) via the Chain Rule
  have h_pow2 : HasDerivAt (fun x : ℝ => (x - 1)^(n + 1)) ((n + 1 : ℝ) * (x - 1)^n) x := by
    convert h_sub.pow (n + 1) using 1
    simp

  -- 3. Derivative of x^(n + 1)
  have h_pow1 : HasDerivAt (fun x : ℝ => x^(n + 1)) ((n + 1 : ℝ) * x^n) x := by
    convert hasDerivAt_pow (n + 1) x using 1
    simp

  -- 4. Derivative of the numerator: x^(n + 1) * (x - 1)^(n + 1) via Product Rule
  have h_num : HasDerivAt (fun x : ℝ => x^(n + 1) * (x - 1)^(n + 1))
    ((n + 1 : ℝ) * x^n * (x - 1)^(n + 1) + x^(n + 1) * (n + 1 : ℝ) * (x - 1)^n) x := by
    have := h_pow1.mul h_pow2
    convert this using 1
    ring

  -- 5. Derivative of the fraction: P(x) / (n + 1)! via Scalar Division
  have h_frac : HasDerivAt (fun x : ℝ => x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ))
    (((n + 1 : ℝ) * x^n * (x - 1)^(n + 1) + x^(n + 1) * (n + 1 : ℝ) * (x - 1)^n) / ((n + 1).factorial : ℝ)) x := by
    exact HasDerivAt.div_const h_num ((n + 1).factorial : ℝ)

  -- 6. Derivative of the full function: Fraction * exp x via Product Rule
  have h_full : HasDerivAt (fun x : ℝ => (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x)
    ((((n + 1 : ℝ) * x^n * (x - 1)^(n + 1) + x^(n + 1) * (n + 1 : ℝ) * (x - 1)^n) / ((n + 1).factorial : ℝ)) * exp x +
     (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x) x := by
    exact HasDerivAt.mul h_frac (hasDerivAt_exp x)

  -- 7. Match the explicit derivative to the targeted integrand sum
  convert h_full using 1

  -- Explicitly handle the (n+1)! = (n+1) * n! coercion in the Reals
  have h_fact : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    have : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    exact_mod_cast this

  -- field_simp clears the denominators and `ring` proves the numerators are equal
  field_simp [h_fact]
  rw [h_fact]
  ring




lemma A_rec_help (n : ℕ) : A (n + 1) + B n + C n = 0 := by
  -- Step 1: Rewrite A(n+1) + B(n) + C(n) as ∫₀¹ f'(x) dx
  have h_integrand : A (n + 1) + B n + C n =
      ∫ x in (0:ℝ)..1,
        (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
        (x^(n + 1) * (x - 1)^n / (n.factorial : ℝ)) * exp x +
        (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x := by
    unfold A B C

    have hA : IntervalIntegrable
        (fun x => x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hB : IntervalIntegrable
        (fun x => x^(n + 1) * (x - 1)^n / (n.factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hC : IntervalIntegrable
        (fun x => x^n * (x - 1)^(n + 1) / (n.factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    -- Combine the three integrals into one using integral_add twice
    simp [← intervalIntegral.integral_add (hA.add hB) hC,
        ← intervalIntegral.integral_add hA hB]


  rw [h_integrand]

  -- Step 2: Rewrite the integrand as f'(x) using f_der_help
  have h_deriv_eq : ∀ x : ℝ,
      (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
      (x^(n + 1) * (x - 1)^n / (n.factorial : ℝ)) * exp x +
      (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x =
      deriv (f n) x := by
    intro x
    exact (f_der_help n x).deriv.symm

  simp_rw [h_deriv_eq]

  -- Step 3: Apply the fundamental theorem of calculus
  -- ∫₀¹ f'(x) dx = f(1) - f(0)
  rw [intervalIntegral.integral_deriv_eq_sub]

  -- Step 4: Show f(1) - f(0) = 0
  · -- f(1) = 0 because (1 - 1)^(n+1) = 0
    -- f(0) = 0 because 0^(n+1) = 0
    simp [f]

  -- FTC side condition 1: f n is differentiable on [0, 1]
  · intro x _
    exact (f_der_help n x).differentiableAt

  -- FTC side condition 2: deriv (f n) is integrable on [0, 1]
  · apply ContinuousOn.intervalIntegrable
    apply Continuous.continuousOn
    unfold f
    fun_prop


lemma A_rec (n : ℕ) : A (n+1) = - B n - C n := by
  linarith [A_rec_help n]





noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  (x^(n + 1) * (x - 1)^(n + 2) / ((n + 1).factorial : ℝ)) * exp x


lemma g_der_help (n : ℕ) : ∀ x : ℝ, HasDerivAt (g n) (
    (x^(n + 2) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
    (x^(n + 1) * (x - 1)^(n + 1) / ((n+1).factorial : ℝ)) * exp x * 2*(n + 1) -
    (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x
  ) x := by
  intro x
  unfold g
  -- 1. Derivative of (x - 1)
  have h_sub : HasDerivAt (fun x : ℝ => x - 1) 1 x := by
    convert (hasDerivAt_id x).sub_const 1

  -- 2. Derivative of (x - 1)^(n + 2) via Chain Rule
  have h_pow2 : HasDerivAt (fun x : ℝ => (x - 1)^(n + 2)) ((n + 2 : ℝ) * (x - 1)^(n + 1)) x := by
    convert h_sub.pow (n + 2) using 1
    simp

  -- 3. Derivative of x^(n + 1)
  have h_pow1 : HasDerivAt (fun x : ℝ => x^(n + 1)) ((n + 1 : ℝ) * x^n) x := by
    convert hasDerivAt_pow (n + 1) x using 1
    simp

  -- 4. Derivative of the numerator: x^(n + 1) * (x - 1)^(n + 2) via Product Rule
  have h_num : HasDerivAt (fun x : ℝ => x^(n + 1) * (x - 1)^(n + 2))
    ((n + 1 : ℝ) * x^n * (x - 1)^(n + 2) + x^(n + 1) * (n + 2 : ℝ) * (x - 1)^(n + 1)) x := by
    have := h_pow1.mul h_pow2
    convert this using 1
    ring

  -- 5. Derivative of the fraction: P(x) / (n + 1)! via Scalar Division
  have h_frac : HasDerivAt (fun x : ℝ => x^(n + 1) * (x - 1)^(n + 2) / ((n + 1).factorial : ℝ))
    (((n + 1 : ℝ) * x^n * (x - 1)^(n + 2) + x^(n + 1) * (n + 2 : ℝ) * (x - 1)^(n + 1)) / ((n + 1).factorial : ℝ)) x := by
    exact HasDerivAt.div_const h_num ((n + 1).factorial : ℝ)

  -- 6. Derivative of the full function: Fraction * exp x via Product Rule
  have h_full : HasDerivAt (fun x : ℝ => (x^(n + 1) * (x - 1)^(n + 2) / ((n + 1).factorial : ℝ)) * exp x)
    ((((n + 1 : ℝ) * x^n * (x - 1)^(n + 2) + x^(n + 1) * (n + 2 : ℝ) * (x - 1)^(n + 1)) / ((n + 1).factorial : ℝ)) * exp x +
     (x^(n + 1) * (x - 1)^(n + 2) / ((n + 1).factorial : ℝ)) * exp x) x := by
    exact HasDerivAt.mul h_frac (hasDerivAt_exp x)

  -- 7. Match the explicit derivative to the targeted integrand sum
  convert h_full using 1

  -- Handle (n+1)! = (n+1) * n! coercion
  have h_fact : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    have : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    exact_mod_cast this

  field_simp [h_fact]
  rw [h_fact]
  ring


lemma B_rec_help (n : ℕ) : B (n + 1) + 2 * (↑n + 1) * A (n + 1) - C n = 0 := by
  have h_integrand : B (n + 1) + 2 * (↑n + 1) * A (n + 1) - C n =
      ∫ x in (0:ℝ)..1,
        (x^(n + 2) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
        (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x * 2 * (n + 1) -
        (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x := by
    unfold A B C
    -- Use `show` to convert n+1+1 to n+2 via definitional equality
    show (∫ x in (0:ℝ)..1, x^(n + 2) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x) +
         2 * (↑n + 1) *
           (∫ x in (0:ℝ)..1, x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x) -
         (∫ x in (0:ℝ)..1, x^n * (x - 1)^(n + 1) / (n.factorial : ℝ) * exp x) = _

    have hB : IntervalIntegrable
        (fun x => x^(n + 2) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hA : IntervalIntegrable
        (fun x => x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hC : IntervalIntegrable
        (fun x => x^n * (x - 1)^(n + 1) / (n.factorial : ℝ) * exp x)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hA2 : IntervalIntegrable
        (fun x => x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x * 2 * (↑n + 1))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _

    have hAscaled : 2 * (↑n + 1) * ∫ x in (0:ℝ)..1,
          x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x =
        ∫ x in (0:ℝ)..1,
          x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x * 2 * (↑n + 1) := by
      have h_rearrange : ∀ x : ℝ,
            x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x * 2 * (↑n + 1) =
            2 * (↑n + 1) * (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ) * exp x) := by
        intro x; ring
      simp_rw [h_rearrange, intervalIntegral.integral_const_mul]

    rw [hAscaled,
        ← intervalIntegral.integral_add hB hA2,
        ← intervalIntegral.integral_sub (hB.add hA2) hC]

  rw [h_integrand]

  -- Step 2: Rewrite the integrand as g'(x)
  have h_deriv_eq : ∀ x : ℝ,
      (x^(n + 2) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x +
      (x^(n + 1) * (x - 1)^(n + 1) / ((n + 1).factorial : ℝ)) * exp x * 2 * (n + 1) -
      (x^n * (x - 1)^(n + 1) / (n.factorial : ℝ)) * exp x =
      deriv (g n) x := by
    intro x
    exact (g_der_help n x).deriv.symm

  simp_rw [h_deriv_eq]

  -- Step 3: Apply the fundamental theorem of calculus
  rw [intervalIntegral.integral_deriv_eq_sub]

  -- Step 4: Show g(1) - g(0) = 0
  · simp [g]

  -- FTC side condition 1: g n is differentiable on [0, 1]
  · intro x _
    exact (g_der_help n x).differentiableAt

  -- FTC side condition 2: deriv (g n) is integrable on [0, 1]
  · apply ContinuousOn.intervalIntegrable
    apply Continuous.continuousOn
    unfold g
    fun_prop




lemma B_rec (n : ℕ) : B (n+1) = -2*(n+1)*(A (n + 1)) + (C n) := by
  linarith [B_rec_help n]

lemma C_rec (n : ℕ) : C n = B n - A n := by
  rw [C, A, B]
  rw [← intervalIntegral.integral_sub]
  · congr 1
    funext x
    ring
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _




lemma big_rec (n : ℕ) : A n = (Q (3*n))*e - P (3*n) ∧ B n = (P (3*n+1)) - (Q (3*n+1))*e
                    ∧ C n = P (3*n+2) - (Q (3*n+2))*e := by
  induction n with
  | zero =>
    have ha0 : e_seq 0 = 1 := by simpa using e_seq_0_mod_3 0
    have ha1 : e_seq 1 = 0 := by simpa using e_seq_1_mod_3 0
    have ha2 : e_seq 2 = 1 := by simpa using e_seq_2_mod_3 0
    have hP0 : P 0 = 1 := by show e_seq 0 = 1; exact ha0
    have hQ0 : Q 0 = 1 := rfl
    have hP1 : P 1 = 1 := by
      show e_seq 0 * e_seq 1 + 1 = 1
      rw [ha0, ha1]
    have hQ1 : Q 1 = 0 := by show e_seq 1 = 0; exact ha1
    have hP2 : P 2 = 2 := by
      show e_seq 2 * P 1 + P 0 = 2
      rw [ha2, hP1, hP0]
    have hQ2 : Q 2 = 1 := by
      show e_seq 2 * Q 1 + Q 0 = 1
      rw [ha2, hQ1, hQ0]
    refine ⟨?_, ?_, ?_⟩
    · show A 0 = (Q 0 : ℝ) * e - (P 0 : ℝ)
      rw [A0, hP0, hQ0]; push_cast; ring
    · show B 0 = (P 1 : ℝ) - (Q 1 : ℝ) * e
      rw [B0, hP1, hQ1]; push_cast; ring
    · show C 0 = (P 2 : ℝ) - (Q 2 : ℝ) * e
      rw [C0, hP2, hQ2]; push_cast; ring
  | succ n ih =>
    obtain ⟨ihA, ihB, ihC⟩ := ih
    -- P(3(n+1)) = P(3n+2) + P(3n+1), and similarly for Q (from P0, Q0)
    have hP_succ : (P (3 * (n + 1)) : ℝ) = (P (3 * n + 2) : ℝ) + (P (3 * n + 1) : ℝ) := by
      have h3 : 3 * (n + 1) = 3 * n + 3 := by ring
      rw [h3]; exact_mod_cast P0 n
    have hQ_succ : (Q (3 * (n + 1)) : ℝ) = (Q (3 * n + 2) : ℝ) + (Q (3 * n + 1) : ℝ) := by
      have h3 : 3 * (n + 1) = 3 * n + 3 := by ring
      rw [h3]; exact_mod_cast Q0 n
    -- Step A: from A_rec : A(n+1) = -B(n) - C(n)
    have stepA : A (n + 1) = (Q (3 * (n + 1)) : ℝ) * e - (P (3 * (n + 1)) : ℝ) := by
      rw [A_rec, ihB, ihC, hP_succ, hQ_succ]
      ring
    -- For the next-level recurrences, we need 3(n+1) = 3n+3, 3(n+1)+1 = 3n+4, 3(n+1)+2 = 3n+5
    have h3n3 : 3 * (n + 1) = 3 * n + 3 := by ring
    have h3n4 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
    have h3n5 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    -- P(3n+4) = 2(n+1) P(3n+3) + P(3n+2), similarly Q (from P1, Q1)
    have hP4 : (P (3 * n + 4) : ℝ) =
        2 * ((n : ℝ) + 1) * (P (3 * n + 3) : ℝ) + (P (3 * n + 2) : ℝ) := by
      have := P1 n
      have hcast : (P (3 * n + 4) : ℝ) =
          ((2 * (n + 1)) : ℕ) * (P (3 * n + 3) : ℝ) + (P (3 * n + 2) : ℝ) := by
        exact_mod_cast this
      rw [hcast]; push_cast; ring
    have hQ4 : (Q (3 * n + 4) : ℝ) =
        2 * ((n : ℝ) + 1) * (Q (3 * n + 3) : ℝ) + (Q (3 * n + 2) : ℝ) := by
      have := Q1 n
      have hcast : (Q (3 * n + 4) : ℝ) =
          ((2 * (n + 1)) : ℕ) * (Q (3 * n + 3) : ℝ) + (Q (3 * n + 2) : ℝ) := by
        exact_mod_cast this
      rw [hcast]; push_cast; ring
    -- P(3n+3) = P(3n+2) + P(3n+1), and similarly for Q (from P0, Q0)
    have hP3 : (P (3 * n + 3) : ℝ) = (P (3 * n + 2) : ℝ) + (P (3 * n + 1) : ℝ) := by
      exact_mod_cast P0 n
    have hQ3 : (Q (3 * n + 3) : ℝ) = (Q (3 * n + 2) : ℝ) + (Q (3 * n + 1) : ℝ) := by
      exact_mod_cast Q0 n
    -- Step B: from B_rec : B(n+1) = -2(n+1) A(n+1) + C(n)
    have stepB : B (n + 1) = (P (3 * (n + 1) + 1) : ℝ) - (Q (3 * (n + 1) + 1) : ℝ) * e := by
      rw [B_rec, stepA, ihC]
      rw [h3n4, hP4, hQ4]
      rw [h3n3]
      rw [hP3, hQ3]
      ring
    -- Step C: from C_rec : C(n+1) = B(n+1) - A(n+1), and P(3n+5) = P(3n+4) + P(3n+3) (from P2)
    have hP5 : (P (3 * n + 5) : ℝ) = (P (3 * n + 4) : ℝ) + (P (3 * n + 3) : ℝ) := by
      have := P2 (n + 1)
      have heq : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
      have heq2 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
      have heq3 : 3 * (n + 1) = 3 * n + 3 := by ring
      rw [heq, heq2, heq3] at this
      exact_mod_cast this
    have hQ5 : (Q (3 * n + 5) : ℝ) = (Q (3 * n + 4) : ℝ) + (Q (3 * n + 3) : ℝ) := by
      have := Q2 (n + 1)
      have heq : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
      have heq2 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
      have heq3 : 3 * (n + 1) = 3 * n + 3 := by ring
      rw [heq, heq2, heq3] at this
      exact_mod_cast this
    have stepC : C (n + 1) = (P (3 * (n + 1) + 2) : ℝ) - (Q (3 * (n + 1) + 2) : ℝ) * e := by
      rw [C_rec, stepB, stepA]
      rw [h3n5, h3n4, h3n3, hP5, hQ5]
      ring
    exact ⟨stepA, stepB, stepC⟩










/-
Step 3: putting it all together
-/
open Filter Topology

-- lemma test (f : ℝ → ℝ) (a b : ℝ) : |∫ (x : ℝ) in (a : ℝ)..b, f x| ≤ ∫ (x : ℝ) in (a : ℝ)..b, |f x| := by
--   refine abs_integral_le_integral_abs ?hab




-- lemma int_zero : ∫ (_ : ℝ) in (0 : ℝ)..1, (0 : ℝ) = 0 := by simp
-- lemma int_const (a : ℝ) : ∫ (_ : ℝ) in (0 : ℝ)..1, (a : ℝ) = a := by simp

--limits of the integrals

lemma A_bound (n : ℕ) :
    ‖A n‖ ≤ Real.exp 1 / n.factorial * (1/4 : ℝ)^n := by
  have hfac_pos : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hcont : Continuous
      (fun x : ℝ => x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x) := by
    fun_prop
  -- pointwise bound of the absolute value on [0,1]
  have hpt : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    rintro x ⟨hx0, hx1⟩
    have hbase : |x * (x - 1)| ≤ 1/4 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (x - 1/2)]
      · nlinarith [hx0, hx1, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hpow : |x^n * (x-1)^n| ≤ (1/4 : ℝ)^n := by
      have h : |x^n * (x-1)^n| = |x * (x-1)|^n := by rw [← mul_pow, abs_pow]
      rw [h]
      exact pow_le_pow_left₀ (abs_nonneg _) hbase n
    have hexp : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    have hexp_pos : (0:ℝ) < Real.exp x := Real.exp_pos x
    have hrw : |x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        = |x^n * (x-1)^n| / (n.factorial : ℝ) * Real.exp x := by
      rw [abs_mul, abs_div, abs_of_pos hfac_pos, abs_of_pos hexp_pos]
    rw [hrw]
    gcongr
  -- bound the integral
  have key :
      |∫ x in (0:ℝ)..1, x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    calc |∫ x in (0:ℝ)..1, x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ ∫ x in (0:ℝ)..1, |x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _x in (0:ℝ)..1, (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hcont.abs.intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · exact hpt
      _ = (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by simp
  show ‖∫ x in (0:ℝ)..1, x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x‖
      ≤ Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n
  rw [Real.norm_eq_abs]
  calc |∫ x in (0:ℝ)..1, x^n * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
      ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := key
    _ = Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n := by ring



lemma A_lim : Tendsto A atTop (𝓝 0) := by
  apply squeeze_zero_norm A_bound
  have hfac : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast Nat.self_le_factorial n
  have h1 : Tendsto (fun n : ℕ => Real.exp 1 / (n.factorial : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfac
  have h2 : Tendsto (fun n : ℕ => ((1:ℝ)/4)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.mul h2



lemma B_bound (n : ℕ) :
    ‖B n‖ ≤ Real.exp 1 / n.factorial * (1/4 : ℝ)^n := by
  have hfac_pos : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hcont : Continuous
      (fun x : ℝ => x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x) := by
    fun_prop
  -- pointwise bound of the absolute value on [0,1]
  have hpt : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    rintro x ⟨hx0, hx1⟩
    have hbase : |x * (x - 1)| ≤ 1/4 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (x - 1/2)]
      · nlinarith [hx0, hx1, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hxabs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hpow : |x^(n+1) * (x-1)^n| ≤ (1/4 : ℝ)^n := by
      have h : |x^(n+1) * (x-1)^n| = |x| * |x * (x-1)|^n := by
        rw [abs_mul, abs_pow, abs_pow, abs_mul, pow_succ]
        ring
      rw [h]
      calc |x| * |x * (x-1)|^n
          ≤ 1 * (1/4 : ℝ)^n := by
            gcongr
        _ = (1/4 : ℝ)^n := by ring
    have hexp : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    have hexp_pos : (0:ℝ) < Real.exp x := Real.exp_pos x
    have hrw : |x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        = |x^(n+1) * (x-1)^n| / (n.factorial : ℝ) * Real.exp x := by
      rw [abs_mul, abs_div, abs_of_pos hfac_pos, abs_of_pos hexp_pos]
    rw [hrw]
    gcongr
  -- bound the integral
  have key :
      |∫ x in (0:ℝ)..1, x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    calc |∫ x in (0:ℝ)..1, x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
        ≤ ∫ x in (0:ℝ)..1, |x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _x in (0:ℝ)..1, (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hcont.abs.intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · exact hpt
      _ = (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by simp
  show ‖∫ x in (0:ℝ)..1, x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x‖
      ≤ Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n
  rw [Real.norm_eq_abs]
  calc |∫ x in (0:ℝ)..1, x^(n+1) * (x-1)^n / (n.factorial : ℝ) * Real.exp x|
      ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := key
    _ = Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n := by ring

lemma B_lim : Tendsto B atTop (𝓝 0) := by
  apply squeeze_zero_norm B_bound
  have hfac : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast Nat.self_le_factorial n
  have h1 : Tendsto (fun n : ℕ => Real.exp 1 / (n.factorial : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfac
  have h2 : Tendsto (fun n : ℕ => ((1:ℝ)/4)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.mul h2





lemma C_bound (n : ℕ) :
    ‖C n‖ ≤ Real.exp 1 / n.factorial * (1/4 : ℝ)^n := by
  have hfac_pos : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hcont : Continuous
      (fun x : ℝ => x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x) := by
    fun_prop
  -- pointwise bound of the absolute value on [0,1]
  have hpt : ∀ x ∈ Set.Icc (0:ℝ) 1,
      |x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    rintro x ⟨hx0, hx1⟩
    have hbase : |x * (x - 1)| ≤ 1/4 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (x - 1/2)]
      · nlinarith [hx0, hx1, mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hx1abs : |x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hpow : |x^n * (x-1)^(n+1)| ≤ (1/4 : ℝ)^n := by
      have h : |x^n * (x-1)^(n+1)| = |x - 1| * |x * (x-1)|^n := by
        rw [show |x * (x-1)| = |x| * |x-1| from abs_mul _ _,
            abs_mul, abs_pow, abs_pow, pow_succ]
        ring
      rw [h]
      calc |x - 1| * |x * (x-1)|^n
          ≤ 1 * (1/4 : ℝ)^n := by gcongr
        _ = (1/4 : ℝ)^n := by ring
    have hexp : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    have hexp_pos : (0:ℝ) < Real.exp x := Real.exp_pos x
    have hrw : |x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x|
        = |x^n * (x-1)^(n+1)| / (n.factorial : ℝ) * Real.exp x := by
      rw [abs_mul, abs_div, abs_of_pos hfac_pos, abs_of_pos hexp_pos]
    rw [hrw]
    gcongr
  -- bound the integral
  have key :
      |∫ x in (0:ℝ)..1, x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x|
        ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
    calc |∫ x in (0:ℝ)..1, x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x|
        ≤ ∫ x in (0:ℝ)..1, |x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _x in (0:ℝ)..1, (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hcont.abs.intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · exact hpt
      _ = (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := by simp
  show ‖∫ x in (0:ℝ)..1, x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x‖
      ≤ Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n
  rw [Real.norm_eq_abs]
  calc |∫ x in (0:ℝ)..1, x^n * (x-1)^(n+1) / (n.factorial : ℝ) * Real.exp x|
      ≤ (1/4 : ℝ)^n / (n.factorial : ℝ) * Real.exp 1 := key
    _ = Real.exp 1 / (n.factorial : ℝ) * (1/4 : ℝ)^n := by ring

lemma C_lim : Tendsto C atTop (𝓝 0) := by
  apply squeeze_zero_norm C_bound
  have hfac : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    exact_mod_cast Nat.self_le_factorial n
  have h1 : Tendsto (fun n : ℕ => Real.exp 1 / (n.factorial : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfac
  have h2 : Tendsto (fun n : ℕ => ((1:ℝ)/4)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h1.mul h2




--Helpers to proof the main theorem: P(n)/Q(n) → e

lemma Q_pos : ∀ i, i ≠ 1 → 1 ≤ Q i := by
  -- Strong induction on i.
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, hi with
    | 0,     _ => simp [Q, q]
    | 1,     h => exact (h rfl).elim
    | 2,     _ =>
        -- Q 2 = e_seq 2 * Q 1 + Q 0 = 1 * 0 + 1 = 1
        simp [Q, q, e_seq]
    | (n+3), _ =>
        -- Q (n+3) = e_seq (n+3) * Q (n+2) + Q (n+1) ≥ Q (n+1) ≥ 1
        rcases eq_or_ne n 0 with hn0 | hn0
        · -- n = 0: prove 1 ≤ Q 3 directly
          subst hn0
          show 1 ≤ Q 3
          have hq0 : Q 0 = 1 := rfl
          have hq1 : Q 1 = 0 := by show e_seq 1 = 0; simpa using e_seq_1_mod_3 0
          have hq2 : Q 2 = 1 := by
            show e_seq 2 * Q 1 + Q 0 = 1
            rw [hq1, hq0]
            simpa using e_seq_2_mod_3 0
          have he3 : e_seq 3 = 1 := by simpa using e_seq_0_mod_3 1
          have : Q 3 = 1 := by
            show e_seq 3 * Q 2 + Q 1 = 1
            rw [he3, hq2, hq1]
          omega
        · -- n ≥ 1: Q (n+1) ≥ 1 by IH, so Q (n+3) ≥ Q (n+1) ≥ 1
          have hne1 : n + 1 ≠ 1 := by omega
          have h1 : 1 ≤ Q (n+1) := ih (n+1) (by omega) hne1
          show 1 ≤ Q (n+3)
          have hrec : Q (n+3) = e_seq (n+3) * Q (n+2) + Q (n+1) := rfl
          rw [hrec]
          have hnn : 0 ≤ e_seq (n+3) * Q (n+2) := Nat.zero_le _
          omega

-- ===== Helper 2: affine ℕ → ℕ tends to atTop =====

lemma tendsto_3n_add (r : ℕ) : Tendsto (fun n : ℕ => 3 * n + r) atTop atTop :=
  (strictMono_nat_of_lt_succ (fun n => by omega)).tendsto_atTop

-- ===== Helper 3: P/Q → e along each residue subsequence mod 3 =====

/-- Generic helper: from "X n → 0" and Q(idx n) ≥ 1, conclude P(idx n)/Q(idx n) → e,
    where X n = ±(Q(idx n) * e - P(idx n)). -/
lemma quotient_tendsto_e_aux
    (X : ℕ → ℝ) (idx : ℕ → ℕ)
    (hX_lim : Tendsto X atTop (𝓝 0))
    (hQ_pos : ∀ n, (1 : ℝ) ≤ (Q (idx n) : ℝ))
    (hX_eq : ∀ n, |X n| = |(Q (idx n) : ℝ) * e - P (idx n)|) :
    Tendsto (fun n => (P (idx n) : ℝ) / Q (idx n)) atTop (𝓝 e) := by
  rw [tendsto_iff_dist_tendsto_zero]
  -- Show |P/Q - e| → 0 by squeeze: |P/Q - e| ≤ |X n|, and |X n| → 0.
  have hQ_ne : ∀ n, (Q (idx n) : ℝ) ≠ 0 := fun n =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (hQ_pos n))
  have hbound : ∀ n, dist ((P (idx n) : ℝ) / Q (idx n)) e ≤ |X n| := by
    intro n
    rw [Real.dist_eq, hX_eq]
    rw [show ((P (idx n) : ℝ) / Q (idx n) - e)
          = -((Q (idx n) : ℝ) * e - P (idx n)) / Q (idx n) by
        have hQne := hQ_ne n
        field_simp
        ring]
    rw [abs_div, abs_neg]
    rw [show |((Q (idx n) : ℝ))| = (Q (idx n) : ℝ) from
        abs_of_pos (lt_of_lt_of_le zero_lt_one (hQ_pos n))]
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hQ_pos n))]
    nlinarith [hQ_pos n, abs_nonneg ((Q (idx n) : ℝ) * e - P (idx n))]
  -- Apply squeeze: 0 ≤ dist(...) ≤ |X n|, and |X n| → 0.
  refine squeeze_zero (fun n => dist_nonneg) hbound ?_
  -- |X n| → 0 from X n → 0
  have : Tendsto (fun n => |X n|) atTop (𝓝 0) := by
    simpa using (continuous_abs.tendsto 0).comp hX_lim
  exact this





-- ===== Helper 4: each of the three residue subsequences converges to e =====

lemma PQ_lim_r0 : Tendsto (fun n => (P (3 * n) : ℝ) / Q (3 * n)) atTop (𝓝 e) := by
  refine quotient_tendsto_e_aux A (fun n => 3 * n) A_lim ?_ ?_
  · intro n
    have h : (1 : ℕ) ≤ Q (3 * n) := Q_pos _ (by omega)
    exact_mod_cast h
  · intro n
    rw [(big_rec n).1];

lemma PQ_lim_r1 : Tendsto (fun n => (P (3 * n + 1) : ℝ) / Q (3 * n + 1)) atTop (𝓝 e) := by
  have hadd : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone
      (fun a b hab => by omega)
      (fun N => ⟨N, by omega⟩)
  have hBshift : Tendsto (fun m => B (m+1)) atTop (𝓝 0) := B_lim.comp hadd
  have hshift : Tendsto
      (fun m => (P (3*(m+1) + 1) : ℝ) / Q (3*(m+1) + 1)) atTop (𝓝 e) := by
    refine quotient_tendsto_e_aux (fun m => B (m+1)) (fun m => 3*(m+1) + 1)
      hBshift ?_ ?_
    · intro m
      have h : (1 : ℕ) ≤ Q (3 * (m+1) + 1) := Q_pos _ (by omega)
      exact_mod_cast h
    · intro m
      simp only []
      rw [(big_rec (m+1)).2.1, abs_sub_comm]
  rw [Metric.tendsto_atTop] at hshift ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hshift ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  have hmN : n - 1 ≥ N := by omega
  have h := hN (n - 1) hmN
  have hrw : 3 * ((n - 1) + 1) + 1 = 3 * n + 1 := by omega
  rwa [hrw] at h


lemma PQ_lim_r2 : Tendsto (fun n => (P (3 * n + 2) : ℝ) / Q (3 * n + 2)) atTop (𝓝 e) := by
  refine quotient_tendsto_e_aux C (fun n => 3 * n + 2) C_lim ?_ ?_
  · intro n
    have h : (1 : ℕ) ≤ Q (3 * n + 2) := Q_pos _ (by omega)
    exact_mod_cast h
  · intro n
    rw [(big_rec n).2.2]
    rw [show |(P (3*n+2) : ℝ) - (Q (3*n+2) : ℝ) * e|
        = |(Q (3*n+2) : ℝ) * e - P (3*n+2)| from (abs_sub_comm _ _)]

-- ===== Helper 5: P/Q → e on all of ℕ (residue covering) =====

lemma PQ_lim : Tendsto (fun i : ℕ => (P i : ℝ) / Q i) atTop (𝓝 e) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h0 := PQ_lim_r0
  have h1 := PQ_lim_r1
  have h2 := PQ_lim_r2
  rw [Metric.tendsto_atTop] at h0 h1 h2
  obtain ⟨N0, hN0⟩ := h0 ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  have key : ∀ᶠ a : ℕ in atTop, dist ((P a : ℝ) / Q a) e < ε := by
    refine Filter.Eventually.atTop_of_arithmetic (n := 3) (by norm_num) ?_
    intro k hk
    interval_cases k
    · exact Filter.eventually_atTop.mpr ⟨N0, fun n hn => hN0 n hn⟩
    · simpa using Filter.eventually_atTop.mpr ⟨N1, fun n hn => hN1 n hn⟩
    · simpa using Filter.eventually_atTop.mpr ⟨N2, fun n hn => hN2 n hn⟩
  exact (Filter.eventually_atTop.mp key)

-- ===== Helper 6: conv e_seq i = P i / Q i for i ≥ 2 =====

lemma conv_eq_PQ_eventually :
    (fun i : ℕ => ((conv e_seq i : ℚ) : ℝ)) =ᶠ[atTop]
    (fun i : ℕ => (P i : ℝ) / Q i) := by
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨2, fun i hi => ?_⟩
  -- For i ≥ 2 we need e_seq i ≠ 0.
  have he : e_seq i ≠ 0 := by
    unfold e_seq
    split_ifs with hmod
    · -- i % 3 = 1 and i ≥ 2 ⇒ i ≥ 4 ⇒ 2*(i-1)/3 ≥ 2 ≠ 0
      have : i ≥ 4 := by omega
      omega
    · norm_num
  have h := conv_eq_p_div_q i e_seq he
  -- Cast through ℚ → ℝ
  rw [h]
  push_cast
  rfl


--the main theorem

theorem e_CF : Tendsto (fun i : ℕ => (conv e_seq i : ℝ)) atTop (𝓝 e) :=
  PQ_lim.congr' conv_eq_PQ_eventually.symm




--a bunch of tests working with Filters

--(x⁻¹) → 0 as x → ∞
example : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero

--1/x → 0 as x → ∞
example : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
  simp only [one_div]; exact tendsto_inv_atTop_zero


example (f : ℝ → ℝ) (g : ℝ → ℝ) (H : ∀ᶠ x in atTop, f x = g x) (hf : Tendsto f atTop atTop)
        : Tendsto g atTop atTop := by
      exact Tendsto.congr' H hf



--100/x → 0 as x → ∞
example : Tendsto (fun x : ℝ => 100/x) atTop (𝓝 0) := by
  have H₁ : Tendsto (fun _ : ℝ => (100 : ℝ)) atTop (𝓝 100) := tendsto_const_nhds
  have H₂ : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  convert Tendsto.mul H₁ H₂ using 2
  simp

--squeeze theorem
example (f : ℝ → ℝ) (hf₁ : f ≥ 0) (hf₂ : ∀ x ≥ 0, f x ≤ x⁻¹) : Tendsto f atTop (𝓝 0) := by
  have hg : Tendsto (fun x : ℝ => (0 : ℝ)) atTop (𝓝 0) := by simp
  have hh : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh
  simp only [eventually_atTop, ge_iff_le]; use 0; intro b _; apply hf₁
  simp only [eventually_atTop, ge_iff_le]; use 0
