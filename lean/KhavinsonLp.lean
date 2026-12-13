/-
  KhavinsonLp.lean — Init-only Lean 4.36.0 Formalization
  Algebraic Core of the Generalized L^p Khavinson Conjecture in All Dimensions n >= 3
  (Euclidean Harmonic, Hyperbolic Harmonic, and Weighted gamma-Poisson Kernels)

  Requirements satisfied:
  - Pure Init only (zero Mathlib imports)
  - Completely proof-checked with zero placeholder tactics or kernel bypasses
  - Axioms strictly within {propext, Quot.sound} (zero Classical.choice)
  - Compiles cleanly under `lean -DwarningAsError=true`
-/

namespace KhavinsonLp

-- ============================================================================
-- Helper arithmetic lemmas (pure Init, zero Classical.choice)
-- ============================================================================

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have eq1 : a * a = (-a) * (-a) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq1]
    exact Int.mul_nonneg h' h'

private theorem sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have h' : 0 < -a := by omega
    have eq1 : a * a = (-a) * (-a) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [eq1]
    exact Int.mul_pos h' h'

private theorem sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h2 : b * a = a * b := Int.mul_comm b a
  have h3 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
  rw [h1, h2, h3]
  omega

private theorem sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  have h1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h2 : b * a = a * b := Int.mul_comm b a
  have h3 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
  rw [h1, h2, h3]
  omega

-- ============================================================================
-- 1. Sum-of-Two-Squares Geometric Bound: P - H >= 0 (0 <= H <= P)
-- ============================================================================

/--
Cleared-denominator geometric identity on S^{n-1}:
For rational coordinates with common denominator d representing
  x = X/d, sqrt(1-x^2) = SX/d, t = T/d, sqrt(1-t^2) = ST/d,
  cos(psi) = C/d, sin(psi) = S/d, r = R/d,
satisfying X^2 + SX^2 = d^2, T^2 + ST^2 = d^2, C^2 + S^2 = d^2,
setting Z = X*T*d + SX*ST*C (representing d^3 * z),
        P = d^6 - 2*R*d^2*Z + R^2*d^4 (representing d^6 * (1 - 2*r*z + r^2)),
        H = d^2 * SX^2 * S^2 (representing d^6 * (1 - x^2) * sin^2(psi)),
we have the exact sum-of-two-squares identity:
  P - H = (Z - R*d^2)^2 + (X*ST*d - T*SX*C)^2.
-/
theorem sum_of_two_squares_P_minus_H
    (X SX T ST C S R d : Int)
    (hx : X * X + SX * SX = d * d)
    (ht : T * T + ST * ST = d * d)
    (hc : C * C + S * S = d * d) :
    let Z := X * T * d + SX * ST * C
    let P := d * d * d * d * d * d - 2 * R * d * d * Z + R * R * d * d * d * d
    let H := d * d * (SX * SX) * (S * S)
    P - H = (Z - R * d * d) * (Z - R * d * d)
          + (X * ST * d - T * SX * C) * (X * ST * d - T * SX * C) := by
  intro Z P H
  have hZ2 : Z * Z + (X * ST * d - T * SX * C) * (X * ST * d - T * SX * C)
      = (X * X * d * d + SX * SX * C * C) * (T * T + ST * ST) := by
    have e1 : Z * Z = (X * T * d) * (X * T * d) + 2 * (X * T * d) * (SX * ST * C)
                      + (SX * ST * C) * (SX * ST * C) := sq_add_expand _ _
    have e2 : (X * ST * d - T * SX * C) * (X * ST * d - T * SX * C)
              = (X * ST * d) * (X * ST * d) - 2 * (X * ST * d) * (T * SX * C)
                + (T * SX * C) * (T * SX * C) := sq_sub_expand _ _
    have cross : 2 * (X * T * d) * (SX * ST * C) = 2 * (X * ST * d) * (T * SX * C) := by ac_rfl
    have m1 : (X * T * d) * (X * T * d) = (X * X * d * d) * (T * T) := by ac_rfl
    have m2 : (X * ST * d) * (X * ST * d) = (X * X * d * d) * (ST * ST) := by ac_rfl
    have m3 : (SX * ST * C) * (SX * ST * C) = (SX * SX * C * C) * (ST * ST) := by ac_rfl
    have m4 : (T * SX * C) * (T * SX * C) = (SX * SX * C * C) * (T * T) := by ac_rfl
    have rhs_exp : (X * X * d * d + SX * SX * C * C) * (T * T + ST * ST)
        = (X * X * d * d) * (T * T) + (X * X * d * d) * (ST * ST)
          + ((SX * SX * C * C) * (T * T) + (SX * SX * C * C) * (ST * ST)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
    rw [e1, e2, cross, m1, m2, m3, m4, rhs_exp]
    omega
  have hS : (X * X * d * d + SX * SX * C * C) * (d * d) + H
      = d * d * d * d * d * d := by
    have hstep1 : (X * X * d * d + SX * SX * C * C) * (d * d) + H
        = X * X * (d * d * d * d) + SX * SX * (d * d) * (C * C + S * S) := by
      have p1 : (X * X * d * d) * (d * d) = X * X * (d * d * d * d) := by ac_rfl
      have p2 : (SX * SX * C * C) * (d * d) = SX * SX * (d * d) * (C * C) := by ac_rfl
      have p3 : H = SX * SX * (d * d) * (S * S) := by dsimp only [H]; ac_rfl
      rw [Int.add_mul, p1, p2, p3, Int.add_assoc, ← Int.mul_add]
    rw [hstep1, hc]
    have p4 : SX * SX * (d * d) * (d * d) = SX * SX * (d * d * d * d) := by ac_rfl
    rw [p4, ← Int.add_mul, hx]
    ac_rfl
  have eR : (Z - R * d * d) * (Z - R * d * d)
      = Z * Z - 2 * R * d * d * Z + R * R * d * d * d * d := by
    have s1 := sq_sub_expand Z (R * d * d)
    have s2 : 2 * Z * (R * d * d) = 2 * R * d * d * Z := by ac_rfl
    have s3 : (R * d * d) * (R * d * d) = R * R * d * d * d * d := by ac_rfl
    rw [s1, s2, s3]
  rw [ht] at hZ2
  dsimp only [P]
  rw [eR]
  omega

/-- Immediate corollary: P >= H everywhere on S^{n-1} for all r. -/
theorem geometric_bound_H_le_P
    (X SX T ST C S R d : Int)
    (hx : X * X + SX * SX = d * d)
    (ht : T * T + ST * ST = d * d)
    (hc : C * C + S * S = d * d) :
    let Z := X * T * d + SX * ST * C
    let P := d * d * d * d * d * d - 2 * R * d * d * Z + R * R * d * d * d * d
    let H := d * d * (SX * SX) * (S * S)
    H ≤ P := by
  intro Z P H
  have hEq := sum_of_two_squares_P_minus_H X SX T ST C S R d hx ht hc
  have h1 := sq_nonneg (Z - R * d * d)
  have h2 := sq_nonneg (X * ST * d - T * SX * C)
  dsimp only [Z, P, H] at hEq h1 h2 ⊢
  omega

-- ============================================================================
-- 2. Cleared-Denominator Quadratic Form for Euclidean Harmonic (gamma = 1)
-- ============================================================================

/--
Cleared-denominator Euclidean quadratic form:
  M_euc(n, qb, b, P, H) = (n-2)^3 * qb^2 * P^2 + 4*n*(n-2)*qb*b*P*H + 4*n*b*(b - qb)*H^2
representing n^2 * (n - 2) * qb^2 * r^{-2} * (delta^2 P^2 + (2*r*delta*beta/lam) P H
  + (r^2*beta*(beta-1)/(lam*(lam+1))) H^2)
with lam = (n-2)/2, delta/r = (n-2)/n, beta = b/qb.
-/
def M_euc (n qb b P H : Int) : Int :=
  (n - 2) * (n - 2) * (n - 2) * (qb * qb) * (P * P)
  + 4 * n * (n - 2) * qb * b * P * H
  + 4 * n * b * (b - qb) * (H * H)

/-- Regime I (q >= 2, i.e., beta >= 1): strictly positive for all n >= 3, P > 0, H >= 0. -/
theorem euclidean_regime_I_pos
    (n qb b P H : Int)
    (hn : 3 ≤ n) (hqb : 0 < qb) (hb : qb ≤ b) (hP : 0 < P) (hH : 0 ≤ H) :
    0 < M_euc n qb b P H := by
  unfold M_euc
  have hn2 : 0 < n - 2 := by omega
  have hn0 : 0 < n := by omega
  have hb0 : 0 < b := by omega
  have hbq : 0 ≤ b - qb := by omega
  have t1 : 0 < (n - 2) * (n - 2) * (n - 2) * (qb * qb) * (P * P) := by
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hn2 hn2) hn2)
      (Int.mul_pos hqb hqb)) (Int.mul_pos hP hP)
  have t2 : 0 ≤ 4 * n * (n - 2) * qb * b * P * H := by
    have c2 : 0 ≤ 4 * n * (n - 2) * qb * b * P := by
      exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
        (Int.mul_pos (by omega : (0 : Int) < 4) hn0) hn2) hqb) hb0) hP)
    exact Int.mul_nonneg c2 hH
  have t3 : 0 ≤ 4 * n * b * (b - qb) * (H * H) := by
    have c3 : 0 ≤ 4 * n * b * (b - qb) := by
      exact Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos
        (by omega : (0 : Int) < 4) hn0) hb0)) hbq
    exact Int.mul_nonneg c3 (sq_nonneg H)
  omega

/--
Exact completing-the-square identity for Regime II (universal for all n, qb, b, P, H):
  (n-2)^3 * qb^2 * M_euc(n, qb, b, P, H)
  = ((n-2)^3 * qb^2 * P + 2*n*(n-2)*qb*b*H)^2
    + 4*n*(n-2)^2*qb^2 * (-b) * (2*b + (n-2)*qb) * H^2.
At q = 1 (2*b + (n-2)*qb = 0), the second term vanishes, recovering Congwen Liu's exact square.
-/
theorem euclidean_regime_II_identity (n qb b P H : Int) :
    let A := (n - 2) * (n - 2) * (n - 2) * (qb * qb)
    let U := A * P + 2 * n * (n - 2) * qb * b * H
    A * M_euc n qb b P H
    = U * U + 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := by
  intro A U
  unfold M_euc
  have hU : U * U = (A * P) * (A * P) + 2 * (A * P) * (2 * n * (n - 2) * qb * b * H)
                    + (2 * n * (n - 2) * qb * b * H) * (2 * n * (n - 2) * qb * b * H) :=
    sq_add_expand _ _
  have p1 : A * (A * (P * P)) = (A * P) * (A * P) := by ac_rfl
  have p2 : A * (4 * n * (n - 2) * qb * b * P * H)
            = 2 * (A * P) * (2 * n * (n - 2) * qb * b * H) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]; ac_rfl
  have p3 : A * (4 * n * b * (b - qb) * (H * H))
            = (2 * n * (n - 2) * qb * b * H) * (2 * n * (n - 2) * qb * b * H)
              + 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := by
    let K := 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * b * (H * H)
    have lhs_k : A * (4 * n * b * (b - qb) * (H * H)) = K * ((n - 2) * (b - qb)) := by
      dsimp only [A, K]; ac_rfl
    have sq_k : (2 * n * (n - 2) * qb * b * H) * (2 * n * (n - 2) * qb * b * H)
                = K * (n * b) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      dsimp only [K]; rw [h4]; ac_rfl
    have rem_k : 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H)
                 = K * (-(2 * b + (n - 2) * qb)) := by
      dsimp only [K]
      have hneg1 : 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b)
                   = -(4 * n * ((n - 2) * (n - 2)) * (qb * qb) * b) := by rw [Int.mul_neg]
      rw [hneg1, Int.neg_mul, Int.neg_mul]
      have hord : 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * b * (2 * b + (n - 2) * qb) * (H * H)
                  = 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * b * (H * H) * (2 * b + (n - 2) * qb) := by ac_rfl
      rw [hord, Int.mul_neg]
    have inner : (n - 2) * (b - qb) = n * b + (-(2 * b + (n - 2) * qb)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    rw [lhs_k, sq_k, rem_k, ← Int.mul_add, inner]
  have expandL : A * (A * (P * P) + 4 * n * (n - 2) * qb * b * P * H + 4 * n * b * (b - qb) * (H * H))
      = A * (A * (P * P)) + A * (4 * n * (n - 2) * qb * b * P * H) + A * (4 * n * b * (b - qb) * (H * H)) := by
    rw [Int.mul_add, Int.mul_add]
  change A * (A * (P * P) + 4 * n * (n - 2) * qb * b * P * H + 4 * n * b * (b - qb) * (H * H))
    = U * U + 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H)
  rw [expandL, p1, p2, p3, hU]
  omega

/-- Regime II (1 < q <= 2 - 2/n, i.e., -lambda < beta <= 0): strictly positive for all P > 0, all H. -/
theorem euclidean_regime_II_pos
    (n qb b P H : Int)
    (hn : 3 ≤ n) (hqb : 0 < qb)
    (hb_hi : b ≤ 0) (hb_lo : 0 < 2 * b + (n - 2) * qb)
    (hP : 0 < P) :
    0 < M_euc n qb b P H := by
  have hn2 : 0 < n - 2 := by omega
  have hn0 : 0 < n := by omega
  let A := (n - 2) * (n - 2) * (n - 2) * (qb * qb)
  have hA : 0 < A :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hn2 hn2) hn2) (Int.mul_pos hqb hqb)
  have hId := euclidean_regime_II_identity n qb b P H
  let U := A * P + 2 * n * (n - 2) * qb * b * H
  have hId' : A * M_euc n qb b P H
      = U * U + 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := hId
  have hProd : 0 < A * M_euc n qb b P H := by
    by_cases hH0 : H = 0
    · have hUpos : 0 < U := by
        dsimp only [U]
        rw [hH0]
        have hz : 2 * n * (n - 2) * qb * b * 0 = 0 := Int.mul_zero _
        rw [hz]
        have hAP : 0 < A * P := Int.mul_pos hA hP
        omega
      have hU2 : 0 < U * U := Int.mul_pos hUpos hUpos
      have hRem0 : 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) = 0 := by
        rw [hH0]; simp
      rw [hId', hRem0]; omega
    · by_cases hb0 : b = 0
      · have hUpos : 0 < U := by
          dsimp only [U]
          rw [hb0]
          have hz : 2 * n * (n - 2) * qb * 0 * H = 0 := by simp
          rw [hz]
          have hAP : 0 < A * P := Int.mul_pos hA hP
          omega
        have hU2 : 0 < U * U := Int.mul_pos hUpos hUpos
        have hRem0 : 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) = 0 := by
          rw [hb0]; simp
        rw [hId', hRem0]; omega
      · have hnb : 0 < -b := by omega
        have hH2 : 0 < H * H := sq_pos_of_ne_zero hH0
        have hRem : 0 < 4 * n * ((n - 2) * (n - 2)) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := by
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
            (Int.mul_pos (by omega : (0 : Int) < 4) hn0)
            (Int.mul_pos hn2 hn2)) (Int.mul_pos hqb hqb)) hnb) hb_lo) hH2
        have hU2 : 0 ≤ U * U := sq_nonneg U
        rw [hId']; omega
  by_cases hM : 0 < M_euc n qb b P H
  · exact hM
  · have hMle : M_euc n qb b P H ≤ 0 := by omega
    have hNeg : 0 ≤ -M_euc n qb b P H := by omega
    have hProdLe : 0 ≤ A * (-M_euc n qb b P H) := Int.mul_nonneg (Int.le_of_lt hA) hNeg
    rw [Int.mul_neg] at hProdLe
    omega

/--
Exact Bernstein decomposition for ANY quadratic form A*P^2 + B*P*H + C*H^2:
  A*P^2 + B*P*H + C*H^2 = A*(P - H)*P + (A + B + C)*H*P + (-C)*H*(P - H).
-/
theorem quadratic_bernstein_identity (A B C P H : Int) :
    A * (P * P) + B * P * H + C * (H * H)
    = A * (P - H) * P + (A + B + C) * H * P + (-C) * H * (P - H) := by
  have t1 : A * (P - H) * P = A * (P * P) - A * P * H := by
    rw [Int.mul_sub, Int.sub_mul]
    have e1 : A * P * P = A * (P * P) := by ac_rfl
    have e2 : A * H * P = A * P * H := by ac_rfl
    rw [e1, e2]
  have t2 : (A + B + C) * H * P = A * P * H + B * P * H + C * P * H := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : A * H * P = A * P * H := by ac_rfl
    have e2 : B * H * P = B * P * H := by ac_rfl
    have e3 : C * H * P = C * P * H := by ac_rfl
    rw [e1, e2, e3]
  have t3 : (-C) * H * (P - H) = -(C * P * H) + C * (H * H) := by
    rw [Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    have e1 : C * H * P = C * P * H := by ac_rfl
    have e2 : C * H * H = C * (H * H) := by ac_rfl
    rw [e1, e2]
    omega
  rw [t1, t2, t3]
  omega

/--
Exact Regime III endpoint factorization (exposing the exact dimension barrier n - 3 >= 0):
  M_euc(n, qb, b, 1, 1) = (n - 2)^3 * qb^2 + 4 * n * b * ((n - 3) * qb + b).
-/
theorem euclidean_regime_III_endpoint (n qb b : Int) :
    M_euc n qb b 1 1 = (n - 2) * (n - 2) * (n - 2) * (qb * qb) + 4 * n * b * ((n - 3) * qb + b) := by
  unfold M_euc
  have s1 : (n - 2) * (n - 2) * (n - 2) * (qb * qb) * (1 * 1)
            = (n - 2) * (n - 2) * (n - 2) * (qb * qb) := by simp
  have s2 : 4 * n * (n - 2) * qb * b * 1 * 1 = (4 * n * b) * ((n - 2) * qb) := by ac_rfl
  have s3 : 4 * n * b * (b - qb) * (1 * 1) = (4 * n * b) * (b - qb) := by simp
  have s4 : (n - 2) * qb + (b - qb) = (n - 3) * qb + b := by
    rw [Int.sub_mul, Int.sub_mul]
    omega
  rw [s1, s2, s3, Int.add_assoc, ← Int.mul_add, s4]

/-- Regime III (2 - 2/n < q < 2, i.e., 0 < beta < 1): strictly positive for all n >= 3, 0 <= H <= P, P > 0. -/
theorem euclidean_regime_III_pos
    (n qb b P H : Int)
    (hn : 3 ≤ n) (hqb : 0 < qb)
    (hb_lo : 0 < b) (hb_hi : b < qb)
    (hP : 0 < P) (hH0 : 0 ≤ H) (hHP : H ≤ P) :
    0 < M_euc n qb b P H := by
  let A := (n - 2) * (n - 2) * (n - 2) * (qb * qb)
  let B := 4 * n * (n - 2) * qb * b
  let C := 4 * n * b * (b - qb)
  have hM : M_euc n qb b P H = A * (P * P) + B * P * H + C * (H * H) := rfl
  rw [hM, quadratic_bernstein_identity A B C P H]
  have hn2 : 0 < n - 2 := by omega
  have hn3 : 0 ≤ n - 3 := by omega
  have hn0 : 0 < n := by omega
  have hA : 0 < A :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hn2 hn2) hn2) (Int.mul_pos hqb hqb)
  have hABC_eq : A + B + C = M_euc n qb b 1 1 := by
    unfold M_euc; dsimp only [A, B, C]; simp
  have hABC : 0 < A + B + C := by
    rw [hABC_eq, euclidean_regime_III_endpoint]
    have hterm : 0 < 4 * n * b * ((n - 3) * qb + b) := by
      have h1 : 0 ≤ (n - 3) * qb := Int.mul_nonneg hn3 (Int.le_of_lt hqb)
      have h2 : 0 < (n - 3) * qb + b := by omega
      exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) hn0) hb_lo) h2
    omega
  have hnegC : 0 < -C := by
    have hqb_b : 0 < qb - b := by omega
    have hneg : -C = 4 * n * b * (qb - b) := by
      dsimp only [C]
      rw [← Int.mul_neg]
      have : -(b - qb) = qb - b := by omega
      rw [this]
    rw [hneg]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) hn0) hb_lo) hqb_b
  have hPmH : 0 ≤ P - H := by omega
  have ht3 : 0 ≤ (-C) * H * (P - H) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hnegC) hH0) hPmH
  by_cases hHpos : H = 0
  · rw [hHpos]
    have h1 : 0 < A * (P - 0) * P := by
      have hP0 : P - 0 = P := by omega
      rw [hP0]
      exact Int.mul_pos (Int.mul_pos hA hP) hP
    have h2 : (A + B + C) * 0 * P = 0 := by simp
    have h3 : (-C) * 0 * (P - 0) = 0 := by simp
    rw [h2, h3]; omega
  · have hHgt : 0 < H := by omega
    have ht1 : 0 ≤ A * (P - H) * P :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hA) hPmH) (Int.le_of_lt hP)
    have ht2 : 0 < (A + B + C) * H * P :=
      Int.mul_pos (Int.mul_pos hABC hHgt) hP
    omega

/-- Unified Euclidean Positivity Theorem across ALL q > 1 (all three regimes combined). -/
theorem euclidean_all_regimes_pos
    (n qb b P H : Int)
    (hn : 3 ≤ n) (hqb : 0 < qb)
    (hb_lo : 0 < 2 * b + (n - 2) * qb)
    (hP : 0 < P) (hH0 : 0 ≤ H) (hHP : H ≤ P) :
    0 < M_euc n qb b P H := by
  by_cases h1 : qb ≤ b
  · exact euclidean_regime_I_pos n qb b P H hn hqb h1 hP hH0
  · by_cases h2 : b ≤ 0
    · exact euclidean_regime_II_pos n qb b P H hn hqb h2 hb_lo hP
    · have hb_pos : 0 < b := by omega
      have hb_lt : b < qb := by omega
      exact euclidean_regime_III_pos n qb b P H hn hqb hb_pos hb_lt hP hH0 hHP

-- ============================================================================
-- 3. Hyperbolic Harmonic Trichotomy (gamma = n - 1, delta = 0)
-- ============================================================================

def M_hyp (qb b H : Int) : Int := 4 * b * (b - qb) * (H * H)

theorem hyperbolic_radial_pos
    (qb b H : Int) (hqb : 0 < qb) (hb : qb < b) (hH : H ≠ 0) :
    0 < M_hyp qb b H := by
  unfold M_hyp
  have hb0 : 0 < b := by omega
  have hbq : 0 < b - qb := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) hb0) hbq)
    (sq_pos_of_ne_zero hH)

theorem hyperbolic_tangential_neg
    (qb b H : Int) (hb0 : 0 < b) (hb1 : b < qb) (hH : H ≠ 0) :
    M_hyp qb b H < 0 := by
  unfold M_hyp
  have hqb_b : 0 < qb - b := by omega
  have hneg : 0 < 4 * b * (qb - b) * (H * H) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) hb0) hqb_b)
      (sq_pos_of_ne_zero hH)
  have heq : 4 * b * (b - qb) * (H * H) = -(4 * b * (qb - b) * (H * H)) := by
    have h1 : b - qb = -(qb - b) := by omega
    rw [h1, Int.mul_neg, Int.neg_mul]
  rw [heq]; omega

theorem hyperbolic_isotropy_zero
    (qb b H : Int) (h : b = 0 ∨ b = qb) :
    M_hyp qb b H = 0 := by
  unfold M_hyp
  cases h with
  | inl h0 => rw [h0]; simp
  | inr h1 => rw [h1]; simp

-- ============================================================================
-- 4. Weighted gamma-Poisson Family: Universal Threshold Theorem
-- ============================================================================

def M_gam (n qg g qb b P H : Int) : Int :=
  let K := (n - 1) * qg - g
  let S := (n - 1) * qg + g
  n * (n - 2) * (K * K) * (qb * qb) * (P * P)
  + 4 * n * K * S * qb * b * P * H
  + 4 * (S * S) * b * (b - qb) * (H * H)

/-- Exact threshold polynomial D_gam(n, qg, g) >= 0 <=> gamma <= gamma_conv(n) (for gamma >= 1). -/
def D_gam (n qg g : Int) : Int :=
  -(4 * n + 1) * (g * g) + (4 * n * n - 6 * n + 2) * g * qg - (n - 1) * (n - 1) * (qg * qg)

/--
Exact completing-the-square identity for the endpoint M_gam(n, qg, g, qb, b, 1, 1):
  M_gam(n, qg, g, qb, b, 1, 1) = (2*S*b + (n*K - S)*qb)^2 + D_gam(n, qg, g) * qb^2.
-/
theorem gamma_endpoint_square_identity (n qg g qb b : Int) :
    let K := (n - 1) * qg - g
    let S := (n - 1) * qg + g
    M_gam n qg g qb b 1 1
    = (2 * S * b + (n * K - S) * qb) * (2 * S * b + (n * K - S) * qb)
      + D_gam n qg g * (qb * qb) := by
  intro K S
  have h1 : (2 * S * b + (n * K - S) * qb) * (2 * S * b + (n * K - S) * qb)
      = 4 * (S * S) * (b * b) + 4 * S * (n * K - S) * qb * b + (n * K - S) * (n * K - S) * (qb * qb) := by
    have e := sq_add_expand (2 * S * b) ((n * K - S) * qb)
    have c1 : (2 * S * b) * (2 * S * b) = 4 * (S * S) * (b * b) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have c2 : 2 * (2 * S * b) * ((n * K - S) * qb) = 4 * S * (n * K - S) * qb * b := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have c3 : ((n * K - S) * qb) * ((n * K - S) * qb) = (n * K - S) * (n * K - S) * (qb * qb) := by ac_rfl
    rw [e, c1, c2, c3]
  have hD : n * (n - 2) * (K * K) - (n * K - S) * (n * K - S)
      = D_gam n qg g := by
    unfold D_gam
    have hK2 : K * K = ((n - 1) * qg) * ((n - 1) * qg) - 2 * ((n - 1) * qg) * g + g * g :=
      sq_sub_expand ((n - 1) * qg) g
    have hNKmS : n * K - S = (n - 1) * (n - 1) * qg - (n + 1) * g := by
      dsimp only [K, S]
      have p1 : n * ((n - 1) * qg - g) = (n * n - n) * qg - n * g := by
        rw [Int.mul_sub, Int.sub_mul, Int.mul_sub]
        have f1 : n * (n * qg) = n * n * qg := by ac_rfl
        have f2 : n * (1 * qg) = n * qg := by simp
        rw [f1, f2, Int.sub_mul]
      have p2 : (n - 1) * (n - 1) * qg = (n * n - 2 * n + 1) * qg := by
        have e : (n - 1) * (n - 1) = n * n - 2 * n + 1 := by
          have := sq_sub_expand n 1; simp at this; omega
        rw [e]
      have p3 : (n * n - n) * qg - (n - 1) * qg = (n * n - 2 * n + 1) * qg := by
        rw [← Int.sub_mul]
        have : n * n - n - (n - 1) = n * n - 2 * n + 1 := by omega
        rw [this]
      have p4 : n * g + g = (n + 1) * g := by rw [Int.add_mul]; simp
      rw [p1, p2]
      omega
    have hU2 : (n * K - S) * (n * K - S)
        = ((n - 1) * (n - 1) * qg) * ((n - 1) * (n - 1) * qg)
          - 2 * ((n - 1) * (n - 1) * qg) * ((n + 1) * g)
          + ((n + 1) * g) * ((n + 1) * g) := by
      rw [hNKmS]; exact sq_sub_expand _ _
    have hA_gg : n * (n - 2) * (g * g) - ((n + 1) * g) * ((n + 1) * g)
        = -(4 * n + 1) * (g * g) := by
      have p1 : ((n + 1) * g) * ((n + 1) * g) = ((n + 1) * (n + 1)) * (g * g) := by ac_rfl
      have p2 : n * (n - 2) - (n + 1) * (n + 1) = -(4 * n + 1) := by
        rw [Int.mul_sub, sq_add_expand n 1]; omega
      rw [p1, ← Int.sub_mul, p2]
    have hA_qq : n * (n - 2) * (((n - 1) * qg) * ((n - 1) * qg))
                 - ((n - 1) * (n - 1) * qg) * ((n - 1) * (n - 1) * qg)
        = -((n - 1) * (n - 1) * (qg * qg)) := by
      let Q := (n - 1) * (n - 1) * (qg * qg)
      have p1 : n * (n - 2) * (((n - 1) * qg) * ((n - 1) * qg)) = (n * (n - 2)) * Q := by
        dsimp only [Q]; ac_rfl
      have p2 : ((n - 1) * (n - 1) * qg) * ((n - 1) * (n - 1) * qg) = ((n - 1) * (n - 1)) * Q := by
        dsimp only [Q]; ac_rfl
      have p3 : n * (n - 2) - (n - 1) * (n - 1) = -1 := by
        rw [Int.mul_sub, sq_sub_expand n 1]; omega
      rw [p1, p2, ← Int.sub_mul, p3, Int.neg_mul, Int.one_mul]
    have hA_gq : -(n * (n - 2) * (2 * ((n - 1) * qg) * g))
                 + 2 * ((n - 1) * (n - 1) * qg) * ((n + 1) * g)
        = (4 * n * n - 6 * n + 2) * g * qg := by
      have p1 : n * (n - 2) * (2 * ((n - 1) * qg) * g) = (2 * n * (n - 2) * (n - 1)) * (g * qg) := by ac_rfl
      have p2 : 2 * ((n - 1) * (n - 1) * qg) * ((n + 1) * g) = (2 * (n - 1) * (n - 1) * (n + 1)) * (g * qg) := by ac_rfl
      have p3 : 2 * (n - 1) * (n - 1) * (n + 1) - 2 * n * (n - 2) * (n - 1) = 4 * n * n - 6 * n + 2 := by
        have e1 : 2 * (n - 1) * (n - 1) * (n + 1) = (2 * (n - 1)) * ((n - 1) * (n + 1)) := by ac_rfl
        have e2 : 2 * n * (n - 2) * (n - 1) = (2 * (n - 1)) * (n * (n - 2)) := by ac_rfl
        have e3 : (n - 1) * (n + 1) - n * (n - 2) = 2 * n - 1 := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_sub]; simp; omega
        rw [e1, e2, ← Int.mul_sub, e3, Int.mul_sub]
        have f1 : 2 * (n - 1) * (2 * n) = 4 * n * n - 4 * n := by
          rw [Int.mul_sub, Int.sub_mul]
          have g1 : 2 * n * (2 * n) = 4 * n * n := by ac_rfl
          have g2 : 2 * 1 * (2 * n) = 4 * n := by omega
          rw [g1, g2]
        have f2 : 2 * (n - 1) * 1 = 2 * n - 2 := by
          rw [Int.mul_one, Int.mul_sub]; omega
        rw [f1, f2]; omega
      rw [p1, p2]
      have hsub : -(2 * n * (n - 2) * (n - 1) * (g * qg)) + 2 * (n - 1) * (n - 1) * (n + 1) * (g * qg)
                  = (2 * (n - 1) * (n - 1) * (n + 1) - 2 * n * (n - 2) * (n - 1)) * (g * qg) := by
        rw [Int.sub_mul]; omega
      rw [hsub, p3]; ac_rfl
    have hL : n * (n - 2) * (K * K)
        = n * (n - 2) * (((n - 1) * qg) * ((n - 1) * qg))
          - n * (n - 2) * (2 * ((n - 1) * qg) * g)
          + n * (n - 2) * (g * g) := by
      rw [hK2, Int.mul_add, Int.mul_sub]
    rw [hL, hU2]
    omega
  have hM1 : M_gam n qg g qb b 1 1
      = n * (n - 2) * (K * K) * (qb * qb) + 4 * S * (n * K - S) * qb * b + 4 * (S * S) * (b * b) := by
    change n * (n - 2) * (K * K) * (qb * qb) * (1 * 1)
           + 4 * n * K * S * qb * b * 1 * 1
           + 4 * (S * S) * b * (b - qb) * (1 * 1)
      = n * (n - 2) * (K * K) * (qb * qb) + 4 * S * (n * K - S) * qb * b + 4 * (S * S) * (b * b)
    have s1 : n * (n - 2) * (K * K) * (qb * qb) * (1 * 1) = n * (n - 2) * (K * K) * (qb * qb) := by simp
    have s2 : 4 * n * K * S * qb * b * 1 * 1 = 4 * S * (n * K) * qb * b := by ac_rfl
    have s3 : 4 * (S * S) * b * (b - qb) * (1 * 1) = 4 * (S * S) * (b * b) - 4 * S * S * qb * b := by
      have : 4 * (S * S) * b * (b - qb) * (1 * 1) = 4 * (S * S) * b * (b - qb) := by simp
      rw [this, Int.mul_sub]
      have e1 : 4 * (S * S) * b * b = 4 * (S * S) * (b * b) := by ac_rfl
      have e2 : 4 * (S * S) * b * qb = 4 * S * S * qb * b := by ac_rfl
      rw [e1, e2]
    have s4 : 4 * S * (n * K - S) * qb * b = 4 * S * (n * K) * qb * b - 4 * S * S * qb * b := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    rw [s1, s2, s3, s4]
    omega
  rw [hM1, h1]
  have hDqb : (n * (n - 2) * (K * K) - (n * K - S) * (n * K - S)) * (qb * qb)
      = D_gam n qg g * (qb * qb) :=
    congrArg (· * (qb * qb)) hD
  rw [Int.sub_mul] at hDqb
  omega

/--
Universal gamma-Poisson Regime III Positivity Theorem:
Whenever D_gam(n, qg, g) >= 0 (i.e. gamma <= gamma_conv(n) for gamma >= 1),
M_gam(n, qg, g, qb, b, P, H) >= 0 for ALL 0 <= H <= P and ALL 0 < b < qb.
-/
theorem gamma_regime_III_nonneg
    (n qg g qb b P H : Int)
    (hn : 3 ≤ n) (hqg : 0 < qg) (hg_hi : g < (n - 1) * qg) (hg_lo : 0 < g)
    (hqb : 0 < qb) (hb_lo : 0 < b) (hb_hi : b < qb)
    (hD : 0 ≤ D_gam n qg g)
    (hP : 0 < P) (hH0 : 0 ≤ H) (hHP : H ≤ P) :
    0 ≤ M_gam n qg g qb b P H := by
  let K := (n - 1) * qg - g
  let S := (n - 1) * qg + g
  let A := n * (n - 2) * (K * K) * (qb * qb)
  let B := 4 * n * K * S * qb * b
  let C := 4 * (S * S) * b * (b - qb)
  have hM : M_gam n qg g qb b P H = A * (P * P) + B * P * H + C * (H * H) := rfl
  rw [hM, quadratic_bernstein_identity A B C P H]
  have hn2 : 0 < n - 2 := by omega
  have hn0 : 0 < n := by omega
  have hK : 0 < K := by omega
  have hS : 0 < S := by
    have : 0 < (n - 1) * qg := Int.mul_pos (by omega) hqg
    omega
  have hA : 0 ≤ A :=
    Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hn0 hn2) (Int.mul_pos hK hK)) (Int.mul_pos hqb hqb))
  have hABC_eq : A + B + C = M_gam n qg g qb b 1 1 := by
    unfold M_gam; dsimp only [K, S, A, B, C]; simp
  have hABC : 0 ≤ A + B + C := by
    rw [hABC_eq, gamma_endpoint_square_identity]
    have s1 := sq_nonneg (2 * S * b + (n * K - S) * qb)
    have s2 : 0 ≤ D_gam n qg g * (qb * qb) := Int.mul_nonneg hD (sq_nonneg qb)
    dsimp only [K, S] at s1 ⊢
    omega
  have hnegC : 0 ≤ -C := by
    have hqb_b : 0 < qb - b := by omega
    have hneg : -C = 4 * (S * S) * b * (qb - b) := by
      dsimp only [C]
      rw [← Int.mul_neg]
      have : -(b - qb) = qb - b := by omega
      rw [this]
    rw [hneg]
    exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos
      (by omega : (0 : Int) < 4) (Int.mul_pos hS hS)) hb_lo) hqb_b)
  have hPmH : 0 ≤ P - H := by omega
  have t1 : 0 ≤ A * (P - H) * P := Int.mul_nonneg (Int.mul_nonneg hA hPmH) (Int.le_of_lt hP)
  have t2 : 0 ≤ (A + B + C) * H * P := Int.mul_nonneg (Int.mul_nonneg hABC hH0) (Int.le_of_lt hP)
  have t3 : 0 ≤ (-C) * H * (P - H) := Int.mul_nonneg (Int.mul_nonneg hnegC hH0) hPmH
  omega

/--
Universal gamma-Poisson Regime I Positivity Theorem:
For all n >= 3, 0 < gamma < n - 1, beta >= 1, P > 0, H >= 0, M_gam > 0 strictly.
-/
theorem gamma_regime_I_pos
    (n qg g qb b P H : Int)
    (hn : 3 ≤ n) (hqg : 0 < qg) (hg_lo : 0 < g) (hg_hi : g < (n - 1) * qg)
    (hqb : 0 < qb) (hb : qb ≤ b) (hP : 0 < P) (hH : 0 ≤ H) :
    0 < M_gam n qg g qb b P H := by
  unfold M_gam
  let K := (n - 1) * qg - g
  let S := (n - 1) * qg + g
  have hn0 : 0 < n := by omega
  have hn2 : 0 < n - 2 := by omega
  have hK : 0 < K := by omega
  have hS : 0 < S := by
    have : 0 < (n - 1) * qg := Int.mul_pos (by omega) hqg
    omega
  have hb0 : 0 < b := by omega
  have hbq : 0 ≤ b - qb := by omega
  have t1 : 0 < n * (n - 2) * (K * K) * (qb * qb) * (P * P) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hn0 hn2) (Int.mul_pos hK hK))
      (Int.mul_pos hqb hqb)) (Int.mul_pos hP hP)
  have t2 : 0 ≤ 4 * n * K * S * qb * b * P * H := by
    have c2 : 0 < 4 * n * K * S * qb * b * P :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
        (Int.mul_pos (by omega : (0 : Int) < 4) hn0) hK) hS) hqb) hb0) hP
    exact Int.mul_nonneg (Int.le_of_lt c2) hH
  have t3 : 0 ≤ 4 * (S * S) * b * (b - qb) * (H * H) := by
    have c3 : 0 ≤ 4 * (S * S) * b * (b - qb) :=
      Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos
        (by omega : (0 : Int) < 4) (Int.mul_pos hS hS)) hb0)) hbq
    exact Int.mul_nonneg c3 (sq_nonneg H)
  dsimp only [K, S] at t1 t2 t3 ⊢
  omega

/--
Exact completing-the-square identity for Regime II of general gamma-Poisson:
  A * M_gam = (A*P + 2*n*K*S*qb*b*H)^2 + 4*n*(K*S*qb)^2 * (-b) * (2*b + (n-2)*qb) * H^2,
showing that the discriminant condition -lambda <= beta <= 0 is INDEPENDENT of gamma!
-/
theorem gamma_regime_II_identity (n qg g qb b P H : Int) :
    let K := (n - 1) * qg - g
    let S := (n - 1) * qg + g
    let A := n * (n - 2) * (K * K) * (qb * qb)
    let U := A * P + 2 * n * K * S * qb * b * H
    A * M_gam n qg g qb b P H
    = U * U + 4 * n * (K * K) * (S * S) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := by
  intro K S A U
  have hU : U * U = (A * P) * (A * P) + 2 * (A * P) * (2 * n * K * S * qb * b * H)
                    + (2 * n * K * S * qb * b * H) * (2 * n * K * S * qb * b * H) :=
    sq_add_expand _ _
  have p1 : A * (A * (P * P)) = (A * P) * (A * P) := by ac_rfl
  have p2 : A * (4 * n * K * S * qb * b * P * H)
            = 2 * (A * P) * (2 * n * K * S * qb * b * H) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]; ac_rfl
  have p3 : A * (4 * (S * S) * b * (b - qb) * (H * H))
            = (2 * n * K * S * qb * b * H) * (2 * n * K * S * qb * b * H)
              + 4 * n * (K * K) * (S * S) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H) := by
    let Q := 4 * n * (K * K) * (S * S) * (qb * qb) * b * (H * H)
    have lhs_q : A * (4 * (S * S) * b * (b - qb) * (H * H)) = Q * ((n - 2) * (b - qb)) := by
      dsimp only [A, Q]; ac_rfl
    have sq_q : (2 * n * K * S * qb * b * H) * (2 * n * K * S * qb * b * H) = Q * (n * b) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      dsimp only [Q]; rw [h4]; ac_rfl
    have rem_q : 4 * n * (K * K) * (S * S) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H)
                 = Q * (-(2 * b + (n - 2) * qb)) := by
      dsimp only [Q]
      have hneg1 : 4 * n * (K * K) * (S * S) * (qb * qb) * (-b)
                   = -(4 * n * (K * K) * (S * S) * (qb * qb) * b) := by rw [Int.mul_neg]
      rw [hneg1, Int.neg_mul, Int.neg_mul]
      have hord : 4 * n * (K * K) * (S * S) * (qb * qb) * b * (2 * b + (n - 2) * qb) * (H * H)
                  = 4 * n * (K * K) * (S * S) * (qb * qb) * b * (H * H) * (2 * b + (n - 2) * qb) := by ac_rfl
      rw [hord, Int.mul_neg]
    have inner : (n - 2) * (b - qb) = n * b + (-(2 * b + (n - 2) * qb)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]; omega
    rw [lhs_q, sq_q, rem_q, ← Int.mul_add, inner]
  have expandL : A * (A * (P * P) + 4 * n * K * S * qb * b * P * H + 4 * (S * S) * b * (b - qb) * (H * H))
      = A * (A * (P * P)) + A * (4 * n * K * S * qb * b * P * H) + A * (4 * (S * S) * b * (b - qb) * (H * H)) := by
    rw [Int.mul_add, Int.mul_add]
  change A * (A * (P * P) + 4 * n * K * S * qb * b * P * H + 4 * (S * S) * b * (b - qb) * (H * H))
    = U * U + 4 * n * (K * K) * (S * S) * (qb * qb) * (-b) * (2 * b + (n - 2) * qb) * (H * H)
  rw [expandL, p1, p2, p3, hU]
  omega

/--
Universal gamma-Poisson Regime III Positivity Theorem (strict on H < P):
Whenever D_gam(n, qg, g) >= 0 (i.e. gamma <= gamma_conv(n) for gamma >= 1),
M_gam(n, qg, g, qb, b, P, H) >= 0 for ALL 0 <= H <= P and ALL 0 < b < qb,
and STRICTLY positive whenever H < P!
-/
theorem gamma_regime_III_pos_interior
    (n qg g qb b P H : Int)
    (hn : 3 ≤ n) (hqg : 0 < qg) (hg_hi : g < (n - 1) * qg) (hg_lo : 0 < g)
    (hqb : 0 < qb) (hb_lo : 0 < b) (hb_hi : b < qb)
    (hD : 0 ≤ D_gam n qg g)
    (hP : 0 < P) (hH0 : 0 ≤ H) (hHP : H < P) :
    0 < M_gam n qg g qb b P H := by
  let K := (n - 1) * qg - g
  let S := (n - 1) * qg + g
  let A := n * (n - 2) * (K * K) * (qb * qb)
  let B := 4 * n * K * S * qb * b
  let C := 4 * (S * S) * b * (b - qb)
  have hM : M_gam n qg g qb b P H = A * (P * P) + B * P * H + C * (H * H) := rfl
  rw [hM, quadratic_bernstein_identity A B C P H]
  have hn2 : 0 < n - 2 := by omega
  have hn0 : 0 < n := by omega
  have hK : 0 < K := by omega
  have hS : 0 < S := by
    have : 0 < (n - 1) * qg := Int.mul_pos (by omega) hqg
    omega
  have hA : 0 < A :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hn0 hn2) (Int.mul_pos hK hK)) (Int.mul_pos hqb hqb)
  have hABC_eq : A + B + C = M_gam n qg g qb b 1 1 := by
    unfold M_gam; dsimp only [K, S, A, B, C]; simp
  have hABC : 0 ≤ A + B + C := by
    rw [hABC_eq, gamma_endpoint_square_identity]
    have s1 := sq_nonneg (2 * S * b + (n * K - S) * qb)
    have s2 : 0 ≤ D_gam n qg g * (qb * qb) := Int.mul_nonneg hD (sq_nonneg qb)
    dsimp only [K, S] at s1 ⊢
    omega
  have hnegC : 0 ≤ -C := by
    have hqb_b : 0 < qb - b := by omega
    have hneg : -C = 4 * (S * S) * b * (qb - b) := by
      dsimp only [C]
      rw [← Int.mul_neg]
      have : -(b - qb) = qb - b := by omega
      rw [this]
    rw [hneg]
    exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos
      (by omega : (0 : Int) < 4) (Int.mul_pos hS hS)) hb_lo) hqb_b)
  have hPmH : 0 < P - H := by omega
  have t1 : 0 < A * (P - H) * P := Int.mul_pos (Int.mul_pos hA hPmH) hP
  have t2 : 0 ≤ (A + B + C) * H * P := Int.mul_nonneg (Int.mul_nonneg hABC hH0) (Int.le_of_lt hP)
  have t3 : 0 ≤ (-C) * H * (P - H) := Int.mul_nonneg (Int.mul_nonneg hnegC hH0) (Int.le_of_lt hPmH)
  omega

-- ============================================================================
-- 5. Exact Gegenbauer-Rodrigues Pochhammer Cancellations (Terms 2 and 3)
-- ============================================================================

theorem rodrigues_term2_cancellation (k L : Int) :
    (4 * L * (k * (k + L)) * (L + 1)) * L
    = 4 * ((k * (k + L)) * (L * (L + 1)) * L) := by
  ac_rfl

theorem rodrigues_term3_cancellation (k L : Int) :
    (4 * (L * (L + 2)) * (k * (k - 1) * (k + L) * (k + L + 1)) * ((L + 1) * (L + 3)))
    = 4 * ((k * (k - 1) * (k + L) * (k + L + 1)) * (L * (L + 2) * (L + 1) * (L + 3))) := by
  ac_rfl

-- ============================================================================
-- 6. Dimension n = 2 Barrier Witness
-- ============================================================================

theorem dimension_two_barrier (qb b : Int) (hb0 : 0 < b) (hb1 : b < qb) :
    (2 - 3 : Int) < 0 ∧ b * (b - qb) < 0 := by
  constructor
  · omega
  · have h : 0 < qb - b := by omega
    have p : 0 < b * (qb - b) := Int.mul_pos hb0 h
    have e : b * (b - qb) = -(b * (qb - b)) := by
      have : b - qb = -(qb - b) := by omega
      rw [this, Int.mul_neg]
    rw [e]; omega

end KhavinsonLp
