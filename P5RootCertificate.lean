import Mathlib

namespace P5RootCertificate

def P (x : Real) : Real :=
  65536*x^6 + 8192*x^5 + 256*x^4
  - 10240*x^3 + 352*x^2 - 672*x + 425

def D (x : Real) : Real :=
  393216*x^5 + 40960*x^4 + 1024*x^3
  - 30720*x^2 + 704*x - 672

theorem derivative_expression_negative
    (x : Real)
    (hx0 : 0 <= x)
    (hx1 : x <= 1/3) :
    D x < 0 := by
  have h2 : 0 <= x^2 := sq_nonneg x
  have h3 : x^3 <= x^2 / 3 := by
    nlinarith [mul_nonneg h2
      (show 0 <= 1/3-x by linarith)]
  have h4 : x^4 <= x^2 / 9 := by
    have h := mul_le_mul_of_nonneg_right h3 hx0
    nlinarith
  have h5 : x^5 <= x^2 / 27 := by
    have h := mul_le_mul_of_nonneg_right h4 hx0
    nlinarith
  unfold D
  nlinarith

/-- Exact divided-difference certificate. -/
theorem polynomial_strict_decrease
    (x y : Real)
    (hx : 0 <= x)
    (hxy : x < y)
    (hy : y <= 1/3) :
    P y < P x := by
  have hy0 : 0 <= y := by linarith
  have hx1 : x <= 1/3 := by linarith

  let s : Real := y^2 + y*x + x^2

  have hs : 0 <= s := by
    dsimp [s]
    positivity

  have h4 :
      y^3 + y^2*x + y*x^2 + x^3 <=
        (4/9 : Real) * s := by
    have h1 := mul_nonneg (sq_nonneg y)
      (show 0 <= 1/3-y by linarith)
    have h2 := mul_nonneg (mul_nonneg hy0 hx)
      (show 0 <= 1/3-y by linarith)
    have h3 := mul_nonneg (sq_nonneg x)
      (show 0 <= 1/3-y by linarith)
    have h4 := mul_nonneg (sq_nonneg x)
      (show 0 <= 1/3-x by linarith)
    have h5 := mul_nonneg hy0 (sq_nonneg (y-x))
    dsimp [s]
    nlinarith

  have h5 :
      y^4 + y^3*x + y^2*x^2 + y*x^3 + x^4
        <= (5/27 : Real) * s := by
    have h1 : y^2 <= 1/9 := by
      nlinarith [mul_nonneg hy0
        (show 0 <= 1/3-y by linarith)]
    have h2 : x^2 <= 1/9 := by
      nlinarith [mul_nonneg hx
        (show 0 <= 1/3-x by linarith)]
    have h3 : y*x <= 1/9 := by
      nlinarith [mul_nonneg hx
        (show 0 <= 1/3-y by linarith)]
    have h4 := mul_nonneg (sq_nonneg y)
      (show 0 <= 1/9-y^2 by linarith)
    have h5 := mul_nonneg (mul_nonneg hy0 hx)
      (show 0 <= 1/9-y^2 by linarith)
    have h6 := mul_nonneg (sq_nonneg x)
      (show 0 <= 1/9-y^2 by linarith)
    have h7 := mul_nonneg (mul_nonneg hy0 hx)
      (show 0 <= 1/9-x^2 by linarith)
    have h8 := mul_nonneg (sq_nonneg x)
      (show 0 <= 1/9-x^2 by linarith)
    have h9 := sq_nonneg (y-x)
    have h10 := mul_nonneg hy0 hx
    dsimp [s]
    nlinarith

  have h6 :
      y^5 + y^4*x + y^3*x^2 +
        y^2*x^3 + y*x^4 + x^5
        <= (2/27 : Real) * s := by
    have hy3 : y^3 <= 1/27 := by
      have h := mul_le_mul_of_nonneg_right
        (show y <= (1/3 : Real) by linarith)
        (sq_nonneg y)
      have h2 : y^2 <= 1/9 := by
        nlinarith [mul_nonneg hy0
          (show 0 <= 1/3-y by linarith)]
      nlinarith
    have hx3 : x^3 <= 1/27 := by
      have h := mul_le_mul_of_nonneg_right
        (show x <= (1/3 : Real) by linarith)
        (sq_nonneg x)
      have h2 : x^2 <= 1/9 := by
        nlinarith [mul_nonneg hx
          (show 0 <= 1/3-x by linarith)]
      nlinarith
    have h1 := mul_nonneg hs
      (show 0 <= 2/27-y^3-x^3 by linarith)
    dsimp [s] at *
    nlinarith

  let q : Real :=
    65536 * (y^5 + y^4*x + y^3*x^2 +
      y^2*x^3 + y*x^4 + x^5)
    + 8192 * (y^4 + y^3*x + y^2*x^2 +
      y*x^3 + x^4)
    + 256 * (y^3 + y^2*x + y*x^2 + x^3)
    - 10240 * s + 352 * (y+x) - 672

  have hq : q < 0 := by
    dsimp [q]
    nlinarith only [h4, h5, h6, hs, hx1, hy]

  have hid : P y - P x = (y-x)*q := by
    dsimp [P, q, s]
    ring

  have hneg := mul_neg_of_pos_of_neg
    (show 0 < y-x by linarith) hq

  linarith

theorem smallest_positive_root
    (r : Real)
    (_hr0 : 0 < r)
    (hr1 : r <= 1/3)
    (hr : P r = 0) :
    forall z : Real, 0 < z -> P z = 0 -> r <= z := by
  intro z hz hzroot
  by_contra hn
  have hzr : z < r := lt_of_not_ge hn
  have h := polynomial_strict_decrease
    z r (le_of_lt hz) hzr hr1
  rw [hr, hzroot] at h
  exact (lt_irrefl 0) h

#print axioms derivative_expression_negative
#print axioms polynomial_strict_decrease
#print axioms smallest_positive_root

end P5RootCertificate
