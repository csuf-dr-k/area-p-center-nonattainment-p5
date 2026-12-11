import Mathlib
import P5RootCertificate

/-!
# Unit-square p-center, p = 5: arithmetic, finite escape, and 13-triangle geometry

Paste this entire file into a NEW Lean 4 + Mathlib editor file.
Mathlib is required: this step uses real numbers, continuous functions and
nonlinear ordered-field arithmetic.

Verification levels (intentionally separate):
  * FULLY PROVED HERE: integer arithmetic, exact algebraic parameters,
    13-triangle coverage, strict finite-demand improvement, and feasible centers.
  * PROVED FROM AN EXPLICIT PUBLISHED-RESULT AXIOM: identification of this
    radius with the five-center area optimum, and final nonattainment.

No intentional `sorry` or `native_decide`. The final section introduces one
EXPLICIT EXTERNAL AXIOM representing the published Heppes--Melissen (1997)
five-circle global-optimality result. See the citation and scope there.
Run the axiom audit at the end. Steps 1--9 passed the user's previous audit.
This newly appended published-result section requires interactive compilation.
NOTE ABOUT COMPUTABILITY:
  * The four real-geometry constructors below are declared `noncomputable`.
    They use exact real division or equality, neither of which is executable.
  * The three `#eval` checks evaluate only integer/Boolean certificates.
  * `#print axioms` may list `propext`, `Classical.choice`, and `Quot.sound`;
    these are standard Lean foundational axioms, not `sorry` admissions.

The early conditional theorems are discharged by the exact geometric
certificates proved in this file. The final nonattainment theorem depends
on one explicitly identified, externally cited global-optimality axiom.
Part V adds a 13-triangle square partition and proves that its vertex
certificate implies completeness of the critical contact set.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace PcenterP5

-- Part I. Existing exact integer certificate, retained for continuity.

def scale : Int := 1000000000000

def rLo : Int := 326160584003
def rHi : Int := 326160584004

def aLo : Int := 148247326390
def aHi : Int := 148247326430

def bLo : Int := 290522730210
def bHi : Int := 290522730215

def p5PolynomialScaled (x : Int) : Int :=
  65536 * x^6 + 8192 * x^5 * scale + 256 * x^4 * scale^2
    - 10240 * x^3 * scale^3 + 352 * x^2 * scale^4
    - 672 * x * scale^5 + 425 * scale^6

def rootBracketOK : Bool :=
  decide (p5PolynomialScaled rLo > 0) &&
  decide (p5PolynomialScaled rHi < 0)

def parametersBracketOK : Bool :=
  decide (bLo > 0) &&
  decide (bHi < 500000000000) &&
  decide (aLo > 0) &&
  decide (aHi < 500000000000) &&
  decide (250000000000^2 + (500000000000 - bLo)^2 > rHi^2) &&
  decide (250000000000^2 + (500000000000 - bHi)^2 < rLo^2) &&
  decide (aLo^2 + bHi^2 < rLo^2) &&
  decide (aHi^2 + bLo^2 > rHi^2)

abbrev IntegerPoint := Int × Int

def facility (a b r : Int) : Nat → IntegerPoint
  | 0 => (250000000000, 500000000000 + b)
  | 1 => (750000000000, 500000000000 + b)
  | 2 => (a, b)
  | 3 => (500000000000, 2*b - r)
  | 4 => (scale - a, b)
  | _ => (0, 0)

def contact (a b : Int) : Nat → IntegerPoint
  | 0 => (0, 0)
  | 1 => (scale, 0)
  | 2 => (0, scale)
  | 3 => (scale, scale)
  | 4 => (0, 2*b)
  | 5 => (scale, 2*b)
  | 6 => (500000000000, scale)
  | 7 => (500000000000, 2*b)
  | 8 => (2*a, 0)
  | 9 => (scale - 2*a, 0)
  | _ => (0, 0)

def assignedFacility : Nat → Nat
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 4
  | 6 => 1
  | 7 => 3
  | 8 => 2
  | 9 => 3
  | _ => 0

def direction : Nat → IntegerPoint
  | 0 => (-1000, -648)
  | 1 => (-381, 1000)
  | 2 => (-1000, -1000)
  | 3 => (1000, 350)
  | 4 => (1000, -117)
  | _ => (0, 0)

def slope (a b r : Int) (k : Nat) : Int :=
  let f := facility a b r (assignedFacility k)
  let v := contact a b k
  let d := direction (assignedFacility k)
  (f.1 - v.1)*d.1 + (f.2 - v.2)*d.2

def parameterCorners : List (Int × Int × Int) :=
  [(aLo,bLo,rLo), (aLo,bLo,rHi),
   (aLo,bHi,rLo), (aLo,bHi,rHi),
   (aHi,bLo,rLo), (aHi,bLo,rHi),
   (aHi,bHi,rLo), (aHi,bHi,rHi)]

def directionsCornersOK : Bool :=
  parameterCorners.all fun (a,b,r) =>
    (List.range 10).all fun k => decide (slope a b r k < 0)

#eval rootBracketOK
#eval parametersBracketOK
#eval directionsCornersOK

theorem rootBracket_verified : rootBracketOK = true := by decide
theorem parametersBracket_verified : parametersBracketOK = true := by decide
theorem directionsCorners_verified : directionsCornersOK = true := by decide

theorem every_integer_sample_has_strict_descent
    (a b r : Int)
    (haL : aLo ≤ a) (haH : a ≤ aHi)
    (hbL : bLo ≤ b) (hbH : b ≤ bHi)
    (hrL : rLo ≤ r) (hrH : r ≤ rHi)
    (k : Nat) (hk : k < 10) :
    slope a b r k < 0 := by
  have hk_cases :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by
    omega
  rcases hk_cases with h | h | h | h | h | h | h | h | h | h <;>
    subst k <;>
    simp [slope, facility, contact, assignedFacility, direction,
          scale, aLo, aHi, bLo, bHi, rLo, rHi] at * <;>
    omega

-- Part II. Geometry-independent theorem over the REALS.
-- This part is what makes the escape argument work for every FINITE set,
-- irrespective of the coordinates of its demand points.

abbrev RealPoint := ℝ × ℝ

/-- Squared Euclidean distance between two planar points. -/
def sqDist (x y : RealPoint) : ℝ :=
  (x.1 - y.1)^2 + (x.2 - y.2)^2

/-- Dot product (f-x)·d, equal to one-half of the distance derivative. -/
def dotSlope (x f d : RealPoint) : ℝ :=
  (f.1 - x.1)*d.1 + (f.2 - x.2)*d.2

/-- Squared length of a displacement vector. -/
def stepSq (d : RealPoint) : ℝ := d.1^2 + d.2^2

/-- Five facilities moved along fixed vectors by a common scalar t. -/
def moveCenters (F D : Fin 5 → RealPoint) (t : ℝ) (i : Fin 5) : RealPoint :=
  ((F i).1 + t*(D i).1, (F i).2 + t*(D i).2)

/-- Exact quadratic expansion, with no approximation or differentiation. -/
theorem sqDist_move (F D : Fin 5 → RealPoint)
    (x : RealPoint) (i : Fin 5) (t : ℝ) :
    sqDist x (moveCenters F D t i) =
      sqDist x (F i) + 2*t*dotSlope x (F i) (D i) +
        t^2*stepSq (D i) := by
  dsimp [sqDist, moveCenters, dotSlope, stepSq]
  ring

theorem stepSq_nonneg (d : RealPoint) : 0 ≤ stepSq d := by
  dsimp [stepSq]
  positivity

/-- A continuous function that starts strictly below a bound stays below it
for every sufficiently small positive step. -/
theorem strict_near_zero (f : ℝ → ℝ) (B : ℝ)
    (hf : ContinuousAt f 0) (h0 : f 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → f t < B := by
  let ε : ℝ := B - f 0
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hf) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t ht htd
  have hdist : dist t (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_pos ht] using htd
  have hd : dist (f t) (f 0) < ε := hclose hdist
  have hdiff : f t - f 0 < ε := by
    have habs : |f t - f 0| < ε := by
      simpa [Real.dist_eq] using hd
    exact (abs_lt.mp habs).2
  dsimp [ε] at hdiff
  linarith

/-- A negative linear term beats a nonnegative quadratic term near zero. -/
theorem negative_linear_dominates_quadratic (b c : ℝ)
    (hb : b < 0) (hc : 0 ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → b*t + c*t^2 < 0 := by
  have hcp : 0 < c + 1 := by linarith
  let δ : ℝ := min 1 ((-b)/(c+1))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (div_pos (by linarith) hcp)
  refine ⟨δ, hδ, ?_⟩
  intro t ht htd
  have ht1 : t < 1 := lt_of_lt_of_le htd (min_le_left _ _)
  have ht2 : t < (-b)/(c+1) := lt_of_lt_of_le htd (min_le_right _ _)
  have hct : t*(c+1) < -b := (lt_div_iff₀ hcp).mp ht2
  have hsq : t*t ≤ t := by
    have hp : 0 ≤ t*(1-t) := mul_nonneg (le_of_lt ht) (by linarith)
    nlinarith
  have hcstep : c*(t*t) ≤ c*t := mul_le_mul_of_nonneg_left hsq hc
  have hneg : b + c*t < 0 := by nlinarith
  have hproduct : t*(b+c*t) < 0 := mul_neg_of_pos_of_neg ht hneg
  nlinarith [hcstep, hproduct]

/-- An active contact with a strictly negative slope becomes strictly covered
at a sufficiently small positive time. -/
theorem critical_contact_escapes (F D : Fin 5 → RealPoint)
    (x : RealPoint) (i : Fin 5) (R : ℝ)
    (hon : sqDist x (F i) = R^2)
    (hslope : dotSlope x (F i) (D i) < 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
        sqDist x (moveCenters F D t i) < R^2 := by
  obtain ⟨δ, hδ, hsmall⟩ := negative_linear_dominates_quadratic
    (2*dotSlope x (F i) (D i)) (stepSq (D i))
    (by linarith) (stepSq_nonneg (D i))
  refine ⟨δ, hδ, ?_⟩
  intro t ht htd
  have hneg := hsmall t ht htd
  rw [sqDist_move, hon]
  nlinarith [hneg]

/-- A point initially strictly covered remains so after a small perturbation. -/
theorem noncritical_point_stays_covered (F D : Fin 5 → RealPoint)
    (x : RealPoint) (i : Fin 5) (R : ℝ)
    (hstrict : sqDist x (F i) < R^2) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
        sqDist x (moveCenters F D t i) < R^2 := by
  have hcont : ContinuousAt
      (fun t : ℝ => sqDist x (moveCenters F D t i)) 0 := by
    unfold sqDist moveCenters
    fun_prop
  have h0 : sqDist x (moveCenters F D 0 i) < R^2 := by
    simpa [moveCenters] using hstrict
  exact strict_near_zero _ _ hcont h0

/-- One small positive step works simultaneously for every member of a
finite set. This lemma does not assume anything about the type of points. -/
theorem uniform_step_for_finite_set {X : Type*} (P : X → ℝ → Prop) :
    ∀ (S : Finset X),
      (∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → P x t) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ x ∈ S, P x t := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨1, by norm_num, ?_⟩
      intro t ht htd x hx
      simp at hx
  | @insert x s hx ih =>
      intro hlocal
      obtain ⟨dx, hdx, hxgood⟩ := hlocal x (by simp)
      obtain ⟨ds, hds, hsgood⟩ := ih (by
        intro y hy
        exact hlocal y (Finset.mem_insert_of_mem hy))
      refine ⟨min dx ds, lt_min hdx hds, ?_⟩
      intro t ht htd y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y
        exact hxgood t ht (lt_of_lt_of_le htd (min_le_left _ _))
      · exact hsgood t ht (lt_of_lt_of_le htd (min_le_right _ _)) y h

/-- GENERAL FINITE-ESCAPE THEOREM (proved, without geometry-specific axioms).
If each listed contact has a nearest facility at squared radius R² with a
strictly negative slope, and every demand point outside the contact set
is initially strictly covered, then all finitely many demands can be
simultaneously covered strictly below R² after one common positive step.

NOTE: this proves the perturbation argument, not the geometric hypotheses.
-/
theorem finite_demand_escape
    (F D : Fin 5 → RealPoint) (C V : Finset RealPoint) (R : ℝ)
    (hcontacts : ∀ x ∈ C, ∃ i : Fin 5,
      sqDist x (F i) = R^2 ∧ dotSlope x (F i) (D i) < 0)
    (hrest : ∀ x ∈ V, x ∉ C →
      ∃ i : Fin 5, sqDist x (F i) < R^2) :
    ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ V, ∃ i : Fin 5,
        sqDist x (moveCenters F D t i) < R^2 := by
  let P : RealPoint → ℝ → Prop := fun x t =>
    ∃ i : Fin 5, sqDist x (moveCenters F D t i) < R^2
  have hlocal : ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → P x t := by
    intro x hx
    by_cases hxc : x ∈ C
    · obtain ⟨i, hon, hslope⟩ := hcontacts x hxc
      obtain ⟨δ, hδ, he⟩ := critical_contact_escapes F D x i R hon hslope
      exact ⟨δ, hδ, fun t ht htd => ⟨i, he t ht htd⟩⟩
    · obtain ⟨i, hstrict⟩ := hrest x hx hxc
      obtain ⟨δ, hδ, he⟩ :=
        noncritical_point_stays_covered F D x i R hstrict
      exact ⟨δ, hδ, fun t ht htd => ⟨i, he t ht htd⟩⟩
  obtain ⟨δ, hδ, hall⟩ := uniform_step_for_finite_set P V hlocal
  refine ⟨δ / 2, by linarith, ?_⟩
  intro x hx
  exact hall (δ/2) (by linarith) (by linarith) x hx

-- Part III. Geometry interface for the particular p=5 covering.
-- These are DEFINITIONS ONLY. The remaining hypotheses must be proved,
-- not assumed silently.

noncomputable def realFiveCenters (a b R : ℝ) (i : Fin 5) : RealPoint :=
  match i.val with
  | 0 => (1/4, 1/2+b)
  | 1 => (3/4, 1/2+b)
  | 2 => (a, b)
  | 3 => (1/2, 2*b-R)
  | 4 => (1-a, b)
  | _ => (0, 0)

noncomputable def realFiveDirections (i : Fin 5) : RealPoint :=
  match i.val with
  | 0 => (-1, -(648/1000))
  | 1 => (-(381/1000), 1)
  | 2 => (-1, -1)
  | 3 => (1, 350/1000)
  | 4 => (1, -(117/1000))
  | _ => (0, 0)

noncomputable def realTenContacts (a b : ℝ) (k : Fin 10) : RealPoint :=
  match k.val with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)
  | 4 => (0, 2*b)
  | 5 => (1, 2*b)
  | 6 => (1/2, 1)
  | 7 => (1/2, 2*b)
  | 8 => (2*a, 0)
  | 9 => (1-2*a, 0)
  | _ => (0, 0)

def realContactAssignment (k : Fin 10) : Fin 5 :=
  match k.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 4
  | 6 => 1
  | 7 => 3
  | 8 => 2
  | 9 => 3
  | _ => 0

noncomputable def tenContactSet (a b : ℝ) : Finset RealPoint :=
  Finset.univ.image (realTenContacts a b)

def inUnitSquare (x : RealPoint) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

/-- A named, explicitly CONDITIONAL p=5 result. Once `hactive` and
`hcomplete` have been proved from the exact algebraic covering, this theorem
immediately gives the universal finite-demand nonattainment statement. -/
theorem p5_nonattainment_from_geometry
    (a b R : ℝ)
    (hactive : ∀ k : Fin 10,
      sqDist (realTenContacts a b k)
        (realFiveCenters a b R (realContactAssignment k)) = R^2 ∧
      dotSlope (realTenContacts a b k)
        (realFiveCenters a b R (realContactAssignment k))
        (realFiveDirections (realContactAssignment k)) < 0)
    (hcomplete : ∀ x : RealPoint,
      inUnitSquare x → x ∉ tenContactSet a b →
      ∃ i : Fin 5, sqDist x (realFiveCenters a b R i) < R^2)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  apply finite_demand_escape
    (realFiveCenters a b R) realFiveDirections
    (tenContactSet a b) V R
  · intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
    subst x
    exact ⟨realContactAssignment k, (hactive k).1, (hactive k).2⟩
  · intro x hx hxc
    exact hcomplete x (hV x hx) hxc


-- Part IV. Translate the contact slopes and circle equations to real arithmetic.
-- These theorems eliminate the numerical slope assumptions from the
-- remaining geometry interface. Decimal literals denote exact rationals.

def realParameterBox (a b R : ℝ) : Prop :=
  (0.148247326390 : ℝ) ≤ a ∧ a ≤ (0.148247326430 : ℝ) ∧
  (0.290522730210 : ℝ) ≤ b ∧ b ≤ (0.290522730215 : ℝ) ∧
  (0.326160584003 : ℝ) ≤ R ∧ R ≤ (0.326160584004 : ℝ)

/-- The three equations defining the published symmetric five-circle layout. -/
def fiveContactEquations (a b R : ℝ) : Prop :=
  a^2 + b^2 = R^2 ∧
  (1/4 : ℝ)^2 + (1/2-b)^2 = R^2 ∧
  (1/2-2*a)^2 + (2*b-R)^2 = R^2

/-- The squared distance of each listed contact from its assigned facility
is exactly R² when the three layout equations are satisfied. -/
theorem ten_contacts_are_at_radius (a b R : ℝ)
    (he : fiveContactEquations a b R) (k : Fin 10) :
    sqDist (realTenContacts a b k)
      (realFiveCenters a b R (realContactAssignment k)) = R^2 := by
  rcases he with ⟨h1, h2, h3⟩
  fin_cases k <;>
    norm_num [sqDist, realTenContacts, realFiveCenters,
      realContactAssignment] <;>
    nlinarith [h1, h2, h3]

/-- Real slopes are strictly negative throughout the specified rational
parameter box; no floating-point arithmetic is used. -/
theorem ten_contact_slopes_are_negative (a b R : ℝ)
    (hb : realParameterBox a b R) (k : Fin 10) :
    dotSlope (realTenContacts a b k)
      (realFiveCenters a b R (realContactAssignment k))
      (realFiveDirections (realContactAssignment k)) < 0 := by
  rcases hb with ⟨haL, haH, hbL, hbH, hrL, hrH⟩
  fin_cases k <;>
    norm_num [dotSlope, realTenContacts, realFiveCenters,
      realContactAssignment, realFiveDirections] <;>
    linarith

/-- After the real algebraic equations and bounds are established, only
Voronoi completeness remains in order to instantiate the finite-escape
argument for any finite demand set contained in the square. -/
theorem p5_nonattainment_if_voronoi_complete
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R)
    (hcomplete : ∀ x : RealPoint,
      inUnitSquare x → x ∉ tenContactSet a b →
      ∃ i : Fin 5, sqDist x (realFiveCenters a b R i) < R^2)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  exact p5_nonattainment_from_geometry a b R
    (fun k => ⟨ten_contacts_are_at_radius a b R he k,
      ten_contact_slopes_are_negative a b R hb k⟩)
    hcomplete V hV

-- These declarations are expected to elaborate if Mathlib is available.
#check rootBracket_verified
#check parametersBracket_verified
#check directionsCorners_verified
#check every_integer_sample_has_strict_descent
#check sqDist_move
#check strict_near_zero
#check negative_linear_dominates_quadratic
#check critical_contact_escapes
#check noncritical_point_stays_covered
#check uniform_step_for_finite_set
#check finite_demand_escape
#check p5_nonattainment_from_geometry
#check ten_contacts_are_at_radius
#check ten_contact_slopes_are_negative
#check p5_nonattainment_if_voronoi_complete

-- Confirm that no hidden sorry-admissions enter these theorems.
#print axioms finite_demand_escape
#print axioms p5_nonattainment_if_voronoi_complete

/-!
NEXT FORMALIZATION TASKS (not proved in this file):
  (1) Real-parameter certification for R, a and b, including root selection.
  (2) Establish the three real contact equations and the parameter box.
      The contact distances and real negative slopes are now proved
      conditionally from these explicit algebraic hypotheses.
  (3) Prove `hcomplete` by a rigorous square-clipped Voronoi decomposition.
  (4) If the facility domain is restricted to the square, prove that the
      perturbed centers remain in the square for sufficiently small t.
  (5) Identify R with the GLOBAL area-optimal radius (a published result),
      or provide an independent formal global optimality proof.

The general theorem can be reused for other values of p by replacing
`Fin 5` with `Fin p` in Part II.
-/


/-!
## Part V. A triangulation-based replacement for Voronoi completeness

The thirteen triangles below form a concrete partition of the unit square
when the parameters lie in `realParameterBox`.  This is a simpler geometric
certificate than a clipped Voronoi construction.  The two auxiliary vertices
are fixed rationals (7/20, 51/100) and (13/20, 51/100).

This part proves a GENERAL strict-disk lemma for every non-vertex point of a
triangle and uses it to reduce `hcomplete` to TWO explicit, separately named
geometric obligations:

 * `p5TrianglesCoverSquare` -- the 13 triangles cover [0,1]^2;
 * `p5TriangleVertexCertificate` -- every triangle vertex is in its assigned
   closed disk and, when not one of the 10 contacts, is strictly inside.

DO NOT treat these obligations as proved until the corresponding Lean
hypotheses have been discharged.  All theorems in this file remain explicitly
conditional at this stage.  No `sorry` or custom axioms are used.
-/

/-- A point at fraction `t` along the segment from `u` to `v`. -/
def mixPoint (t : ℝ) (u v : RealPoint) : RealPoint :=
  ((1-t)*u.1+t*v.1, (1-t)*u.2+t*v.2)

@[simp] theorem mixPoint_zero (u v : RealPoint) :
    mixPoint 0 u v = u := by
  apply Prod.ext <;> simp [mixPoint]

@[simp] theorem mixPoint_one (u v : RealPoint) :
    mixPoint 1 u v = v := by
  apply Prod.ext <;> simp [mixPoint]

theorem mixPoint_self (t : ℝ) (u : RealPoint) :
    mixPoint t u u = u := by
  apply Prod.ext <;> dsimp [mixPoint] <;> ring

/-- The exact Euclidean squared-distance variance identity. -/
theorem sqDist_mixPoint (u v f : RealPoint) (t : ℝ) :
    sqDist (mixPoint t u v) f =
      (1-t)*sqDist u f + t*sqDist v f - t*(1-t)*sqDist u v := by
  dsimp [sqDist, mixPoint]
  ring

theorem sqDist_nonneg (u v : RealPoint) : 0 ≤ sqDist u v := by
  dsimp [sqDist]
  positivity

theorem sqDist_zero_implies_eq (u v : RealPoint)
    (h : sqDist u v = 0) : u = v := by
  have hfirst : u.1 = v.1 := by
    dsimp [sqDist] at h
    nlinarith [sq_nonneg (u.1-v.1), sq_nonneg (u.2-v.2)]
  have hsecond : u.2 = v.2 := by
    dsimp [sqDist] at h
    nlinarith [sq_nonneg (u.1-v.1), sq_nonneg (u.2-v.2)]
  exact Prod.ext hfirst hsecond

theorem sqDist_pos_of_ne (u v : RealPoint) (hne : u ≠ v) :
    0 < sqDist u v := by
  rcases lt_or_eq_of_le (sqDist_nonneg u v) with hpos | hzero
  · exact hpos
  · exfalso
    exact hne (sqDist_zero_implies_eq u v hzero.symm)

/-- Every closed chord connecting two points in a disk stays in that disk. -/
theorem sqDist_mixPoint_le (u v f : RealPoint) (R t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : sqDist u f ≤ R^2) (hv : sqDist v f ≤ R^2) :
    sqDist (mixPoint t u v) f ≤ R^2 := by
  have h1t : 0 ≤ 1-t := by linarith
  have ha : 0 ≤ (1-t)*(R^2-sqDist u f) :=
    mul_nonneg h1t (by linarith)
  have hb : 0 ≤ t*(R^2-sqDist v f) :=
    mul_nonneg ht0 (by linarith)
  have hc : 0 ≤ (t*(1-t))*sqDist u v :=
    mul_nonneg (mul_nonneg ht0 h1t) (sqDist_nonneg u v)
  rw [sqDist_mixPoint]
  nlinarith [ha, hb, hc]

/-- A nontrivial chord between distinct disk points is STRICTLY inside. -/
theorem sqDist_mixPoint_lt (u v f : RealPoint) (R t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hne : u ≠ v)
    (hu : sqDist u f ≤ R^2) (hv : sqDist v f ≤ R^2) :
    sqDist (mixPoint t u v) f < R^2 := by
  have h1t : 0 < 1-t := by linarith
  have ha : 0 ≤ (1-t)*(R^2-sqDist u f) :=
    mul_nonneg (le_of_lt h1t) (by linarith)
  have hb : 0 ≤ t*(R^2-sqDist v f) :=
    mul_nonneg (le_of_lt ht0) (by linarith)
  have hc : 0 < (t*(1-t))*sqDist u v :=
    mul_pos (mul_pos ht0 h1t) (sqDist_pos_of_ne u v hne)
  rw [sqDist_mixPoint]
  nlinarith [ha, hb, hc]

/-- A closed triangle expressed via two successive segment interpolations. -/
def inTriangle (x u v w : RealPoint) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    x = mixPoint t (mixPoint s u v) w

/-- Except for its three vertices, every point in a triangle with all
three vertices in a disk is strictly within that disk. No noncollinearity
assumption is needed. -/
theorem inTriangle_strict_off_vertices
    (x u v w f : RealPoint) (R : ℝ)
    (hu : sqDist u f ≤ R^2)
    (hv : sqDist v f ≤ R^2)
    (hw : sqDist w f ≤ R^2)
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (htri : inTriangle x u v w) :
    sqDist x f < R^2 := by
  rcases htri with ⟨s,t,hs0,hs1,ht0,ht1,hx⟩
  have hbase : sqDist (mixPoint s u v) f ≤ R^2 :=
    sqDist_mixPoint_le u v f R s hs0 hs1 hu hv
  rcases lt_or_eq_of_le ht0 with htp | htz
  · rcases lt_or_eq_of_le ht1 with htl | hte
    · have hbw : mixPoint s u v ≠ w := by
        intro heq
        apply hxw
        calc
          x = mixPoint t (mixPoint s u v) w := hx
          _ = mixPoint t w w := by rw [heq]
          _ = w := mixPoint_self t w
      rw [hx]
      exact sqDist_mixPoint_lt (mixPoint s u v) w f R t
        htp htl hbw hbase hw
    · have hxw' : x = w := by
        simpa [hte, mixPoint_one] using hx
      exact (hxw hxw').elim
  · have hxbase : x = mixPoint s u v := by
      simpa [htz.symm, mixPoint_zero] using hx
    rcases lt_or_eq_of_le hs0 with hsp | hse
    · rcases lt_or_eq_of_le hs1 with hsl | hse1
      · have huv : u ≠ v := by
          intro heq
          apply hxv
          calc
            x = mixPoint s u v := hxbase
            _ = mixPoint s v v := by rw [heq]
            _ = v := mixPoint_self s v
        rw [hxbase]
        exact sqDist_mixPoint_lt u v f R s hsp hsl huv hu hv
      · have hxv' : x = v := by
          simpa [hse1, mixPoint_one] using hxbase
        exact (hxv hxv').elim
    · have hxu' : x = u := by
        simpa [hse.symm, mixPoint_zero] using hxbase
      exact (hxu hxu').elim

/-- The thirteen explicit triangles. `center` is the facility whose disk
contains the triangle, subject to the vertex inequalities. -/
structure P5Triangle where
  center : Fin 5
  v0 : RealPoint
  v1 : RealPoint
  v2 : RealPoint

/-- Fixed rational interior vertices; approximate coordinates are
(0.35,0.51) and (0.65,0.51), respectively. -/
noncomputable def p5InteriorLeft : RealPoint := (7/20, 51/100)
noncomputable def p5InteriorRight : RealPoint := (13/20, 51/100)

noncomputable def p5Triangle (a b : ℝ) (j : Fin 13) : P5Triangle :=
  let A : RealPoint := (0,0)
  let B : RealPoint := (2*a,0)
  let C : RealPoint := (1-2*a,0)
  let D : RealPoint := (1,0)
  let E : RealPoint := (0,2*b)
  let G : RealPoint := (1,2*b)
  let T : RealPoint := (1/2,2*b)
  let J : RealPoint := (1/2,1)
  let H : RealPoint := (0,1)
  let I : RealPoint := (1,1)
  let U : RealPoint := p5InteriorLeft
  let W : RealPoint := p5InteriorRight
  match j.val with
  | 0 => ⟨0,T,J,H⟩
  | 1 => ⟨0,T,H,E⟩
  | 2 => ⟨0,T,E,U⟩
  | 3 => ⟨1,G,I,J⟩
  | 4 => ⟨1,G,J,T⟩
  | 5 => ⟨1,G,T,W⟩
  | 6 => ⟨2,A,B,U⟩
  | 7 => ⟨2,A,U,E⟩
  | 8 => ⟨3,B,C,W⟩
  | 9 => ⟨3,B,W,T⟩
  | 10 => ⟨3,B,T,U⟩
  | 11 => ⟨4,C,D,G⟩
  | 12 => ⟨4,C,G,W⟩
  | _ => ⟨0,A,A,A⟩

/-- The first outstanding geometric obligation: an exact triangulation
of the unit square. -/
def p5TrianglesCoverSquare (a b : ℝ) : Prop :=
  ∀ x : RealPoint, inUnitSquare x →
    ∃ j : Fin 13,
      let T := p5Triangle a b j
      inTriangle x T.v0 T.v1 T.v2

/-- The second outstanding geometric obligation: vertex inequalities.
This entails only 13 * 3 finite, explicit squared-distance comparisons,
where the 10 boundary contacts have equality and the two rational auxiliary
vertices are strictly inside their assigned disks.

External rational-interval audit, not yet a Lean theorem:
  U=(7/20,51/100) is strictly inside disks 0, 2, 3;
  W=(13/20,51/100) is strictly inside disks 1, 3, 4.
  Using the parameter box in Part IV, all six squared-distance
  margins R^2 - dist^2 exceed 0.0175.
  The 13 signed triangle double-areas sum symbolically to 2,
  independently of a,b. All individual areas are positive in the
  parameter box. The remaining coverage proof must still establish
  a genuine partition (area equality alone is insufficient). -/
def p5TriangleVertexCertificate (a b R : ℝ) : Prop :=
  ∀ j : Fin 13,
    let T := p5Triangle a b j
    let f := realFiveCenters a b R T.center
    (sqDist T.v0 f ≤ R^2 ∧
      (T.v0 ∉ tenContactSet a b → sqDist T.v0 f < R^2)) ∧
    (sqDist T.v1 f ≤ R^2 ∧
      (T.v1 ∉ tenContactSet a b → sqDist T.v1 f < R^2)) ∧
    (sqDist T.v2 f ≤ R^2 ∧
      (T.v2 ∉ tenContactSet a b → sqDist T.v2 f < R^2))

/-- Triangle certificate implies the previously missing strict coverage
outside the ten contacts. This is proved without Voronoi geometry. -/
theorem p5_geometric_completeness_from_triangles
    (a b R : ℝ)
    (hcover : p5TrianglesCoverSquare a b)
    (hvertices : p5TriangleVertexCertificate a b R) :
    ∀ x : RealPoint, inUnitSquare x →
      x ∉ tenContactSet a b →
      ∃ i : Fin 5, sqDist x (realFiveCenters a b R i) < R^2 := by
  intro x hx hxc
  obtain ⟨j,hj⟩ := hcover x hx
  let T := p5Triangle a b j
  let f := realFiveCenters a b R T.center
  have hv := hvertices j
  change
    (sqDist T.v0 f ≤ R^2 ∧
        (T.v0 ∉ tenContactSet a b → sqDist T.v0 f < R^2)) ∧
      (sqDist T.v1 f ≤ R^2 ∧
        (T.v1 ∉ tenContactSet a b → sqDist T.v1 f < R^2)) ∧
      (sqDist T.v2 f ≤ R^2 ∧
        (T.v2 ∉ tenContactSet a b → sqDist T.v2 f < R^2)) at hv
  rcases hv with ⟨⟨hv0,hv0strict⟩,⟨hv1,hv1strict⟩,⟨hv2,hv2strict⟩⟩
  refine ⟨T.center, ?_⟩
  by_cases h0 : x = T.v0
  · rw [h0]
    exact hv0strict (by intro hh; apply hxc; simpa [h0] using hh)
  by_cases h1 : x = T.v1
  · rw [h1]
    exact hv1strict (by intro hh; apply hxc; simpa [h1] using hh)
  by_cases h2 : x = T.v2
  · rw [h2]
    exact hv2strict (by intro hh; apply hxc; simpa [h2] using hh)
  exact inTriangle_strict_off_vertices x T.v0 T.v1 T.v2 f R
    hv0 hv1 hv2 h0 h1 h2 hj

/-- Improved conditional p=5 theorem: Voronoi completeness is no longer
assumed. Its only geometric inputs are the 13-triangle partition and
39 explicit vertex inequalities, both displayed as named hypotheses. -/
theorem p5_nonattainment_if_triangular_certificate
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R)
    (hcover : p5TrianglesCoverSquare a b)
    (hvertices : p5TriangleVertexCertificate a b R)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  exact p5_nonattainment_if_voronoi_complete a b R he hb
    (p5_geometric_completeness_from_triangles a b R hcover hvertices)
    V hV

#check sqDist_mixPoint
#check sqDist_mixPoint_lt
#check inTriangle_strict_off_vertices
#check p5_geometric_completeness_from_triangles
#check p5_nonattainment_if_triangular_certificate
#print axioms p5_geometric_completeness_from_triangles
#print axioms p5_nonattainment_if_triangular_certificate


/-!
## Part VI. Exact 39 triangle-vertex inequalities (Step 4, repaired)

This section DISCHARGES `p5TriangleVertexCertificate` from the three
contact equations and the rational parameter box. It does not assume
triangulation coverage, algebraic parameter existence, or area optimality.

The six strict distance identities and 17 boundary identities are expanded
using explicit coordinates (`change`) before polynomial elimination.
There are 23 distinct vertex/facility incidences among the 39 slots:
17 boundary incidences and six strict interior incidences. The repeated
slots are assembled into the 13 triangles below. Every decimal used is
an exact rational literal; no approximate real-number evaluation is used.
-/

/-- Any listed contact belongs to the finite contact set. -/
private theorem p5_listed_contact_mem (a b : ℝ) (k : Fin 10) :
    realTenContacts a b k ∈ tenContactSet a b := by
  apply Finset.mem_image.mpr
  exact ⟨k, Finset.mem_univ _, rfl⟩

/-- A contact on the disk boundary satisfies both clauses of a vertex test. -/
private theorem p5_vertex_test_boundary (a b R : ℝ) (v f : RealPoint)
    (hd : sqDist v f = R^2) (hv : v ∈ tenContactSet a b) :
    sqDist v f ≤ R^2 ∧
      (v ∉ tenContactSet a b → sqDist v f < R^2) := by
  refine ⟨le_of_eq hd, ?_⟩
  intro hn
  exact (hn hv).elim

/-- A strictly covered vertex satisfies both clauses automatically. -/
private theorem p5_vertex_test_interior (a b R : ℝ) (v f : RealPoint)
    (hd : sqDist v f < R^2) :
    sqDist v f ≤ R^2 ∧
      (v ∉ tenContactSet a b → sqDist v f < R^2) :=
  ⟨le_of_lt hd, fun _ => hd⟩

/-- All 39 vertex inequalities for the explicit 13-triangle certificate,
including the strict clauses at the two rational auxiliary vertices. -/
theorem p5_vertex_certificate_of_equations
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R) :
    p5TriangleVertexCertificate a b R := by
  rcases he with ⟨h1, h2, h3⟩
  rcases hb with ⟨haL, haH, hbL, hbH, hrL, hrH⟩

  let A : RealPoint := (0, 0)
  let B : RealPoint := (2*a, 0)
  let C : RealPoint := (1-2*a, 0)
  let D : RealPoint := (1, 0)
  let E : RealPoint := (0, 2*b)
  let G : RealPoint := (1, 2*b)
  let T : RealPoint := (1/2, 2*b)
  let J : RealPoint := (1/2, 1)
  let H : RealPoint := (0, 1)
  let I : RealPoint := (1, 1)
  let U : RealPoint := p5InteriorLeft
  let W : RealPoint := p5InteriorRight

  -- The ten distinct boundary vertices are literally among the ten contacts.
  have hmA : A ∈ tenContactSet a b := by
    change realTenContacts a b (0 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 0
  have hmB : B ∈ tenContactSet a b := by
    change realTenContacts a b (8 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 8
  have hmC : C ∈ tenContactSet a b := by
    change realTenContacts a b (9 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 9
  have hmD : D ∈ tenContactSet a b := by
    change realTenContacts a b (1 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 1
  have hmE : E ∈ tenContactSet a b := by
    change realTenContacts a b (4 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 4
  have hmG : G ∈ tenContactSet a b := by
    change realTenContacts a b (5 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 5
  have hmT : T ∈ tenContactSet a b := by
    change realTenContacts a b (7 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 7
  have hmJ : J ∈ tenContactSet a b := by
    change realTenContacts a b (6 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 6
  have hmH : H ∈ tenContactSet a b := by
    change realTenContacts a b (2 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 2
  have hmI : I ∈ tenContactSet a b := by
    change realTenContacts a b (3 : Fin 10) ∈ tenContactSet a b
    exact p5_listed_contact_mem a b 3

  -- The 17 distinct contact/facility incidences. These are all equalities.
  have h0E : sqDist E (realFiveCenters a b R (0 : Fin 5)) = R^2 := by
    change ((0 : ℝ) - (1/4 : ℝ))^2 + ((2*b : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h0H : sqDist H (realFiveCenters a b R (0 : Fin 5)) = R^2 := by
    change ((0 : ℝ) - (1/4 : ℝ))^2 + ((1 : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h0J : sqDist J (realFiveCenters a b R (0 : Fin 5)) = R^2 := by
    change ((1/2 : ℝ) - (1/4 : ℝ))^2 + ((1 : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h0T : sqDist T (realFiveCenters a b R (0 : Fin 5)) = R^2 := by
    change ((1/2 : ℝ) - (1/4 : ℝ))^2 + ((2*b : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h1G : sqDist G (realFiveCenters a b R (1 : Fin 5)) = R^2 := by
    change ((1 : ℝ) - (3/4 : ℝ))^2 + ((2*b : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h1I : sqDist I (realFiveCenters a b R (1 : Fin 5)) = R^2 := by
    change ((1 : ℝ) - (3/4 : ℝ))^2 + ((1 : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h1J : sqDist J (realFiveCenters a b R (1 : Fin 5)) = R^2 := by
    change ((1/2 : ℝ) - (3/4 : ℝ))^2 + ((1 : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h1T : sqDist T (realFiveCenters a b R (1 : Fin 5)) = R^2 := by
    change ((1/2 : ℝ) - (3/4 : ℝ))^2 + ((2*b : ℝ) - (1/2+b : ℝ))^2 = R^2
    nlinarith only [h2]
  have h2A : sqDist A (realFiveCenters a b R (2 : Fin 5)) = R^2 := by
    change ((0 : ℝ) - (a : ℝ))^2 + ((0 : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  have h2B : sqDist B (realFiveCenters a b R (2 : Fin 5)) = R^2 := by
    change ((2*a : ℝ) - (a : ℝ))^2 + ((0 : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  have h2E : sqDist E (realFiveCenters a b R (2 : Fin 5)) = R^2 := by
    change ((0 : ℝ) - (a : ℝ))^2 + ((2*b : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  have h3B : sqDist B (realFiveCenters a b R (3 : Fin 5)) = R^2 := by
    change ((2*a : ℝ) - (1/2 : ℝ))^2 + ((0 : ℝ) - (2*b-R : ℝ))^2 = R^2
    nlinarith only [h3]
  have h3C : sqDist C (realFiveCenters a b R (3 : Fin 5)) = R^2 := by
    change ((1-2*a : ℝ) - (1/2 : ℝ))^2 + ((0 : ℝ) - (2*b-R : ℝ))^2 = R^2
    nlinarith only [h3]
  have h3T : sqDist T (realFiveCenters a b R (3 : Fin 5)) = R^2 := by
    change ((1/2 : ℝ) - (1/2 : ℝ))^2 + ((2*b : ℝ) - (2*b-R : ℝ))^2 = R^2
    ring
  have h4C : sqDist C (realFiveCenters a b R (4 : Fin 5)) = R^2 := by
    change ((1-2*a : ℝ) - (1-a : ℝ))^2 + ((0 : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  have h4D : sqDist D (realFiveCenters a b R (4 : Fin 5)) = R^2 := by
    change ((1 : ℝ) - (1-a : ℝ))^2 + ((0 : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  have h4G : sqDist G (realFiveCenters a b R (4 : Fin 5)) = R^2 := by
    change ((1 : ℝ) - (1-a : ℝ))^2 + ((2*b : ℝ) - (b : ℝ))^2 = R^2
    nlinarith only [h1]
  -- Six strict incidences reduce to three positive R^2 - distance^2
  -- margins, using the contact equalities. The symmetries are checked
  -- independently in Lean, not asserted as geometric symmetry axioms.
  have hmargin01 : (0 : ℝ) < (189/625 : ℝ) - (49/50)*b := by
    linarith only [hbH]
  have hmargin24 : (0 : ℝ) < (7/10 : ℝ)*a + (51/50)*b - (1913/5000) := by
    linarith only [haL, hbL]
  have hmargin3 : (0 : ℝ) < (6087/5000 : ℝ) - 2*a - (49/25)*b - (51/50)*R := by
    linarith only [haH, hbH, hrH]
  have h0Uid : R^2 - sqDist U (realFiveCenters a b R (0 : Fin 5)) =
      (189/625 : ℝ) - (49/50)*b := by
    change R^2 - (((7/20 : ℝ) - (1/4 : ℝ))^2 + ((51/100 : ℝ) - (1/2+b : ℝ))^2) = (189/625 : ℝ) - (49/50)*b
    nlinarith only [h2]
  have h0U : sqDist U (realFiveCenters a b R (0 : Fin 5)) < R^2 := by
    linarith only [h0Uid, hmargin01]
  have h1Wid : R^2 - sqDist W (realFiveCenters a b R (1 : Fin 5)) =
      (189/625 : ℝ) - (49/50)*b := by
    change R^2 - (((13/20 : ℝ) - (3/4 : ℝ))^2 + ((51/100 : ℝ) - (1/2+b : ℝ))^2) = (189/625 : ℝ) - (49/50)*b
    nlinarith only [h2]
  have h1W : sqDist W (realFiveCenters a b R (1 : Fin 5)) < R^2 := by
    linarith only [h1Wid, hmargin01]
  have h2Uid : R^2 - sqDist U (realFiveCenters a b R (2 : Fin 5)) =
      (7/10 : ℝ)*a + (51/50)*b - (1913/5000) := by
    change R^2 - (((7/20 : ℝ) - (a : ℝ))^2 + ((51/100 : ℝ) - (b : ℝ))^2) = (7/10 : ℝ)*a + (51/50)*b - (1913/5000)
    nlinarith only [h1]
  have h2U : sqDist U (realFiveCenters a b R (2 : Fin 5)) < R^2 := by
    linarith only [h2Uid, hmargin24]
  have h3Uid : R^2 - sqDist U (realFiveCenters a b R (3 : Fin 5)) =
      (6087/5000 : ℝ) - 2*a - (49/25)*b - (51/50)*R := by
    change R^2 - (((7/20 : ℝ) - (1/2 : ℝ))^2 + ((51/100 : ℝ) - (2*b-R : ℝ))^2) = (6087/5000 : ℝ) - 2*a - (49/25)*b - (51/50)*R
    nlinarith only [h1, h2, h3]
  have h3U : sqDist U (realFiveCenters a b R (3 : Fin 5)) < R^2 := by
    linarith only [h3Uid, hmargin3]
  have h3Wid : R^2 - sqDist W (realFiveCenters a b R (3 : Fin 5)) =
      (6087/5000 : ℝ) - 2*a - (49/25)*b - (51/50)*R := by
    change R^2 - (((13/20 : ℝ) - (1/2 : ℝ))^2 + ((51/100 : ℝ) - (2*b-R : ℝ))^2) = (6087/5000 : ℝ) - 2*a - (49/25)*b - (51/50)*R
    nlinarith only [h1, h2, h3]
  have h3W : sqDist W (realFiveCenters a b R (3 : Fin 5)) < R^2 := by
    linarith only [h3Wid, hmargin3]
  have h4Wid : R^2 - sqDist W (realFiveCenters a b R (4 : Fin 5)) =
      (7/10 : ℝ)*a + (51/50)*b - (1913/5000) := by
    change R^2 - (((13/20 : ℝ) - (1-a : ℝ))^2 + ((51/100 : ℝ) - (b : ℝ))^2) = (7/10 : ℝ)*a + (51/50)*b - (1913/5000)
    nlinarith only [h1]
  have h4W : sqDist W (realFiveCenters a b R (4 : Fin 5)) < R^2 := by
    linarith only [h4Wid, hmargin24]

  -- Reassemble the 39 occurrences into the exact predicate from Part V.
  -- Definitional reduction of `p5Triangle` selects the facility and vertices.
  intro j
  fin_cases j
  · exact ⟨
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 0) h0T hmT),
      (p5_vertex_test_boundary a b R J (realFiveCenters a b R 0) h0J hmJ),
      (p5_vertex_test_boundary a b R H (realFiveCenters a b R 0) h0H hmH)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 0) h0T hmT),
      (p5_vertex_test_boundary a b R H (realFiveCenters a b R 0) h0H hmH),
      (p5_vertex_test_boundary a b R E (realFiveCenters a b R 0) h0E hmE)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 0) h0T hmT),
      (p5_vertex_test_boundary a b R E (realFiveCenters a b R 0) h0E hmE),
      (p5_vertex_test_interior a b R U (realFiveCenters a b R 0) h0U)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R G (realFiveCenters a b R 1) h1G hmG),
      (p5_vertex_test_boundary a b R I (realFiveCenters a b R 1) h1I hmI),
      (p5_vertex_test_boundary a b R J (realFiveCenters a b R 1) h1J hmJ)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R G (realFiveCenters a b R 1) h1G hmG),
      (p5_vertex_test_boundary a b R J (realFiveCenters a b R 1) h1J hmJ),
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 1) h1T hmT)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R G (realFiveCenters a b R 1) h1G hmG),
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 1) h1T hmT),
      (p5_vertex_test_interior a b R W (realFiveCenters a b R 1) h1W)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R A (realFiveCenters a b R 2) h2A hmA),
      (p5_vertex_test_boundary a b R B (realFiveCenters a b R 2) h2B hmB),
      (p5_vertex_test_interior a b R U (realFiveCenters a b R 2) h2U)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R A (realFiveCenters a b R 2) h2A hmA),
      (p5_vertex_test_interior a b R U (realFiveCenters a b R 2) h2U),
      (p5_vertex_test_boundary a b R E (realFiveCenters a b R 2) h2E hmE)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R B (realFiveCenters a b R 3) h3B hmB),
      (p5_vertex_test_boundary a b R C (realFiveCenters a b R 3) h3C hmC),
      (p5_vertex_test_interior a b R W (realFiveCenters a b R 3) h3W)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R B (realFiveCenters a b R 3) h3B hmB),
      (p5_vertex_test_interior a b R W (realFiveCenters a b R 3) h3W),
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 3) h3T hmT)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R B (realFiveCenters a b R 3) h3B hmB),
      (p5_vertex_test_boundary a b R T (realFiveCenters a b R 3) h3T hmT),
      (p5_vertex_test_interior a b R U (realFiveCenters a b R 3) h3U)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R C (realFiveCenters a b R 4) h4C hmC),
      (p5_vertex_test_boundary a b R D (realFiveCenters a b R 4) h4D hmD),
      (p5_vertex_test_boundary a b R G (realFiveCenters a b R 4) h4G hmG)
    ⟩
  · exact ⟨
      (p5_vertex_test_boundary a b R C (realFiveCenters a b R 4) h4C hmC),
      (p5_vertex_test_boundary a b R G (realFiveCenters a b R 4) h4G hmG),
      (p5_vertex_test_interior a b R W (realFiveCenters a b R 4) h4W)
    ⟩

/-- A sharper form of the already verified conditional nonattainment theorem:
39 vertex conditions are proved, so the only geometric partition assumption
left in this statement is `p5TrianglesCoverSquare`. -/
theorem p5_nonattainment_if_triangle_partition
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R)
    (hcover : p5TrianglesCoverSquare a b)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  exact p5_nonattainment_if_triangular_certificate a b R he hb hcover
    (p5_vertex_certificate_of_equations a b R he hb) V hV

#check p5_vertex_certificate_of_equations
#check p5_nonattainment_if_triangle_partition
#print axioms p5_vertex_certificate_of_equations
#print axioms p5_nonattainment_if_triangle_partition


/-!
## Part VII. Certified subdivision of the upper strip (Step 5)

The 13-triangle coverage obligation now reduces to the lower strip.
The four top triangles cover the full closed rectangle [0,1] x [2*b,1].
The right-hand bottom triangle also has an explicit half-plane certificate.
These results introduce no axioms and do not modify Parts I-VI.
-/

/-- A nonnegative barycentric combination of three points lies in the
closed triangle defined in Part V. The proof is valid even for degenerate
triangles. -/
theorem inTriangle_of_barycentric
    (x u v w : RealPoint) (alpha beta gamma : ℝ)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hc : 0 ≤ gamma)
    (hsum : alpha + beta + gamma = 1)
    (hx : x.1 = alpha*u.1 + beta*v.1 + gamma*w.1)
    (hy : x.2 = alpha*u.2 + beta*v.2 + gamma*w.2) :
    inTriangle x u v w := by
  by_cases hd : alpha + beta = 0
  · have ha0 : alpha = 0 := by linarith
    have hb0 : beta = 0 := by linarith
    have hc1 : gamma = 1 := by linarith
    have hxw : x = w := by
      apply Prod.ext
      · simpa [ha0, hb0, hc1] using hx
      · simpa [ha0, hb0, hc1] using hy
    refine ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simpa only [mixPoint_one] using hxw
  · have hdpos : 0 < alpha + beta := by
      rcases lt_or_eq_of_le (add_nonneg ha hb) with hp | hz
      · exact hp
      · exact (hd hz.symm).elim
    have hgamma : gamma ≤ 1 := by linarith
    have hden : 1 - gamma = alpha + beta := by linarith
    have hcoef0 : (1-gamma) * (1-beta/(alpha+beta)) = alpha := by
      rw [hden]
      field_simp [ne_of_gt hdpos]
      ring
    have hcoef1 : (1-gamma) * (beta/(alpha+beta)) = beta := by
      rw [hden]
      field_simp [ne_of_gt hdpos]
    refine ⟨beta/(alpha+beta), gamma,
      div_nonneg hb (le_of_lt hdpos), ?_, hc, hgamma, ?_⟩
    · exact (div_le_iff₀ hdpos).2 (by linarith)
    · apply Prod.ext
      · change x.1 =
          (1-gamma)*((1-beta/(alpha+beta))*u.1 +
            (beta/(alpha+beta))*v.1)+gamma*w.1
        calc
          x.1 = alpha*u.1 + beta*v.1 + gamma*w.1 := hx
          _ = ((1-gamma)*(1-beta/(alpha+beta)))*u.1 +
                ((1-gamma)*(beta/(alpha+beta)))*v.1 + gamma*w.1 := by
                rw [hcoef0, hcoef1]
          _ = (1-gamma)*((1-beta/(alpha+beta))*u.1 +
                (beta/(alpha+beta))*v.1)+gamma*w.1 := by ring
      · change x.2 =
          (1-gamma)*((1-beta/(alpha+beta))*u.2 +
            (beta/(alpha+beta))*v.2)+gamma*w.2
        calc
          x.2 = alpha*u.2 + beta*v.2 + gamma*w.2 := hy
          _ = ((1-gamma)*(1-beta/(alpha+beta)))*u.2 +
                ((1-gamma)*(beta/(alpha+beta)))*v.2 + gamma*w.2 := by
                rw [hcoef0, hcoef1]
          _ = (1-gamma)*((1-beta/(alpha+beta))*u.2 +
                (beta/(alpha+beta))*v.2)+gamma*w.2 := by ring

/-- A rectangle is covered by the two triangles obtained by drawing
its diagonal from (xhi,ylo) to (xlo,yhi). -/
theorem rectangle_diagonal_cover
    (xlo xhi ylo yhi : ℝ) (x : RealPoint)
    (hw : xlo < xhi) (hh : ylo < yhi)
    (hxl : xlo ≤ x.1) (hxh : x.1 ≤ xhi)
    (hyl : ylo ≤ x.2) (hyh : x.2 ≤ yhi) :
    inTriangle x (xhi,ylo) (xlo,yhi) (xlo,ylo) ∨
    inTriangle x (xhi,ylo) (xhi,yhi) (xlo,yhi) := by
  let X : ℝ := (x.1-xlo)/(xhi-xlo)
  let Y : ℝ := (x.2-ylo)/(yhi-ylo)
  have hwidth : 0 < xhi-xlo := sub_pos.mpr hw
  have hheight : 0 < yhi-ylo := sub_pos.mpr hh
  have hX0 : 0 ≤ X := by
    change 0 ≤ (x.1-xlo)/(xhi-xlo)
    exact div_nonneg (by linarith) (le_of_lt hwidth)
  have hX1 : X ≤ 1 := by
    change (x.1-xlo)/(xhi-xlo) ≤ 1
    exact (div_le_iff₀ hwidth).2 (by linarith)
  have hY0 : 0 ≤ Y := by
    change 0 ≤ (x.2-ylo)/(yhi-ylo)
    exact div_nonneg (by linarith) (le_of_lt hheight)
  have hY1 : Y ≤ 1 := by
    change (x.2-ylo)/(yhi-ylo) ≤ 1
    exact (div_le_iff₀ hheight).2 (by linarith)
  have hXcoord : (xhi-xlo)*X = x.1-xlo := by
    change (xhi-xlo)*((x.1-xlo)/(xhi-xlo)) = x.1-xlo
    field_simp [ne_of_gt hwidth]
  have hYcoord : (yhi-ylo)*Y = x.2-ylo := by
    change (yhi-ylo)*((x.2-ylo)/(yhi-ylo)) = x.2-ylo
    field_simp [ne_of_gt hheight]
  by_cases hdiag : X+Y ≤ 1
  · left
    apply inTriangle_of_barycentric x (xhi,ylo) (xlo,yhi) (xlo,ylo)
      X Y (1-X-Y) hX0 hY0 (by linarith) (by ring)
    · change x.1 = X*xhi + Y*xlo + (1-X-Y)*xlo
      nlinarith only [hXcoord]
    · change x.2 = X*ylo + Y*yhi + (1-X-Y)*ylo
      nlinarith only [hYcoord]
  · right
    have hdiag' : 1 ≤ X+Y := by linarith
    apply inTriangle_of_barycentric x (xhi,ylo) (xhi,yhi) (xlo,yhi)
      (1-Y) (X+Y-1) (1-X) (by linarith) (by linarith)
      (by linarith) (by ring)
    · change x.1 = (1-Y)*xhi + (X+Y-1)*xhi + (1-X)*xlo
      nlinarith only [hXcoord]
    · change x.2 = (1-Y)*ylo + (X+Y-1)*yhi + (1-X)*yhi
      nlinarith only [hYcoord]

/-- The top four members of the 13-triangle list cover the entire
upper rectangle of the square, including its boundary. -/
theorem p5_upper_strip_covered
    (a b : ℝ) (hb : b < 1/2) (x : RealPoint)
    (hx : inUnitSquare x) (hupper : 2*b ≤ x.2) :
    ∃ j : Fin 13,
      let T := p5Triangle a b j
      inTriangle x T.v0 T.v1 T.v2 := by
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  have hh : 2*b < 1 := by linarith
  by_cases hleft : x.1 ≤ (1/2 : ℝ)
  · rcases rectangle_diagonal_cover (0 : ℝ) (1/2 : ℝ) (2*b) 1 x
        (by norm_num) hh hx0 hleft hupper hy1 with hlow | hhigh
    · refine ⟨(1 : Fin 13), ?_⟩
      change inTriangle x (1/2,2*b) (0,1) (0,2*b)
      exact hlow
    · refine ⟨(0 : Fin 13), ?_⟩
      change inTriangle x (1/2,2*b) (1/2,1) (0,1)
      exact hhigh
  · have hxmid : (1/2 : ℝ) ≤ x.1 := by linarith
    rcases rectangle_diagonal_cover (1/2 : ℝ) 1 (2*b) 1 x
        (by norm_num) hh hxmid hx1 hupper hy1 with hlow | hhigh
    · refine ⟨(4 : Fin 13), ?_⟩
      change inTriangle x (1,2*b) (1/2,1) (1/2,2*b)
      exact hlow
    · refine ⟨(3 : Fin 13), ?_⟩
      change inTriangle x (1,2*b) (1,1) (1/2,1)
      exact hhigh

/-- The numerical parameter box implies the required upper-strip height. -/
theorem p5_b_below_half (a b R : ℝ)
    (hb : realParameterBox a b R) : b < 1/2 := by
  rcases hb with ⟨_, _, _, hbh, _, _⟩
  linarith

/-- The remaining full-square coverage obligation can be restricted to
points strictly BELOW y = 2*b. On the separating line the upper theorem
already supplies a triangle. This is a genuine reduction, not an axiom. -/
theorem p5TrianglesCoverSquare_of_lower_strip
    (a b : ℝ) (hb : b < 1/2)
    (hlower : ∀ x : RealPoint,
      inUnitSquare x → x.2 < 2*b →
      ∃ j : Fin 13,
        let T := p5Triangle a b j
        inTriangle x T.v0 T.v1 T.v2) :
    p5TrianglesCoverSquare a b := by
  intro x hx
  by_cases hupper : 2*b ≤ x.2
  · exact p5_upper_strip_covered a b hb x hx hupper
  · exact hlower x hx (lt_of_not_ge hupper)

/-- The bottom-right wedge (bounded by C=(1-2*a,0), D=(1,0),
and G=(1,2*b)) belongs to triangle 11. The sloping-edge condition
is written without division. -/
theorem p5_right_wedge_in_triangle
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : RealPoint)
    (hxl : 1-2*a ≤ x.1) (hxh : x.1 ≤ 1)
    (hyl : 0 ≤ x.2)
    (hside : a*x.2 ≤ b*(x.1-(1-2*a))) :
    inTriangle x (1-2*a,0) (1,0) (1,2*b) := by
  let X : ℝ := (x.1-(1-2*a))/(2*a)
  let Y : ℝ := x.2/(2*b)
  have h2a : 0 < 2*a := by linarith
  have h2b : 0 < 2*b := by linarith
  have hX0 : 0 ≤ X := by
    change 0 ≤ (x.1-(1-2*a))/(2*a)
    exact div_nonneg (by linarith) (le_of_lt h2a)
  have hX1 : X ≤ 1 := by
    change (x.1-(1-2*a))/(2*a) ≤ 1
    exact (div_le_iff₀ h2a).2 (by linarith)
  have hY0 : 0 ≤ Y := by
    change 0 ≤ x.2/(2*b)
    exact div_nonneg hyl (le_of_lt h2b)
  have hYX : Y ≤ X := by
    change x.2/(2*b) ≤ (x.1-(1-2*a))/(2*a)
    apply (div_le_div_iff₀ h2b h2a).2
    nlinarith only [hside]
  have hXcoord : (2*a)*X = x.1-(1-2*a) := by
    change (2*a)*((x.1-(1-2*a))/(2*a)) = x.1-(1-2*a)
    field_simp [ne_of_gt h2a]
  have hYcoord : (2*b)*Y = x.2 := by
    change (2*b)*(x.2/(2*b)) = x.2
    field_simp [ne_of_gt h2b]
  apply inTriangle_of_barycentric x (1-2*a,0) (1,0) (1,2*b)
    (1-X) (X-Y) Y (by linarith) (by linarith) hY0 (by ring)
  · change x.1 = (1-X)*(1-2*a) + (X-Y)*1 + Y*1
    nlinarith only [hXcoord]
  · change x.2 = (1-X)*0 + (X-Y)*0 + Y*(2*b)
    nlinarith only [hYcoord]

/-- The stronger nonattainment theorem now only needs a certificate for
the lower strip. It preserves the exact same conclusion as Step 4. -/
theorem p5_nonattainment_if_lower_strip_partition
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R)
    (hlower : ∀ x : RealPoint,
      inUnitSquare x → x.2 < 2*b →
      ∃ j : Fin 13,
        let T := p5Triangle a b j
        inTriangle x T.v0 T.v1 T.v2)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  exact p5_nonattainment_if_triangle_partition a b R he hb
    (p5TrianglesCoverSquare_of_lower_strip a b
      (p5_b_below_half a b R hb) hlower) V hV

#check inTriangle_of_barycentric
#check rectangle_diagonal_cover
#check p5_upper_strip_covered
#check p5_right_wedge_in_triangle
#check p5_nonattainment_if_lower_strip_partition
#print axioms p5_upper_strip_covered
#print axioms p5_nonattainment_if_lower_strip_partition


/-!
### Further decomposition: only two quadrilateral fans remain

In the lower strip, the line B--T separates the left quadrilateral from
its complement. The line C--G separates the middle quadrilateral from
the right wedge. Each line is expressed as a cross-multiplied polynomial
inequality; hence no division or approximate coordinates enter the claim.
The left fan consists of triangles 2,6,7,10; the middle fan of 5,8,9,12.
-/

def p5LeftFanCovers (a b : ℝ) : Prop :=
  ∀ x : RealPoint, inUnitSquare x → x.2 < 2*b →
    2*b*(x.1-2*a) ≤ (1/2-2*a)*x.2 →
    ∃ j : Fin 13,
      (j = 2 ∨ j = 6 ∨ j = 7 ∨ j = 10) ∧
      (let T := p5Triangle a b j
       inTriangle x T.v0 T.v1 T.v2)

def p5MiddleFanCovers (a b : ℝ) : Prop :=
  ∀ x : RealPoint, inUnitSquare x → x.2 < 2*b →
    (1/2-2*a)*x.2 < 2*b*(x.1-2*a) →
    b*(x.1-(1-2*a)) < a*x.2 →
    ∃ j : Fin 13,
      (j = 5 ∨ j = 8 ∨ j = 9 ∨ j = 12) ∧
      (let T := p5Triangle a b j
       inTriangle x T.v0 T.v1 T.v2)

/-- Exact decomposition into the proved four upper triangles, the proved
right-hand triangle, and the two remaining fan certificates. -/
theorem p5TrianglesCoverSquare_of_two_fans
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hbhalf : b < 1/2)
    (hleft : p5LeftFanCovers a b)
    (hmiddle : p5MiddleFanCovers a b) :
    p5TrianglesCoverSquare a b := by
  apply p5TrianglesCoverSquare_of_lower_strip a b hbhalf
  intro x hx hbottom
  rcases hx with ⟨hx0, hx1, hy0, hy1⟩
  by_cases hl : 2*b*(x.1-2*a) ≤ (1/2-2*a)*x.2
  · obtain ⟨j, _, hj⟩ := hleft x ⟨hx0,hx1,hy0,hy1⟩ hbottom hl
    exact ⟨j,hj⟩
  · have hr : (1/2-2*a)*x.2 < 2*b*(x.1-2*a) := lt_of_not_ge hl
    by_cases hm : b*(x.1-(1-2*a)) < a*x.2
    · obtain ⟨j, _, hj⟩ :=
        hmiddle x ⟨hx0,hx1,hy0,hy1⟩ hbottom hr hm
      exact ⟨j,hj⟩
    · have hside : a*x.2 ≤ b*(x.1-(1-2*a)) := le_of_not_gt hm
      have hxc : 1-2*a ≤ x.1 := by
        by_contra hn
        have hneg : x.1-(1-2*a) < 0 := by linarith
        have hprod : b*(x.1-(1-2*a)) < 0 := mul_neg_of_pos_of_neg hb hneg
        have hnonneg : 0 ≤ a*x.2 := mul_nonneg (le_of_lt ha) hy0
        linarith
      refine ⟨(11 : Fin 13), ?_⟩
      change inTriangle x (1-2*a,0) (1,0) (1,2*b)
      exact p5_right_wedge_in_triangle a b ha hb x hxc hx1 hy0 hside

/-- The actual p=5 parameter box ensures strict positivity of a and b. -/
theorem p5_ab_positive (a b R : ℝ)
    (hb : realParameterBox a b R) : 0 < a ∧ 0 < b := by
  rcases hb with ⟨haL, _, hbL, _, _, _⟩
  constructor <;> linarith

/-- Refined conditional nonattainment theorem: the old 39 vertex checks,
all 10 descent checks, the entire upper strip and the right lower wedge
are discharged. Only two lower-quadrilateral fan predicates remain. -/
theorem p5_nonattainment_if_two_fan_partitions
    (a b R : ℝ)
    (he : fiveContactEquations a b R)
    (hb : realParameterBox a b R)
    (hleft : p5LeftFanCovers a b)
    (hmiddle : p5MiddleFanCovers a b)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  obtain ⟨ha, hbp⟩ := p5_ab_positive a b R hb
  exact p5_nonattainment_if_triangle_partition a b R he hb
    (p5TrianglesCoverSquare_of_two_fans a b ha hbp
      (p5_b_below_half a b R hb) hleft hmiddle) V hV

#check p5TrianglesCoverSquare_of_two_fans
#check p5_nonattainment_if_two_fan_partitions
#print axioms p5TrianglesCoverSquare_of_two_fans
#print axioms p5_nonattainment_if_two_fan_partitions


/-!
## Part VIII. Step 6: the two exact quadrilateral fans

This part uses signed double areas (determinants), not floating-point
point-in-polygon checks.  The generic fan lemma is reusable for both
lower quadrilaterals.  Its three positive barycentric area weights
prevent all four radial signs from having the same strict sign.
-/

/-- Oriented double area of the triangle with vertices p,q,r. -/
def p5Cross (p q r : RealPoint) : Real :=
  (q.1-p.1)*(r.2-p.2) - (q.2-p.2)*(r.1-p.1)

private theorem p5Cross_swap (p q x : RealPoint) :
    p5Cross p q x = -p5Cross q p x := by
  unfold p5Cross
  ring

private theorem p5Cross_flip_nonneg (p q x : RealPoint)
    (h : p5Cross p q x <= 0) : 0 <= p5Cross q p x := by
  rw [p5Cross_swap]
  linarith

/-- A positive oriented triangle is exactly described by the three
nonnegative edge-side determinants. -/
theorem p5_inTriangle_of_cross
    (x u v w : RealPoint)
    (hdet : 0 < p5Cross u v w)
    (hUV : 0 <= p5Cross u v x)
    (hVW : 0 <= p5Cross v w x)
    (hWU : 0 <= p5Cross w u x) :
    inTriangle x u v w := by
  let det : Real := p5Cross u v w
  let alpha : Real := p5Cross v w x / det
  let beta : Real := p5Cross w u x / det
  let gamma : Real := p5Cross u v x / det
  have hdetpos : 0 < det := hdet
  have hdetne : Not (det = 0) := ne_of_gt hdetpos
  have hAlpha : 0 <= alpha := div_nonneg hVW (le_of_lt hdetpos)
  have hBeta : 0 <= beta := div_nonneg hWU (le_of_lt hdetpos)
  have hGamma : 0 <= gamma := div_nonneg hUV (le_of_lt hdetpos)
  have hAreas : p5Cross v w x + p5Cross w u x + p5Cross u v x = det := by
    dsimp [det, p5Cross]
    ring
  have hX : x.1 * det = p5Cross v w x * u.1 +
      p5Cross w u x * v.1 + p5Cross u v x * w.1 := by
    dsimp [det, p5Cross]
    ring
  have hY : x.2 * det = p5Cross v w x * u.2 +
      p5Cross w u x * v.2 + p5Cross u v x * w.2 := by
    dsimp [det, p5Cross]
    ring
  have hSum : alpha + beta + gamma = 1 := by
    calc
      alpha + beta + gamma =
          (p5Cross v w x + p5Cross w u x + p5Cross u v x) / det := by
            dsimp [alpha,beta,gamma]
            ring
      _ = det / det := by rw [hAreas]
      _ = 1 := div_self hdetne
  have hxCoord : x.1 = alpha*u.1 + beta*v.1 + gamma*w.1 := by
    calc
      x.1 = x.1 * (det / det) := by simp [div_self hdetne]
      _ = (x.1*det)/det := by ring
      _ = (p5Cross v w x * u.1 + p5Cross w u x * v.1 +
            p5Cross u v x * w.1)/det := by rw [hX]
      _ = alpha*u.1 + beta*v.1 + gamma*w.1 := by
        dsimp [alpha,beta,gamma]
        ring
  have hyCoord : x.2 = alpha*u.2 + beta*v.2 + gamma*w.2 := by
    calc
      x.2 = x.2 * (det / det) := by simp [div_self hdetne]
      _ = (x.2*det)/det := by ring
      _ = (p5Cross v w x * u.2 + p5Cross w u x * v.2 +
            p5Cross u v x * w.2)/det := by rw [hY]
      _ = alpha*u.2 + beta*v.2 + gamma*w.2 := by
        dsimp [alpha,beta,gamma]
        ring
  exact inTriangle_of_barycentric x u v w alpha beta gamma
    hAlpha hBeta hGamma hSum hxCoord hyCoord

/-- Cyclic rotation does not change the underlying closed triangle. -/
theorem p5_inTriangle_rotate (x u v w : RealPoint)
    (h : inTriangle x u v w) : inTriangle x v w u := by
  rcases h with ⟨s,t,hs0,hs1,ht0,ht1,hx⟩
  let alpha : Real := (1-t)*(1-s)
  let beta : Real := (1-t)*s
  let gamma : Real := t
  have ha : 0 <= alpha :=
    mul_nonneg (by linarith) (by linarith)
  have hb : 0 <= beta := mul_nonneg (by linarith) hs0
  have hc : 0 <= gamma := ht0
  have hsum : beta + gamma + alpha = 1 := by
    dsimp [alpha,beta,gamma]
    ring
  have hxcoord : x.1 = alpha*u.1 + beta*v.1 + gamma*w.1 := by
    rw [hx]
    dsimp [mixPoint,alpha,beta,gamma]
    ring
  have hycoord : x.2 = alpha*u.2 + beta*v.2 + gamma*w.2 := by
    rw [hx]
    dsimp [mixPoint,alpha,beta,gamma]
    ring
  apply inTriangle_of_barycentric x v w u beta gamma alpha hb hc ha hsum
  · calc
      x.1 = alpha*u.1 + beta*v.1 + gamma*w.1 := hxcoord
      _ = beta*v.1 + gamma*w.1 + alpha*u.1 := by ring
  · calc
      x.2 = alpha*u.2 + beta*v.2 + gamma*w.2 := hycoord
      _ = beta*v.2 + gamma*w.2 + alpha*u.2 := by ring

/-- Unnormalized barycentric areas yield an exact dependence among
three rays from their barycenter. No positivity is needed for the identity. -/
private theorem p5Cross_weighted_zero (u b c d x : RealPoint) :
    p5Cross c d u * p5Cross u b x +
    p5Cross d b u * p5Cross u c x +
    p5Cross b c u * p5Cross u d x = 0 := by
  unfold p5Cross
  ring

/-- The three signed radial coordinates cannot all be positive, nor
can they all be negative, when their oriented area weights are positive. -/
private theorem p5Cross_mixed_signs (u b c d x : RealPoint)
    (hwB : 0 < p5Cross c d u)
    (hwC : 0 < p5Cross d b u)
    (hwD : 0 < p5Cross b c u) :
    (p5Cross u b x <= 0 ∨ p5Cross u c x <= 0 ∨ p5Cross u d x <= 0) ∧
    (0 <= p5Cross u b x ∨ 0 <= p5Cross u c x ∨ 0 <= p5Cross u d x) := by
  have hz := p5Cross_weighted_zero u b c d x
  constructor
  · by_contra hn
    push Not at hn
    rcases hn with ⟨hB,hC,hD⟩
    have h1 := mul_pos hwB hB
    have h2 := mul_pos hwC hC
    have h3 := mul_pos hwD hD
    linarith
  · by_contra hn
    push Not at hn
    rcases hn with ⟨hB,hC,hD⟩
    have h1 := mul_neg_of_pos_of_neg hwB hB
    have h2 := mul_neg_of_pos_of_neg hwC hC
    have h3 := mul_neg_of_pos_of_neg hwD hD
    linarith

/-- Generic exact fan triangulation of a convex quadrilateral A-B-C-D
around an interior point U. Conditions are determinant inequalities only. -/
theorem p5_quad_fan_cover
    (A B C D U x : RealPoint)
    (hAB : 0 <= p5Cross A B x)
    (hBC : 0 <= p5Cross B C x)
    (hCD : 0 <= p5Cross C D x)
    (hDA : 0 <= p5Cross D A x)
    (hoAB : 0 < p5Cross A B U)
    (hoBC : 0 < p5Cross B C U)
    (hoCD : 0 < p5Cross C D U)
    (hoDA : 0 < p5Cross D A U)
    (hwC : 0 < p5Cross D B U) :
    inTriangle x A B U ∨ inTriangle x B C U ∨
      inTriangle x C D U ∨ inTriangle x D A U := by
  obtain ⟨hmin,hmax⟩ := p5Cross_mixed_signs U B C D x hoCD hwC hoBC
  by_cases ha : 0 <= p5Cross U A x
  · by_cases hb : p5Cross U B x <= 0
    · exact Or.inl (p5_inTriangle_of_cross x A B U hoAB
        hAB (p5Cross_flip_nonneg U B x hb) ha)
    · have hbpos : 0 <= p5Cross U B x := by linarith
      by_cases hc : p5Cross U C x <= 0
      · exact Or.inr (Or.inl (p5_inTriangle_of_cross x B C U hoBC
          hBC (p5Cross_flip_nonneg U C x hc) hbpos))
      · have hcpos : 0 <= p5Cross U C x := by linarith
        by_cases hd : p5Cross U D x <= 0
        · exact Or.inr (Or.inr (Or.inl (p5_inTriangle_of_cross x C D U hoCD
            hCD (p5Cross_flip_nonneg U D x hd) hcpos)))
        · exfalso
          rcases hmin with hB | hC | hD <;> linarith
  · have haneg : p5Cross U A x <= 0 := by linarith
    by_cases hd : 0 <= p5Cross U D x
    · exact Or.inr (Or.inr (Or.inr (p5_inTriangle_of_cross x D A U hoDA
        hDA (p5Cross_flip_nonneg U A x haneg) hd)))
    · by_cases hc : 0 <= p5Cross U C x
      · have hdneg : p5Cross U D x <= 0 := by linarith
        exact Or.inr (Or.inr (Or.inl (p5_inTriangle_of_cross x C D U hoCD
          hCD (p5Cross_flip_nonneg U D x hdneg) hc)))
      · have hcneg : p5Cross U C x <= 0 := by linarith
        have hb : 0 <= p5Cross U B x := by
          rcases hmax with hB | hC | hD
          · exact hB
          · exfalso; linarith
          · exfalso; linarith
        exact Or.inr (Or.inl (p5_inTriangle_of_cross x B C U hoBC
          hBC (p5Cross_flip_nonneg U C x hcneg) hb))

/-! Coarse exact rational parameter bounds used below. They are weaker
than `realParameterBox` but sufficient for all orientation certificates. -/
private theorem p5_coarse_param_bounds (a b R : Real)
    (h : realParameterBox a b R) :
    (7/50 : Real) <= a ∧ a <= (3/20 : Real) ∧
    (29/100 : Real) <= b ∧ b <= (3/10 : Real) ∧
    (7/50 : Real)*(29/100) <= a*b ∧
    a*b <= (3/20 : Real)*(3/10) := by
  rcases h with ⟨haL,haH,hbL,hbH,_,_⟩
  have ha0 : (7/50 : Real) <= a := by linarith
  have ha1 : a <= (3/20 : Real) := by linarith
  have hb0 : (29/100 : Real) <= b := by linarith
  have hb1 : b <= (3/10 : Real) := by linarith
  have hlo1 : (7/50 : Real)*(29/100) <= a*(29/100) :=
    mul_le_mul_of_nonneg_right ha0 (by norm_num)
  have hlo2 : a*(29/100 : Real) <= a*b :=
    mul_le_mul_of_nonneg_left hb0 (by linarith)
  have hhi1 : a*b <= (3/20 : Real)*b :=
    mul_le_mul_of_nonneg_right ha1 (by linarith)
  have hhi2 : (3/20 : Real)*b <= (3/20 : Real)*(3/10) :=
    mul_le_mul_of_nonneg_left hb1 (by norm_num)
  constructor
  · exact ha0
  constructor
  · exact ha1
  constructor
  · exact hb0
  constructor
  · exact hb1
  constructor
  · linarith
  · linarith

/-- Exact determinant-based coverage of the left quadrilateral fan.
Its four triangles are indexed 6, 10, 2, and 7. -/
theorem p5_left_fan_covered (a b R : Real)
    (hbox : realParameterBox a b R) : p5LeftFanCovers a b := by
  obtain ⟨ha0,ha1,hb0,hb1,hab0,hab1⟩ := p5_coarse_param_bounds a b R hbox
  have hAT : 0 < p5Cross (0,0) (2*a,0) p5InteriorLeft := by
    dsimp [p5Cross,p5InteriorLeft]
    nlinarith only [ha0]
  have hBT : 0 < p5Cross (2*a,0) (1/2,2*b) p5InteriorLeft := by
    dsimp [p5Cross,p5InteriorLeft]
    nlinarith only [ha1,hb1,hab0]
  have hTE : 0 < p5Cross (1/2,2*b) (0,2*b) p5InteriorLeft := by
    dsimp [p5Cross,p5InteriorLeft]
    nlinarith only [hb0]
  have hEA : 0 < p5Cross (0,2*b) (0,0) p5InteriorLeft := by
    dsimp [p5Cross,p5InteriorLeft]
    nlinarith only [hb0]
  have hEB : 0 < p5Cross (0,2*b) (2*a,0) p5InteriorLeft := by
    dsimp [p5Cross,p5InteriorLeft]
    nlinarith only [ha0,hb0,hab1]
  intro x hx hbottom hleft
  rcases hx with ⟨hx0,hx1,hy0,hy1⟩
  have hAB : 0 <= p5Cross (0,0) (2*a,0) x := by
    dsimp [p5Cross]
    nlinarith [mul_nonneg (by linarith : (0 : Real) <= a) hy0]
  have hBTedge : 0 <= p5Cross (2*a,0) (1/2,2*b) x := by
    dsimp [p5Cross]
    nlinarith only [hleft]
  have hTEedge : 0 <= p5Cross (1/2,2*b) (0,2*b) x := by
    dsimp [p5Cross]
    linarith
  have hEAedge : 0 <= p5Cross (0,2*b) (0,0) x := by
    dsimp [p5Cross]
    nlinarith [mul_nonneg (by linarith : (0 : Real) <= b) hx0]
  rcases p5_quad_fan_cover (0,0) (2*a,0) (1/2,2*b) (0,2*b)
      p5InteriorLeft x hAB hBTedge hTEedge hEAedge
      hAT hBT hTE hEA hEB with h6 | h10 | h2 | h7
  · refine ⟨(6 : Fin 13), Or.inr (Or.inl rfl), ?_⟩
    change inTriangle x (0,0) (2*a,0) p5InteriorLeft
    exact h6
  · refine ⟨(10 : Fin 13), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    change inTriangle x (2*a,0) (1/2,2*b) p5InteriorLeft
    exact h10
  · refine ⟨(2 : Fin 13), Or.inl rfl, ?_⟩
    change inTriangle x (1/2,2*b) (0,2*b) p5InteriorLeft
    exact h2
  · refine ⟨(7 : Fin 13), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    change inTriangle x (0,0) p5InteriorLeft (0,2*b)
    exact p5_inTriangle_rotate x (0,2*b) (0,0) p5InteriorLeft h7

/-- Exact determinant-based coverage of the middle quadrilateral fan.
Its four triangles are indexed 12, 5, 9, and 8. -/
theorem p5_middle_fan_covered (a b R : Real)
    (hbox : realParameterBox a b R) : p5MiddleFanCovers a b := by
  obtain ⟨ha0,ha1,hb0,hb1,hab0,hab1⟩ := p5_coarse_param_bounds a b R hbox
  have hCG : 0 < p5Cross (1-2*a,0) (1,2*b) p5InteriorRight := by
    dsimp [p5Cross,p5InteriorRight]
    nlinarith only [ha0,hb0,hab1]
  have hGT : 0 < p5Cross (1,2*b) (1/2,2*b) p5InteriorRight := by
    dsimp [p5Cross,p5InteriorRight]
    nlinarith only [hb0]
  have hTB : 0 < p5Cross (1/2,2*b) (2*a,0) p5InteriorRight := by
    dsimp [p5Cross,p5InteriorRight]
    nlinarith only [ha0,hb0,hab1]
  have hBC : 0 < p5Cross (2*a,0) (1-2*a,0) p5InteriorRight := by
    dsimp [p5Cross,p5InteriorRight]
    nlinarith only [ha1]
  have hBG : 0 < p5Cross (2*a,0) (1,2*b) p5InteriorRight := by
    dsimp [p5Cross,p5InteriorRight]
    nlinarith only [ha1,hb1,hab0]
  intro x hx hbottom hmiddle hright
  rcases hx with ⟨hx0,hx1,hy0,hy1⟩
  have heCG : 0 <= p5Cross (1-2*a,0) (1,2*b) x := by
    dsimp [p5Cross]
    nlinarith only [hright]
  have heGT : 0 <= p5Cross (1,2*b) (1/2,2*b) x := by
    dsimp [p5Cross]
    linarith
  have heTB : 0 <= p5Cross (1/2,2*b) (2*a,0) x := by
    dsimp [p5Cross]
    nlinarith only [hmiddle]
  have heBC : 0 <= p5Cross (2*a,0) (1-2*a,0) x := by
    dsimp [p5Cross]
    have hwidth : 0 <= 1-4*a := by linarith
    nlinarith [mul_nonneg hwidth hy0]
  rcases p5_quad_fan_cover (1-2*a,0) (1,2*b) (1/2,2*b) (2*a,0)
      p5InteriorRight x heCG heGT heTB heBC
      hCG hGT hTB hBC hBG with h12 | h5 | h9 | h8
  · refine ⟨(12 : Fin 13), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    change inTriangle x (1-2*a,0) (1,2*b) p5InteriorRight
    exact h12
  · refine ⟨(5 : Fin 13), Or.inl rfl, ?_⟩
    change inTriangle x (1,2*b) (1/2,2*b) p5InteriorRight
    exact h5
  · refine ⟨(9 : Fin 13), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    change inTriangle x (2*a,0) p5InteriorRight (1/2,2*b)
    exact p5_inTriangle_rotate x (1/2,2*b) (2*a,0) p5InteriorRight h9
  · refine ⟨(8 : Fin 13), Or.inr (Or.inl rfl), ?_⟩
    change inTriangle x (2*a,0) (1-2*a,0) p5InteriorRight
    exact h8

/-- All thirteen triangles cover the entire square for parameters
in the certified rational interval box. No fan hypothesis remains. -/
theorem p5TrianglesCoverSquare_of_parameterBox (a b R : Real)
    (hbox : realParameterBox a b R) : p5TrianglesCoverSquare a b := by
  obtain ⟨ha,hb⟩ := p5_ab_positive a b R hbox
  exact p5TrianglesCoverSquare_of_two_fans a b ha hb
    (p5_b_below_half a b R hbox)
    (p5_left_fan_covered a b R hbox)
    (p5_middle_fan_covered a b R hbox)

/-- Geometric nonattainment no longer requires a triangulation axiom
or a fan hypothesis. It still needs the three contact equations and
parameter enclosure, both explicit assumptions. -/
theorem p5_nonattainment_from_contact_equations
    (a b R : Real)
    (he : fiveContactEquations a b R)
    (hbox : realParameterBox a b R)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : Real, 0 < t ∧ ∀ x ∈ V, ∃ i : Fin 5,
      sqDist x (moveCenters (realFiveCenters a b R)
        realFiveDirections t i) < R^2 := by
  exact p5_nonattainment_if_triangle_partition a b R he hbox
    (p5TrianglesCoverSquare_of_parameterBox a b R hbox) V hV

#check p5_inTriangle_of_cross
#check p5_quad_fan_cover
#check p5_left_fan_covered
#check p5_middle_fan_covered
#check p5TrianglesCoverSquare_of_parameterBox
#check p5_nonattainment_from_contact_equations
#print axioms p5_left_fan_covered
#print axioms p5_middle_fan_covered
#print axioms p5TrianglesCoverSquare_of_parameterBox
#print axioms p5_nonattainment_from_contact_equations

-- Part IX. Existence of the exact algebraic five-facility parameters.
-- This step removes the three contact equations AND the parameter box as
-- hypotheses, leaving only the finite-demand and unit-square assumptions.

/-- A rational bracket of width 10^(-15) around the relevant sextic root. -/
private noncomputable def p5RadiusLower : ℝ := 326160584003987 / 1000000000000000
private noncomputable def p5RadiusUpper : ℝ := 326160584003988 / 1000000000000000

/-- Elimination polynomial of the three contact equations. -/
private def p5RadiusPolynomial (r : ℝ) : ℝ :=
  65536*r^6 + 8192*r^5 + 256*r^4 - 10240*r^3
    + 352*r^2 - 672*r + 425

/-- Exact rational-polynomial reconstruction of the first parameter. -/
private noncomputable def p5AOfRadius (r : ℝ) : ℝ :=
  -(1327104*r^5 + 489472*r^4 - 637376*r^3
    - 487312*r^2 + 62988*r + 20981) / 148352

/-- Exact rational-polynomial reconstruction of the second parameter. -/
private noncomputable def p5BOfRadius (r : ℝ) : ℝ :=
  -(1523712*r^5 - 141312*r^4 - 116416*r^3
    - 78736*r^2 + 55836*r - 31371) / 74176

/-- Certified existence of a real zero of the sextic in a narrow rational
interval. The endpoint comparisons are exact rational arithmetic. -/
theorem p5_radius_root_exists :
    ∃ r : ℝ, p5RadiusLower ≤ r ∧ r ≤ p5RadiusUpper ∧
      p5RadiusPolynomial r = 0 := by
  have hle : p5RadiusLower ≤ p5RadiusUpper := by
    norm_num [p5RadiusLower, p5RadiusUpper]
  have hlo : 0 < p5RadiusPolynomial p5RadiusLower := by
    norm_num [p5RadiusPolynomial, p5RadiusLower]
  have hhi : p5RadiusPolynomial p5RadiusUpper < 0 := by
    norm_num [p5RadiusPolynomial, p5RadiusUpper]
  have hcont : Continuous p5RadiusPolynomial := by
    unfold p5RadiusPolynomial
    fun_prop
  have hmem : (0 : ℝ) ∈ p5RadiusPolynomial ''
      Set.Icc p5RadiusLower p5RadiusUpper :=
    (intermediate_value_Icc' (f := p5RadiusPolynomial) hle
      hcont.continuousOn) ⟨le_of_lt hhi, le_of_lt hlo⟩
  rcases hmem with ⟨r, ⟨hrlo, hrhi⟩, hzero⟩
  exact ⟨r, hrlo, hrhi, hzero⟩

/-- The first eliminated circle equation is divisible by the sextic. -/
private theorem p5_equation1_polynomial_identity (r : ℝ) :
    (p5AOfRadius r)^2 + (p5BOfRadius r)^2 - r^2 =
      p5RadiusPolynomial r *
        ((168579072*r^4 - 27532800*r^3 - 39809456*r^2
          - 10469448*r + 10298261) / 22008315904) := by
  unfold p5AOfRadius p5BOfRadius p5RadiusPolynomial
  ring

/-- The second eliminated circle equation is divisible by the sextic. -/
private theorem p5_equation2_polynomial_identity (r : ℝ) :
    (1/4 : ℝ)^2 + (1/2-p5BOfRadius r)^2 - r^2 =
      p5RadiusPolynomial r *
        ((35426304*r^4 - 10999296*r^3 - 3872112*r^2
          + 2903160*r + 886033) / 5502078976) := by
  unfold p5BOfRadius p5RadiusPolynomial
  ring

/-- The third eliminated circle equation is divisible by the sextic. -/
private theorem p5_equation3_polynomial_identity (r : ℝ) :
    (1/2-2*p5AOfRadius r)^2 + (2*p5BOfRadius r-r)^2 - r^2 =
      p5RadiusPolynomial r *
        ((168579072*r^4 - 27532800*r^3 - 39809456*r^2
          - 10469448*r + 17196629) / 5502078976) := by
  unfold p5AOfRadius p5BOfRadius p5RadiusPolynomial
  ring

/-- The reconstructed coordinates satisfy all three contact equations
when the sextic vanishes. These are exact, not approximate, equations. -/
theorem p5_contact_equations_of_radius_root (r : ℝ)
    (hr : p5RadiusPolynomial r = 0) :
    fiveContactEquations (p5AOfRadius r) (p5BOfRadius r) r := by
  have h1 := p5_equation1_polynomial_identity r
  have h2 := p5_equation2_polynomial_identity r
  have h3 := p5_equation3_polynomial_identity r
  rw [hr] at h1 h2 h3
  simp only [zero_mul] at h1 h2 h3
  unfold fiveContactEquations
  constructor
  · linarith only [h1]
  constructor
  · linarith only [h2]
  · linarith only [h3]

/-- Rational interval arithmetic bounds the polynomial coordinates.
Monotonicity of powers on the nonnegative reals converts the one-dimensional
radius enclosure into independent enclosures for r, r²,...,r⁵. -/
private theorem p5_reconstructed_parameters_in_box (r : ℝ)
    (hrlo : p5RadiusLower ≤ r) (hrhi : r ≤ p5RadiusUpper) :
    (0.148247326390 : ℝ) ≤ p5AOfRadius r ∧
    p5AOfRadius r ≤ (0.148247326430 : ℝ) ∧
    (0.290522730210 : ℝ) ≤ p5BOfRadius r ∧
    p5BOfRadius r ≤ (0.290522730215 : ℝ) := by
  have hlow0 : (0 : ℝ) ≤ p5RadiusLower := by
    norm_num [p5RadiusLower]
  have hr0 : 0 ≤ r := le_trans hlow0 hrlo
  have h2lo := pow_le_pow_left₀ hlow0 hrlo 2
  have h3lo := pow_le_pow_left₀ hlow0 hrlo 3
  have h4lo := pow_le_pow_left₀ hlow0 hrlo 4
  have h5lo := pow_le_pow_left₀ hlow0 hrlo 5
  have h2hi := pow_le_pow_left₀ hr0 hrhi 2
  have h3hi := pow_le_pow_left₀ hr0 hrhi 3
  have h4hi := pow_le_pow_left₀ hr0 hrhi 4
  have h5hi := pow_le_pow_left₀ hr0 hrhi 5
  dsimp [p5RadiusLower, p5RadiusUpper] at hrlo hrhi h2lo h3lo h4lo h5lo h2hi h3hi h4hi h5hi
  -- `norm_num1` simplifies the constant rational powers without changing
  -- the variable power terms.
  norm_num at h2lo h3lo h4lo h5lo h2hi h3hi h4hi h5hi
  constructor
  · unfold p5AOfRadius
    linarith only [hrlo, hrhi, h2lo, h2hi, h3lo, h3hi,
      h4lo, h4hi, h5lo, h5hi]
  constructor
  · unfold p5AOfRadius
    linarith only [hrlo, hrhi, h2lo, h2hi, h3lo, h3hi,
      h4lo, h4hi, h5lo, h5hi]
  constructor
  · unfold p5BOfRadius
    linarith only [hrlo, hrhi, h2lo, h2hi, h3lo, h3hi,
      h4lo, h4hi, h5lo, h5hi]
  · unfold p5BOfRadius
    linarith only [hrlo, hrhi, h2lo, h2hi, h3lo, h3hi,
      h4lo, h4hi, h5lo, h5hi]

/-- Exact algebraic existence: all three contact equations and every
coordinate enclosure follow without any external root or geometry axiom. -/
theorem p5_exact_contact_parameters_exist :
    ∃ a b r : ℝ, fiveContactEquations a b r ∧ realParameterBox a b r := by
  obtain ⟨r, hrlo, hrhi, hroot⟩ := p5_radius_root_exists
  refine ⟨p5AOfRadius r, p5BOfRadius r, r,
    p5_contact_equations_of_radius_root r hroot, ?_⟩
  obtain ⟨haL, haH, hbL, hbH⟩ :=
    p5_reconstructed_parameters_in_box r hrlo hrhi
  change (0.148247326390 : ℝ) ≤ p5AOfRadius r ∧
    p5AOfRadius r ≤ (0.148247326430 : ℝ) ∧
    (0.290522730210 : ℝ) ≤ p5BOfRadius r ∧
    p5BOfRadius r ≤ (0.290522730215 : ℝ) ∧
    (0.326160584003 : ℝ) ≤ r ∧ r ≤ (0.326160584004 : ℝ)
  refine ⟨haL, haH, hbL, hbH, ?_, ?_⟩
  · have h : (0.326160584003 : ℝ) ≤ p5RadiusLower := by
      norm_num [p5RadiusLower]
    exact le_trans h hrlo
  · have h : p5RadiusUpper ≤ (0.326160584004 : ℝ) := by
      norm_num [p5RadiusUpper]
    exact le_trans hrhi h

/-- Unconditional existence of a common strict-descent perturbation for
any finite demand set in the unit square, using this exact layout. -/
theorem p5_finite_demand_strict_descent (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ a b r t : ℝ,
      fiveContactEquations a b r ∧ realParameterBox a b r ∧ 0 < t ∧
      ∀ x ∈ V, ∃ i : Fin 5,
        sqDist x (moveCenters (realFiveCenters a b r)
          realFiveDirections t i) < r^2 := by
  obtain ⟨a, b, r, he, hbox⟩ := p5_exact_contact_parameters_exist
  obtain ⟨t, ht, hstrict⟩ :=
    p5_nonattainment_from_contact_equations a b r he hbox V hV
  exact ⟨a, b, r, t, he, hbox, ht, hstrict⟩

#check p5_radius_root_exists
#check p5_contact_equations_of_radius_root
#check p5_reconstructed_parameters_in_box
#check p5_exact_contact_parameters_exist
#check p5_finite_demand_strict_descent
#print axioms p5_radius_root_exists
#print axioms p5_contact_equations_of_radius_root
#print axioms p5_reconstructed_parameters_in_box
#print axioms p5_exact_contact_parameters_exist
#print axioms p5_finite_demand_strict_descent


-- Part X. Facility feasibility and a common strict finite-demand radius.
-- All preceding declarations are retained unchanged.  This part makes the
-- finite-escape argument compatible with facilities constrained to [0,1]^2.

/-- The finite-escape step may be chosen below any prescribed positive cap.
This is the bounded version of `finite_demand_escape`; the same local
certificates work for *every* sufficiently small positive perturbation. -/
theorem finite_demand_escape_with_cap
    (F D : Fin 5 → RealPoint) (C V : Finset RealPoint)
    (R cap : ℝ) (hcap : 0 < cap)
    (hcontacts : ∀ x ∈ C, ∃ i : Fin 5,
      sqDist x (F i) = R^2 ∧ dotSlope x (F i) (D i) < 0)
    (hrest : ∀ x ∈ V, x ∉ C →
      ∃ i : Fin 5, sqDist x (F i) < R^2) :
    ∃ t : ℝ, 0 < t ∧ t < cap ∧
      ∀ x ∈ V, ∃ i : Fin 5,
        sqDist x (moveCenters F D t i) < R^2 := by
  let P : RealPoint → ℝ → Prop := fun x t =>
    ∃ i : Fin 5, sqDist x (moveCenters F D t i) < R^2
  have hlocal : ∀ x ∈ V, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → P x t := by
    intro x hx
    by_cases hxc : x ∈ C
    · obtain ⟨i, hon, hslope⟩ := hcontacts x hxc
      obtain ⟨δ, hδ, he⟩ := critical_contact_escapes F D x i R hon hslope
      exact ⟨δ, hδ, fun t ht htd => ⟨i, he t ht htd⟩⟩
    · obtain ⟨i, hstrict⟩ := hrest x hx hxc
      obtain ⟨δ, hδ, he⟩ :=
        noncritical_point_stays_covered F D x i R hstrict
      exact ⟨δ, hδ, fun t ht htd => ⟨i, he t ht htd⟩⟩
  obtain ⟨δ, hδ, hall⟩ := uniform_step_for_finite_set P V hlocal
  let t : ℝ := min δ cap / 2
  have hmin : 0 < min δ cap := lt_min hδ hcap
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have htd : t < δ := by
    have hh := min_le_left δ cap
    dsimp [t]
    linarith
  have htc : t < cap := by
    have hh := min_le_right δ cap
    dsimp [t]
    linarith
  refine ⟨t, ht, htc, ?_⟩
  intro x hx
  exact hall t ht htd x hx

/-- For the certified parameter box, all five displaced facilities remain
in the unit square for every perturbation from 0 through 1/10.  The bound
is deliberately coarse and is proved by rational linear arithmetic. -/
theorem p5_moved_centers_in_unit_square
    (a b r t : ℝ) (hbox : realParameterBox a b r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (1/10 : ℝ)) (i : Fin 5) :
    inUnitSquare (moveCenters (realFiveCenters a b r)
      realFiveDirections t i) := by
  rcases hbox with ⟨haL, haH, hbL, hbH, hrL, hrH⟩
  fin_cases i
  all_goals
    dsimp [inUnitSquare, moveCenters, realFiveCenters, realFiveDirections]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The exact five-facility layout strictly covers any prescribed finite
demand set at some perturbation smaller than 1/10. -/
theorem p5_nonattainment_with_small_step
    (a b r : ℝ) (he : fiveContactEquations a b r)
    (hbox : realParameterBox a b r)
    (V : Finset RealPoint) (hV : ∀ x ∈ V, inUnitSquare x) :
    ∃ t : ℝ, 0 < t ∧ t < (1/10 : ℝ) ∧
      ∀ x ∈ V, ∃ i : Fin 5,
        sqDist x (moveCenters (realFiveCenters a b r)
          realFiveDirections t i) < r^2 := by
  have hcontact : ∀ x ∈ tenContactSet a b, ∃ i : Fin 5,
      sqDist x (realFiveCenters a b r i) = r^2 ∧
      dotSlope x (realFiveCenters a b r i) (realFiveDirections i) < 0 := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
    subst x
    exact ⟨realContactAssignment k,
      ten_contacts_are_at_radius a b r he k,
      ten_contact_slopes_are_negative a b r hbox k⟩
  have hcomplete : ∀ x : RealPoint,
      inUnitSquare x → x ∉ tenContactSet a b →
      ∃ i : Fin 5, sqDist x (realFiveCenters a b r i) < r^2 :=
    p5_geometric_completeness_from_triangles a b r
      (p5TrianglesCoverSquare_of_parameterBox a b r hbox)
      (p5_vertex_certificate_of_equations a b r he hbox)
  apply finite_demand_escape_with_cap
    (realFiveCenters a b r) realFiveDirections
    (tenContactSet a b) V r (1/10) (by norm_num)
  · exact hcontact
  · intro x hx hxc
    exact hcomplete x (hV x hx) hxc

/-- A finite set of strictly covered demands has a single nonnegative
squared-radius upper bound that is strictly below the original bound.
This proof also handles the empty demand set. -/
theorem p5_uniform_squared_radius_of_finite_cover
    (F : Fin 5 → RealPoint) (R : ℝ) (hR : 0 < R^2) :
    ∀ (V : Finset RealPoint),
      (∀ x ∈ V, ∃ i : Fin 5, sqDist x (F i) < R^2) →
      ∃ s : ℝ, 0 ≤ s ∧ s < R^2 ∧
        ∀ x ∈ V, ∃ i : Fin 5, sqDist x (F i) ≤ s := by
  classical
  intro V
  induction V using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨0, le_refl 0, hR, ?_⟩
      intro x hx
      simp at hx
  | @insert x S hx ih =>
      intro hstrict
      have htail : ∀ y ∈ S, ∃ i : Fin 5, sqDist y (F i) < R^2 := by
        intro y hy
        exact hstrict y (Finset.mem_insert_of_mem hy)
      obtain ⟨s, hs0, hsR, hscov⟩ := ih htail
      obtain ⟨i, hi⟩ := hstrict x (Finset.mem_insert_self x S)
      refine ⟨max s (sqDist x (F i)), ?_, ?_, ?_⟩
      · exact le_trans hs0 (le_max_left _ _)
      · exact max_lt hsR hi
      · intro y hy
        rcases Finset.mem_insert.mp hy with heq | hmem
        · subst y
          exact ⟨i, le_max_right _ _⟩
        · obtain ⟨j, hj⟩ := hscov y hmem
          exact ⟨j, le_trans hj (le_max_left _ _)⟩

/-- One fixed *exact* reference radius works for ALL finite subsets of the
square. Each demand set has five square-feasible facilities and a common
squared covering radius strictly below that reference squared radius. -/
theorem p5_fixed_reference_strict_finite_demand_cover :
    ∃ a b r : ℝ,
      fiveContactEquations a b r ∧ realParameterBox a b r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ∃ F : Fin 5 → RealPoint,
          (∀ i, inUnitSquare (F i)) ∧
          ∃ s : ℝ, 0 ≤ s ∧ s < r^2 ∧
            ∀ x ∈ V, ∃ i : Fin 5, sqDist x (F i) ≤ s := by
  obtain ⟨a, b, r, he, hbox⟩ := p5_exact_contact_parameters_exist
  refine ⟨a, b, r, he, hbox, ?_⟩
  intro V hV
  obtain ⟨t, ht0, htcap, hstrict⟩ :=
    p5_nonattainment_with_small_step a b r he hbox V hV
  let F : Fin 5 → RealPoint :=
    moveCenters (realFiveCenters a b r) realFiveDirections t
  have hF : ∀ i, inUnitSquare (F i) := by
    intro i
    exact p5_moved_centers_in_unit_square a b r t hbox
      (le_of_lt ht0) (le_of_lt htcap) i
  have hrpos : 0 < r := by
    rcases hbox with ⟨_, _, _, _, hrL, _⟩
    linarith
  have hrsq : 0 < r^2 := pow_pos hrpos 2
  obtain ⟨s, hs0, hslt, hsCov⟩ :=
    p5_uniform_squared_radius_of_finite_cover F r hrsq V hstrict
  exact ⟨F, hF, s, hs0, hslt, hsCov⟩

/-- The same result in Euclidean rather than squared Euclidean radius.
The bound r is chosen once, independently of the finite demand set. -/
theorem p5_fixed_reference_strict_euclidean_cover :
    ∃ a b r : ℝ,
      fiveContactEquations a b r ∧ realParameterBox a b r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ∃ F : Fin 5 → RealPoint,
          (∀ i, inUnitSquare (F i)) ∧
          ∃ radius : ℝ, 0 ≤ radius ∧ radius < r ∧
            ∀ x ∈ V, ∃ i : Fin 5,
              Real.sqrt (sqDist x (F i)) ≤ radius := by
  obtain ⟨a, b, r, he, hbox, hall⟩ :=
    p5_fixed_reference_strict_finite_demand_cover
  refine ⟨a, b, r, he, hbox, ?_⟩
  intro V hV
  obtain ⟨F, hF, s, hs0, hslt, hCov⟩ := hall V hV
  refine ⟨F, hF, Real.sqrt s, Real.sqrt_nonneg s, ?_, ?_⟩
  · have hr0 : 0 ≤ r := by
      rcases hbox with ⟨_, _, _, _, hrL, _⟩
      linarith
    have hsr : Real.sqrt s < Real.sqrt (r^2) :=
      Real.sqrt_lt_sqrt hs0 hslt
    rw [Real.sqrt_sq hr0] at hsr
    exact hsr
  · intro x hx
    obtain ⟨i, hi⟩ := hCov x hx
    exact ⟨i, Real.sqrt_le_sqrt hi⟩

/-- The unperturbed certified layout is square-feasible and covers the
ENTIRE unit square at squared radius r².  This is a covering certificate,
not a proof that r is the globally smallest possible area radius. -/
theorem p5_area_candidate_covers_square
    (a b r : ℝ) (he : fiveContactEquations a b r)
    (hbox : realParameterBox a b r) :
    (∀ i : Fin 5, inUnitSquare (realFiveCenters a b r i)) ∧
    (∀ x : RealPoint, inUnitSquare x →
      ∃ i : Fin 5, sqDist x (realFiveCenters a b r i) ≤ r^2) := by
  constructor
  · intro i
    have h := p5_moved_centers_in_unit_square a b r 0 hbox
      (by norm_num) (by norm_num) i
    simpa [moveCenters] using h
  · intro x hx
    by_cases hc : x ∈ tenContactSet a b
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
      subst x
      exact ⟨realContactAssignment k,
        le_of_eq (ten_contacts_are_at_radius a b r he k)⟩
    · obtain ⟨i, hi⟩ :=
        p5_geometric_completeness_from_triangles a b r
          (p5TrianglesCoverSquare_of_parameterBox a b r hbox)
          (p5_vertex_certificate_of_equations a b r he hbox)
          x hx hc
      exact ⟨i, le_of_lt hi⟩

/-- A single exact five-facility layout covers the area at radius r, while
EVERY finite demand set has another square-feasible five-facility solution
at a strictly smaller Euclidean radius.  The additional identification of
r with the *optimal area radius* remains a separate mathematical task. -/
theorem p5_area_candidate_and_finite_improvement :
    ∃ a b r : ℝ,
      fiveContactEquations a b r ∧ realParameterBox a b r ∧
      (∀ i : Fin 5, inUnitSquare (realFiveCenters a b r i)) ∧
      (∀ x : RealPoint, inUnitSquare x →
        ∃ i : Fin 5, sqDist x (realFiveCenters a b r i) ≤ r^2) ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ∃ F : Fin 5 → RealPoint,
          (∀ i, inUnitSquare (F i)) ∧
          ∃ radius : ℝ, 0 ≤ radius ∧ radius < r ∧
            ∀ x ∈ V, ∃ i : Fin 5,
              Real.sqrt (sqDist x (F i)) ≤ radius := by
  obtain ⟨a, b, r, he, hbox, hfinite⟩ :=
    p5_fixed_reference_strict_euclidean_cover
  obtain ⟨hcenters, harea⟩ := p5_area_candidate_covers_square a b r he hbox
  exact ⟨a, b, r, he, hbox, hcenters, harea, hfinite⟩

#check finite_demand_escape_with_cap
#check p5_moved_centers_in_unit_square
#check p5_nonattainment_with_small_step
#check p5_uniform_squared_radius_of_finite_cover
#check p5_fixed_reference_strict_finite_demand_cover
#check p5_fixed_reference_strict_euclidean_cover
#check p5_area_candidate_covers_square
#check p5_area_candidate_and_finite_improvement
#print axioms finite_demand_escape_with_cap
#print axioms p5_moved_centers_in_unit_square
#print axioms p5_nonattainment_with_small_step
#print axioms p5_uniform_squared_radius_of_finite_cover
#print axioms p5_fixed_reference_strict_finite_demand_cover
#print axioms p5_fixed_reference_strict_euclidean_cover
#print axioms p5_area_candidate_covers_square
#print axioms p5_area_candidate_and_finite_improvement


-- Part IX. Variational formulation of the five-center nonattainment claim.
-- All statements below use Euclidean radii and square-feasible facilities.
-- They preserve the logical distinction between a certified upper bound
-- and the globally optimal area-covering radius.

/-- Five square-feasible facilities cover the whole unit square at radius `r`.
    The radius is nonnegative, and distances are ordinary Euclidean distances. -/
def p5AreaCoverAt (r : ℝ) : Prop :=
  0 ≤ r ∧
    ∃ F : Fin 5 → RealPoint,
      (∀ i : Fin 5, inUnitSquare (F i)) ∧
      ∀ x : RealPoint, inUnitSquare x →
        ∃ i : Fin 5, Real.sqrt (sqDist x (F i)) ≤ r

/-- Five square-feasible facilities cover a finite demand set at radius `r`. -/
def p5FiniteCoverAt (V : Finset RealPoint) (r : ℝ) : Prop :=
  0 ≤ r ∧
    ∃ F : Fin 5 → RealPoint,
      (∀ i : Fin 5, inUnitSquare (F i)) ∧
      ∀ x ∈ V, ∃ i : Fin 5, Real.sqrt (sqDist x (F i)) ≤ r

/-- `r` is the minimum feasible radius for covering the entire square. -/
def p5AreaOptimalRadius (r : ℝ) : Prop :=
  p5AreaCoverAt r ∧
    ∀ q : ℝ, p5AreaCoverAt q → r ≤ q

/-- Convert the exact squared-radius area certificate to Euclidean radii. -/
theorem p5_area_cover_at_certified_radius
    (a b r : ℝ) (he : fiveContactEquations a b r)
    (hbox : realParameterBox a b r) :
    p5AreaCoverAt r := by
  obtain ⟨hfac, hcover⟩ := p5_area_candidate_covers_square a b r he hbox
  have hr0 : 0 ≤ r := by
    rcases hbox with ⟨_, _, _, _, hrlo, _⟩
    linarith
  refine ⟨hr0, realFiveCenters a b r, hfac, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  refine ⟨i, ?_⟩
  have hroot := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_sq hr0] at hroot
  exact hroot

/-- Unconditional reference-radius gap: a certified area cover at radius `r`
    exists, yet every finite demand set admits a strictly better feasible
    five-center cover.  This does *not* identify `r` with the area optimum. -/
theorem p5_reference_radius_gap :
    ∃ a b r : ℝ,
      fiveContactEquations a b r ∧
      realParameterBox a b r ∧
      p5AreaCoverAt r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ∃ q : ℝ, q < r ∧ p5FiniteCoverAt V q := by
  obtain ⟨a, b, r, he, hbox, hfinite⟩ :=
    p5_fixed_reference_strict_euclidean_cover
  refine ⟨a, b, r, he, hbox,
    p5_area_cover_at_certified_radius a b r he hbox, ?_⟩
  intro V hV
  obtain ⟨F, hF, q, hq0, hqr, hcover⟩ := hfinite V hV
  exact ⟨q, hqr, hq0, F, hF, hcover⟩

/-- No finite set certifies the *reference* radius as a lower bound for the
    five-center minimax problem.  This is proved without global optimality. -/
theorem p5_no_finite_sample_forces_reference_radius :
    ∃ r : ℝ,
      p5AreaCoverAt r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ¬ (∀ q : ℝ, p5FiniteCoverAt V q → r ≤ q) := by
  obtain ⟨a, b, r, he, hbox, harea, hfinite⟩ := p5_reference_radius_gap
  refine ⟨r, harea, ?_⟩
  intro V hV hminimal
  obtain ⟨q, hqr, hqcover⟩ := hfinite V hV
  have hmin := hminimal q hqcover
  linarith

/-- The remaining five-circle covering theorem, stated as an explicit
    mathematical hypothesis.  This is NOT introduced as an axiom:
    Step 9 proves consequences conditional on it.
    It says that every square-feasible area covering has radius at least
    the algebraic five-center reference radius. -/
def p5GlobalFiveCircleLowerBound : Prop :=
  ∀ (a b r : ℝ),
    fiveContactEquations a b r →
    realParameterBox a b r →
    ∀ q : ℝ, p5AreaCoverAt q → r ≤ q

/-- The published five-circle lower bound, if formalized as the preceding
    proposition, identifies our algebraic reference radius with the true
    optimal area radius. -/
theorem p5_reference_radius_optimal_of_global_lower_bound
    (hglobal : p5GlobalFiveCircleLowerBound) :
    ∃ r : ℝ, p5AreaOptimalRadius r := by
  obtain ⟨a, b, r, he, hbox, harea, _⟩ := p5_reference_radius_gap
  exact ⟨r, harea, hglobal a b r he hbox⟩

/-- The precise p = 5 nonattainment statement.  Its sole extra hypothesis
    is the universal area-covering lower bound above; all remaining parts
    have been proved in Steps 1--8. -/
theorem p5_nonattainment_of_global_lower_bound
    (hglobal : p5GlobalFiveCircleLowerBound) :
    ∃ r : ℝ,
      p5AreaOptimalRadius r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ∃ q : ℝ, q < r ∧ p5FiniteCoverAt V q := by
  obtain ⟨a, b, r, he, hbox, harea, hfinite⟩ := p5_reference_radius_gap
  exact ⟨r, ⟨harea, hglobal a b r he hbox⟩, hfinite⟩

/-- Equivalent certificate-exclusion formulation: no finite set in the
    square has a five-center optimal radius equal to the area optimum. -/
theorem p5_no_finite_set_attains_area_optimal_radius
    (hglobal : p5GlobalFiveCircleLowerBound) :
    ∃ r : ℝ,
      p5AreaOptimalRadius r ∧
      ∀ (V : Finset RealPoint),
        (∀ x ∈ V, inUnitSquare x) →
        ¬ (∀ q : ℝ, p5FiniteCoverAt V q → r ≤ q) := by
  obtain ⟨r, hopt, hfinite⟩ :=
    p5_nonattainment_of_global_lower_bound hglobal
  refine ⟨r, hopt, ?_⟩
  intro V hV hminimal
  obtain ⟨q, hqr, hcover⟩ := hfinite V hV
  have hmin := hminimal q hcover
  linarith

#check p5AreaCoverAt
#check p5FiniteCoverAt
#check p5AreaOptimalRadius
#check p5GlobalFiveCircleLowerBound
#check p5_area_cover_at_certified_radius
#check p5_reference_radius_gap
#check p5_no_finite_sample_forces_reference_radius
#check p5_reference_radius_optimal_of_global_lower_bound
#check p5_nonattainment_of_global_lower_bound
#check p5_no_finite_set_attains_area_optimal_radius
#print axioms p5_area_cover_at_certified_radius
#print axioms p5_reference_radius_gap
#print axioms p5_no_finite_sample_forces_reference_radius
#print axioms p5_reference_radius_optimal_of_global_lower_bound
#print axioms p5_nonattainment_of_global_lower_bound
#print axioms p5_no_finite_set_attains_area_optimal_radius

/-!
## Published global optimality and formally verified algebraic linkage

External mathematical input:

A. Heppes and H. Melissen,
Covering a Rectangle with Equal Circles,
Periodica Mathematica Hungarica 34 (1997), 65--81.
Theorem 5, Section 8, p. 72.
DOI: 10.1023/A:1004224507766.

For the unit square, the published theorem identifies the optimal
five-circle radius as the smallest positive root of the sextic.

The algebraic identification of our certified root with that smallest
positive root is proved below, independently of the external theorem.
-/

/-- The certified radius is the smallest positive root of the
published sextic. -/
theorem p5_certified_root_is_smallest
    (r : Real)
    (hlo : p5RadiusLower <= r)
    (hhi : r <= p5RadiusUpper)
    (hroot : p5RadiusPolynomial r = 0) :
    0 < r /\ P5RootCertificate.P r = 0 /\
      forall z : Real,
        0 < z -> P5RootCertificate.P z = 0 -> r <= z := by
  have hr0 : 0 < r := by
    have h : 0 < p5RadiusLower := by
      norm_num [p5RadiusLower]
    exact lt_of_lt_of_le h hlo
  have hr1 : r <= 1/3 := by
    have h : p5RadiusUpper <= (1/3 : Real) := by
      norm_num [p5RadiusUpper]
    exact le_trans hhi h
  have hp : P5RootCertificate.P r = 0 := by
    simpa [P5RootCertificate.P, p5RadiusPolynomial] using hroot
  exact ⟨hr0, hp,
    P5RootCertificate.smallest_positive_root r hr0 hr1 hp⟩

/-- The exact reconstructed parameters, retaining the certified
smallest-positive-root property. -/
theorem p5_exact_smallest_root_parameters_exist :
    exists a b r : Real,
      fiveContactEquations a b r /\
      realParameterBox a b r /\
      0 < r /\
      P5RootCertificate.P r = 0 /\
      forall z : Real,
        0 < z -> P5RootCertificate.P z = 0 -> r <= z := by
  obtain ⟨r, hrlo, hrhi, hroot⟩ := p5_radius_root_exists
  obtain ⟨haL, haH, hbL, hbH⟩ :=
    p5_reconstructed_parameters_in_box r hrlo hrhi
  have hbox : realParameterBox (p5AOfRadius r)
      (p5BOfRadius r) r := by
    change (0.148247326390 : Real) <= p5AOfRadius r /\
      p5AOfRadius r <= (0.148247326430 : Real) /\
      (0.290522730210 : Real) <= p5BOfRadius r /\
      p5BOfRadius r <= (0.290522730215 : Real) /\
      (0.326160584003 : Real) <= r /\
      r <= (0.326160584004 : Real)
    refine ⟨haL, haH, hbL, hbH, ?_, ?_⟩
    · exact le_trans
        (show (0.326160584003 : Real) <= p5RadiusLower by
          norm_num [p5RadiusLower]) hrlo
    · exact le_trans hrhi
        (show p5RadiusUpper <= (0.326160584004 : Real) by
          norm_num [p5RadiusUpper])
  exact ⟨p5AOfRadius r, p5BOfRadius r, r,
    p5_contact_equations_of_radius_root r hroot,
    hbox, p5_certified_root_is_smallest r hrlo hrhi hroot⟩

/-- The published lower bound, expressed directly in terms of the
smallest positive root of the published sextic. -/
def p5PublishedLowerBound : Prop :=
  forall r : Real,
    0 < r ->
    P5RootCertificate.P r = 0 ->
    (forall z : Real,
      0 < z -> P5RootCertificate.P z = 0 -> r <= z) ->
    forall q : Real, p5AreaCoverAt q -> r <= q

/-- The sole external mathematical input:
Heppes and Melissen (1997), Theorem 5, specialized to the unit square.

No algebraic root identification or finite-demand improvement
is included in this external axiom. -/
axiom heppes_melissen_1997_five_circle_lower_bound :
    p5PublishedLowerBound

#print axioms p5_certified_root_is_smallest
#print axioms p5_exact_smallest_root_parameters_exist



/-!
## Final exact nonattainment theorems

The conditional theorem below requires only the published
global lower bound as an explicit hypothesis.

The subsequent literature-dependent theorem discharges that
hypothesis using the named Heppes--Melissen external axiom.
-/

/-- Every finite demand set admits a strictly smaller radius
than any reference configuration satisfying the certified
contact equations and parameter box. -/
theorem p5_finite_cover_below_certified_radius
    (a b r : Real)
    (he : fiveContactEquations a b r)
    (hbox : realParameterBox a b r)
    (V : Finset RealPoint)
    (hV : ∀ x ∈ V, inUnitSquare x) :
    exists q : Real, q < r /\ p5FiniteCoverAt V q := by
  have hr : 0 < r := by
    rcases hbox with ⟨_, _, _, _, hlo, _⟩
    linarith
  obtain ⟨t, ht, htcap, hstrict⟩ :=
    p5_nonattainment_with_small_step a b r he hbox V hV
  let F := moveCenters (realFiveCenters a b r)
    realFiveDirections t
  have hF : forall i : Fin 5, inUnitSquare (F i) := by
    intro i
    exact p5_moved_centers_in_unit_square a b r t hbox
      (le_of_lt ht) (le_of_lt htcap) i
  have hrsq : 0 < r^2 := by positivity
  obtain ⟨s, hs0, hsr, hcover⟩ :=
    p5_uniform_squared_radius_of_finite_cover F r hrsq V hstrict
  have hq0 : 0 <= Real.sqrt s := Real.sqrt_nonneg s
  have hqsq : (Real.sqrt s)^2 = s := Real.sq_sqrt hs0
  have hqr : Real.sqrt s < r := by
    by_contra hn
    have hle : r <= Real.sqrt s := le_of_not_gt hn
    have hmul := mul_nonneg
      (sub_nonneg.mpr hle)
      (show 0 <= Real.sqrt s + r by linarith)
    nlinarith only [hmul, hqsq, hsr]
  refine ⟨Real.sqrt s, hqr, hq0, F, hF, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact ⟨i, Real.sqrt_le_sqrt hi⟩

/-- Exact optimality and finite nonattainment, conditional
only on the published smallest-positive-root lower bound. -/
theorem p5_nonattainment_of_published_lower_bound
    (hglobal : p5PublishedLowerBound) :
    exists a b r : Real,
      fiveContactEquations a b r /\
      realParameterBox a b r /\
      0 < r /\
      P5RootCertificate.P r = 0 /\
      (forall z : Real,
        0 < z -> P5RootCertificate.P z = 0 -> r <= z) /\
      p5AreaOptimalRadius r /\
      forall V : Finset RealPoint,
        (∀ x ∈ V, inUnitSquare x) ->
        exists q : Real, q < r /\ p5FiniteCoverAt V q := by
  obtain ⟨a, b, r, he, hbox, hr0, hp, hmin⟩ :=
    p5_exact_smallest_root_parameters_exist
  refine ⟨a, b, r, he, hbox, hr0, hp, hmin, ?_, ?_⟩
  · exact ⟨p5_area_cover_at_certified_radius a b r he hbox,
      hglobal r hr0 hp hmin⟩
  · intro V hV
    exact p5_finite_cover_below_certified_radius
      a b r he hbox V hV

/-- Authoritative final theorem for p = 5.

The exact area optimum is the smallest positive root of the
published sextic. Every finite demand set admits a strictly
smaller covering radius.

The sole nonstandard axiom is the published global lower
bound of Heppes and Melissen (1997), Theorem 5.
-/
theorem p5_nonattainment_exact_radius_with_published_optimality :
    exists a b r : Real,
      fiveContactEquations a b r /\
      realParameterBox a b r /\
      0 < r /\
      P5RootCertificate.P r = 0 /\
      (forall z : Real,
        0 < z -> P5RootCertificate.P z = 0 -> r <= z) /\
      p5AreaOptimalRadius r /\
      forall V : Finset RealPoint,
        (∀ x ∈ V, inUnitSquare x) ->
        exists q : Real, q < r /\ p5FiniteCoverAt V q := by
  exact p5_nonattainment_of_published_lower_bound
    heppes_melissen_1997_five_circle_lower_bound

/-- Equivalent exclusion of finite attainment. -/
theorem p5_no_finite_set_attains_area_radius_with_published_result :
    exists r : Real,
      p5AreaOptimalRadius r /\
      forall V : Finset RealPoint,
        (∀ x ∈ V, inUnitSquare x) ->
        Not (forall q : Real, p5FiniteCoverAt V q -> r <= q) := by
  obtain ⟨a, b, r, he, hbox, hr0, hp, hmin, hopt, hfinite⟩ :=
    p5_nonattainment_exact_radius_with_published_optimality
  refine ⟨r, hopt, ?_⟩
  intro V hV hforce
  obtain ⟨q, hqr, hq⟩ := hfinite V hV
  exact (not_le_of_gt hqr) (hforce q hq)

#check p5_nonattainment_of_published_lower_bound
#check p5_nonattainment_exact_radius_with_published_optimality
#check p5_no_finite_set_attains_area_radius_with_published_result

#print axioms p5_finite_cover_below_certified_radius
#print axioms p5_nonattainment_of_published_lower_bound
#print axioms p5_nonattainment_exact_radius_with_published_optimality
#print axioms p5_no_finite_set_attains_area_radius_with_published_result

end PcenterP5
