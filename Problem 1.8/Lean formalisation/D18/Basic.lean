import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The integer coordinate model for ℤ[√-2]. A square is allowed to be zero. -/
namespace D18

@[ext] structure R where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace R

instance : Zero R := ⟨⟨0, 0⟩⟩
instance : One R := ⟨⟨1, 0⟩⟩
instance : Add R := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg R := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul R := ⟨fun x y =>
  ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem zero_re : (0 : R).re = 0 := rfl
@[simp] theorem zero_im : (0 : R).im = 0 := rfl
@[simp] theorem one_re : (1 : R).re = 1 := rfl
@[simp] theorem one_im : (1 : R).im = 0 := rfl
@[simp] theorem add_re (x y : R) : (x+y).re = x.re+y.re := rfl
@[simp] theorem add_im (x y : R) : (x+y).im = x.im+y.im := rfl
@[simp] theorem neg_re (x : R) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : R) : (-x).im = -x.im := rfl
@[simp] theorem mul_re (x y : R) : (x*y).re = x.re*y.re - 2*x.im*y.im := rfl
@[simp] theorem mul_im (x y : R) : (x*y).im = x.re*y.im + x.im*y.re := rfl

instance : CommRing R := by
  refine {
    add := (· + ·), zero := 0, neg := Neg.neg, mul := (· * ·), one := 1
    nsmul := nsmulRec, zsmul := zsmulRec
    natCast := fun n => ⟨n, 0⟩
    intCast := fun z => ⟨z, 0⟩
    add_assoc := ?_, add_comm := ?_, add_zero := ?_, zero_add := ?_
    neg_add_cancel := ?_, mul_assoc := ?_, mul_comm := ?_
    mul_one := ?_, one_mul := ?_, zero_mul := ?_, mul_zero := ?_
    left_distrib := ?_, right_distrib := ?_ } <;>
    intros <;> apply R.ext <;> simp <;> ring

@[simp] theorem sub_re (x y : R) : (x-y).re = x.re-y.re := rfl
@[simp] theorem sub_im (x y : R) : (x-y).im = x.im-y.im := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : R).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : R).im = 0 := rfl
@[simp] theorem intCast_re (z : ℤ) : (z : R).re = z := rfl
@[simp] theorem intCast_im (z : ℤ) : (z : R).im = 0 := rfl
@[simp] theorem ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R).re = n := rfl
@[simp] theorem ofNat_im (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : R).im = 0 := rfl

instance : Nontrivial R := ⟨⟨0,1,by decide⟩⟩
instance : CharZero R where
  cast_injective _ _ h := by simpa using congrArg re h

end R

def norm (x : R) : ℤ := x.re^2 + 2*x.im^2

theorem norm_mul (x y : R) : norm (x*y) = norm x * norm y := by
  simp [norm]
  ring

def Square (x : R) : Prop := ∃ r : R, r*r = x

def Valid (a b c d : R) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Quad (n a b c d : R) : Prop :=
  Valid a b c d ∧ Square (a*b+n) ∧ Square (a*c+n) ∧ Square (a*d+n) ∧
  Square (b*c+n) ∧ Square (b*d+n) ∧ Square (c*d+n)

/-- The unit slice of the exceptional conic, at n = 8. -/
theorem unitConic {x y : R} (hq : x*x+x*y+y*y = 7)
    (hv : Valid 1 (x*x-8) (y*y-8) ((x+y)*(x+y)-8)) :
    Quad 8 1 (x*x-8) (y*y-8) ((x+y)*(x+y)-8) := by
  refine ⟨hv, ⟨x, by ring⟩, ⟨y, by ring⟩, ⟨x+y, by ring⟩,
    ⟨x*y+4, ?_⟩, ⟨x*x+x*y-4, ?_⟩, ⟨y*y+x*y-4, ?_⟩⟩
  all_goals linear_combination 8 * hq

end D18
