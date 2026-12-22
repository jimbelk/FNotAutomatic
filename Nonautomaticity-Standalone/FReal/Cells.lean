import FReal.Dyadic

noncomputable section
namespace FReal
structure Cell where
  a : ℤ
  n : ℕ
  deriving DecidableEq

namespace Cell
variable (I J : Cell)
def left := (I.a : ℝ) / 2^I.n
def right := ((I.a : ℝ)+1) / 2^I.n
def len := (1:ℝ) / 2^I.n
def closed := Set.Icc I.left I.right
def inside := Set.Ioo I.left I.right
theorem length_eq : I.right - I.left = I.len := by unfold right left len; ring
theorem positive : 0 < I.len := by unfold len; positivity
theorem lt : I.left < I.right := sub_pos.mp (I.length_eq.symm ▸ I.positive : 0 < I.right - I.left)
theorem left_grid : Grid I.n I.left := grid_iff.mpr ⟨I.a,rfl⟩
theorem right_grid : Grid I.n I.right := grid_iff.mpr ⟨I.a+1, by simp [right]⟩
theorem left_dyadic : Dyadic I.left := ⟨_,I.left_grid⟩
theorem right_dyadic : Dyadic I.right := ⟨_,I.right_grid⟩
theorem mem_iff {x : ℝ} : x ∈ I.inside ↔ (I.a:ℝ) < x*2^I.n ∧ x*2^I.n < I.a+1 := by
  unfold inside left right
  rw [Set.mem_Ioo, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]

theorem no_grid {x : ℝ} (hx : x ∈ I.inside) : ¬ Grid I.n x := by
  rintro ⟨z,hz⟩
  have h := I.mem_iff.mp hx
  rw [hz] at h
  have a : I.a < z := by exact_mod_cast h.1
  have b : z < I.a+1 := by exact_mod_cast h.2
  omega

theorem lt_depth {x : ℝ} (hx : x ∈ I.inside) (h : Dyadic x) : I.n < depth x :=
  lt_of_not_ge fun k => I.no_grid hx (h.depth_le.mp k)

theorem nested {x : ℝ} (hi : x ∈ I.inside) (hj : x ∈ J.inside) (h : J.n ≤ I.n) :
    I.closed ⊆ J.closed := by
  apply Set.Icc_subset_Icc
  · exact le_of_not_gt fun e => I.no_grid ⟨e,hj.1.trans hi.2⟩ (J.left_grid.mono h)
  · exact le_of_not_gt fun e => I.no_grid ⟨hi.1.trans hj.2,e⟩ (J.right_grid.mono h)

theorem trichotomy : Disjoint I.inside J.inside ∨ I.closed ⊆ J.closed ∨ J.closed ⊆ I.closed := by
  by_cases h : Disjoint I.inside J.inside
  · exact Or.inl h
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp h
  exact Or.inr ((le_total J.n I.n).imp (I.nested J hx hy) (J.nested I hy hx))

def atPoint (n : ℕ) (x : ℝ) : Cell := ⟨⌊x*2^n⌋,n⟩
theorem cover (n : ℕ) (x : ℝ) :
    (atPoint n x).left ≤ x ∧ x < (atPoint n x).right := by
  simp only [left,right,atPoint,div_le_iff₀ (by positivity : (0:ℝ)<2^n),
    lt_div_iff₀ (by positivity : (0:ℝ)<2^n)]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem integer_container : ∃ k : ℤ, I.closed ⊆ Set.Icc (k:ℝ) (k+1) := by
  refine ⟨⌊I.left⌋, Set.Icc_subset_Icc (Int.floor_le _) ?_⟩
  exact le_of_not_gt fun e => I.no_grid ⟨Int.lt_floor_add_one _,e⟩
    (by simpa using grid_int (⌊I.left⌋+1) I.n)

theorem within {a b : ℝ} (h : a < b) :
    ∃ I : Cell, a < I.left ∧ I.right < b := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < (b-a)/2 by linarith)
    (by norm_num : (1/2:ℝ)<1)
  let I := atPoint n ((a+b)/2)
  have hl : I.len < (b-a)/2 := by simpa [one_div_pow, len,I,atPoint] using hn
  have hc : I.left ≤ (a+b)/2 ∧ (a+b)/2 < I.right := cover _ _
  exact ⟨I, by linarith [I.length_eq], by linarith [I.length_eq]⟩

def translate (z : ℤ) : Cell := ⟨I.a + z*2^I.n,I.n⟩
def half : Cell := ⟨I.a,I.n+1⟩
def double : Cell := ⟨I.a,I.n-1⟩
theorem translate_ends (z : ℤ) :
    (I.translate z).left = I.left + z ∧ (I.translate z).right = I.right + z := by
  simp only [translate,left,right,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  constructor <;> field_simp
  ring

theorem half_ends : I.half.left = I.left/2 ∧ I.half.right = I.right/2 := by
  simp only [half,left,right,pow_succ] 
  constructor <;> ring

theorem double_ends (h : 0 < I.n) :
    I.double.left = 2*I.left ∧ I.double.right = 2*I.right := by
  obtain ⟨a,n⟩ := I
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ h)
  | succ n =>
    simp only [double,left,right,Nat.add_sub_cancel,pow_succ]
    constructor <;> field_simp

end Cell

theorem dense_dyadic : Dense {x : ℝ | Dyadic x} := by
  apply dense_of_exists_between
  intro a b h
  obtain ⟨I,ha,hb⟩ := Cell.within h
  exact ⟨I.left, I.left_dyadic, ha, I.lt.trans hb⟩
end FReal
