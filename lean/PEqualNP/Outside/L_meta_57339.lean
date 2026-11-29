import PEqualNP.Defs

/-
The gate bank and indexed sample reduction follow the project helpers
GraphSampleDistance, GraphSeedSamples, FiniteGateBank, CoverCircuitList
and LowMergeWires. Their occurrence semantics are re-established below
so the proof has no dependency outside the base definitions.
-/

namespace PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate

theorem empty (R : Nat → Prop) : ∀ j, j < 0 → R j :=
  fun j h => False.elim (Nat.not_lt_zero j h)

theorem snoc (R : Nat → Prop) (n : Nat)
    (prefixValid : ∀ j, j < n → R j) (lastValid : R n) :
    ∀ j, j < n+1 → R j := by
  intro j bound
  rcases Nat.lt_succ_iff_lt_or_eq.mp bound with below | same
  · exact prefixValid j below
  · subst j
    exact lastValid

end PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate

namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators

noncomputable section

abbrev W (n : Nat) := Finset (Fin n)

def low (A : Finset (W n)) (i : Fin n) : Finset (W n) := A.filter (fun x => i∉x)

def high (A : Finset (W n)) (i : Fin n) : Finset (W n) := A.filter (fun x => i∈x)

def insertStratum (A : Finset (W n)) (i : Fin n) : Prop :=
  ∀ x∈A, insert i x∈A

def eraseStratum (A : Finset (W n)) (i : Fin n) : Prop :=
  ∀ x∈A, x.erase i∈A

theorem high_image (A : Finset (W n)) (i : Fin n)
    (up : insertStratum A i) (dn : eraseStratum A i) :
    high A i = (low A i).image (insert i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp hx
    have lower : x.erase i∈low A i := Finset.mem_filter.mpr ⟨dn x ha, by simp⟩
    exact Finset.mem_image.mpr ⟨x.erase i,lower,Finset.insert_erase hi⟩
  · intro hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨up _ (Finset.mem_filter.mp hz).1,Finset.mem_insert_self _ _⟩

theorem split_sum (A : Finset (W n)) (i : Fin n)
    (up : insertStratum A i) (dn : eraseStratum A i) (f : W n → Nat) :
    A.sum f = (low A i).sum (fun x => f x + f (insert i x)) := by
  have injective : Set.InjOn (insert i) (↑(low A i) : Set (W n)) := by
    intro x hx y hy h
    have h₁ : i∉x := (Finset.mem_filter.mp hx).2
    have h₂ : i∉y := (Finset.mem_filter.mp hy).2
    simpa only [Finset.erase_insert h₁,Finset.erase_insert h₂] using congrArg (fun z : W n => z.erase i) h
  have partition : (high A i).sum f + (low A i).sum f = A.sum f := by
    exact Finset.sum_filter_add_sum_filter_not A (fun x => i∈x) f
  calc
    A.sum f = (low A i).sum f + (high A i).sum f := by rw [Nat.add_comm]; exact partition.symm
    _ = (low A i).sum (fun x => f x + f (insert i x)) := by
      rw [high_image A i up dn,Finset.sum_image injective,Finset.sum_add_distrib]

def compress (i : Fin n) (w : W n → Nat) (x : W n) : Nat :=
  if i∈x then min (w (x.erase i)) (w x) else max (w x) (w (insert i x))

theorem compress_low (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x) :
    compress i w x = max (w x) (w (insert i x)) := by simp [compress,h]

theorem compress_high (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x) :
    compress i w (insert i x) = min (w x) (w (insert i x)) := by
  simp [compress,Finset.erase_insert h]

private lemma sumMaxMin (a b : Nat) : max a b + min a b = a+b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,min_eq_left h,Nat.add_comm]
  · rw [max_eq_left h,min_eq_right h]

private lemma up_all (i : Fin n) : insertStratum Finset.univ i := by
  intro x hx
  exact Finset.mem_univ _

private lemma dn_all (i : Fin n) : eraseStratum Finset.univ i := by
  intro x hx
  exact Finset.mem_univ _

def mass (w : W n → Nat) : Nat := Finset.univ.sum w

def potency (w : W n → Nat) : Nat := Finset.univ.sum (fun x => w x * x.card)

theorem mass_compress (i : Fin n) (w : W n → Nat) : mass (compress i w) = mass w := by
  unfold mass
  rw [split_sum _ i (up_all i) (dn_all i) (compress i w),split_sum _ i (up_all i) (dn_all i) w]
  apply Finset.sum_congr rfl
  intro x hx
  have h : i∉x := (Finset.mem_filter.mp hx).2
  rw [compress_low i w h,compress_high i w h,sumMaxMin]

private lemma cost_of_pair (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x) :
    w x*x.card + w (insert i x)*(insert i x).card =
      (w x + w (insert i x))*x.card + w (insert i x) := by
  rw [Finset.card_insert_of_notMem h,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_assoc]

theorem potential_pair (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x) :
    (compress i w) x*x.card + (compress i w) (insert i x)*(insert i x).card ≤
      w x*x.card + w (insert i x)*(insert i x).card := by
  rw [cost_of_pair i (compress i w) h,cost_of_pair i w h,compress_low i w h,compress_high i w h,sumMaxMin]
  exact Nat.add_le_add_left (min_le_right _ _) _

theorem potential_pair_strict (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x)
    (bad : w x < w (insert i x)) :
    (compress i w) x*x.card + (compress i w) (insert i x)*(insert i x).card <
      w x*x.card + w (insert i x)*(insert i x).card := by
  rw [cost_of_pair i (compress i w) h,cost_of_pair i w h,compress_low i w h,compress_high i w h,sumMaxMin,min_eq_left bad.le]
  exact Nat.add_lt_add_left bad _

theorem potency_compress_lt (i : Fin n) (w : W n → Nat) {x : W n} (h : i∉x)
    (bad : w x < w (insert i x)) : potency (compress i w) < potency w := by
  unfold potency
  rw [split_sum _ i (up_all i) (dn_all i) (fun y => compress i w y * y.card),
    split_sum _ i (up_all i) (dn_all i) (fun y => w y * y.card)]
  apply Finset.sum_lt_sum
  · intro y hy
    exact potential_pair i w (Finset.mem_filter.mp hy).2
  · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,potential_pair_strict i w h bad⟩

end
end PEqualNP.Outside.L_meta_57339_aux.Compression


namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
noncomputable section

private lemma swap_min (a b c d : Nat) (hab : a≤b) (hdc : d≤c) :
    min a c + min b d ≤ min b c + min a d := by
  rcases le_total a d with h | h
  · rw [min_eq_left (h.trans hdc),min_eq_left h]
    have mono : min b d ≤ min b c := min_le_min_left b hdc
    omega
  · rw [min_eq_right (h.trans hab),min_eq_right h]
    have mono : min a c ≤ min b c := min_le_min_right c hab
    omega

theorem zip_min (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [max_eq_right hab,max_eq_right hcd,min_eq_left hab,min_eq_left hcd]
    omega
  · rw [max_eq_right hab,max_eq_left hdc,min_eq_left hab,min_eq_right hdc]
    exact swap_min a b c d hab hdc
  · rw [max_eq_left hba,max_eq_right hcd,min_eq_right hba,min_eq_left hcd]
    have e := swap_min b a d c hba hcd
    omega
  · rw [max_eq_left hba,max_eq_left hdc,min_eq_right hba,min_eq_right hdc]

def layer (i : Fin n) : Finset (W n) := low Finset.univ i

def margin (i : Fin n) (w : W n → Nat) : Nat :=
  (layer i).sum (fun x => min (w x) (w (insert i x)))

private lemma layer_absent (i : Fin n) {x : W n} (h : x∈layer i) : i∉x :=
  (Finset.mem_filter.mp h).2

private lemma layer_up (i j : Fin n) (ne : i≠j) : insertStratum (layer j) i := by
  intro x hx
  have h := layer_absent j hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change j∉insert i x
  simp [Finset.mem_insert,ne.symm,h]

private lemma layer_dn (i j : Fin n) : eraseStratum (layer j) i := by
  intro x hx
  have h := layer_absent j hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change j∉x.erase i
  exact fun hj => h (Finset.mem_of_mem_erase hj)

theorem margin_self (i : Fin n) (w : W n → Nat) : margin i w = margin i (compress i w) := by
  unfold margin
  apply Finset.sum_congr rfl
  intro x hx
  have h := layer_absent i hx
  rw [compress_low _ _ h,compress_high _ _ h]
  have sub : min (w x) (w (insert i x)) ≤ max (w x) (w (insert i x)) :=
    (min_le_left _ _).trans (le_max_left _ _)
  rw [min_eq_right sub]

theorem margin_other (i j : Fin n) (ne : i≠j) (w : W n → Nat) :
    margin j w ≤ margin j (compress i w) := by
  unfold margin
  rw [split_sum (layer j) i (layer_up i j ne) (layer_dn i j)
      (fun x => min (w x) (w (insert j x))),
    split_sum (layer j) i (layer_up i j ne) (layer_dn i j)
      (fun x => min (compress i w x) (compress i w (insert j x)))]
  apply Finset.sum_le_sum
  intro x hx
  have hi : i∉x := (Finset.mem_filter.mp hx).2
  have hij : i∉insert j x := by simp [Finset.mem_insert,ne,hi]
  rw [Finset.insert_comm j i x,compress_low _ _ hi,compress_high _ _ hi,
    compress_low _ _ hij,compress_high _ _ hij]
  exact zip_min _ _ _ _

theorem margin_compress (i j : Fin n) (w : W n → Nat) :
    margin j w ≤ margin j (compress i w) := by
  by_cases e : i=j
  · subst j
    exact (margin_self i w).le
  · exact margin_other i j e w

def down (w : W n → Nat) : Prop :=
  ∀ i x, i∉x → w (insert i x) ≤ w x

end
end PEqualNP.Outside.L_meta_57339_aux.Compression


namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
noncomputable section

private lemma strict_zip_of_opposite (a b c d : Nat) (ab : a+b=1) (cd : c+d=1)
    (opposite : a≠c) :
    min a c+min b d < min (max a b) (max c d)+min (min a b) (min c d) := by
  have shape : (a=0 ∧ b=1 ∧ c=1 ∧ d=0) ∨ (a=1 ∧ b=0 ∧ c=0 ∧ d=1) := by omega
  rcases shape with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> decide

theorem inverse_aligned (i j : Fin n) (different : i≠j) (w : W n → Nat)
    (x : W n) (xi : i∉x) (xj : j∉x)
    (singleton₁ : w x + w (insert i x)=1)
    (singleton₂ : w (insert j x)+w (insert i (insert j x))=1)
    (same : margin j (compress i w)=margin j w) :
    w x = w (insert j x) := by
  by_contra opposite
  have strict : margin j w < margin j (compress i w) := by
    unfold margin
    rw [split_sum (layer j) i (layer_up i j different) (layer_dn i j)
        (fun z => min (w z) (w (insert j z))),
      split_sum (layer j) i (layer_up i j different) (layer_dn i j)
        (fun z => min (compress i w z) (compress i w (insert j z)))]
    apply Finset.sum_lt_sum
    · intro y hy
      have yi : i∉y := (Finset.mem_filter.mp hy).2
      have yji : i∉insert j y := by simp [Finset.mem_insert,different,yi]
      rw [Finset.insert_comm j i y,compress_low _ _ yi,compress_high _ _ yi,
        compress_low _ _ yji,compress_high _ _ yji]
      exact zip_min _ _ _ _
    · refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,xj⟩,xi⟩,?_⟩
      have xji : i∉insert j x := by simp [Finset.mem_insert,different,xi]
      rw [Finset.insert_comm j i x,compress_low _ _ xi,compress_high _ _ xi,
        compress_low _ _ xji,compress_high _ _ xji]
      exact strict_zip_of_opposite _ _ _ _ singleton₁ singleton₂ opposite
  exact (not_lt_of_ge same.le) strict

end
end PEqualNP.Outside.L_meta_57339_aux.Compression


namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators

noncomputable section

def squareEdges (i j : Fin n) (w : W n → Nat) (x : W n) : Nat :=
  min (w x) (w (insert j x)) +
    min (w (insert i x)) (w (insert j (insert i x)))

private lemma margin_squares (i j : Fin n) (ne : i≠j) (w : W n → Nat) :
    margin j w = (low (layer j) i).sum (squareEdges i j w) := by
  unfold margin squareEdges
  exact split_sum _ i (layer_up i j ne) (layer_dn i j) _

theorem square_mono (i j : Fin n) (ne : i≠j) (w : W n → Nat) (x : W n) (xi : i∉x) :
    squareEdges i j w x ≤ squareEdges i j (compress i w) x := by
  have xij : i∉insert j x := by simp [Finset.mem_insert,ne,xi]
  unfold squareEdges
  rw [Finset.insert_comm j i x,compress_low _ _ xi,compress_high _ _ xi,
    compress_low _ _ xij,compress_high _ _ xij]
  exact zip_min _ _ _ _

theorem square_eq (i j : Fin n) (ne : i≠j) (w : W n → Nat) (x : W n) (xi : i∉x)
    (xj : j∉x) (same : margin j (compress i w)=margin j w) :
    squareEdges i j (compress i w) x = squareEdges i j w x := by
  apply le_antisymm _ (square_mono i j ne w x xi)
  by_contra! greater
  have strict : margin j w < margin j (compress i w) := by
    rw [margin_squares i j ne w,margin_squares i j ne (compress i w)]
    apply Finset.sum_lt_sum
    · intro y hy
      exact square_mono i j ne w y (Finset.mem_filter.mp hy).2
    · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,xj⟩,xi⟩,greater⟩
  exact (not_lt_of_ge same.le) strict

def projActive (i : Fin n) (w : W n → Nat) (x : W n) : Prop :=
  i∉x ∧ 0<w x+w (insert i x)

def projUp (i : Fin n) (w : W n → Nat) (x y : W n) : Prop :=
  i∉x ∧ ∃ j : Fin n, i≠j ∧ j∉x ∧ y=insert j x ∧ 0<squareEdges i j w x

def projAdj (i : Fin n) (w : W n → Nat) (x y : W n) : Prop :=
  projUp i w x y ∨ projUp i w y x

theorem proj_up_invariant (i : Fin n) (w : W n → Nat) (x y : W n)
    (same : ∀ j, margin j (compress i w)=margin j w) :
    projUp i (compress i w) x y ↔ projUp i w x y := by
  constructor
  · rintro ⟨xi,j,jne,xj,rfl,p⟩
    exact ⟨xi,j,jne,xj,rfl,by simpa only [square_eq i j jne w x xi xj (same j)] using p⟩
  · rintro ⟨xi,j,jne,xj,rfl,p⟩
    refine ⟨xi,j,jne,xj,rfl,?_⟩
    rw [square_eq i j jne w x xi xj (same j)]
    exact p

theorem proj_graph_invariant (i : Fin n) (w : W n → Nat)
    (same : ∀ j, margin j (compress i w)=margin j w) :
    projAdj i (compress i w)=projAdj i w := by
  funext x y
  exact propext (or_congr (proj_up_invariant i w x y same) (proj_up_invariant i w y x same))

def projSingleton (i : Fin n) (w : W n → Nat) (x : W n) : Prop :=
  w x+w (insert i x)=1

def singAdj (i : Fin n) (w : W n → Nat) (x y : W n) : Prop :=
  projAdj i w x y ∧ projSingleton i w x ∧ projSingleton i w y

theorem singleton_edge_align (i : Fin n) (w : W n → Nat)
    (same : ∀ j, margin j (compress i w)=margin j w) {x y : W n}
    (edge : singAdj i w x y) : w x=w y := by
  obtain ⟨left|right,sx,sy⟩ := edge
  · obtain ⟨xi,j,jne,xj,rfl,_⟩ := left
    exact inverse_aligned i j jne w x xi xj sx sy (same j)
  · obtain ⟨yi,j,jne,yj,rfl,_⟩ := right
    exact (inverse_aligned i j jne w y yi yj sy sx (same j)).symm

theorem singleton_component_align (i : Fin n) (w : W n → Nat)
    (same : ∀ j, margin j (compress i w)=margin j w) {x y : W n}
    (path : Relation.ReflTransGen (singAdj i w) x y) : w x=w y := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact ih.trans (singleton_edge_align i w same step)

end
end PEqualNP.Outside.L_meta_57339_aux.Compression



namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
noncomputable section

def flipChoice (i : Fin n) (w : W n → Nat) (x : W n) : Bool :=
  decide (w x < w (insert i x))

def reflect (i : Fin n) (choose : W n → Bool) (w : W n → Nat) (x : W n) : Nat :=
  if choose (x.erase i) then
    if i∈x then w (x.erase i) else w (insert i x)
  else w x

lemma reflect_low (i : Fin n) (choose : W n → Bool) (w : W n → Nat) (x : W n) (lo : i∉x) :
    reflect i choose w x = if choose x then w (insert i x) else w x := by
  simp [reflect,lo,Finset.erase_eq_of_notMem lo]

lemma reflect_high (i : Fin n) (choose : W n → Bool) (w : W n → Nat) (x : W n) (lo : i∉x) :
    reflect i choose w (insert i x) = if choose x then w x else w (insert i x) := by
  simp [reflect,Finset.erase_insert lo]

private lemma reflect_low_recovers (i : Fin n) (w : W n → Nat) (x : W n) (lo : i∉x) :
    reflect i (flipChoice i w) (compress i w) x=w x := by
  rw [reflect_low _ _ _ _ lo,compress_high _ _ lo,compress_low _ _ lo]
  by_cases flip : w x < w (insert i x)
  · simp [flipChoice,flip,min_eq_left flip.le]
  · simp [flipChoice,flip,max_eq_left (Nat.le_of_not_gt flip)]

private lemma reflect_high_recovers (i : Fin n) (w : W n → Nat) (x : W n) (lo : i∉x) :
    reflect i (flipChoice i w) (compress i w) (insert i x)=w (insert i x) := by
  rw [reflect_high _ _ _ _ lo,compress_low _ _ lo,compress_high _ _ lo]
  by_cases flip : w x < w (insert i x)
  · simp [flipChoice,flip,max_eq_right flip.le]
  · simp [flipChoice,flip,min_eq_right (Nat.le_of_not_gt flip)]

theorem reflect_recovers (i : Fin n) (w : W n → Nat) :
    reflect i (flipChoice i w) (compress i w)=w := by
  funext x
  by_cases hi : i∈x
  · have low : i∉x.erase i := by simp
    simpa only [Finset.insert_erase hi] using reflect_high_recovers i w (x.erase i) low
  · exact reflect_low_recovers i w x hi

theorem compressed_singletons (i : Fin n) (w : W n → Nat) (x : W n) :
    projSingleton i (compress i w) x ↔ projSingleton i w x := by
  by_cases high : i∈x
  · unfold projSingleton
    rw [Finset.insert_eq_of_mem high]
    omega
  · unfold projSingleton
    rw [compress_low _ _ high,compress_high _ _ high,sumMaxMin]

theorem singleton_graph_invariant (i : Fin n) (w : W n → Nat)
    (same : ∀ j, margin j (compress i w)=margin j w) :
    singAdj i (compress i w)=singAdj i w := by
  funext x y
  apply propext
  unfold singAdj
  rw [proj_graph_invariant i w same,compressed_singletons,compressed_singletons]

theorem reflect_same_choice (i : Fin n) (w : W n → Nat)
    (same : ∀ j, margin j (compress i w)=margin j w) (x y : W n)
    (path : Relation.ReflTransGen (singAdj i (compress i w)) x y)
    (sx : projSingleton i (compress i w) x) (sy : projSingleton i (compress i w) y) :
    flipChoice i w x = flipChoice i w y := by
  rw [singleton_graph_invariant i w same] at path
  have lower := singleton_component_align i w same path
  have c₁ := (compressed_singletons i w x).mp sx
  have c₂ := (compressed_singletons i w y).mp sy
  unfold projSingleton at c₁ c₂
  have upper : w (insert i x)=w (insert i y) := by omega
  unfold flipChoice
  rw [lower,upper]

end
end PEqualNP.Outside.L_meta_57339_aux.Compression




namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

abbrev W (n : Nat) := Finset (Fin n)
abbrev Rows (n : Nat) := Finset (W n)

def agree (D x y : W n) : Prop := ∀ i, i∉D → (i∈x ↔ i∈y)
def confined (D : W n) (A : Rows n) : Prop := ∀ x∈A, ∀ y∈A, agree D x y

lemma agree_mono {D E x y : W n} (sub : D⊆E) (e : agree D x y) : agree E x y :=
  fun i out => e i (fun inside => out (sub inside))

theorem union_confined (D T : W n) (A B : Rows n) (anchor : W n)
    (a : anchor∈A) (b : anchor∈B) (fa : confined D A) (fb : confined T B) :
    confined (D∪T) (A∪B) := by
  have pin (x : W n) (hx : x∈A∪B) : agree (D∪T) x anchor := by
    rcases Finset.mem_union.mp hx with al | br
    · exact agree_mono Finset.subset_union_left (fa x al anchor a)
    · exact agree_mono Finset.subset_union_right (fb x br anchor b)
  intro x hx y hy i off
  exact (pin x hx i off).trans (pin y hy i off).symm

theorem only_anchor_overlap (D T : W n) (A B : Rows n) (anchor : W n)
    (a : anchor∈A) (b : anchor∈B) (fa : confined D A) (fb : confined T B)
    (dis : Disjoint D T) : A∩B={anchor} := by
  ext x
  constructor
  · intro existsBoth
    obtain ⟨ax,bx⟩ := Finset.mem_inter.mp existsBoth
    apply Finset.mem_singleton.mpr
    ext i
    by_cases side : i∈D
    · exact fb x bx anchor b i (fun it => (Finset.disjoint_left.mp dis) side it)
    · exact fa x ax anchor a i side
  · intro hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_inter.mpr ⟨a,b⟩

def edge (x y : W n) : Prop :=
  ∃ j : Fin n, ¬(j∈x ↔ j∈y) ∧ agree {j} x y

private lemma bitDiff {x y : W n} (different : x≠y) :
    ∃ i, ¬(i∈x ↔ i∈y) := by
  by_contra no
  apply different
  ext i
  by_contra h
  exact no ⟨i,h⟩

theorem nonanchor_no_cross (D T : W n) (A B : Rows n) (anchor : W n)
    (pa : anchor∈A) (pb : anchor∈B) (fa : confined D A) (fb : confined T B)
    (dis : Disjoint D T) {x y : W n} (ha : x∈A) (hb : y∈B) (xa : x≠anchor) (ya : y≠anchor) :
    ¬ edge x y := by
  intro edgeXY
  obtain ⟨i,diffX⟩ := bitDiff xa
  obtain ⟨j,diffY⟩ := bitDiff ya
  have iD : i∈D := by
    by_contra h
    exact diffX (fa x ha anchor pa i h)
  have jT : j∈T := by
    by_contra h
    exact diffY (fb y hb anchor pb j h)
  have iT : i∉T := fun h => (Finset.disjoint_left.mp dis) iD h
  have jD : j∉D := fun h => (Finset.disjoint_left.mp dis) h jT
  have diffi : ¬(i∈x ↔ i∈y) :=
    fun h => diffX (h.trans (fb y hb anchor pb i iT))
  have diffj : ¬(j∈x ↔ j∈y) :=
    fun h => diffY (h.symm.trans (fa x ha anchor pa j jD))
  obtain ⟨k,_,same⟩ := edgeXY
  have ik : i=k := by
    by_contra h
    exact diffi (same i (by simpa using h))
  have jk : j=k := by
    by_contra h
    exact diffj (same j (by simpa using h))
  exact jD ((ik.trans jk.symm) ▸ iD)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

theorem projection_inj_off_axes (T : W n) (B : Rows n) (i : Fin n)
    (fit : confined T B) (out : i∉T) : Set.InjOn (fun x => x.erase i) (↑B : Set (W n)) := by
  intro x hx y hy eq
  ext j
  by_cases same : j=i
  · subst j
    exact fit x hx y hy i out
  · have balanced := congrArg (fun s : W n => j∈s) eq
    simpa [Finset.mem_erase,same] using Iff.of_eq balanced

theorem fresh_projection_separate (D T : W n) (A B : Rows n) (a : W n) (i : Fin n)
    (atA : a∈A) (atB : a∈B) (old : confined D A) (new : confined T B)
    (fresh : Disjoint D T) (out : i∉T) {x y : W n} (hx : x∈A) (hy : y∈B) (notAnchor : y≠a) :
    x.erase i≠y.erase i := by
  intro cross
  obtain ⟨j,diff⟩ := bitDiff notAnchor
  have jT : j∈T := by
    by_contra un
    exact diff (new y hy a atB j un)
  have jD : j∉D := fun h => (Finset.disjoint_left.mp fresh) h jT
  have ji : j≠i := fun r => out (r ▸ jT)
  have projected := Iff.of_eq (congrArg (fun z : W n => j∈z) cross)
  have eq : j∈x ↔ j∈y := by simpa [Finset.mem_erase,ji] using projected
  exact diff (eq.symm.trans (old x hx a atA j jD))

def flipPoint (i : Fin n) (x : W n) : W n :=
  if i∈x then x.erase i else insert i x

lemma flip_involution (i : Fin n) : Function.Involutive (flipPoint i) := by
  intro x
  by_cases hi : i∈x
  · simp [flipPoint,hi,Finset.insert_erase hi]
  · simp [flipPoint,hi,Finset.erase_insert hi]

lemma flip_residue (i : Fin n) (x : W n) : (flipPoint i x).erase i=x.erase i := by
  by_cases hi : i∈x <;> simp [flipPoint,hi,Finset.erase_insert_eq_erase]

lemma flip_other (i j : Fin n) (ne : j≠i) (x : W n) : j∈flipPoint i x ↔ j∈x := by
  by_cases hi : i∈x <;> simp [flipPoint,hi,ne,Finset.mem_insert]

lemma flip_self (i : Fin n) (x : W n) : i∈flipPoint i x ↔ i∉x := by
  by_cases h : i∈x <;> simp [flipPoint,h]

def shiftPoint (i : Fin n) (flip : Bool) (x : W n) : W n :=
  if flip then flipPoint i x else x

def writePoint (i : Fin n) (choose : W n → Bool) (x : W n) : W n :=
  shiftPoint i (choose (x.erase i)) x

theorem write_involution (i : Fin n) (choose : W n → Bool) :
    Function.Involutive (writePoint i choose) := by
  intro x
  by_cases e : choose (x.erase i)=true
  · simp [writePoint,shiftPoint,e,flip_residue,flip_involution i x]
  · simp [writePoint,shiftPoint,e]

theorem shift_confined (D : W n) (A : Rows n) (i : Fin n) (flip : Bool)
    (keep : confined D A) : confined D (A.image (shiftPoint i flip)) := by
  intro x hx y hy j outside
  obtain ⟨x',xx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y',yy,rfl⟩ := Finset.mem_image.mp hy
  have same := keep x' xx y' yy j outside
  cases flip
  · exact same
  · by_cases basis : j=i
    · subst j
      simp only [shiftPoint,ite_true,flip_self]
      exact not_congr same
    · simpa only [shiftPoint,ite_true,flip_other _ _ basis] using same

theorem split_written_tile (A B : Rows n) (a : W n) (i : Fin n) (f : W n → Bool) (b : Bool)
    (aA : a∈A) (aB : a∈B)
    (other : ∀ y∈B, y≠a → f (y.erase i)=b)
    (anchorIn : shiftPoint i b a∈A.image (writePoint i f)) :
    (A∪B).image (writePoint i f)=
      A.image (writePoint i f) ∪ B.image (shiftPoint i b) := by
  ext x
  constructor
  · intro included
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp included
    rcases Finset.mem_union.mp hy with inA | inB
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ inA)
    · by_cases same : y=a
      · subst y
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ aA)
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨y,inB,by simp only [writePoint,other y inB same]⟩
  · intro included
    rcases Finset.mem_union.mp included with fromA | fromB
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp fromA
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hy)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp fromB
      by_cases same : y=a
      · subst y
        obtain ⟨z,zh,eq⟩ := Finset.mem_image.mp anchorIn
        exact Finset.mem_image.mpr ⟨z,Finset.mem_union_left _ zh,eq⟩
      · apply Finset.mem_image.mpr
        exact ⟨y,Finset.mem_union_right _ hy, by simp only [writePoint,other y hy same]⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing




namespace PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic

open Classical
open scoped BigOperators
noncomputable section

abbrev W (n : Nat) := Finset (Fin n)

def pairLows (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun x => i∉x ∧ insert i x∈A)

def falseSide (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun x => i∉x)

def trueSide (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun x => i∈x)

theorem pairs_bound_left (A : Finset (W n)) (i : Fin n) :
    (pairLows A i).card ≤ (falseSide A i).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h,lo,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h,lo⟩

theorem pairs_bound_right (A : Finset (W n)) (i : Fin n) :
    (pairLows A i).card ≤ (trueSide A i).card := by
  have inject : Set.InjOn (insert i) (↑(pairLows A i) : Set (W n)) := by
    intro a ha b hb e
    have na := (Finset.mem_filter.mp ha).2.1
    have nb := (Finset.mem_filter.mp hb).2.1
    simpa only [Finset.erase_insert na,Finset.erase_insert nb] using
      congrArg (fun x : W n => x.erase i) e
  have sub : ((pairLows A i).image (insert i)) ⊆ trueSide A i := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2.2,Finset.mem_insert_self _ _⟩
  rw [← Finset.card_image_of_injOn inject]
  exact Finset.card_le_card sub

theorem base_sides_size (A : Finset (W n)) (i : Fin n) (eleven : A.card=11)
    (four : 4≤(pairLows A i).card) :
    (falseSide A i).card≤7 ∧ (trueSide A i).card≤7 := by
  have count : (trueSide A i).card+(falseSide A i).card=A.card :=
    Finset.card_filter_add_card_filter_not (fun x => i∈x)
  have lo := four.trans (pairs_bound_left A i)
  have hi := four.trans (pairs_bound_right A i)
  omega

def subcube (T a : W n) : Finset (W n) :=
  T.powerset.image (fun s => (a\T)∪s)

theorem cube_card (T a : W n) : (subcube T a).card=2^T.card := by
  unfold subcube
  rw [Finset.card_image_of_injOn,Finset.card_powerset]
  intro s hs t ht eq
  have first : ((a\T)∪s)∩T=s := by
    ext j
    have hst := Finset.mem_powerset.mp hs
    by_cases h : j∈s
    · simp [h,hst h]
    · simp [h]
  have second : ((a\T)∪t)∩T=t := by
    ext j
    have hst := Finset.mem_powerset.mp ht
    by_cases h : j∈t
    · simp [h,hst h]
    · simp [h]
  exact first.symm.trans ((congrArg (fun x : W n => x∩T) eq).trans second)

theorem cube_avoids_fourth (T a : W n) (i : Fin n) (notAxis : i∉T) :
    ∀ x∈subcube T a, (i∈x ↔ i∈a) := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  have ins : i∉s := fun h => notAxis ((Finset.mem_powerset.mp hs) h)
  simp [notAxis,ins]

theorem no_full_three_cube (A : Finset (W n)) (T a : W n) (i : Fin n)
    (eleven : A.card=11) (four : 4≤(pairLows A i).card)
    (three : T.card=3) (otherAxis : i∉T) :
    ¬ subcube T a ⊆ A := by
  intro included
  obtain ⟨lo,hi⟩ := base_sides_size A i eleven four
  have eight : (subcube T a).card=8 := by rw [cube_card,three]; decide
  by_cases side : i∈a
  · have sub : subcube T a ⊆ trueSide A i := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨included hx,(cube_avoids_fourth T a i otherAxis x hx).mpr side⟩
    have c := Finset.card_le_card sub
    omega
  · have sub : subcube T a ⊆ falseSide A i := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨included hx,fun h => side ((cube_avoids_fourth T a i otherAxis x hx).mp h)⟩
    have c := Finset.card_le_card sub
    omega

end
end PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

def railDown (i : Fin n) (R : Rows n) : Prop := ∀ x∈R, x.erase i∈R

def singleLow (i : Fin n) (R : Rows n) (x : W n) : Prop :=
  i∉x ∧ x∈R ∧ insert i x∉R

def flagsValid (i : Fin n) (R : Rows n) (f : W n→Bool) : Prop :=
  ∀ x y, singleLow i R x → singleLow i R y → edge x y → f x=f y

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.VertexGluing (Rows railDown singleLow flagsValid writePoint write_involution shiftPoint flipPoint edge)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

def marking (A : Rows n) (x : W n) : Nat := if x∈A then 1 else 0

private lemma mark_cap (A : Rows n) (x : W n) : marking A x≤1 := by
  unfold marking; split <;> decide

private lemma mark_dense (A : Rows n) (i : Fin n) (closed : railDown i A) (x : W n)
    (lo : i∉x) : marking A (insert i x)≤marking A x := by
  by_cases high : insert i x∈A
  · have carried := closed _ high
    rw [Finset.erase_insert lo] at carried
    simp [marking,high,carried]
  · simp [marking,high]

private lemma single_from_sum (A : Rows n) (i : Fin n) (closed : railDown i A)
    (x : W n) (lo : i∉x) (one : marking A x+marking A (insert i x)=1) :
    singleLow i A x := by
  have le := mark_dense A i closed x lo
  have yes : marking A x=1 := by omega
  have no : marking A (insert i x)=0 := by omega
  exact ⟨lo,by simpa [marking] using yes,by simpa [marking] using no⟩

theorem reflect_weight_image (A : Rows n) (i : Fin n) (f : W n→Bool) :
    marking (A.image (writePoint i f))=reflect i f (marking A) := by
  funext x
  have seen : (x∈A.image (writePoint i f)) ↔ writePoint i f x∈A := by
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rwa [write_involution i f y]
    · intro hx
      exact Finset.mem_image.mpr ⟨writePoint i f x,hx,write_involution i f x⟩
  change (if x∈A.image (writePoint i f) then 1 else 0)=_
  rw [show (if x∈A.image (writePoint i f) then (1:Nat) else 0) =
      (if writePoint i f x∈A then 1 else 0) by simp only [seen]]
  by_cases h : i∈x
  · by_cases flip : f (x.erase i)=true <;>
      simp [reflect,marking,writePoint,shiftPoint,flipPoint,flip,h]
  · have er : x.erase i=x := Finset.erase_eq_of_notMem h
    by_cases flip : f x=true <;>
      simp [reflect,marking,writePoint,shiftPoint,flipPoint,er,flip,h]

private lemma distinct_binary_mass (a b : Nat) (sorted : b≤a) (bound : a≤1)
    (different : a≠b) : a+b=1 := by omega

private lemma swap_count (a b c d : Nat) (f g : Bool)
    (ab : b≤a) (cd : d≤c) (aCap : a≤1) (cCap : c≤1)
    (flags : a+b=1 → c+d=1 → f=g) :
    min (if f then b else a) (if g then d else c) +
      min (if f then a else b) (if g then c else d) = min a c+min b d := by
  by_cases h : a=b
  · subst b
    cases g <;> simp [Nat.add_comm]
  by_cases h' : c=d
  · subst d
    cases f <;> simp [Nat.add_comm]
  have same : f=g := flags (distinct_binary_mass a b ab aCap h)
    (distinct_binary_mass c d cd cCap h')
  subst g
  cases f <;> simp [Nat.add_comm]

private lemma low_insert_edge (x : W n) (j : Fin n) (lo : j∉x) : edge x (insert j x) := by
  refine ⟨j,?_,?_⟩
  · exact fun h => lo (h.mpr (Finset.mem_insert_self _ _))
  · intro v out
    have ne : v≠j := by simpa using out
    simp [Finset.mem_insert,ne]

private lemma cube_square_preserved (A : Rows n) (i j : Fin n) (f : W n→Bool)
    (iNe : i≠j) (closed : railDown i A) (okay : flagsValid i A f)
    (x : W n) (xi : i∉x) (xj : j∉x) :
    squareEdges i j (reflect i f (marking A)) x = squareEdges i j (marking A) x := by
  have yi : i∉insert j x := by simp [Finset.mem_insert,xi,iNe]
  unfold squareEdges
  rw [Finset.insert_comm j i x,reflect_low _ _ _ _ xi,reflect_high _ _ _ _ xi,
    reflect_low _ _ _ _ yi,reflect_high _ _ _ _ yi]
  apply swap_count
  · exact mark_dense A i closed x xi
  · exact mark_dense A i closed _ yi
  · exact mark_cap A _
  · exact mark_cap A _
  · intro ax byHigh
    exact okay _ _ (single_from_sum A i closed x xi ax)
      (single_from_sum A i closed _ yi byHigh) (low_insert_edge x j xj)

theorem reflect_margin_eq (A : Rows n) (i j : Fin n) (f : W n→Bool)
    (closed : railDown i A) (okay : flagsValid i A f) :
    margin j (reflect i f (marking A))=margin j (marking A) := by
  by_cases e : i=j
  · subst j
    unfold margin
    apply Finset.sum_congr rfl
    intro x hx
    have xi : i∉x := (Finset.mem_filter.mp hx).2
    rw [reflect_low _ _ _ _ xi,reflect_high _ _ _ _ xi]
    cases f x <;> simp [min_comm]
  · rw [margin_squares i j e (reflect i f (marking A)),margin_squares i j e (marking A)]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨prior,xi⟩ := Finset.mem_filter.mp hx
    exact cube_square_preserved A i j f e closed okay x xi ((Finset.mem_filter.mp prior).2)

theorem marking_margin (A : Rows n) (i : Fin n) :
    margin i (marking A)=(pairLows A i).card := by
  have receipt : (layer i).filter (fun x => x∈A ∧ insert i x∈A) = pairLows A i := by
    ext x
    simp only [layer,low,pairLows,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  unfold margin
  calc
    _ = (layer i).sum (fun x => if x∈A ∧ insert i x∈A then (1:Nat) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases xl : x∈A <;> by_cases yl : insert i x∈A <;> simp [marking,xl,yl]
    _ = _ := by
      rw [← Finset.sum_filter,receipt]
      simp

theorem written_counts (A : Rows n) (i j : Fin n) (f : W n→Bool)
    (closed : railDown i A) (okay : flagsValid i A f) :
    (pairLows (A.image (writePoint i f)) j).card=(pairLows A j).card := by
  rw [← marking_margin,← marking_margin,reflect_weight_image,reflect_margin_eq _ _ _ _ closed okay]

end
end PEqualNP.Outside.L_meta_57339_aux.Compression



namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

theorem cube_agree (T c x : W n) : x∈subcube T c ↔ agree T x c := by
  constructor
  · intro hx i it
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    have nu : i∉u := fun h => it ((Finset.mem_powerset.mp hu) h)
    simp [it,nu]
  · intro same
    refine Finset.mem_image.mpr ⟨x∩T,Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
    ext i
    by_cases b : i∈T
    · simp [b]
    · simpa [b] using (same i b).symm

def xorPoint (a x : W n) : W n := (a\x) ∪ (x\a)

private theorem xor_involutive (a : W n) : Function.Involutive (xorPoint a) := by
  intro x
  ext i
  by_cases ai : i∈a <;> simp [xorPoint,ai]

private theorem xor_empty (a : W n) : xorPoint a ∅=a := by simp [xorPoint]

private lemma xor_moves_within (T a s : W n) (h : s⊆T) :
    xorPoint a s∈subcube T a := by
  apply (cube_agree _ _ _).mpr
  intro i it
  have xs : i∉s := fun k => it (h k)
  simp [xorPoint,xs]

private lemma xor_restrict (T a x : W n) (h : x∈subcube T a) : xorPoint a x⊆T := by
  intro i ix
  by_contra no
  have e := (cube_agree T a x).mp h i no
  have impossible : i∉xorPoint a x := by simp [xorPoint,e]
  exact impossible ix

private lemma xor_edge (a : W n) {x y : W n} (h : edge x y) :
    edge (xorPoint a x) (xorPoint a y) := by
  obtain ⟨j,jDiff,rest⟩ := h
  refine ⟨j,?_,?_⟩
  · intro clash
    apply jDiff
    by_cases ja : j∈a
    · have eq : (j∉x ↔ j∉y) := by simpa [xorPoint,ja] using clash
      simpa only [not_not] using not_congr eq
    · simpa [xorPoint,ja] using clash
  · intro k kb
    have e := rest k kb
    by_cases ak : k∈a
    · simpa [xorPoint,ak] using not_congr e
    · simpa [xorPoint,ak] using e

private def maskedEdge (T x y : W n) : Prop :=
  x⊆T ∧ y⊆T ∧ x.Nonempty ∧ y.Nonempty ∧ edge x y

private theorem reversed_masked (T : W n) {x y : W n} (h : maskedEdge T x y) :
    maskedEdge T y x := by
  obtain ⟨a,b,c,d,j,D,e⟩ := h
  exact ⟨b,a,d,c,j,(fun k => D k.symm),fun i hi => (e i hi).symm⟩

private theorem reverse_mask_walk (T : W n) {x y : W n}
    (h : Relation.ReflTransGen (maskedEdge T) x y) :
    Relation.ReflTransGen (maskedEdge T) y x := by
  induction h with
  | refl => exact .refl
  | tail pre one ih =>
    exact (Relation.ReflTransGen.single (reversed_masked T one)).trans ih

private theorem to_union (T x y : W n) (xs : x⊆T) (xn : x.Nonempty) (ys : y⊆T) :
    Relation.ReflTransGen (maskedEdge T) x (x∪y) := by
  induction y using Finset.induction_on with
  | empty => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen (maskedEdge T) x x)
  | @insert j y no ih =>
    have jl : j∈T := ys (Finset.mem_insert_self _ _)
    have yy : y⊆T := fun k hk => ys (Finset.mem_insert_of_mem hk)
    have up := ih yy
    rw [Finset.union_insert]
    by_cases old : j∈x∪y
    · rwa [Finset.insert_eq_of_mem old]
    · apply up.tail
      have fits : x∪y⊆T := Finset.union_subset xs yy
      have present : (x∪y).Nonempty := xn.mono Finset.subset_union_left
      refine ⟨fits,Finset.insert_subset jl fits,present,Finset.insert_nonempty _ _,j,?_,?_⟩
      · exact fun h => old (h.mpr (Finset.mem_insert_self _ _))
      · intro k kne
        have different : k≠j := by simpa using kne
        simp [Finset.mem_insert,different]

private theorem mask_walk (T x y : W n) (xs : x⊆T) (ys : y⊆T)
    (xn : x.Nonempty) (yn : y.Nonempty) :
    Relation.ReflTransGen (maskedEdge T) x y := by
  have left := to_union T x y xs xn ys
  have right := to_union T y x ys yn xs
  rw [Finset.union_comm y x] at right
  exact left.trans (reverse_mask_walk T right)

def clippedEdge (T c a x y : W n) : Prop :=
  x∈subcube T c ∧ y∈subcube T c ∧ x≠a ∧ y≠a ∧ edge x y

theorem cube_recenter (T a b : W n) (bb : b∈subcube T a) :
    subcube T a=subcube T b := by
  ext x
  simp only [cube_agree,agree]
  have agreeB := (cube_agree _ _ _).mp bb
  constructor <;> intro h i off
  · exact (h i off).trans (agreeB i off).symm
  · exact (h i off).trans (agreeB i off)

theorem cube_minus_anchor_connected (T c a x y : W n) (aa : a∈subcube T c)
    (xx : x∈subcube T c) (yy : y∈subcube T c) (xa : x≠a) (ya : y≠a) :
    Relation.ReflTransGen (clippedEdge T c a) x y := by
  have recenter := cube_recenter T c a aa
  have xx' : x∈subcube T a := recenter ▸ xx
  have yy' : y∈subcube T a := recenter ▸ yy
  let f : W n → W n := xorPoint a
  have invol := xor_involutive a
  have notEmpty (z : W n) (no : z≠a) : (f z).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hole
    exact no (by simpa only [f,invol z,xor_empty] using congrArg f hole)
  have walk := mask_walk T (f x) (f y)
    (xor_restrict T a x xx') (xor_restrict T a y yy') (notEmpty x xa) (notEmpty y ya)
  have step (u v : W n) (h : maskedEdge T u v) : clippedEdge T c a (f u) (f v) := by
    obtain ⟨ut,vt,un,vn,near⟩ := h
    have nom (s : W n) (ne : s.Nonempty) : f s≠a := by
      intro bad
      have e : s=∅ := invol.injective (bad.trans (xor_empty a).symm)
      exact (Finset.nonempty_iff_ne_empty.mp ne) e
    exact ⟨recenter.symm ▸ xor_moves_within T a u ut,recenter.symm ▸ xor_moves_within T a v vt,
      nom u un,nom v vn,xor_edge a near⟩
  have lift := Relation.ReflTransGen.lift f step (f x) (f y) walk
  change Relation.ReflTransGen (clippedEdge T c a)
    (xorPoint a (xorPoint a x)) (xorPoint a (xorPoint a y)) at lift
  rw [xor_involutive a x,xor_involutive a y] at lift
  exact lift

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

private lemma old_fibers (D T : W n) (A B : Rows n) (a : W n) (i : Fin n)
    (aA : a∈A) (aB : a∈B) (old : confined D A) (new : confined T B)
    (fresh : Disjoint D T) (out : i∉T)
    {x y : W n} (hx : x∈A) (hy : y∈A∪B) (e : x.erase i=y.erase i) : y∈A := by
  rcases Finset.mem_union.mp hy with own | inB
  · exact own
  · by_cases atAnchor : y=a
    · simpa only [atAnchor] using aA
    · exact (fresh_projection_separate D T A B a i aA aB old new fresh out hx inB atAnchor e).elim

theorem old_compatible_prefix (D T : W n) (A B : Rows n) (a : W n) (i : Fin n) (f : W n→Bool)
    (aA : a∈A) (aB : a∈B) (old : confined D A) (new : confined T B)
    (fresh : Disjoint D T) (out : i∉T)
    (down : railDown i (A∪B)) (flags : flagsValid i (A∪B) f) :
    railDown i A ∧ flagsValid i A f := by
  have owns {x y} (hx : x∈A) (hy : y∈A∪B) (eq : x.erase i=y.erase i) :=
    old_fibers D T A B a i aA aB old new fresh out hx hy eq
  constructor
  · intro x hx
    exact owns hx (down _ (Finset.mem_union_left _ hx)) Finset.erase_idem.symm
  · have lifts (x) (h : singleLow i A x) : singleLow i (A∪B) x :=
      ⟨h.1,Finset.mem_union_left _ h.2.1,fun high =>
        h.2.2 (owns h.2.1 high (Finset.erase_insert_eq_erase _ _).symm)⟩
    exact fun x y hx hy e => flags x y (lifts x hx) (lifts y hy) e

private lemma new_singletons (D T : W n) (A B : Rows n) (a : W n) (i : Fin n)
    (aA : a∈A) (aB : a∈B) (old : confined D A) (new : confined T B)
    (fresh : Disjoint D T) (out : i∉T) (down : railDown i (A∪B)) :
    ∀ x∈B, x≠a → singleLow i (A∪B) x := by
  intro x xB xa
  have inj := projection_inj_off_axes T B i new out
  have no : i∉x := by
    intro ii
    have earlier := down x (Finset.mem_union_right _ xB)
    rcases Finset.mem_union.mp earlier with inA | inB
    · exact fresh_projection_separate D T A B a i aA aB old new fresh out inA xB xa Finset.erase_idem
    · have e := inj inB xB Finset.erase_idem
      exact (Finset.mem_erase.mp (show i∈x.erase i from e.symm ▸ ii)).1 rfl
  refine ⟨no,Finset.mem_union_right _ xB,?_⟩
  intro zIn
  rcases Finset.mem_union.mp zIn with inA | inB
  · exact fresh_projection_separate D T A B a i aA aB old new fresh out inA xB xa
      (Finset.erase_insert_eq_erase _ _)
  · have e := inj inB xB (Finset.erase_insert_eq_erase _ _)
    exact no (e ▸ Finset.mem_insert_self _ _)

private theorem shift_involution (i : Fin n) (b : Bool) : Function.Involutive (shiftPoint i b) := by
  intro x
  cases b
  · rfl
  · exact flip_involution i x

private theorem shift_agree (T x y : W n) (i : Fin n) (b : Bool) (h : agree T x y) :
    agree T (shiftPoint i b x) (shiftPoint i b y) := by
  intro j missing
  have yes := h j missing
  cases b
  · exact yes
  · by_cases ax : j=i
    · subst j
      simpa only [shiftPoint,ite_true,flip_self] using not_congr yes
    · simpa only [shiftPoint,ite_true,flip_other _ _ ax] using yes

theorem shift_cube (T c : W n) (i : Fin n) (b : Bool) :
    (subcube T c).image (shiftPoint i b)=subcube T (shiftPoint i b c) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (cube_agree _ _ _).mpr (shift_agree T y c i b ((cube_agree _ _ _).mp hy))
  · intro hx
    have grab := shift_agree T x (shiftPoint i b c) i b ((cube_agree _ _ _).mp hx)
    rw [shift_involution i b c] at grab
    exact Finset.mem_image.mpr ⟨shiftPoint i b x,(cube_agree _ _ _).mpr grab,shift_involution i b x⟩

private lemma edge_flip (i : Fin n) (a : W n) : edge a (flipPoint i a) := by
  refine ⟨i,?_,?_⟩
  · simp only [flip_self]
    tauto
  · intro j notSingle
    exact (flip_other i j (by simpa using notSingle) a).symm

private lemma flipped_neq (i : Fin n) (a : W n) : flipPoint i a≠a := by
  intro e
  have wrong := flip_self i a
  rw [e] at wrong
  tauto

private theorem full_anchor_written (A : Rows n) (a : W n) (i : Fin n) (f : W n→Bool)
    (b : Bool) (atA : a∈A) (low : i∉a) (both : insert i a∈A) :
    shiftPoint i b a∈A.image (writePoint i f) := by
  have toggleIn : flipPoint i a∈A := by simpa [flipPoint,low] using both
  cases b <;> cases p : f (a.erase i)
  · exact Finset.mem_image.mpr ⟨a,atA,by simp [writePoint,shiftPoint,p]⟩
  · exact Finset.mem_image.mpr ⟨flipPoint i a,toggleIn,by simp [writePoint,shiftPoint,flip_residue,p,flip_involution i a]⟩
  · exact Finset.mem_image.mpr ⟨flipPoint i a,toggleIn,by simp [writePoint,shiftPoint,flip_residue,p]⟩
  · exact Finset.mem_image.mpr ⟨a,atA,by simp [writePoint,shiftPoint,p]⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

def cutEdge (B : Rows n) (a x y : W n) : Prop :=
  x∈B ∧ y∈B ∧ x≠a ∧ y≠a ∧ edge x y

def resilient (B : Rows n) : Prop :=
  ∀ a∈B, (∃ p∈B, p≠a ∧ edge a p) ∧
    ∀ x∈B, ∀ y∈B, x≠a → y≠a → Relation.ReflTransGen (cutEdge B a) x y

theorem resilient_subcube (T c : W n) (axes : T.Nonempty) : resilient (subcube T c) := by
  intro a aB
  constructor
  · obtain ⟨j,jT⟩ := axes
    let p := flipPoint j a
    have pB : p∈subcube T c := by
      apply (cube_agree _ _ _).mpr
      intro k ko
      have kj : k≠j := fun e => ko (e.symm ▸ jT)
      exact (flip_other j k kj a).trans ((cube_agree _ _ _).mp aB k ko)
    exact ⟨p,pB,flipped_neq j a,edge_flip j a⟩
  · intro x xB y yB xne yne
    exact cube_minus_anchor_connected T c a x y aB xB yB xne yne

theorem reflected_resilient_extension (D T : W n) (A B : Rows n) (a : W n)
    (i : Fin n) (f : W n→Bool)
    (aA : a∈A) (aB : a∈B) (old : confined D A) (new : confined T B)
    (fresh : Disjoint D T) (out : i∉T) (alive : resilient B)
    (down : railDown i (A∪B)) (flags : flagsValid i (A∪B) f) :
    ∃ b : Bool, railDown i B ∧ shiftPoint i b a∈A.image (writePoint i f) ∧
      shiftPoint i b a∈B.image (shiftPoint i b) ∧
      (A∪B).image (writePoint i f) =
        A.image (writePoint i f) ∪ B.image (shiftPoint i b) := by
  obtain ⟨⟨p,pB,pa,step⟩,paths⟩ := alive a aB
  have single := new_singletons D T A B a i aA aB old new fresh out down
  have sp := single p pB pa
  have al : i∉a := fun h => sp.1 ((new p pB a aB i out).mpr h)
  let b := f (p.erase i)
  have common : ∀ y∈B, y≠a → f (y.erase i)=b := by
    intro y yB ya
    have w := paths y yB p pB ya pa
    have lemmaStep (x z : W n) (s : cutEdge B a x z) : f (x.erase i)=f (z.erase i) := by
      obtain ⟨xB,zB,xa,za,adj⟩ := s
      have sx := single x xB xa
      have sz := single z zB za
      rw [Finset.erase_eq_of_notMem sx.1,Finset.erase_eq_of_notMem sz.1]
      exact flags x z sx sz adj
    have path_eq (u v : W n) (route : Relation.ReflTransGen (cutEdge B a) u v) :
        f (u.erase i)=f (v.erase i) := by
      induction route with
      | refl => rfl
      | tail _ one ih => exact ih.trans (lemmaStep _ _ one)
    exact path_eq y p w
  have anchor : shiftPoint i b a∈A.image (writePoint i f) := by
    by_cases both : insert i a∈A
    · exact full_anchor_written A a i f b aA al both
    · have nf : insert i a∉A∪B := fun hf => both
        (old_fibers D T A B a i aA aB old new fresh out aA hf (Finset.erase_insert_eq_erase _ _).symm)
      have asa : singleLow i (A∪B) a := ⟨al,Finset.mem_union_left _ aA,nf⟩
      have same : f a=f p := flags a p asa sp step
      have atFlag : f (a.erase i)=b := by
        simpa only [b,Finset.erase_eq_of_notMem al,Finset.erase_eq_of_notMem sp.1] using same
      exact Finset.mem_image.mpr ⟨a,aA,by simp only [writePoint,atFlag]⟩
  have peel : railDown i B := by
    intro y yB
    have yl : i∉y := fun yy => sp.1 ((new p pB y yB i out).mpr yy)
    simpa only [Finset.erase_eq_of_notMem yl] using yB
  exact ⟨b,peel,anchor,Finset.mem_image_of_mem _ aB,
    split_written_tile A B a i f b aA aB common anchor⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

structure Tile (n : Nat) where
  axes : W n
  vertices : Rows n

def useAxes : List (Tile n) → W n
  | [] => ∅
  | a::A => a.axes ∪ useAxes A

def useRows : List (Tile n) → Rows n
  | [] => ∅
  | a::A => a.vertices ∪ useRows A

theorem useAxes_append (A B : List (Tile n)) : useAxes (A++B)=useAxes A∪useAxes B := by
  induction A with
  | nil => simp [useAxes]
  | cons a A ih => simp [useAxes,ih,Finset.union_assoc]

theorem useRows_append (A B : List (Tile n)) : useRows (A++B)=useRows A∪useRows B := by
  induction A with
  | nil => simp [useRows]
  | cons a A ih => simp [useRows,ih,Finset.union_assoc]

theorem useAxes_mem (A : List (Tile n)) (i : Fin n) :
    i∈useAxes A ↔ ∃ t∈A,i∈t.axes := by
  induction A with
  | nil => simp [useAxes]
  | cons a A ih =>
    simp only [useAxes,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (ha|⟨t,ht,it⟩)
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨t,Or.inr ht,it⟩
    · rintro ⟨t,rfl|ht,it⟩
      · exact Or.inl it
      · exact Or.inr ⟨t,ht,it⟩

theorem useRows_mem (A : List (Tile n)) (x : W n) :
    x∈useRows A ↔ ∃ t∈A,x∈t.vertices := by
  induction A with
  | nil => simp [useRows]
  | cons a A ih =>
    simp only [useRows,Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (ha|⟨t,ht,it⟩)
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨t,Or.inr ht,it⟩
    · rintro ⟨t,rfl|ht,it⟩
      · exact Or.inl it
      · exact Or.inr ⟨t,ht,it⟩

theorem useAxes_perm {A B : List (Tile n)} (e : A.Perm B) : useAxes A=useAxes B := by
  ext i
  simp only [useAxes_mem,e.mem_iff]

theorem useRows_perm {A B : List (Tile n)} (e : A.Perm B) : useRows A=useRows B := by
  ext i
  simp only [useRows_mem,e.mem_iff]

def meets (A B : Rows n) : Prop := ∃ x∈A,x∈B

inductive Order : List (Tile n) → Prop
  | one (t : Tile n) : confined t.axes t.vertices → Order [t]
  | more (A : List (Tile n)) (t : Tile n) : Order A → confined t.axes t.vertices →
      Disjoint (useAxes A) t.axes → meets (useRows A) t.vertices → Order (A++[t])

private theorem not_nil {A : List (Tile n)} (h : Order A) : A≠[] := by
  cases h <;> simp

theorem assembly_confined {A : List (Tile n)} (o : Order A) :
    confined (useAxes A) (useRows A) := by
  induction o with
  | one t fit =>
    simpa [useRows,useAxes] using fit
  | more A t prior fit fresh attach ih =>
    obtain ⟨x,hx,tx⟩ := attach
    simpa [useAxes_append,useRows_append,useAxes,useRows] using
      union_confined (useAxes A) t.axes (useRows A) t.vertices x hx tx ih fit

private def headHit (t : Tile n) (A : List (Tile n)) : Prop :=
  ∃ a, A.head?=some a ∧ meets t.vertices a.vertices

private lemma head_append_hit (t : Tile n) (A : List (Tile n)) (r : Tile n)
    (nonempty : A≠[]) : headHit t (A++[r]) ↔ headHit t A := by
  cases A with
  | nil => exact (nonempty rfl).elim
  | cons a A => simp [headHit]

private theorem prepend_connected {A : List (Tile n)} (o : Order A) (t : Tile n)
    (fit : confined t.axes t.vertices) (fresh : Disjoint t.axes (useAxes A))
    (hits : headHit t A) : Order (t::A) := by
  induction o with
  | one a af =>
    have m : meets t.vertices a.vertices := by simpa [headHit] using hits
    have d : Disjoint (useAxes [t]) a.axes := by simpa [useAxes] using fresh
    have meet : meets (useRows [t]) a.vertices := by simpa [useRows] using m
    exact Order.more [t] a (Order.one t fit) af d meet
  | more A a prev af ADis m ih =>
    have f : Disjoint t.axes (useAxes A) := by
      apply fresh.mono_right
      simp [useAxes_append,useAxes,Finset.subset_union_left]
    have g : Disjoint t.axes a.axes := by
      apply fresh.mono_right
      simp [useAxes_append,useAxes,Finset.subset_union_right]
    have prevHit : headHit t A := (head_append_hit t A a (not_nil prev)).mp hits
    have ordering : Order (t::A) := ih f prevHit
    have nodup : Disjoint (useAxes (t::A)) a.axes := Finset.disjoint_union_left.mpr ⟨g,ADis⟩
    obtain ⟨x,hx,ax⟩ := m
    have newMeet : meets (useRows (t::A)) a.vertices :=
      ⟨x,Finset.mem_union_right _ hx,ax⟩
    simpa only [List.cons_append] using Order.more (t::A) a ordering af nodup newMeet

theorem reroot {A : List (Tile n)} (o : Order A) (t : Tile n) (ht : t∈A) :
    ∃ B : List (Tile n), Order B ∧ B.Perm A ∧ B.head?=some t := by
  induction o generalizing t with
  | one a fit =>
    have e : t=a := by simpa using ht
    subst t
    exact ⟨[a],Order.one a fit,List.Perm.refl _,rfl⟩
  | more A a prev af fresh attach ih =>
    have hm : t∈A ∨ t=a := by simpa using ht
    rcases hm with inside | same
    · obtain ⟨B,bo,bp,head⟩ := ih t inside
      have fr : Disjoint (useAxes B) a.axes := by rw [useAxes_perm bp]; exact fresh
      have mt : meets (useRows B) a.vertices := by rw [useRows_perm bp]; exact attach
      refine ⟨B++[a],Order.more B a bo af fr mt,bp.append_right [a],?_⟩
      cases B with
      | nil => simp at head
      | cons b B => simpa using head
    · subst t
      obtain ⟨x,xA,xa⟩ := attach
      obtain ⟨r,rA,xr⟩ := (useRows_mem A x).mp xA
      obtain ⟨B,bo,bp,head⟩ := ih r rA
      have fr : Disjoint a.axes (useAxes B) := by rw [useAxes_perm bp]; exact fresh.symm
      have order := prepend_connected bo a af fr ⟨r,head,x,xa,xr⟩
      have perm : (a::A).Perm (A++[a]) := by
        simpa only [List.singleton_append] using (List.perm_append_comm (l₁:=[a]) (l₂:=A))
      exact ⟨a::B,order,(bp.cons a).trans perm,rfl⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube pairLows)
open PEqualNP.Outside.L_meta_57339_aux.Compression (written_counts)
noncomputable section

def baseTile (t : Tile n) : Prop :=
  t.axes.card=4 ∧ t.vertices.card=11 ∧ ∀ i∈t.axes,(pairLows t.vertices i).card=4

def cubeTile (t : Tile n) : Prop :=
  t.axes.card=3 ∧ ∃ c,t.vertices=subcube t.axes c

def allowedTile (t : Tile n) : Prop := baseTile t ∨ cubeTile t

def BaseResilience (n : Nat) : Prop :=
  ∀ t : Tile n, confined t.axes t.vertices → baseTile t → resilient t.vertices

def typedOrder (A : List (Tile n)) : Prop := ∀ t∈A,allowedTile t

def countAxis (k : Nat) (A : List (Tile n)) : Nat :=
  ((A.map Tile.axes).filter (fun T => T.card==k)).length

def Assembly (q : Nat) (R : Rows n) : Prop :=
  ∃ A : List (Tile n), Order A ∧ useRows A=R ∧ useAxes A=Finset.univ ∧
    typedOrder A ∧ countAxis 4 A=1 ∧ countAxis 3 A=q

private lemma axis_fold (A : List (Tile n)) :
    useAxes A = (A.map Tile.axes).foldr (·∪·) ∅ := by
  induction A with
  | nil => rfl
  | cons t A ih => simp [useAxes,ih]

private lemma axis_eq_map {A B : List (Tile n)} (e : A.map Tile.axes=B.map Tile.axes) :
    useAxes A=useAxes B := by simp only [axis_fold,e]

private lemma write_off (i j : Fin n) (f : W n→Bool) (x : W n) (ne : j≠i) :
    j∈writePoint i f x ↔ j∈x := by
  unfold writePoint shiftPoint
  split
  · exact flip_other i j ne x
  · rfl

private theorem write_inside_confined (t : Tile n) (i : Fin n) (f : W n→Bool)
    (inside : i∈t.axes) (fit : confined t.axes t.vertices) :
    confined t.axes (t.vertices.image (writePoint i f)) := by
  intro x hx y hy j notin
  obtain ⟨a,aT,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,bT,rfl⟩ := Finset.mem_image.mp hy
  have ne : j≠i := fun e => notin (e.symm ▸ inside)
  exact (write_off i j f a ne).trans ((fit a aT b bT j notin).trans (write_off i j f b ne).symm)

private theorem write_cube_fixed (T c : W n) (i : Fin n) (f : W n→Bool) (inside : i∈T) :
    (subcube T c).image (writePoint i f)=subcube T c := by
  have lifts (x : W n) (hx : x∈subcube T c) : writePoint i f x∈subcube T c := by
    apply (cube_agree _ _ _).mpr
    intro j missing
    have ne : j≠i := fun e => missing (e.symm ▸ inside)
    exact (write_off i j f x ne).trans ((cube_agree _ _ _).mp hx j missing)
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact lifts y hy
  · intro hx
    exact Finset.mem_image.mpr ⟨writePoint i f x,lifts x hx,write_involution i f x⟩

private theorem written_base (t : Tile n) (i : Fin n) (f : W n→Bool)
    (base : baseTile t) (closed : railDown i t.vertices) (correct : flagsValid i t.vertices f) :
    baseTile ⟨t.axes,t.vertices.image (writePoint i f)⟩ := by
  obtain ⟨four,eleven,counts⟩ := base
  refine ⟨four,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (write_involution i f).injective]
    exact eleven
  · intro j hj
    exact (written_counts t.vertices i j f closed correct).trans (counts j hj)

private theorem written_origin_kind (t : Tile n) (i : Fin n) (f : W n→Bool) (inside : i∈t.axes)
    (allow : allowedTile t) (closed : railDown i t.vertices) (correct : flagsValid i t.vertices f) :
    allowedTile ⟨t.axes,t.vertices.image (writePoint i f)⟩ := by
  rcases allow with base | ⟨three,c,form⟩
  · exact Or.inl (written_base t i f base closed correct)
  · refine Or.inr ⟨three,c,?_⟩
    change t.vertices.image (writePoint i f)=subcube t.axes c
    rw [form,write_cube_fixed _ _ _ _ inside]

private theorem written_shift_kind (t : Tile n) (i : Fin n) (b : Bool)
    (allow : allowedTile t) (closed : railDown i t.vertices) :
    allowedTile ⟨t.axes,t.vertices.image (shiftPoint i b)⟩ := by
  rcases allow with base | ⟨three,c,form⟩
  · exact Or.inl (written_base t i (fun _ => b) base closed (fun _ _ _ _ _ => rfl))
  · refine Or.inr ⟨three,shiftPoint i b c,?_⟩
    change t.vertices.image (shiftPoint i b)=subcube t.axes (shiftPoint i b c)
    rw [form,shift_cube]

private theorem tile_resilient (t : Tile n) (fit : confined t.axes t.vertices)
    (baseLaw : BaseResilience n) (allow : allowedTile t) : resilient t.vertices := by
  rcases allow with base | ⟨three,c,form⟩
  · exact baseLaw t fit base
  · have alive : t.axes.Nonempty := Finset.card_pos.mp (by omega)
    rw [form]
    exact resilient_subcube t.axes c alive

private def beginsOn (i : Fin n) (A : List (Tile n)) : Prop :=
  ∃ t, A.head?=some t ∧ i∈t.axes

private lemma begins_drop (i : Fin n) (A : List (Tile n)) (a : Tile n) (h : A≠[]) :
    beginsOn i (A++[a]) → beginsOn i A := by
  cases A with
  | nil => exact (h rfl).elim
  | cons => simp [beginsOn]

theorem written_rooted_order (i : Fin n) (f : W n→Bool) (baseLaw : BaseResilience n)
    {A : List (Tile n)} (o : Order A) (begin : beginsOn i A) (tags : typedOrder A)
    (down : railDown i (useRows A)) (flags : flagsValid i (useRows A) f) :
    ∃ B : List (Tile n), Order B ∧ typedOrder B ∧
      B.map Tile.axes=A.map Tile.axes ∧ useRows B=(useRows A).image (writePoint i f) := by
  induction o with
  | one t fit =>
    let v : Tile n := ⟨t.axes,t.vertices.image (writePoint i f)⟩
    have here : i∈t.axes := by simpa [beginsOn] using begin
    have allowed : allowedTile v := written_origin_kind t i f here
      (tags t (by simp)) (by simpa [useRows] using down) (by simpa [useRows] using flags)
    refine ⟨[v],Order.one v (write_inside_confined t i f here fit),?_,rfl,?_⟩
    · intro u hu
      have e : u=v := by simpa using hu
      simpa [e] using allowed
    · simp [v,useRows]
  | more A t prior fit fresh touch ih =>
    have oldBegin := begins_drop i A t (not_nil prior) begin
    have inside : i∈useAxes A := by
      obtain ⟨r,head,hit⟩ := oldBegin
      have mem : r∈A := List.mem_of_head? head
      exact (useAxes_mem A i).mpr ⟨r,mem,hit⟩
    have newMiss : i∉t.axes := fun h => (Finset.disjoint_left.mp fresh) inside h
    have oldTags : typedOrder A := fun a aA => tags a (List.mem_append_left _ aA)
    have newTag : allowedTile t := tags t (List.mem_append_right _ (by simp))
    have oldShape := assembly_confined prior
    obtain ⟨a,aA,aT⟩ := touch
    have allDown : railDown i (useRows A∪t.vertices) := by simpa [useRows_append,useRows] using down
    have allFlags : flagsValid i (useRows A∪t.vertices) f := by simpa [useRows_append,useRows] using flags
    obtain ⟨priorDown,priorFlags⟩ :=
      old_compatible_prefix (useAxes A) t.axes (useRows A) t.vertices a i f aA aT oldShape fit fresh newMiss allDown allFlags
    obtain ⟨B,ordered,Btags,axesEq,rowsEq⟩ := ih oldBegin oldTags priorDown priorFlags
    obtain ⟨b,individual,attachB,attachT,writeEq⟩ :=
      reflected_resilient_extension (useAxes A) t.axes (useRows A) t.vertices a i f aA aT
        oldShape fit fresh newMiss (tile_resilient t fit baseLaw newTag) allDown allFlags
    let v : Tile n := ⟨t.axes,t.vertices.image (shiftPoint i b)⟩
    have free : Disjoint (useAxes B) v.axes := by
      rw [axis_eq_map axesEq]
      exact fresh
    have attach : meets (useRows B) v.vertices := ⟨shiftPoint i b a,rowsEq.symm ▸ attachB,attachT⟩
    refine ⟨B++[v],Order.more B v ordered (shift_confined t.axes t.vertices i b fit) free attach,?_,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with uB | last
      · exact Btags u uB
      · have e : u=v := by simpa using last
        subst u
        exact written_shift_kind t i b newTag individual
    · simp [List.map_append,axesEq,v]
    · rw [useRows_append,useRows_append]
      simpa [v,useRows,rowsEq] using writeEq.symm

theorem assembly_reflect (q : Nat) (R : Rows n) (i : Fin n) (f : W n→Bool)
    (baseLaw : BaseResilience n) (assembled : Assembly q R)
    (closed : railDown i R) (correct : flagsValid i R f) :
    Assembly q (R.image (writePoint i f)) := by
  obtain ⟨L,order,rows,axis,tags,four,three⟩ := assembled
  have used : i∈useAxes L := by rw [axis]; exact Finset.mem_univ _
  obtain ⟨t,tL,ti⟩ := (useAxes_mem L i).mp used
  obtain ⟨M,mo,perm,head⟩ := reroot order t tL
  have sameRows := (useRows_perm perm).trans rows
  have mtags : typedOrder M := fun a ha => tags a (perm.mem_iff.mp ha)
  obtain ⟨B,bo,btags,eqAxes,eqRows⟩ := written_rooted_order i f baseLaw mo ⟨t,head,ti⟩ mtags
    (sameRows.symm ▸ closed) (sameRows.symm ▸ correct)
  have eqNodes := perm.map (Tile.axes (n:=n))
  refine ⟨B,bo,eqRows.trans (congrArg (fun r : Rows n => r.image (writePoint i f)) sameRows),
    ?_,btags,?_,?_⟩
  · exact (axis_eq_map eqAxes).trans ((useAxes_perm perm).trans axis)
  · unfold countAxis at four ⊢
    rw [eqAxes, (eqNodes.filter (fun T : W n => T.card==4)).length_eq]
    exact four
  · unfold countAxis at three ⊢
    rw [eqAxes, (eqNodes.filter (fun T : W n => T.card==3)).length_eq]
    exact three

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing



namespace PEqualNP.Outside.L_meta_57339_aux.AssemblyInverse

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Compression
open PEqualNP.Outside.L_meta_57339_aux.VertexGluing (Rows railDown singleLow flagsValid edge writePoint Assembly BaseResilience assembly_reflect)
noncomputable section

def positiveRows (w : W n→Nat) : Rows n := Finset.univ.filter (fun x => 0<w x)
def capOne (w : W n→Nat) : Prop := ∀ x, w x≤1

lemma pin (w : W n→Nat) (x : W n) : x∈positiveRows w ↔ 0<w x := by
  simp [positiveRows]

lemma compress_cap (w : W n→Nat) (u : capOne w) (i : Fin n) : capOne (compress i w) := by
  intro x
  unfold compress
  split
  · exact (min_le_right _ _).trans (u x)
  · exact max_le (u x) (u (insert i x))

lemma compressed_down (i : Fin n) (w : W n→Nat) : railDown i (positiveRows (compress i w)) := by
  intro x hx
  by_cases hi : i∈x
  · let z := x.erase i
    have lo : i∉z := by simp [z]
    have hx' : 0<compress i w (insert i z) := by
      simpa only [z,Finset.insert_erase hi] using (pin _ x).mp hx
    rw [compress_high _ _ lo] at hx'
    apply (pin _ z).mpr
    rw [compress_low _ _ lo]
    exact hx'.trans_le ((min_le_left _ _).trans (le_max_left _ _))
  · simpa only [Finset.erase_eq_of_notMem hi] using hx

private lemma split_edge {x y : W n} (adj : edge x y) :
    (∃ j, j∉x ∧ y=insert j x) ∨ (∃ j, j∉y ∧ x=insert j y) := by
  obtain ⟨j,diff,same⟩ := adj
  by_cases xj : j∈x
  · have yj : j∉y := fun h => diff (iff_of_true xj h)
    refine Or.inr ⟨j,yj,?_⟩
    ext k
    by_cases kj : k=j
    · subst k
      simp [xj]
    · have miss : k∉({j}:W n) := by simpa using kj
      simpa [Finset.mem_insert,kj] using (same k miss)
  · have yj : j∈y := by
      by_contra h
      exact diff (iff_of_false xj h)
    refine Or.inl ⟨j,xj,?_⟩
    ext k
    by_cases kj : k=j
    · subst k
      simp [yj]
    · have miss : k∉({j}:W n) := by simpa using kj
      simpa [Finset.mem_insert,kj] using (same k miss).symm

private lemma low_single_bool (i : Fin n) (w : W n→Nat) (u : capOne w) {x : W n}
    (s : singleLow i (positiveRows w) x) : projSingleton i w x := by
  have present := (pin w x).mp s.2.1
  have high : ¬ 0<w (insert i x) := fun h => s.2.2 ((pin w _).mpr h)
  have low := u x
  unfold projSingleton
  omega

private lemma up_adjacency (i j : Fin n) (w : W n→Nat) {x : W n}
    (xi : i∉x) (yi : i∉insert j x) (xj : j∉x) (xIn : 0<w x) (yIn : 0<w (insert j x)) :
    projUp i w x (insert j x) := by
  have ne : i≠j := by
    intro e
    subst j
    exact yi (Finset.mem_insert_self _ _)
  have m : 0<min (w x) (w (insert j x)) := Nat.lt_min.mpr ⟨xIn,yIn⟩
  exact ⟨xi,j,ne,xj,rfl,by unfold squareEdges; omega⟩

theorem flags_of_exact_step (i : Fin n) (w : W n→Nat) (unit : capOne w)
    (same : ∀ j, margin j (compress i w)=margin j w) :
    flagsValid i (positiveRows (compress i w)) (flipChoice i w) := by
  intro x y xs ys adj
  have u := compress_cap w unit i
  have xOne := low_single_bool i _ u xs
  have yOne := low_single_bool i _ u ys
  have posX := (pin _ x).mp xs.2.1
  have posY := (pin _ y).mp ys.2.1
  have ask : projAdj i (compress i w) x y := by
    rcases split_edge adj with ⟨j,xj,rfl⟩ | ⟨j,yj,rfl⟩
    · exact Or.inl (up_adjacency i j _ xs.1 ys.1 xj posX posY)
    · exact Or.inr (up_adjacency i j _ ys.1 xs.1 yj posY posX)
  exact reflect_same_choice i w same x y (Relation.ReflTransGen.single ⟨ask,xOne,yOne⟩) xOne yOne

private lemma marking_positive (w : W n→Nat) (unit : capOne w) :
    marking (positiveRows w)=w := by
  funext x
  by_cases h : 0<w x
  · have e : w x=1 := by
      have c := unit x
      omega
    simp [marking,pin,h,e]
  · have e : w x=0 := by omega
    simp [marking,pin,e]

theorem physical_inverse_rows (i : Fin n) (w : W n→Nat) (unit : capOne w) :
    (positiveRows (compress i w)).image (writePoint i (flipChoice i w))=positiveRows w := by
  have eq := reflect_weight_image (positiveRows (compress i w)) i (flipChoice i w)
  rw [marking_positive _ (compress_cap w unit i),reflect_recovers] at eq
  ext x
  have mark := congrArg (fun a : W n→Nat => 0<a x) eq
  have pos : (0<marking ((positiveRows (compress i w)).image (writePoint i (flipChoice i w))) x) ↔
      x∈(positiveRows (compress i w)).image (writePoint i (flipChoice i w)) := by
    by_cases hx : x∈(positiveRows (compress i w)).image (writePoint i (flipChoice i w)) <;> simp [marking,hx]
  exact pos.symm.trans ((Iff.of_eq mark).trans (pin w x).symm)

theorem assembly_step_inverse (q : Nat) (i : Fin n) (w : W n→Nat) (unit : capOne w)
    (baseLaw : BaseResilience n) (same : ∀ j, margin j (compress i w)=margin j w)
    (prev : Assembly q (positiveRows (compress i w))) : Assembly q (positiveRows w) := by
  have p := assembly_reflect q _ i (flipChoice i w) baseLaw prev
    (compressed_down i w) (flags_of_exact_step i w unit same)
  rwa [physical_inverse_rows i w unit] at p

end
end PEqualNP.Outside.L_meta_57339_aux.AssemblyInverse




namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators

noncomputable section

abbrev W (n : Nat) := Finset (Fin n)

def downward (A : Finset (W n)) : Prop :=
  ∀ ⦃x y : W n⦄, y∈A → x⊆y → x∈A

def near (A : Finset (W n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j≠i ∧ ({i,j} : W n)∈A)

def through (A : Finset (W n)) (i : Fin n) : Finset (W n) :=
  A.filter (fun x => i∈x)

def highs (A : Finset (W n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 3≤(near A i).card)

def silent (A : Finset (W n)) (i : Fin n) : Prop :=
  ∀ x∈A, x.card=3 → i∉x

theorem near_symm (A : Finset (W n)) {i j : Fin n} (e : j∈near A i) : i∈near A j := by
  obtain ⟨hne,face⟩ := (Finset.mem_filter.mp e).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,by
    rwa [Finset.pair_comm j i]⟩

private lemma erase_hits (A : Finset (W n)) (decr : downward A) (i : Fin n) :
    (through A i).image (fun x => x.erase i) ⊆ (near A i).powerset := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨ax,ix⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_powerset.mpr
  intro j hj
  obtain ⟨ne,jx⟩ := Finset.mem_erase.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,decr ax ?_⟩
  simpa [Finset.insert_subset_iff,ix,jx]

private lemma erase_card (A : Finset (W n)) (i : Fin n) :
    ((through A i).image (fun x => x.erase i)).card = (through A i).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  have ix := (Finset.mem_filter.mp hx).2
  have iy := (Finset.mem_filter.mp hy).2
  simpa [Finset.insert_erase ix,Finset.insert_erase iy] using
    congrArg (insert i) eq

theorem degree_at_least_two (A : Finset (W n)) (decr : downward A) (i : Fin n)
    (many : 4≤(through A i).card) : 2≤(near A i).card := by
  have bound := Finset.card_le_card (erase_hits A decr i)
  rw [erase_card,Finset.card_powerset] at bound
  by_contra! no
  have e : (near A i).card=0 ∨ (near A i).card=1 := by omega
  rcases e with e | e <;> simp only [e, Nat.pow_zero, Nat.pow_one] at bound <;> omega

theorem degree_two_triangle (A : Finset (W n)) (decr : downward A) (i : Fin n)
    (many : 4≤(through A i).card) (deg : (near A i).card=2) :
    insert i (near A i)∈A ∧ (insert i (near A i)).card=3 := by
  have sub := erase_hits A decr i
  have enough : ((near A i).powerset).card ≤ ((through A i).image (fun x => x.erase i)).card := by
    rw [Finset.card_powerset,deg,erase_card]
    exact many
  have eq := Finset.eq_of_subset_of_card_le sub enough
  have anchor : near A i ∈ (through A i).image (fun x => x.erase i) := by
    rw [eq]
    exact Finset.mem_powerset_self _
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp anchor
  obtain ⟨ax,ix⟩ := Finset.mem_filter.mp hx
  have center : i ∉ near A i := by simp [near]
  refine ⟨?_,by rw [Finset.card_insert_of_notMem center,deg]⟩
  rw [← ex, Finset.insert_erase ix]
  exact ax

theorem quiet_high_neighborhood (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (i : Fin n) (high : i∈highs A) (quiet : silent A i) :
    near A i ⊆ (highs A).erase i := by
  intro j side
  have ne := (Finset.mem_filter.mp side).2.1
  refine Finset.mem_erase.mpr ⟨ne,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra! no
  have two := degree_at_least_two A decr j (valid j)
  have eq : (near A j).card=2 := by omega
  obtain ⟨face,c⟩ := degree_two_triangle A decr j (valid j) eq
  exact quiet _ face c (Finset.mem_insert_of_mem (near_symm A side))

theorem quiet_high_bound (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (i : Fin n) (high : i∈highs A) (quiet : silent A i) :
    (near A i).card ≤ (highs A).card-1 := by
  rw [← Finset.card_erase_of_mem high]
  exact Finset.card_le_card (quiet_high_neighborhood A decr valid i high quiet)

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles


namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators
noncomputable section

def rank (A : Finset (W n)) (k : Nat) : Finset (W n) := A.filter (fun x => x.card=k)

def incidence (A : Finset (W n)) (k : Nat) (i : Fin n) : Finset (W n) :=
  (through A i).filter (fun x => x.card=k)

def huge (A : Finset (W n)) : Finset (W n) := A.filter (fun x => 4≤x.card)

theorem degree_pairs (A : Finset (W n)) (i : Fin n) :
    (incidence A 2 i).card = (near A i).card := by
  have equal : incidence A 2 i = (near A i).image (fun j => ({i,j} : W n)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨step,two⟩ := Finset.mem_filter.mp hx
      obtain ⟨inside,has⟩ := Finset.mem_filter.mp step
      have size : (x.erase i).card=1 := by rw [Finset.card_erase_of_mem has,two]
      obtain ⟨j,erase⟩ := Finset.card_eq_one.mp size
      have member : j∈x.erase i := by simp [erase]
      have direction := (Finset.mem_erase.mp member).1
      have exactWord : ({i,j} : W n)=x := by
        simpa only [erase] using Finset.insert_erase has
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,direction,exactWord ▸ inside⟩,exactWord⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ne,face⟩ := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨face,by simp⟩,?_⟩
      simp [ne.symm,Finset.card_insert_of_notMem]
  rw [equal]
  apply Finset.card_image_of_injOn
  intro a ha b hb pair
  have ai : i∉({a} : W n) := by
    simpa using (Finset.mem_filter.mp ha).2.1.symm
  have bi : i∉({b} : W n) := by
    simpa using (Finset.mem_filter.mp hb).2.1.symm
  have eq := congrArg (fun w : W n => w.erase i) pair
  simpa only [Finset.erase_insert ai,Finset.erase_insert bi,Finset.singleton_inj] using eq

lemma face_subset_near (A : Finset (W n)) (down : downward A) (i : Fin n) {x : W n}
    (hx : x∈A) (iX : i∈x) : x⊆insert i (near A i) := by
  intro j jX
  by_cases same : j=i
  · subst j
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,down hx (by
      simp [Finset.insert_subset_iff,iX,jX])⟩

theorem low_single_triangle (A : Finset (W n)) (down : downward A)
    (i : Fin n) (valid : 4≤(through A i).card) (deg : (near A i).card=2) :
    (incidence A 3 i).card=1 := by
  let t := insert i (near A i)
  obtain ⟨ht,card⟩ := degree_two_triangle A down i valid deg
  apply Finset.card_eq_one.mpr
  refine ⟨t,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hA,three⟩ := Finset.mem_filter.mp hx
    obtain ⟨face,center⟩ := Finset.mem_filter.mp hA
    apply Finset.mem_singleton.mpr
    apply Finset.eq_of_subset_of_card_le (face_subset_near A down i face center)
    exact card.le.trans_eq three.symm
  · intro hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,Finset.mem_insert_self _ _⟩,card⟩

theorem count_incidence (A : Finset (W n)) (k : Nat) :
    (∑ i : Fin n, (incidence A k i).card) = k*(rank A k).card := by
  have alt (i : Fin n) : incidence A k i = (rank A k).filter (fun x => i∈x) := by
    ext x
    simp only [incidence,through,rank,Finset.mem_filter]
    tauto
  calc
    _ = ∑ i : Fin n, ∑ _x ∈ (rank A k).filter (fun x => i∈x), 1 := by simp [alt]
    _ = ∑ i : Fin n, ∑ x∈rank A k, if i∈x then 1 else 0 := by simp only [Finset.sum_filter]
    _ = k*(rank A k).card := by
      rw [Finset.sum_comm]
      have each (x : W n) (hx : x∈rank A k) :
          (∑ i : Fin n, if i∈x then 1 else 0)=k := by
        rw [← Finset.sum_filter,show Finset.univ.filter (fun i : Fin n => i∈x)=x by
          ext i; simp]
        simpa using (Finset.mem_filter.mp hx).2
      have eq := Finset.sum_congr (rfl : rank A k = rank A k) each
      simpa [Nat.mul_comm] using eq

private lemma filled_singletons (A : Finset (W n)) (down : downward A)
    (valid : ∀ i, 4≤(through A i).card) : ∀ i, ({i} : W n)∈A := by
  intro i
  have nonempty : (through A i).Nonempty := Finset.card_pos.mp (by have a:=valid i; omega)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨Ax,ix⟩ := Finset.mem_filter.mp hx
  exact down Ax (by simpa using ix)

theorem count_small (A : Finset (W n)) (down : downward A)
    (valid : ∀ i, 4≤(through A i).card) (pos : 0<n) :
    (rank A 0).card=1 ∧ (rank A 1).card=n := by
  have singles := filled_singletons A down valid
  have empty : (∅ : W n)∈A := down (singles ⟨0,pos⟩) (Finset.empty_subset _)
  constructor
  · apply Finset.card_eq_one.mpr
    refine ⟨∅,?_⟩
    ext x
    simp only [rank,Finset.mem_filter,Finset.card_eq_zero,Finset.mem_singleton]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨empty,rfl⟩
  · have eq : rank A 1 = Finset.univ.image (fun i => ({i} : W n)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · intro hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨singles i,by simp⟩
    have inj : Function.Injective (fun i : Fin n => ({i} : W n)) := by
      intro i j e
      simpa using e
    rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

private def tailRank (A : Finset (W n)) (k : Nat) : Finset (W n) := A.filter (fun x => k≤x.card)

private lemma rank_partition (A : Finset (W n)) (k : Nat) :
    (rank A k).card+(tailRank A (k+1)).card=(tailRank A k).card := by
  have entry : (tailRank A k).filter (fun x => x.card=k) = rank A k := by
    ext x
    simp only [tailRank,rank,Finset.mem_filter]
    by_cases h : x∈A <;> simp [h] <;> omega
  have later : (tailRank A k).filter (fun x => ¬ x.card=k) = tailRank A (k+1) := by
    ext x
    simp only [tailRank,Finset.mem_filter]
    by_cases h : x∈A <;> simp [h] <;> omega
  have e := Finset.card_filter_add_card_filter_not (s:=tailRank A k) (fun x => x.card=k)
  rwa [entry,later] at e

theorem rank_sum (A : Finset (W n)) :
    A.card = (rank A 0).card + (rank A 1).card + (rank A 2).card +
      (rank A 3).card + (huge A).card := by
  have bot : tailRank A 0 = A := by ext x; simp [tailRank]
  have top : tailRank A 4 = huge A := rfl
  have e0 := rank_partition A 0
  have e1 := rank_partition A 1
  have e2 := rank_partition A 2
  have e3 := rank_partition A 3
  simp only [Nat.reduceAdd] at e0 e1 e2 e3
  rw [bot] at e0
  rw [top] at e3
  omega

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles


namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators
noncomputable section

def triangleLoad (A : Finset (W n)) (i : Fin n) : Nat :=
  ((through A i).filter (fun x => x.card=3)).card

def extraDegree (A : Finset (W n)) : Nat :=
  (highs A).sum (fun i => (near A i).card-3)

def highTriples (A : Finset (W n)) : Nat :=
  (highs A).sum (triangleLoad A)

lemma silent_of_zero (A : Finset (W n)) (i : Fin n) (zero : triangleLoad A i=0) :
    silent A i := by
  intro x hx hc hi
  have hit : x ∈ (through A i).filter (fun y => y.card=3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hi⟩,hc⟩
  have pos : 0<triangleLoad A i := Finset.card_pos.mpr ⟨x,hit⟩
  omega

private lemma rigid_zero {h : Nat} : 6*h≠4 := by omega

private lemma rigid_small {c d k h : Nat} (bill : c+3*d+2*k+6*h=4)
    (positive : 0<c) (few : c<4) (all : c≤k) : False := by omega

private lemma rigid_no_silent {c d : Nat} (few : c<4)
    (high : 3≤d) (silentBound : d≤c-1) : False := by omega

private lemma rigid_upper {c d k h : Nat} (bill : c+3*d+2*k+6*h=4) : c≤4 := by omega

private lemma rigid_no_extras {d k h : Nat} (bill : 4+3*d+2*k+6*h=4) :
    d=0 ∧ k=0 ∧ h=0 := by omega

theorem exactly_four_rigid (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (H : Nat)
    (slack : (highs A).card+3*extraDegree A+2*highTriples A+6*H=4) :
    (highs A).card=4 ∧ H=0 ∧ ∀ i∈highs A, near A i=(highs A).erase i ∧ silent A i := by
  have upper : (highs A).card≤4 := rigid_upper slack
  have lower : 4≤(highs A).card := by
    apply Nat.le_of_not_lt
    intro few
    have positive : 0<(highs A).card := Nat.pos_of_ne_zero (fun h => by
      have none := Finset.card_eq_zero.mp h
      unfold extraDegree highTriples at slack
      rw [none] at slack
      simp only [Finset.card_empty,Finset.sum_empty,Nat.mul_zero,Nat.zero_add] at slack
      exact rigid_zero slack)
    have each (i) (hi : i∈highs A) : 1≤triangleLoad A i := by
      apply Nat.le_of_not_lt
      intro bad
      have z : triangleLoad A i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)
      have quiet : silent A i := silent_of_zero A i z
      have small := quiet_high_bound A decr valid i hi quiet
      have large : 3≤(near A i).card := (Finset.mem_filter.mp hi).2
      exact rigid_no_silent few large small
    have all : (∑ _i ∈ highs A, 1) ≤ highTriples A := Finset.sum_le_sum each
    have nTrip : (highs A).card≤highTriples A := by simpa [Finset.sum_const] using all
    exact rigid_small slack positive few nTrip
  have card : (highs A).card=4 := Nat.le_antisymm upper lower
  have bill : 4+3*extraDegree A+2*highTriples A+6*H=4 := by
    simpa only [card] using slack
  obtain ⟨jZero,kZero,hZero⟩ := rigid_no_extras bill
  refine ⟨card,hZero,?_⟩
  intro i hi
  have degreeG : 3≤(near A i).card := (Finset.mem_filter.mp hi).2
  have jBound : (near A i).card-3≤extraDegree A :=
    Finset.single_le_sum (f:=fun j : Fin n => (near A j).card-3) (fun _ _ => Nat.zero_le _) hi
  have kBound : triangleLoad A i≤highTriples A :=
    Finset.single_le_sum (f:=triangleLoad A) (fun _ _ => Nat.zero_le _) hi
  rw [jZero] at jBound
  rw [kZero] at kBound
  have degreeE : (near A i).card=3 :=
    Nat.le_antisymm (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero jBound)) degreeG
  have quiet : silent A i := silent_of_zero A i (Nat.eq_zero_of_le_zero kBound)
  refine ⟨Finset.eq_of_subset_of_card_le (quiet_high_neighborhood A decr valid i hi quiet) ?_,quiet⟩
  rw [Finset.card_erase_of_mem hi,card,degreeE] <;> decide

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles


namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators
noncomputable section

private def rankCost (A : Finset (W n)) (i : Fin n) : Nat :=
  3*(near A i).card + 2*triangleLoad A i

private lemma rank_cost_twothirds (A : Finset (W n)) :
    (∑ i : Fin n, rankCost A i) = 6*(rank A 2).card+6*(rank A 3).card := by
  have pairCounts : (∑ i : Fin n, (near A i).card)=2*(rank A 2).card := by
    simpa only [degree_pairs] using count_incidence A 2
  have tripleCounts : (∑ i : Fin n, triangleLoad A i)=3*(rank A 3).card := by
    simpa only [triangleLoad,incidence] using count_incidence A 3
  simp only [rankCost,Finset.sum_add_distrib,← Finset.mul_sum,pairCounts,tripleCounts]
  omega

private lemma rank_cost_split (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) :
    (∑ i : Fin n, rankCost A i) =
      8*n + (highs A).card + 3*extraDegree A + 2*highTriples A := by
  have atCoord (i : Fin n) :
      rankCost A i = 8 + (if i∈highs A then 1+3*((near A i).card-3)+2*triangleLoad A i else 0) := by
    unfold rankCost
    by_cases big : i∈highs A
    · have min : 3≤(near A i).card := (Finset.mem_filter.mp big).2
      simp only [if_pos big]
      omega
    · have over : ¬3≤(near A i).card := by
        intro h
        exact big (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have min := degree_at_least_two A decr i (valid i)
      have d : (near A i).card=2 := by omega
      have t : triangleLoad A i=1 := low_single_triangle A decr i (valid i) d
      simp [big,d,t]
  simp_rw [atCoord]
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun i : Fin n => i∈highs A)) = highs A by ext i; simp]
  have allEight : (∑ _i : Fin n, (8 : Nat)) = 8*n := by simp [Nat.mul_comm]
  have hiOnes : (∑ _i∈highs A, (1 : Nat)) = (highs A).card := by simp
  have hin : (∑ i∈highs A, 3*((near A i).card-3)) = 3*extraDegree A := by
    rw [extraDegree,Finset.mul_sum]
  have hit : (∑ i∈highs A, 2*triangleLoad A i) = 2*highTriples A := by
    rw [highTriples,Finset.mul_sum]
  simp only [Finset.sum_add_distrib,allEight,hiOnes,hin,hit,Nat.add_assoc]

theorem minimal_slack (q : Nat) (A : Finset (W (4+3*q))) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) :
    (highs A).card+3*extraDegree A+2*highTriples A+6*(huge A).card=4 := by
  have ranks := rank_sum A
  obtain ⟨rk0,rk1⟩ := count_small A decr valid (by omega)
  rw [size,rk0,rk1] at ranks
  have globC := rank_cost_twothirds A
  have locC := rank_cost_split A decr valid
  omega

theorem actual_four_high (q : Nat) (A : Finset (W (4+3*q))) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) :
    (highs A).card=4 ∧ (huge A).card=0 ∧
      ∀ i∈highs A, near A i=(highs A).erase i ∧ silent A i :=
  exactly_four_rigid A decr valid _ (minimal_slack q A decr valid size)

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles



namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators
noncomputable section

private lemma degree_low (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (i : Fin n) (low : i∉highs A) :
    (near A i).card=2 := by
  have over : ¬3≤(near A i).card :=
    fun h => low (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have min := degree_at_least_two A decr i (valid i)
  omega

private lemma lows_union (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card)
    (quiet : ∀ i∈highs A, silent A i) :
    (rank A 3).biUnion id = Finset.univ \ highs A := by
  ext i
  constructor
  · intro h
    obtain ⟨T,ranked,iT⟩ := Finset.mem_biUnion.mp h
    obtain ⟨tA,t3⟩ := Finset.mem_filter.mp ranked
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hi => quiet i hi T tA t3 iT⟩
  · intro hi
    have outside := (Finset.mem_sdiff.mp hi).2
    have two := degree_low A decr valid i outside
    obtain ⟨tA,t3⟩ := degree_two_triangle A decr i (valid i) two
    exact Finset.mem_biUnion.mpr ⟨insert i (near A i),Finset.mem_filter.mpr ⟨tA,t3⟩,
      Finset.mem_insert_self _ _⟩

theorem triples_disjoint (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (quiet : ∀ i∈highs A, silent A i) :
    (↑(rank A 3) : Set (W n)).PairwiseDisjoint id := by
  intro T hT U hU different
  apply Finset.disjoint_left.mpr
  intro i iT iU
  obtain ⟨tA,t3⟩ := Finset.mem_filter.mp hT
  obtain ⟨uA,u3⟩ := Finset.mem_filter.mp hU
  have outside : i∉highs A := fun hi => quiet i hi T tA t3 iT
  have two := degree_low A decr valid i outside
  have exactly := low_single_triangle A decr i (valid i) two
  obtain ⟨s,single⟩ := Finset.card_eq_one.mp exactly
  have ti : T∈incidence A 3 i := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨tA,iT⟩,t3⟩
  have ui : U∈incidence A 3 i := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨uA,iU⟩,u3⟩
  rw [single] at ti ui
  exact different ((Finset.mem_singleton.mp ti).trans (Finset.mem_singleton.mp ui).symm)

theorem triples_count (q : Nat) (A : Finset (W (4+3*q))) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) :
    (rank A 3).card=q := by
  obtain ⟨four,_,net⟩ := actual_four_high q A decr valid size
  have quiet : ∀ i∈highs A, silent A i := fun i h => (net i h).2
  have pairs := triples_disjoint A decr valid quiet
  have count := Finset.card_biUnion pairs
  rw [lows_union A decr valid quiet,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,four] at count
  have value : (∑ T∈rank A 3, (id T).card)=3*(rank A 3).card := by
    have eq : (∑ T∈rank A 3, (id T).card)=∑ _T∈rank A 3, (3:Nat) := by
      apply Finset.sum_congr rfl
      intro T T3
      exact (Finset.mem_filter.mp T3).2
    simpa [Nat.mul_comm] using eq
  rw [value] at count
  omega

theorem sorted_faces (q : Nat) (A : Finset (W (4+3*q))) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) (x : W (4+3*q)) :
    x∈A ↔ (x⊆highs A ∧ x.card≤2) ∨ ∃ T∈rank A 3, x⊆T := by
  obtain ⟨four,noHuge,net⟩ := actual_four_high q A decr valid size
  have small (y : W (4+3*q)) (hy : y∈A) : y.card≤3 := by
    by_contra! no
    have inHuge : y∈huge A := Finset.mem_filter.mpr ⟨hy,no⟩
    rw [Finset.card_eq_zero.mp noHuge] at inHuge
    exact Finset.notMem_empty _ inHuge
  constructor
  · intro has
    by_cases triple : x.card=3
    · exact Or.inr ⟨x,Finset.mem_filter.mpr ⟨has,triple⟩,Finset.Subset.rfl⟩
    · have sx := small x has
      have pairOrSmaller : x.card≤2 := by omega
      by_cases zero : x=∅
      · exact Or.inl ⟨by simpa [zero],pairOrSmaller⟩
      · obtain ⟨i,ix⟩ := Finset.nonempty_iff_ne_empty.mpr zero
        have sub := face_subset_near A decr i has ix
        by_cases high : i∈highs A
        · rw [(net i high).1,Finset.insert_erase high] at sub
          exact Or.inl ⟨sub,pairOrSmaller⟩
        · obtain ⟨tA,t3⟩ := degree_two_triangle A decr i (valid i)
            (degree_low A decr valid i high)
          exact Or.inr ⟨insert i (near A i),Finset.mem_filter.mpr ⟨tA,t3⟩,sub⟩
  · rintro (⟨sub,sc⟩|⟨T,T3,sub⟩)
    · by_cases pair : x.card=2
      · obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp pair
        have iH : i∈highs A := sub (by simp)
        have jH : j∈highs A := sub (by simp)
        have nj : j∈near A i := (net i iH).1.symm ▸ Finset.mem_erase.mpr ⟨ij.symm,jH⟩
        exact (Finset.mem_filter.mp nj).2.2
      · have asize : x.card=0 ∨ x.card=1 := by omega
        have singles := filled_singletons A decr valid
        rcases asize with zero | one
        · obtain rfl := Finset.card_eq_zero.mp zero
          exact decr (singles ⟨0,by omega⟩) (Finset.empty_subset _)
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
          exact singles i
    · exact decr (Finset.mem_filter.mp T3).1 sub

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles


namespace PEqualNP.Outside.L_meta_57339_aux.LowTriangles

open Classical
open scoped BigOperators
noncomputable section

private lemma rank_zero_through (A : Finset (W n)) (i : Fin n) :
    (rank (through A i) 0).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨side,c⟩ := Finset.mem_filter.mp hx
  have xx := Finset.card_eq_zero.mp c
  have incl := (Finset.mem_filter.mp side).2
  rw [xx] at incl
  exact Finset.notMem_empty _ incl

private lemma rank_one_through (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (i : Fin n) :
    (rank (through A i) 1).card=1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨{i},?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨side,c⟩ := Finset.mem_filter.mp hx
    have incl := (Finset.mem_filter.mp side).2
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp c
    have eq := Finset.mem_singleton.mp incl
    simpa [eq]
  · intro hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨filled_singletons A decr valid i,by simp⟩,by simp⟩

private lemma triangles_zero_of_quiet (A : Finset (W n)) (i : Fin n) (q : silent A i) :
    triangleLoad A i=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨side,three⟩ := Finset.mem_filter.mp hx
  obtain ⟨mem,has⟩ := Finset.mem_filter.mp side
  exact q x mem three has

private lemma actual_through_bill (A : Finset (W n)) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (noHuge : (huge A).card=0) (i : Fin n) :
    (through A i).card = 1 + (near A i).card + triangleLoad A i := by
  have bigger : huge (through A i) ⊆ huge A := by
    intro x hx
    obtain ⟨th,xx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp th).1,xx⟩
  have zero : (huge (through A i)).card=0 :=
    Nat.eq_zero_of_le_zero ((Finset.card_le_card bigger).trans_eq noHuge)
  have areas := rank_sum (through A i)
  have pair : (rank (through A i) 2).card = (near A i).card := degree_pairs A i
  have tri : (rank (through A i) 3).card = triangleLoad A i := rfl
  rw [rank_zero_through,rank_one_through A decr valid i,zero,pair,tri] at areas
  omega

theorem exact_sorted_counts (q : Nat) (A : Finset (W (4+3*q))) (decr : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) :
    ∀ i, (through A i).card=4 := by
  obtain ⟨four,noHuge,net⟩ := actual_four_high q A decr valid size
  intro i
  have value := actual_through_bill A decr valid noHuge i
  by_cases h : i∈highs A
  · obtain ⟨nearby,quiet⟩ := net i h
    rw [nearby,Finset.card_erase_of_mem h,four,triangles_zero_of_quiet A i quiet] at value
    omega
  · have notHigh : ¬3≤(near A i).card :=
      fun b => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)
    have low := degree_at_least_two A decr i (valid i)
    have two : (near A i).card=2 := by omega
    have one : triangleLoad A i=1 := low_single_triangle A decr i (valid i) two
    omega

end
end PEqualNP.Outside.L_meta_57339_aux.LowTriangles



namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube pairLows)
open PEqualNP.Outside.L_meta_57339_aux.LowTriangles (highs rank through downward actual_four_high silent triples_count
  sorted_faces triples_disjoint lows_union)
noncomputable section

def baseOrigin (D : W n) : Rows n :=
  insert ∅ (D.powersetCard 1 ∪ D.powersetCard 2)

lemma baseOrigin_mem (D x : W n) :
    x∈baseOrigin D ↔ x⊆D ∧ x.card≤2 := by
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp h
        exact ⟨s,by omega⟩
      · obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp h
        exact ⟨s,by omega⟩
  · rintro ⟨sub,cap⟩
    have sz : x.card=0 ∨ x.card=1 ∨ x.card=2 := by omega
    rcases sz with z|one|two
    · rw [Finset.card_eq_zero.mp z]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨sub,one⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨sub,two⟩))

private lemma baseOrigin_size (D : W n) (four : D.card=4) : (baseOrigin D).card=11 := by
  have empty : (∅ : W n)∉D.powersetCard 1∪D.powersetCard 2 := by simp
  have dis : Disjoint (D.powersetCard 1) (D.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    have c := (Finset.mem_powersetCard.mp h₁).2
    have c' := (Finset.mem_powersetCard.mp h₂).2
    omega
  rw [baseOrigin,Finset.card_insert_of_notMem empty,Finset.card_union_of_disjoint dis,
    Finset.card_powersetCard,Finset.card_powersetCard,four] <;> decide

private lemma baseOrigin_fit (D : W n) : confined D (baseOrigin D) := by
  intro x hx y hy i outside
  have h₁ := (baseOrigin_mem D x).mp hx
  have h₂ := (baseOrigin_mem D y).mp hy
  exact iff_of_false (fun h => outside (h₁.1 h)) (fun h => outside (h₂.1 h))

private lemma baseOrigin_pairs (D : W n) (four : D.card=4) (i : Fin n) (iD : i∈D) :
    (pairLows (baseOrigin D) i).card=4 := by
  let F := (D.erase i).image (fun j => ({j}:W n))
  have e : pairLows (baseOrigin D) i=insert ∅ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨xB,absent,up⟩ := Finset.mem_filter.mp hx
      have sx := ((baseOrigin_mem _ _).mp xB).1
      have c := ((baseOrigin_mem _ _).mp up).2
      rw [Finset.card_insert_of_notMem absent] at c
      have r : x.card=0 ∨ x.card=1 := by omega
      rcases r with z | one
      · rw [Finset.card_eq_zero.mp z]
        exact Finset.mem_insert_self _ _
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
        have jd : j∈D := sx (by simp)
        have ne : j≠i := fun h => absent (by simp [h])
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,jd⟩,rfl⟩)
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hf
      · exact Finset.mem_filter.mpr ⟨(baseOrigin_mem D ∅).mpr (by simp),by simp,
          (baseOrigin_mem D _).mpr (by simpa using iD)⟩
      · obtain ⟨j,jF,rfl⟩ := Finset.mem_image.mp hf
        obtain ⟨ne,jD⟩ := Finset.mem_erase.mp jF
        refine Finset.mem_filter.mpr ⟨(baseOrigin_mem D _).mpr (by simpa using jD),by simpa using ne.symm,
          (baseOrigin_mem D _).mpr ?_⟩
        simp [Finset.insert_subset_iff,Finset.card_insert_of_notMem,ne.symm,jD,iD]
  have absent : (∅ : W n)∉F := by simp [F]
  have inj : Function.Injective (fun j : Fin n => ({j}:W n)) := by
    intro j k hk; simpa using hk
  rw [e,Finset.card_insert_of_notMem absent]
  unfold F
  rw [Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem iD,four]

def seedTile (D : W n) : Tile n := ⟨D,baseOrigin D⟩
def zeroCubeTile (T : W n) : Tile n := ⟨T,subcube T ∅⟩

lemma zeroCube_mem (T x : W n) : x∈(zeroCubeTile T).vertices ↔ x⊆T := by
  change x∈subcube T ∅ ↔ _
  rw [cube_agree]
  constructor
  · intro h i ix
    by_contra out
    exact Finset.notMem_empty _ ((h i out).mp ix)
  · intro sub i out
    exact iff_of_false (fun hi => out (sub hi)) (by simp)

private lemma zeroCube_fit (T : W n) : confined T (zeroCubeTile T).vertices := by
  intro x hx y hy i out
  exact iff_of_false (fun h => out ((zeroCube_mem T x).mp hx h))
    (fun h => out ((zeroCube_mem T y).mp hy h))

private theorem seed_order (D : W n) (Ts : List (W n)) (fresh : ∀ T∈Ts,Disjoint D T)
    (separate : Ts.Pairwise Disjoint) : Order (seedTile D::Ts.map zeroCubeTile) := by
  induction Ts using List.reverseRecOn with
  | nil => exact Order.one _ (baseOrigin_fit D)
  | append_singleton Ts T ih =>
    have before := ih (fun U h => fresh U (List.mem_append_left _ h)) (List.pairwise_append.mp separate).1
    let L := seedTile D::Ts.map zeroCubeTile
    have free : Disjoint (useAxes L) T := by
      apply Finset.disjoint_left.mpr
      intro j hj q
      obtain ⟨u,ul,uj⟩ := (useAxes_mem L j).mp hj
      rcases List.mem_cons.mp ul with isBase | other
      · subst u
        exact (Finset.disjoint_left.mp (fresh T (List.mem_append_right _ (by simp)))) uj q
      · obtain ⟨U,UT,rfl⟩ := List.mem_map.mp other
        have d := (List.pairwise_append.mp separate).2.2 U UT T (by simp)
        exact (Finset.disjoint_left.mp d) uj q
    have meeting : meets (useRows L) (zeroCubeTile T).vertices := by
      refine ⟨∅,?_,(zeroCube_mem T ∅).mpr (by simp)⟩
      exact (useRows_mem L ∅).mpr ⟨seedTile D,by simp [L],(baseOrigin_mem D ∅).mpr (by simp)⟩
    simpa only [L,List.cons_append,List.map_append,List.map_cons,List.map_nil] using
      Order.more L (zeroCubeTile T) before (zeroCube_fit T) free meeting

theorem sorted_family_assembly (q : Nat) (A : Rows (4+3*q)) (decl : downward A)
    (valid : ∀ i, 4≤(through A i).card) (size : A.card=11+7*q) :
    Assembly q A := by
  let D := highs A
  let Ts := (rank A 3).toList
  let L := seedTile D::Ts.map zeroCubeTile
  obtain ⟨four,_,core⟩ := actual_four_high q A decl valid size
  have quiet : ∀ i∈D, silent A i := fun i hi => (core i hi).2
  have dis := triples_disjoint A decl valid quiet
  have cf : ∀ T∈Ts,T.card=3 := fun _ h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
  have fresh : ∀ T∈Ts, Disjoint D T := by
    intro T h
    obtain ⟨TA,T3⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp h)
    apply Finset.disjoint_left.mpr
    intro j hi hT
    exact quiet j hi T TA T3 hT
  have separate : Ts.Pairwise Disjoint :=
    List.Pairwise.imp_of_mem (fun h₁ h₂ ne => dis (Finset.mem_toList.mp h₁) (Finset.mem_toList.mp h₂) ne)
      (rank A 3).nodup_toList
  have count : Ts.length=q := by simp [Ts,triples_count q A decl valid size]
  have axesEq : L.map Tile.axes=D::Ts := by simp [L,seedTile,zeroCubeTile,List.map_map,Function.comp_def]
  refine ⟨L,seed_order D Ts fresh separate,?_,?_,?_,?_,?_⟩
  · ext x
    rw [useRows_mem,sorted_faces q A decl valid size]
    constructor
    · rintro ⟨u,hu,ux⟩
      rcases List.mem_cons.mp hu with e | c
      · subst u
        exact Or.inl ((baseOrigin_mem _ _).mp ux)
      · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp c
        exact Or.inr ⟨T,Finset.mem_toList.mp hT,(zeroCube_mem _ _).mp ux⟩
    · rintro (base|⟨T,hT,xT⟩)
      · exact ⟨seedTile D,by simp [L],(baseOrigin_mem _ _).mpr base⟩
      · have v : zeroCubeTile T∈Ts.map zeroCubeTile := List.mem_map.mpr ⟨T,Finset.mem_toList.mpr hT,rfl⟩
        exact ⟨zeroCubeTile T,List.mem_cons.mpr (Or.inr v),(zeroCube_mem _ _).mpr xT⟩
  · apply Finset.eq_univ_of_forall
    intro i
    apply (useAxes_mem L i).mpr
    by_cases inD : i∈D
    · exact ⟨seedTile D,by simp [L],inD⟩
    · have inLow : i∈(rank A 3).biUnion id := by
        rw [lows_union A decl valid quiet]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inD⟩
      obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp inLow
      exact ⟨zeroCubeTile T,List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨T,Finset.mem_toList.mpr hT,rfl⟩)),ht⟩
  · intro u hu
    rcases List.mem_cons.mp hu with e | rest
    · subst u
      exact Or.inl ⟨four,baseOrigin_size D four,fun j hj => baseOrigin_pairs D four j hj⟩
    · obtain ⟨T,hT,rfl⟩ := List.mem_map.mp rest
      exact Or.inr ⟨cf T hT,∅,rfl⟩
  · unfold countAxis
    have none : (Ts.filter (fun v => v.card==4))=[] :=
      List.filter_eq_nil_iff.mpr (fun v h => by simp [cf v h])
    simp [axesEq,none,show D.card=4 from four]
  · unfold countAxis
    have all : (Ts.filter (fun v => v.card==3))=Ts :=
      List.filter_eq_self.mpr (fun v h => by simp [cf v h])
    simp [axesEq,all,count,show D.card=4 from four]

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing


namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
noncomputable section

inductive Reach (n : Nat) : (W n → Nat) → (W n → Nat) → Prop
  | refl (w : W n → Nat) : Reach n w w
  | next (w v : W n → Nat) (i : Fin n) :
      Reach n (compress i w) v → Reach n w v

theorem reach_mass {w v : W n → Nat} (h : Reach n w v) : mass w=mass v := by
  induction h with
  | refl => rfl
  | next w v i _ ih => exact (mass_compress i w).symm.trans ih

theorem reach_margin {w v : W n → Nat} (h : Reach n w v) (i : Fin n) :
    margin i w≤margin i v := by
  induction h with
  | refl => exact le_rfl
  | next w v j _ ih => exact (margin_compress j i w).trans ih

theorem reach_down (w : W n → Nat) : ∃ v, Reach n w v ∧ down v := by
  suffices all : ∀ (k : Nat) (a : W n → Nat), potency a≤k →
      ∃ v, Reach n a v ∧ down v from all _ w le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a bound
    by_cases sorted : down a
    · exact ⟨a,.refl a,sorted⟩
    · unfold down at sorted
      push_neg at sorted
      obtain ⟨i,x,xi,bad⟩ := sorted
      have descent : potency (compress i a)<k :=
        (potency_compress_lt i a xi bad).trans_le bound
      obtain ⟨v,path,done⟩ := ih _ descent (compress i a) le_rfl
      exact ⟨v,.next a v i path,done⟩

theorem pullback_unchanged {w v : W n → Nat} (h : Reach n w v)
    (property : (W n → Nat) → Prop)
    (undo : ∀ a j, (∀ i, margin i (compress j a)=margin i a) → property (compress j a) → property a)
    (ends : ∀ i, margin i w=margin i v) (last : property v) : property w := by
  induction h with
  | refl => exact last
  | next a b j following ih =>
    have noRise (i) : margin i (compress j a)=margin i a := by
      have lower := margin_compress j i a
      have upper := reach_margin following i
      rw [← ends i] at upper
      exact le_antisymm upper lower
    have rem (i) : margin i (compress j a)=margin i b := (noRise i).trans (ends i)
    exact undo a j noRise (ih rem last)

end
end PEqualNP.Outside.L_meta_57339_aux.Compression


namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators

noncomputable section

lemma down_anti {w : W n → Nat} (decr : down w)
    {a b : W n} (ab : a⊆b) : w b ≤ w a := by
  have extra (c : W n) : w (a∪c)≤w a := by
    induction c using Finset.induction_on with
    | empty => simp
    | @insert j c hc ih =>
      rw [Finset.union_insert]
      by_cases hj : j ∈ a∪c
      · simpa [Finset.insert_eq_of_mem hj] using ih
      · exact (decr j (a∪c) hj).trans ih
  simpa only [Finset.union_eq_right.mpr ab] using extra b

lemma margin_sorted (w : W n → Nat) (decr : down w) (i : Fin n) :
    margin i w = (high Finset.univ i).sum w := by
  unfold margin layer
  rw [high_image _ i (up_all i) (dn_all i)]
  have inj : Set.InjOn (insert i) (↑(low Finset.univ i) : Set (W n)) := by
    intro x hx y hy h
    have xi : i∉x := (Finset.mem_filter.mp hx).2
    have yi : i∉y := (Finset.mem_filter.mp hy).2
    simpa only [Finset.erase_insert xi,Finset.erase_insert yi] using
      congrArg (fun z : W n => z.erase i) h
  rw [Finset.sum_image inj]
  apply Finset.sum_congr rfl
  intro x hx
  exact min_eq_right (decr i x (Finset.mem_filter.mp hx).2)

def atSize (i : Fin n) (k : Nat) : Finset (W n) :=
  (high Finset.univ i).filter (fun x => x.card=k)

def bulk (i : Fin n) : Finset (W n) :=
  (high Finset.univ i).filter (fun x => 3≤x.card)

def charge (i : Fin n) (w : W n → Nat) : Nat :=
  6*w {i} + 3*(atSize i 2).sum w + 2*(atSize i 3).sum w

private lemma one_eq (i : Fin n) {x : W n} (ix : i∈x) (c : x.card=1) :
    x={i} := by
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp c
  simpa using (Finset.mem_singleton.mp ix).symm

private lemma layer_split (i : Fin n) :
    high Finset.univ i = ({ {i} } ∪ atSize i 2) ∪ bulk i := by
  ext x
  change (x∈Finset.univ.filter (fun z : W n => i∈z)) ↔ _
  simp only [atSize,bulk,high,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · intro hi
    have pos : 0<x.card := Finset.card_pos.mpr ⟨i,hi⟩
    by_cases c₁ : x.card=1
    · exact Or.inl (Or.inl (one_eq i hi c₁))
    · by_cases c₂ : x.card=2
      · exact Or.inl (Or.inr ⟨hi,c₂⟩)
      · exact Or.inr ⟨hi,by omega⟩
  · rintro ((rfl|⟨h,_⟩)|⟨h,_⟩)
    · simp
    · exact h
    · exact h

private lemma split_loaded (i : Fin n) (w : W n → Nat) (decr : down w) :
    margin i w = w {i} + (atSize i 2).sum w + (bulk i).sum w := by
  have left : Disjoint ({ {i} } : Finset (W n)) (atSize i 2) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain rfl := Finset.mem_singleton.mp hx
    have hc := (Finset.mem_filter.mp hy).2
    simp at hc
  have right : Disjoint (({ {i} } : Finset (W n)) ∪ atSize i 2) (bulk i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have big := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_union.mp hx with a | b
    · obtain rfl := Finset.mem_singleton.mp a
      simp at big
    · have h := (Finset.mem_filter.mp b).2
      omega
  rw [margin_sorted w decr i,layer_split i,Finset.sum_union right,Finset.sum_union left,
    Finset.sum_singleton]

private lemma sum_positive_witness (A : Finset (W n)) (w : W n → Nat) (pos : 0<A.sum w) :
    ∃ x∈A, 0<w x := by
  by_contra ff
  have z : A.sum w=0 := Finset.sum_eq_zero (fun x hx => by
    by_contra nne
    exact ff ⟨x,hx,Nat.pos_of_ne_zero nne⟩)
  omega

private lemma isize (i : Fin n) {x : W n} {k : Nat} (has : i∈x) (hc : x.card=k) :
    x∈atSize i k :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,has⟩,hc⟩

private lemma bulk_fills (i : Fin n) (w : W n → Nat) (decr : down w) :
    0<(bulk i).sum w → 2≤(atSize i 2).sum w ∧ 1≤(atSize i 3).sum w := by
  intro pos
  obtain ⟨x,hx,hpos⟩ := sum_positive_witness _ _ pos
  obtain ⟨hix,bx⟩ := Finset.mem_filter.mp hx
  have ix : i∈x := (Finset.mem_filter.mp hix).2
  have enough : 2≤(x.erase i).card := by
    rw [Finset.card_erase_of_mem ix]
    omega
  obtain ⟨d,dx,dc⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp dc
  have ha : a∈x.erase i := dx (by simp)
  have hb : b∈x.erase i := dx (by simp)
  obtain ⟨ai,ax⟩ := Finset.mem_erase.mp ha
  obtain ⟨bi,bex⟩ := Finset.mem_erase.mp hb
  let p : W n := {i,a}
  let r : W n := {i,b}
  let t : W n := {i,a,b}
  have p_ne_r : p≠r := by
    intro e
    have ap : a∈p := by simp [p]
    rw [e] at ap
    simpa [r,ai,ab] using ap
  have cp : p.card=2 := by simp [p,ai.symm,Finset.card_insert_of_notMem]
  have cr : r.card=2 := by simp [r,bi.symm,Finset.card_insert_of_notMem]
  have ct : t.card=3 := by simp [t,ai.symm,bi.symm,ab,Finset.card_insert_of_notMem]
  have ps : p⊆x := by simp [p,Finset.insert_subset_iff,ix,ax]
  have rs : r⊆x := by simp [r,Finset.insert_subset_iff,ix,bex]
  have ts : t⊆x := by simp [t,Finset.insert_subset_iff,ix,ax,bex]
  have pw : w x≤w p := down_anti decr ps
  have rw' : w x≤w r := down_anti decr rs
  have tw : w x≤w t := down_anti decr ts
  have pMem := isize i (by simp [p]) cp
  have rMem := isize i (by simp [r]) cr
  have tMem := isize i (by simp [t]) ct
  have pp : ({p,r} : Finset (W n)) ⊆ atSize i 2 := by
    simp [Finset.insert_subset_iff,pMem,rMem]
  have lower := Finset.sum_le_sum_of_subset (f:=w) pp
  simp [Finset.sum_insert,p_ne_r] at lower
  have triple := Finset.single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) tMem
  change w p + w r ≤ (atSize i 2).sum w at lower
  change w t ≤ (atSize i 3).sum w at triple
  exact ⟨by omega,by omega⟩

theorem charge_lower (i : Fin n) (w : W n → Nat) (decr : down w) (valid : 4≤margin i w) :
    14≤charge i w := by
  have pos : 0<(high Finset.univ i).sum w := by
    rw [← margin_sorted w decr i]
    omega
  obtain ⟨x,hx,hw⟩ := sum_positive_witness _ _ pos
  have ix : i∈x := (Finset.mem_filter.mp hx).2
  have sx : ({i} : W n)⊆x := by simpa using ix
  have single : 1≤w {i} := hw.trans_le (down_anti decr sx)
  have blocks := split_loaded i w decr
  by_cases enough : 4≤w {i}+(atSize i 2).sum w
  · unfold charge
    omega
  · have large : 0<(bulk i).sum w := by omega
    obtain ⟨two,three⟩ := bulk_fills i w decr large
    unfold charge
    omega

end
end PEqualNP.Outside.L_meta_57339_aux.Compression


namespace PEqualNP.Outside.L_meta_57339_aux.NormalizeSet

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.Compression (W compress Reach reach_down reach_mass reach_margin mass margin down down_anti margin_sorted high)
open PEqualNP.Outside.L_meta_57339_aux.LowTriangles (downward through)

noncomputable section

def indic (A : Finset (W n)) (x : W n) : Nat := if x∈A then 1 else 0

def carrier (w : W n → Nat) : Finset (W n) := Finset.univ.filter (fun x => 0<w x)

def unit (w : W n → Nat) : Prop := ∀ x, w x≤1

theorem unit_indic (A : Finset (W n)) : unit (indic A) := by
  intro x
  unfold indic
  split <;> decide

theorem unit_compress (w : W n → Nat) (hw : unit w) (i : Fin n) : unit (compress i w) := by
  intro x
  unfold compress
  split
  · exact (min_le_right _ _).trans (hw x)
  · exact max_le (hw x) (hw (insert i x))

theorem unit_reach {w v : W n → Nat} (h : Reach n w v) (hw : unit w) : unit v := by
  induction h with
  | refl => exact hw
  | next a b i _ ih =>
    exact ih (unit_compress a hw i)

theorem weight_carrier (w : W n → Nat) (hw : unit w) : w=indic (carrier w) := by
  funext x
  unfold carrier indic
  by_cases pos : 0<w x
  · have one : w x=1 := by
      have hi := hw x
      omega
    simp [pos,one]
  · have zero : w x=0 := by omega
    simp [zero]

theorem downward_carrier (w : W n → Nat) (re : down w) : downward (carrier w) := by
  intro b a ha sub
  have pos := (Finset.mem_filter.mp ha).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos.trans_le (down_anti re sub)⟩

theorem mass_indic (A : Finset (W n)) : mass (indic A)=A.card := by
  have keep : (Finset.univ : Finset (W n)).filter (fun x => x∈A) = A := by ext x; simp
  unfold mass indic
  rw [← Finset.sum_filter,keep]
  simp

theorem sorted_margin_indic (A : Finset (W n)) (decr : down (indic A)) (i : Fin n) :
    margin i (indic A) = (through A i).card := by
  rw [margin_sorted _ decr]
  unfold indic
  rw [← Finset.sum_filter]
  have same : (high Finset.univ i).filter (fun x => x∈A) = through A i := by
    ext x
    simp only [high,through,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
  rw [same]
  simp

theorem exact_normal_family (A : Finset (W n)) :
    ∃ B : Finset (W n), Reach n (indic A) (indic B) ∧ downward B ∧
      B.card=A.card ∧ ∀ i, margin i (indic A)≤(through B i).card := by
  obtain ⟨v,path,done⟩ := reach_down (indic A)
  have un := unit_reach path (unit_indic A)
  let B := carrier v
  have vw : v=indic B := weight_carrier v un
  have massEq := reach_mass path
  rw [vw,mass_indic,mass_indic] at massEq
  have co i := reach_margin path i
  refine ⟨B,vw ▸ path,downward_carrier v done,massEq.symm,?_⟩
  intro i
  have vdec : down (indic B) := vw ▸ done
  simpa only [vw,sorted_margin_indic B vdec] using co i

end
end PEqualNP.Outside.L_meta_57339_aux.NormalizeSet


namespace PEqualNP.Outside.L_meta_57339_aux.NormalizeSet

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Compression (W Reach margin down)
open PEqualNP.Outside.L_meta_57339_aux.LowTriangles (downward through exact_sorted_counts)

noncomputable section

theorem indic_sorted (A : Finset (W n)) (decl : downward A) : down (indic A) := by
  intro i x _
  unfold indic
  by_cases present : insert i x∈A
  · have lower : x∈A := decl present (fun j hj => Finset.mem_insert_of_mem hj)
    simp [present,lower]
  · simp [present]

theorem exact_minimum_reach (q : Nat) (A : Finset (W (4+3*q)))
    (size : A.card=11+7*q) (valid : ∀ i, 4≤margin i (indic A)) :
    ∃ B : Finset (W (4+3*q)), Reach (4+3*q) (indic A) (indic B) ∧ downward B ∧
      B.card=11+7*q ∧ (∀ i, margin i (indic A)=4 ∧ margin i (indic B)=4) := by
  obtain ⟨B,path,decl,same,inc⟩ := exact_normal_family A
  have Bsize := same.trans size
  have Bvalid (i : Fin (4+3*q)) := (valid i).trans (inc i)
  have directionCounts := exact_sorted_counts q B decl Bvalid Bsize
  refine ⟨B,path,decl,Bsize,?_⟩
  intro i
  have upper := inc i
  rw [directionCounts i] at upper
  have mb : margin i (indic B)=4 := (sorted_margin_indic B (indic_sorted B decl) i).trans (directionCounts i)
  exact ⟨le_antisymm upper (valid i),mb⟩

end
end PEqualNP.Outside.L_meta_57339_aux.NormalizeSet



namespace PEqualNP.Outside.L_meta_57339_aux.NibbleCode

abbrev W4 := Finset (Fin 4)

def chunk (b : Bool) (k : Nat) : Nat := if b then k else 0

def nibb (a b c d : Bool) : Nat :=
  chunk a 1 + chunk b 2 + chunk c 4 + chunk d 8

private lemma nibble_bound (a b c d : Bool) : nibb a b c d<16 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def bits (w : W4) (i : Fin 4) : Bool := decide (i∈w)

def encode (w : W4) : Fin 16 :=
  ⟨nibb (bits w 0) (bits w 1) (bits w 2) (bits w 3),nibble_bound _ _ _ _⟩

def decode (c : Fin 16) : W4 :=
  Finset.univ.filter (fun i => c.val.testBit i.val=true)

private theorem bool_mem_bank (a : Bool) : a ∈ ([false,true] : List Bool) := by
  cases a <;> decide

set_option maxRecDepth 8000 in
private theorem byte_bit_bank :
    ([false,true] : List Bool).all (fun a =>
      ([false,true] : List Bool).all (fun b =>
        ([false,true] : List Bool).all (fun c =>
          ([false,true] : List Bool).all (fun d =>
            (List.finRange 4).all (fun i => decide
              ((nibb a b c d).testBit i.val =
                if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d)))))) = true := by
  decide +kernel

private theorem byte_bit (a b c d : Bool) (i : Fin 4) :
    (nibb a b c d).testBit i.val =
      if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d := by
  have h1 := List.all_eq_true.mp byte_bit_bank a (bool_mem_bank a)
  have h2 := List.all_eq_true.mp h1 b (bool_mem_bank b)
  have h3 := List.all_eq_true.mp h2 c (bool_mem_bank c)
  have h4 := List.all_eq_true.mp h3 d (bool_mem_bank d)
  exact of_decide_eq_true (List.all_eq_true.mp h4 i (List.mem_finRange i))

theorem decode_encode (w : W4) : decode (encode w)=w := by
  ext i
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and,encode,byte_bit]
  fin_cases i <;> simp [bits]

private theorem code_roundtrip_bank :
    (List.finRange 16).all (fun c => decide (encode (decode c)=c)) = true := by
  decide +kernel

theorem encode_decode (c : Fin 16) : encode (decode c)=c :=
  of_decide_eq_true (List.all_eq_true.mp code_roundtrip_bank c (List.mem_finRange c))

def coding : W4 ≃ Fin 16 := ⟨encode,decode,decode_encode,encode_decode⟩

theorem index_bit (w : W4) (i : Fin 4) : (encode w).val.testBit i.val = bits w i := by
  unfold encode
  rw [byte_bit]
  fin_cases i <;> rfl

theorem add_direction (w : W4) (i : Fin 4) (low : i∉w) :
    (encode (insert i w)).val=(encode w).val + 2^i.val := by
  fin_cases i
  · change (0:Fin 4)∉w at low
    simp [encode,nibb,bits,chunk,low] <;> omega
  · change (1:Fin 4)∉w at low
    simp [encode,nibb,bits,chunk,low] <;> omega
  · change (2:Fin 4)∉w at low
    simp [encode,nibb,bits,chunk,low] <;> omega
  · change (3:Fin 4)∉w at low
    simp [encode,nibb,bits,chunk,low] <;> omega

end PEqualNP.Outside.L_meta_57339_aux.NibbleCode





namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
noncomputable section

def supportWeight (A : Finset (W n)) (x : W n) : Nat :=
  if x∈A then 1 else 0

private lemma support_mass (A : Finset (W n)) :
    (Finset.univ : Finset (W n)).sum (supportWeight A)=A.card := by
  have eq : Finset.univ.filter (fun x : W n => x∈A) = A := by ext x; simp
  unfold supportWeight
  rw [← Finset.sum_filter,eq]
  simp

theorem layer_card (i : Fin n) : (layer i).card=2^(n-1) := by
  have eq : layer i = ((Finset.univ : W n).erase i).powerset := by
    ext x
    change x∈(Finset.univ.filter (fun z : W n => i∉z)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powerset]
    constructor
    · intro absent j belongs
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro same
      subst j
      exact absent belongs
    · intro sub has
      exact (Finset.mem_erase.mp (sub has)).1 rfl
  rw [eq,Finset.card_powerset,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]

theorem complement_balance (A : Finset (W n)) (i : Fin n) :
    let B := Finset.univ \ A
    margin i (supportWeight A)+B.card = (layer i).card+margin i (supportWeight B) := by
  let B := Finset.univ \ A
  change margin i (supportWeight A)+B.card = (layer i).card+margin i (supportWeight B)
  unfold margin
  rw [← support_mass B,split_sum _ i (up_all i) (dn_all i)]
  change (layer i).sum (fun x => min (supportWeight A x) (supportWeight A (insert i x))) +
      (layer i).sum (fun x => supportWeight B x + supportWeight B (insert i x)) =
      (layer i).card + (layer i).sum (fun x => min (supportWeight B x) (supportWeight B (insert i x)))
  have one : (layer i).card=(∑ _x ∈ layer i, 1) := by simp
  rw [one,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases xA : x∈A <;> by_cases yA : insert i x∈A <;>
    simp [B,supportWeight,xA,yA]

theorem base_criterion (A : Finset (W 4)) (eleven : A.card=11) :
    let B := Finset.univ \ A
    B.card=5 ∧ (∀ i, 4≤margin i (supportWeight A)) ↔
      ∀ i, 1≤margin i (supportWeight B) := by
  let B := Finset.univ \ A
  change B.card=5 ∧ (∀ i, 4≤margin i (supportWeight A)) ↔ ∀ i, 1≤margin i (supportWeight B)
  have h := Finset.card_sdiff_of_subset (Finset.subset_univ A)
  have size : B.card=5 := by
    simpa [B,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,eleven] using h
  constructor
  · intro good i
    have k := complement_balance A i
    change margin i (supportWeight A)+B.card = (layer i).card+margin i (supportWeight B) at k
    rw [size,layer_card] at k
    have a := good.2 i
    omega
  · intro good
    refine ⟨size,?_⟩
    intro i
    have k := complement_balance A i
    change margin i (supportWeight A)+B.card = (layer i).card+margin i (supportWeight B) at k
    rw [size,layer_card] at k
    have a := good i
    omega

end
end PEqualNP.Outside.L_meta_57339_aux.Compression





namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

abbrev Crop {n : Nat} (D : W n) := ↥D

def project (D : W n) (e : Fin d ≃ Crop D) (x : W n) : W d :=
  Finset.univ.filter (fun j => (e j).val∈x)

def extendPoint (D : W n) (e : Fin d ≃ Crop D) (a : W n) (s : W d) : W n :=
  (a\D) ∪ s.image (fun j => (e j).val)

lemma projected_mem (D : W n) (e : Fin d ≃ Crop D) (x : W n) (j : Fin d) :
    j∈project D e x ↔ (e j).val∈x := by simp [project]

lemma extended_mem (D : W n) (e : Fin d ≃ Crop D) (a : W n) (s : W d) (j : Fin d) :
    (e j).val∈extendPoint D e a s ↔ j∈s := by
  unfold extendPoint
  simp only [Finset.mem_union,Finset.mem_sdiff,(e j).property,not_true_eq_false,and_false,false_or,Finset.mem_image]
  constructor
  · rintro ⟨k,hk,eq⟩
    have kk : k=j := e.injective (Subtype.ext eq)
    exact kk ▸ hk
  · intro h
    exact ⟨j,h,rfl⟩

lemma extended_out (D : W n) (e : Fin d ≃ Crop D) (a : W n) (s : W d) (i : Fin n)
    (outside : i∉D) : i∈extendPoint D e a s ↔ i∈a := by
  unfold extendPoint
  simp only [Finset.mem_union,Finset.mem_sdiff,outside,not_false_eq_true,and_true,Finset.mem_image]
  constructor
  · rintro (h|⟨j,_,rfl⟩)
    · exact h
    · exact (outside (e j).property).elim
  · exact Or.inl

lemma project_inj_confined (D : W n) (e : Fin d ≃ Crop D) {x y : W n}
    (h : agree D x y) (eq : project D e x=project D e y) : x=y := by
  ext i
  by_cases inside : i∈D
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,inside⟩
    have out := Iff.of_eq (congrArg (fun s : W d => j∈s) eq)
    rw [projected_mem,projected_mem,hj] at out
    exact out
  · exact h i inside

theorem stretch_recover (D : W n) (e : Fin d ≃ Crop D) (a x : W n) (scope : agree D x a) :
    extendPoint D e a (project D e x)=x := by
  ext i
  by_cases H : i∈D
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,H⟩
    have atCode : (e j).val∈extendPoint D e a (project D e x) ↔ (e j).val∈x :=
      (extended_mem D e a _ j).trans (projected_mem D e x j)
    simpa only [hj] using atCode
  · exact (extended_out D e a _ i H).trans (scope i H).symm

theorem project_insert (D : W n) (e : Fin d ≃ Crop D) (x : W n) (j : Fin d) :
    project D e (insert (e j).val x)=insert j (project D e x) := by
  ext k
  simp only [projected_mem,Finset.mem_insert]
  constructor
  · rintro (hh|hh)
    · exact Or.inl (e.injective (Subtype.ext hh))
    · exact Or.inr hh
  · rintro (rfl|hh)
    · exact Or.inl rfl
    · exact Or.inr hh

theorem lifted_edge (D : W n) (e : Fin d ≃ Crop D) (a : W n) {x y : W d} (adj : edge x y) :
    edge (extendPoint D e a x) (extendPoint D e a y) := by
  obtain ⟨j,now,agreeOther⟩ := adj
  refine ⟨(e j).val,?_,?_⟩
  · simpa only [extended_mem] using now
  · intro i outside
    by_cases inside : i∈D
    · obtain ⟨k,hk⟩ := e.surjective ⟨i,inside⟩
      have no : k∉({j}:W d) := by
        intro mem
        obtain rfl := Finset.mem_singleton.mp mem
        exact outside (Finset.mem_singleton.mpr (congrArg Subtype.val hk).symm)
      have result := (extended_mem D e a x k).trans ((agreeOther k no).trans (extended_mem D e a y k).symm)
      simpa only [hk] using result
    · exact (extended_out D e a x i inside).trans (extended_out D e a y i inside).symm

theorem projected_pair_count (D : W n) (e : Fin d ≃ Crop D) (A : Rows n)
    (fit : confined D A) (j : Fin d) :
    (pairLows (A.image (project D e)) j).card=(pairLows A (e j).val).card := by
  have inj : Set.InjOn (project D e) (↑(pairLows A (e j).val) : Set (W n)) := by
    intro x hx y hy eq
    exact project_inj_confined D e (fit x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) eq
  rw [← Finset.card_image_of_injOn inj]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨pr,low,up⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,yA,rfl⟩ := Finset.mem_image.mp pr
    obtain ⟨z,zA,zEq⟩ := Finset.mem_image.mp up
    have lo : (e j).val∉y := fun h => low ((projected_mem D e y j).mpr h)
    have yScope : agree D z (insert (e j).val y) := by
      intro i out
      have ne : i≠(e j).val := fun eq => out (eq.symm ▸ (e j).property)
      simpa [Finset.mem_insert,ne] using fit z zA y yA i out
    have eq : z = insert (e j).val y :=
      project_inj_confined D e yScope (zEq.trans (project_insert D e y j).symm)
    have yUp : insert (e j).val y∈A := eq ▸ zA
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨yA,lo,yUp⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨yA,yLo,yUp⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ yA,
      fun h => yLo ((projected_mem D e y j).mp h),
      Finset.mem_image.mpr ⟨insert (e j).val y,yUp,project_insert D e y j⟩⟩

theorem resilient_from_crop (D : W n) (e : Fin d ≃ Crop D) (A : Rows n)
    (fit : confined D A) (known : resilient (A.image (project D e))) :
    resilient A := by
  intro a aA
  let j := project D e
  let g := extendPoint D e a
  have map_in {x : W d} (hx : x∈A.image j) : g x∈A := by
    obtain ⟨z,zA,rfl⟩ := Finset.mem_image.mp hx
    show extendPoint D e a (project D e z)∈A
    rw [stretch_recover _ _ _ _ (fit z zA a aA)]
    exact zA
  have gr (x) (xA : x∈A) : g (j x)=x :=
    stretch_recover _ _ _ _ (fit x xA a aA)
  have unmarked {x} (hx : x∈A.image j) (ne : x≠j a) : g x≠a := by
    obtain ⟨z,zA,rfl⟩ := Finset.mem_image.mp hx
    intro bad
    exact ne (congrArg j ((gr z zA).symm.trans bad))
  obtain ⟨⟨v,hv,dv,edgeV⟩,walks⟩ := known (j a) (Finset.mem_image_of_mem j aA)
  constructor
  · refine ⟨g v,map_in hv,unmarked hv dv,?_⟩
    have lifted := lifted_edge D e a edgeV
    change edge (g (j a)) (g v) at lifted
    simpa only [gr a aA] using lifted
  · intro x xA y yA xa ya
    have liftNe (z) (zA : z∈A) (other : z≠a) : j z≠j a :=
      fun eq => other (project_inj_confined D e (fit z zA a aA) eq)
    have route := walks _ (Finset.mem_image_of_mem j xA) _ (Finset.mem_image_of_mem j yA)
      (liftNe x xA xa) (liftNe y yA ya)
    have walk (z u : W d) (h : cutEdge (A.image j) (j a) z u) : cutEdge A a (g z) (g u) := by
      obtain ⟨za,ua,zn,un,step⟩ := h
      exact ⟨map_in za,map_in ua,unmarked za zn,unmarked ua un,lifted_edge D e a step⟩
    have lifted := Relation.ReflTransGen.lift g walk (j x) (j y) route
    change Relation.ReflTransGen (cutEdge A a) (g (j x)) (g (j y)) at lifted
    simpa only [gr x xA,gr y yA] using lifted

theorem base_4d_transfer (n : Nat)
    (known : ∀ A : Rows 4, A.card=11 → (∀ j : Fin 4,(pairLows A j).card=4) → resilient A) :
    BaseResilience n := by
  intro v fit checked
  obtain ⟨four,eleven,margin⟩ := checked
  let e : Fin 4 ≃ Crop v.axes :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using four)).symm
  let A := v.vertices.image (project v.axes e)
  have inj : Set.InjOn (project v.axes e) (↑v.vertices : Set (W n)) :=
    fun x hx y hy eq => project_inj_confined v.axes e (fit x hx y hy) eq
  have s : A.card=11 := by
    unfold A
    rw [Finset.card_image_of_injOn inj]
    exact eleven
  have each (j : Fin 4) : (pairLows A j).card=4 :=
    (projected_pair_count v.axes e v.vertices fit j).trans (margin (e j).val (e j).property)
  exact resilient_from_crop v.axes e v.vertices fit (known A s each)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing















-- The straight-line append, monotonicity and finite interpolation scaffolding is
-- adapted from the authenticated upstream CoverCircuitList, LowMergeWires,
-- FiniteGateBank and GraphSeedSamples helpers at commit eed306fb48188b73ba3d078652b6341f1b2a038a.

namespace PEqualNP.Outside.L_meta_57339_aux.GateRunner
open PEqualNP.CircuitLowerBounds
/-- The wires after running the gates `gs` on the wire list `w`. -/
def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl


end PEqualNP.Outside.L_meta_57339_aux.GateRunner

namespace PEqualNP.Outside.L_meta_57339_aux.GateBank

open PEqualNP
open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_57339_aux.GateRunner (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

/-- A list of legal gates, relative to n input wires. -/
structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    PEqualNP.Outside.L_meta_57339_aux.GateRunner.eval_and2,PEqualNP.Outside.L_meta_57339_aux.GateRunner.eval_or2, readI,readJ] <;> rfl

theorem anyList {raw : X → List Bool} (width : ∀ x, (raw x).length=n) (p : Net n)
    (zero : p.has raw (fun _ => false)) (l : List J) (f : J → X → Bool)
    (known : ∀ i ∈ l, p.has raw (f i)) :
    ∃ q, Grow raw p q l.length 0 ∧ q.has raw (fun x => l.any (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,zero⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => known i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := binary width q _ _ (gq.1 _ (known j (by simp))) old false
    exact ⟨r,chain gq gr,by simpa [List.any_cons] using ans⟩

/-- Append a bounded implementation for every requested output, keeping all earlier wires available. -/
theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

theorem Net.readsBack (p : Net n) : ReadsBack n ⟨p.gates,0⟩ := by
  intro j hj i hi
  exact p.back j hj i (by simpa [gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using hi)

end PEqualNP.Outside.L_meta_57339_aux.GateBank

namespace PEqualNP.Outside.L_meta_57339_aux.LowMergeProof

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- One gate step of the fold. -/
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

/-- The value read from wire `i` by gate number `j` on input `x`. -/
def rd (C : Circuit) (x : List Bool) (g i : ℕ) : Bool :=
  if i < g then (C.wires x).getD i false else false

/-! ## Monotonicity -/

/-- Pointwise order on Bool lists read through `getD`. -/
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h

end PEqualNP.Outside.L_meta_57339_aux.LowMergeProof

namespace PEqualNP.Outside.L_meta_57339_aux.Interpolation

open PEqualNP
open Classical CircuitLowerBounds MetaComplexity PEqualNP.Outside.L_meta_57339_aux.GateBank

abbrev Word (n : Nat) := Finset (Fin n)
abbrev Test (n : Nat) := Word n → Bool

def row (L : List (Test n)) (x : Word n) := L.map (fun f => f x)
def ordered (L : List (Test n)) (x y : Word n) := ∀ f∈L, f x=true → f y=true

def fits (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n)) :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output<L.length+C.size ∧
    ∀ f∈T, ∃ j<L.length+C.size, ∀ x∈A, (C.wires (row L x)).getD j false=f x

private theorem everyList {X J : Type} {w : Nat} {r : X → List Bool}
    (width : ∀ x,(r x).length=w) (p : Net w) (one : p.has r (fun _ => true))
    (l : List J) (f : J → X → Bool) (live : ∀ i∈l,p.has r (f i)) :
    ∃ q, Grow r p q l.length 0 ∧ q.has r (fun x => l.all (fun j => f j x)) := by
  induction l with
  | nil => exact ⟨p,start _ _,one⟩
  | cons i l ih =>
    obtain ⟨q,g,old⟩ := ih (fun j hj => live j (by simp [hj]))
    obtain ⟨s,k,out⟩ := binary width q _ _ (g.1 _ (live i (by simp))) old true
    exact ⟨s,chain g k,by simpa [List.all_cons] using out⟩

theorem sample_interpolation (A : Finset (Word n)) (L : List (Test n)) (T : Finset (Test n))
    (zero : (fun _ => false)∈L) (one : (fun _ => true)∈L) :
    fits A L T ↔ ∀ x∈A, ∀ y∈A, ordered L x y → ∀ f∈T, f x=true → f y=true := by
  constructor
  · rintro ⟨C,mono,_,_,get⟩ x hx y hy ord f hf fv
    obtain ⟨j,_,val⟩ := get f hf
    have le : PEqualNP.Outside.L_meta_57339_aux.LowMergeProof.LeL (row L x) (row L y) := by
      intro i
      by_cases h : i<L.length
      · rw [List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L x).length),
          List.getD_eq_getElem _ _ (by simpa [row] using h : i<(row L y).length)]
        simpa [row] using ord L[i] (List.getElem_mem h)
      · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
    have imp := PEqualNP.Outside.L_meta_57339_aux.LowMergeProof.wires_mono C (fun g hg => (mono g hg).1) _ _ (by simp [row]) le j
    rw [val x hx,val y hy] at imp
    exact imp fv
  · intro mono
    let r := fun x : A => row L x.val
    have width (x : A) : (r x).length=L.length := by simp [r,row]
    let p := empty L.length
    have inp (f : Test n) (hf : f∈L) : p.has r (fun x => f x.val) := by
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hf
      refine ⟨i,by simpa [p,empty] using hi,?_⟩
      intro x
      change (row L x.val).getD i false = f x.val
      rw [List.getD_eq_getElem _ _ (by simpa [row] using hi)]
      simpa [row] using congrFun he x.val
    let U := A.toList
    let term := fun (x : Word n) (y : A) => (L.filter (fun f => f x)).all (fun f => f y.val)
    have termIff (x : Word n) (y : A) : term x y=true ↔ ordered L x y := by
      simp only [term,ordered,List.all_eq_true,List.mem_filter,and_imp]
    obtain ⟨q,cq,allTerms⟩ := batch (raw:=r) p U term L.length 0 (by
      intro x _ net keep
      obtain ⟨s,gs,out⟩ := everyList width net (keep _ (inp _ one)) (L.filter (fun f => f x))
        (fun f y => f y.val) (fun f hf => keep _ (inp f (List.mem_filter.mp hf).1))
      exact ⟨s,allowance gs (List.length_filter_le ..),out⟩)
    obtain ⟨s,cs,allOut⟩ := batch (raw:=r) q T.toList (fun f (x : A) => f x.val) U.length 0 (by
      intro f hf net keep
      obtain ⟨v,gv,out⟩ := anyList width net (keep _ (cq.1 _ (inp _ zero))) (U.filter f) term
        (fun x hx => keep _ (allTerms x (List.mem_filter.mp hx).1))
      refine ⟨v,allowance gv (List.length_filter_le ..),?_⟩
      have eq : (fun y : A => (U.filter f).any (fun x => term x y)) = fun y => f y.val := by
        funext y
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x,hx,holds⟩
          obtain ⟨a,b⟩ := List.mem_filter.mp hx
          exact mono x (by simpa [U] using a) y.val y.property ((termIff x y).mp holds) f
            (by simpa using hf) b
        · intro b
          exact ⟨y.val,List.mem_filter.mpr ⟨by simpa [U] using y.property,b⟩,
            (termIff _ _).mpr (fun _ _ => id)⟩
      exact eq ▸ out)
    let C : Circuit := ⟨s.gates,0⟩
    have cost : s.cost=0 := by rw [cs.2.2,cq.2.2]; simp [p,empty,Net.cost,NotBracket.notCount]
    have no : (C.gates.filter (fun g => decide (g.op=GateOp.not)))=[] := by
      apply List.length_eq_zero_iff.mp
      simpa [C,Net.cost,NotBracket.notCount] using cost
    refine ⟨C,?_,s.readsBack,by have := List.length_pos_of_mem zero; change 0<L.length+_; omega,?_⟩
    · intro g hg
      have ops := s.fan g hg
      have notGate : g.op≠GateOp.not := by
        intro h
        have m : g∈C.gates.filter (fun t => decide (t.op=GateOp.not)) := by simp [hg,h]
        rw [no] at m
        simp at m
      simpa [Set.mem_insert_iff,Set.mem_singleton_iff,notGate] using ops
    · intro f hf
      obtain ⟨j,hj,h⟩ := allOut f (by simpa using hf)
      exact ⟨j,hj,fun x hx => h ⟨x,hx⟩⟩


end PEqualNP.Outside.L_meta_57339_aux.Interpolation

namespace PEqualNP.Outside.L_meta_57339_aux.DirectKeeps

open Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_57339_aux.Interpolation (Word Test row ordered fits sample_interpolation)

noncomputable section

def bit (i : Fin n) (x : Word n) : Bool := decide (i∈x)
def inv (i : Fin n) (x : Word n) : Bool := !(bit i x)

def bank (S : Word n) : List (Test n) :=
  (({fun _ => false,fun _ => true} : Finset (Test n)) ∪
    Finset.univ.image bit ∪ S.image inv).toList

def target (n : Nat) : Finset (Test n) := Finset.univ.image inv

def fitAt (A : Finset (Word n)) (S : Word n) (p : Nat) : Prop :=
  let L := bank S
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output<L.length+C.size ∧ C.size≤p ∧
    ∀ i : Fin n, ∃ j<L.length+C.size, ∀ u∈A,
      (C.wires (L.map (fun g => g u))).getD j false=inv i u

def keepsHere (A : Finset (Word n)) : Prop :=
  ∀ S : Word n, ∀ p : Nat, fitAt A S p ↔ S=Finset.univ

def hasPair (A : Finset (Word n)) (i : Fin n) : Prop :=
  ∃ x∈A, i ∉ x ∧ insert i x ∈ A

private lemma zero_input (S : Word n) : (fun _ => false) ∈ bank S := by simp [bank]
private lemma one_input (S : Word n) : (fun _ => true) ∈ bank S := by simp [bank]
private lemma positive_input (S : Word n) (i : Fin n) : bit i∈bank S := by
  apply Finset.mem_toList.mpr
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem bit (Finset.mem_univ i)))
private lemma seeded_input (S : Word n) (i : Fin n) (hi : i∈S) : inv i∈bank S := by
  exact Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem inv hi))
private lemma target_mem (i : Fin n) : inv i∈target n := Finset.mem_image_of_mem inv (Finset.mem_univ i)

private lemma unbounded (A : Finset (Word n)) (S : Word n) :
    fits A (bank S) (target n) ↔ ∃ p, fitAt A S p := by
  constructor
  · rintro ⟨C,mo,back,out,all⟩
    exact ⟨C.size,C,mo,back,out,le_rfl,fun i => all (inv i) (target_mem i)⟩
  · rintro ⟨p,C,mo,back,out,sz,all⟩
    refine ⟨C,mo,back,out,?_⟩
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact all i

lemma compare_iff (S x y : Word n) :
    ordered (bank S) x y ↔ x⊆y ∧ Disjoint (y\x) S := by
  constructor
  · intro h
    refine ⟨?_,Finset.disjoint_left.mpr ?_⟩
    · intro i hi
      exact of_decide_eq_true (h (bit i) (positive_input S i) (by simp [bit,hi]))
    · intro i di si
      have pp := Finset.mem_sdiff.mp di
      have fail := h (inv i) (seeded_input S i si) (by simp [inv,bit,pp.2])
      simp [inv,bit,pp.1] at fail
  · rintro ⟨sub,dis⟩ f hin
    simp only [bank,Finset.mem_toList,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_image,Finset.mem_univ,true_and] at hin
    rcases hin with (((rfl|rfl)|⟨i,rfl⟩)|⟨i,hi,rfl⟩)
    · exact id
    · exact id
    · simpa [bit] using @sub i
    · simp [inv,bit]
      intro hx hy
      exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨hy,hx⟩) hi

private lemma force_insert (x y : Word n) (i : Fin n) (sub : x⊆y)
    (dis : Disjoint (y\x) ((Finset.univ : Word n).erase i))
    (yi : i∈y) : y = insert i x := by
  ext j
  constructor
  · intro jy
    by_cases jx : j∈x
    · exact Finset.mem_insert_of_mem jx
    · have same : j=i := by
        by_contra h
        exact Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨jy,jx⟩)
          (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      subst j
      exact Finset.mem_insert_self _ _
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact yi
    · exact sub h

private lemma full_fit (A : Finset (Word n)) (p : Nat) : fitAt A Finset.univ p := by
  let C : Circuit := ⟨[],0⟩
  let L : List (Test n) := bank Finset.univ
  have starts : 0 < L.length := List.length_pos_of_mem (zero_input _)
  refine ⟨C,by simp [Monotone2,C],by simp [NestedCover.ReadsBack,C],
    by simpa [C,Circuit.size] using starts, by simp [C,Circuit.size],?_⟩
  intro i
  have wires : inv i∈L := seeded_input _ i (Finset.mem_univ _)
  obtain ⟨j,jb,read⟩ := List.mem_iff_getElem.mp wires
  refine ⟨j,by simpa [C,Circuit.size] using jb,?_⟩
  intro u hu
  change (L.map (fun g => g u)).getD j false=inv i u
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem jb]
  exact congrFun read u

lemma keep_iff_pairs (A : Finset (Word n)) : keepsHere A ↔ ∀ i : Fin n, hasPair A i := by
  constructor
  · intro good i
    by_contra no
    let S : Word n := Finset.univ.erase i
    have notSeed : i∉S := by simp [S]
    have v : fits A (bank S) (target n) := by
      apply (sample_interpolation _ _ _ (zero_input S) (one_input S)).mpr
      intro x hx y hy ord f hf trueX
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
      by_cases h : j=i
      · subst j
        by_contra falseY
        have xi : i∉x := by simpa [inv,bit] using trueX
        have yi : i∈y := by simpa [inv,bit] using falseY
        have comp := (compare_iff S x y).mp ord
        have eq : y=insert i x := force_insert x y i comp.1 comp.2 yi
        exact no ⟨x,hx,xi,eq ▸ hy⟩
      · exact ord (inv j) (seeded_input S j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)) trueX
    obtain ⟨p,fs⟩ := (unbounded A S).mp v
    have full := (good S p).mp fs
    exact notSeed (by rw [full]; exact Finset.mem_univ i)
  · intro all S p
    constructor
    · intro fs
      by_contra no
      have missing : ∃ i : Fin n, i∉S := by
        by_contra hn
        apply no
        apply Finset.eq_univ_of_forall
        intro i
        by_contra hi
        exact hn ⟨i,hi⟩
      obtain ⟨i,noSeed⟩ := missing
      obtain ⟨x,hx,xi,hy⟩ := all i
      have each : ordered (bank S) x (insert i x) := by
        apply (compare_iff S x (insert i x)).mpr
        refine ⟨fun j hj => Finset.mem_insert_of_mem hj,Finset.disjoint_left.mpr ?_⟩
        intro j je js
        obtain ⟨ji,jx⟩ := Finset.mem_sdiff.mp je
        rcases Finset.mem_insert.mp ji with rfl | old
        · exact noSeed js
        · exact jx old
      have mono := (sample_interpolation _ _ _ (zero_input S) (one_input S)).mp
        ((unbounded A S).mpr ⟨p,fs⟩)
      have wrong := mono x hx (insert i x) hy each (inv i) (target_mem i) (by simp [inv,bit,xi])
      simp [inv,bit] at wrong
    · rintro rfl
      exact full_fit A p

end
end PEqualNP.Outside.L_meta_57339_aux.DirectKeeps



namespace PEqualNP.Outside.L_meta_57339_aux.IndexLoss

open Classical
open scoped BigOperators
noncomputable section

variable {X : Type} [DecidableEq X] {m : Nat}

def support (row : Fin m → X) : Finset X := Finset.univ.image row
def fiber (row : Fin m → X) (u : X) : Finset (Fin m) := Finset.univ.filter (fun k => row k=u)
def weight (row : Fin m → X) (u : X) : Nat := (fiber row u).card
def remains (row : Fin m → X) (lost : Finset (Fin m)) : Finset X :=
  (Finset.univ \ lost).image row
def spent (row : Fin m → X) (lost : Finset (Fin m)) (u : X) : Nat :=
  (lost.filter (fun k => row k=u)).card

lemma weight_pos (row : Fin m → X) {u : X} (hu : u ∈ support row) : 0 < weight row u := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
  apply Finset.card_pos.mpr
  exact ⟨k,by simp [fiber]⟩

lemma spent_budget (row : Fin m → X) (lost : Finset (Fin m)) :
    (support row).sum (spent row lost) = lost.card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise (f:=row)
  intro i hi
  exact Finset.mem_image_of_mem row (Finset.mem_univ i)

lemma remains_filter (row : Fin m → X) (lost : Finset (Fin m)) :
    remains row lost = (support row).filter (fun u => spent row lost u < weight row u) := by
  ext u
  have sub : lost.filter (fun k => row k=u) ⊆ fiber row u := by
    intro i hi
    simpa [fiber] using (Finset.mem_filter.mp hi).2
  have card := Finset.card_sdiff_of_subset sub
  have nonemp : (fiber row u \ lost.filter (fun k => row k=u)).Nonempty ↔
      spent row lost u < weight row u := by
    rw [← Finset.card_pos, card]
    change 0 < weight row u - spent row lost u ↔ _
    omega
  constructor
  · intro hu
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hu
    have il := (Finset.mem_sdiff.mp hi).2
    have iu : u ∈ support row := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,ei⟩
    refine Finset.mem_filter.mpr ⟨iu,nonemp.mp ?_⟩
    exact ⟨i,by simp [fiber,ei,il]⟩
  · intro hu
    obtain ⟨i,hi⟩ := nonemp.mpr (Finset.mem_filter.mp hu).2
    have eq : row i = u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    have il : i ∉ lost := by
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨h,eq⟩)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,il⟩,eq⟩

def eraseAll (row : Fin m → X) (Z : Finset X) : Finset (Fin m) :=
  Finset.univ.filter (fun k => row k∈Z)

lemma eraseAll_budget (row : Fin m → X) (Z : Finset X) :
    (eraseAll row Z).card = Z.sum (weight row) := by
  have maps : Set.MapsTo row (↑(eraseAll row Z) : Set (Fin m)) (↑Z : Set X) := by
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro u hu
  change ((eraseAll row Z).filter (fun k => row k=u)).card = (fiber row u).card
  congr 1
  ext k
  by_cases h : row k=u <;> simp [eraseAll,fiber,h,hu]

lemma eraseAll_remains (row : Fin m → X) (Z : Finset X) :
    remains row (eraseAll row Z) = support row \ Z := by
  ext u
  constructor
  · intro hu
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hu
    have outside : u ∉ Z := by
      intro hz
      have killed : i ∈ eraseAll row Z := by simp [eraseAll,ei,hz]
      exact (Finset.mem_sdiff.mp hi).2 killed
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,ei⟩,outside⟩
  · intro hu
    obtain ⟨inA,out⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨i,_,ei⟩ := Finset.mem_image.mp inA
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,ei⟩
    simpa [eraseAll,ei] using out

end
end PEqualNP.Outside.L_meta_57339_aux.IndexLoss



-- Weighted disjoint-pair deletion lemma credited to the P=NP GraphSampleDistance helper,
-- authenticated upstream eed306fb48188b73ba3d078652b6341f1b2a038a, Git blob
-- dff47d062f7695b07218d6e305dd32d6bc87f9d7. The singleton interface is original.
namespace PEqualNP.Outside.L_meta_57339_aux.PairCost

abbrev W (n : Nat) := Finset (Fin n)

abbrev lows (A : Finset (W n)) (B : W n) :=
  A.filter (fun u => Disjoint u B ∧ u∪B∈A)

theorem pairLoss (A : Finset (W n)) (B : W n) (w : W n → Nat) (d : Nat) :
    (∀ Z ⊆ A, Z.sum w ≤ d → ∃ u∈A\Z, Disjoint u B ∧ u∪B∈A\Z) ↔
    d < (lows A B).sum (fun u => min (w u) (w (u∪B))) := by
  classical
  let L := lows A B
  let pick (sel : W n → Bool) (u : W n) := if sel u then u else u∪B
  have info (u) (hu : u∈L) := Finset.mem_filter.mp hu
  have side (sel) (u) (hu : u∈L) : pick sel u ∈ A := by
    dsimp [pick]; split
    · exact (info u hu).1
    · exact (info u hu).2.2
  have recovers (sel) (u) (hu : u∈L) : pick sel u \ B = u := by
    dsimp [pick]; split
    · exact Finset.sdiff_eq_self_of_disjoint (info u hu).2.1
    · exact Finset.union_sdiff_cancel_right (info u hu).2.1
  have inj (sel) : Set.InjOn (pick sel) L := by
    intro u hu v hv eq
    exact (recovers sel u hu).symm.trans ((congrArg (fun z => z \ B) eq).trans (recovers sel v hv))
  constructor
  · intro robust
    by_contra! cheap
    let sel (u : W n) := decide (w u ≤ w (u∪B))
    let Z := L.image (pick sel)
    have sub : Z ⊆ A := by
      rintro _ hz; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz; exact side sel u hu
    have bill : Z.sum w = L.sum (fun u => min (w u) (w (u∪B))) := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : w u ≤ w (u∪B)
      · simp [pick,sel,h,min_eq_left h]
      · simp [pick,sel,h,min_eq_right (le_of_not_ge h)]
    obtain ⟨u,hu,dis,hv⟩ := robust Z sub (bill.trans_le cheap)
    have low : u∈L := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,dis,(Finset.mem_sdiff.mp hv).1⟩
    have killed := Finset.mem_image_of_mem (pick sel) low
    change pick sel u ∈ Z at killed
    unfold pick at killed
    split at killed
    · exact (Finset.mem_sdiff.mp hu).2 killed
    · exact (Finset.mem_sdiff.mp hv).2 killed
  · intro large Z _ budget
    by_contra fail
    let sel (u : W n) := decide (u∈Z)
    have killed : L.image (pick sel) ⊆ Z := by
      rintro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : u∈Z
      · simpa [pick,sel,h] using h
      · have h' : u∪B∈Z := by
          by_contra high
          exact fail ⟨u,Finset.mem_sdiff.mpr ⟨(info u hu).1,h⟩,(info u hu).2.1,
            Finset.mem_sdiff.mpr ⟨(info u hu).2.2,high⟩⟩
        simpa [pick,sel,h] using h'
    have count : L.sum (fun u => min (w u) (w (u∪B))) ≤ (L.image (pick sel)).sum w := by
      rw [Finset.sum_image (inj sel)]
      apply Finset.sum_le_sum
      intro u _
      dsimp [pick]; split
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact (not_le_of_gt large) (count.trans ((Finset.sum_le_sum_of_subset killed).trans budget))


def hasPair (A : Finset (W n)) (i : Fin n) : Prop :=
  ∃ x∈A, i∉x ∧ insert i x∈A

lemma pairCost_singleton (A : Finset (W n)) (w : W n → Nat) (d : Nat) (i : Fin n) :
    (∀ Z ⊆ A, Z.sum w ≤ d → hasPair (A\Z) i) ↔
    d < (lows A ({i} : W n)).sum (fun x => min (w x) (w (insert i x))) := by
  classical
  simpa only [hasPair, Finset.disjoint_singleton_right, Finset.union_singleton] using
    (pairLoss A ({i} : W n) w d)

end PEqualNP.Outside.L_meta_57339_aux.PairCost


namespace PEqualNP.Outside.L_meta_57339_aux.DirectIndex

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_57339_aux.Interpolation (Word Test)
open PEqualNP.Outside.L_meta_57339_aux.DirectKeeps (bank inv keepsHere fitAt)
open PEqualNP.Outside.L_meta_57339_aux.IndexLoss (support weight remains spent eraseAll)

noncomputable section

def fitWith (L : List (Test n)) (row : Fin m → Word n) (lost : Finset (Fin m)) (p : Nat) : Prop :=
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output < L.length+C.size ∧ C.size≤p ∧
    ∀ i : Fin n, ∃ j<L.length+C.size, ∀ k : Fin m, k∉lost →
      (C.wires (L.map (fun f => f (row k)))).getD j false=inv i (row k)

def rowFit (row : Fin m → Word n) (lost : Finset (Fin m)) (S : Word n) (p : Nat) : Prop :=
  fitWith (bank S) row lost p

def IndexedKeeps (row : Fin m → Word n) : Prop :=
  ∀ lost : Finset (Fin m), lost.card<4 → ∀ S : Word n, ∀ p : Nat,
    rowFit row lost S p ↔ S=Finset.univ

def postedKeeps (m : Nat) (row : Fin m → Word n) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  ∀ (lost : Finset (Fin m)), lost.card < 4 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ

theorem posted_iff (row : Fin m → Word n) : postedKeeps m row ↔ IndexedKeeps row := by
  first
  | rfl
  | unfold postedKeeps IndexedKeeps
    dsimp only
    let cb : Fin n → Word n → Bool := fun i x => @decide (i∈x) (Classical.propDecidable _)
    let cn : Fin n → Word n → Bool := fun i x => !(cb i x)
    have pbit : cb = PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bit := by
      funext i x
      by_cases h : i∈x <;> simp [cb,PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bit,h]
    have pneg : cn = inv := by
      funext i x
      change (!(cb i x)) = (!(PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bit i x))
      rw [pbit]
    rw [show (fun (i : Fin n) (x : Word n) => @decide (i∈x) (Classical.propDecidable _)) = PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bit from pbit]
    rw [show (fun (i : Fin n) (x : Word n) => !(@decide (i∈x) (Classical.propDecidable _))) = inv from pneg]
    have applyNeg (i : Fin n) (x : Word n) :
        (!(@decide (i∈x) (Classical.propDecidable _))) = inv i x :=
      congrFun (congrFun pneg i) x
    simp only [applyNeg]
    let leftBank : Word n → List (Test n) := fun S =>
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      (({fun _ => false,fun _ => true} : Finset (Test n)) ∪
        Finset.univ.image PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bit ∪ S.image inv).toList
    have equalBank : leftBank = bank := by
      funext S
      unfold leftBank PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.bank
      apply congrArg Finset.toList
      ext f
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image]
    change (∀ (lost : Finset (Fin m)), lost.card<4 → ∀ (S : Word n) (p : Nat),
      fitWith (leftBank S) row lost p ↔ S=Finset.univ) ↔
      (∀ (lost : Finset (Fin m)), lost.card<4 → ∀ (S : Word n) (p : Nat),
      fitWith (bank S) row lost p ↔ S=Finset.univ)
    rw [equalBank]

private lemma row_iff (row : Fin m → Word n) (lost : Finset (Fin m)) (S : Word n) (p : Nat) :
    rowFit row lost S p ↔ fitAt (remains row lost) S p := by
  constructor
  · rintro ⟨C,mo,back,out,size,all⟩
    refine ⟨C,mo,back,out,size,?_⟩
    intro i
    obtain ⟨j,jb,hj⟩ := all i
    refine ⟨j,jb,?_⟩
    intro u hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    exact hj k (Finset.mem_sdiff.mp hk).2
  · rintro ⟨C,mo,back,out,size,all⟩
    refine ⟨C,mo,back,out,size,?_⟩
    intro i
    obtain ⟨j,jb,hj⟩ := all i
    exact ⟨j,jb,fun k hk => hj _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hk⟩))⟩

theorem row_support_iff (row : Fin m → Word n) :
    IndexedKeeps row ↔ ∀ lost : Finset (Fin m), lost.card<4 → keepsHere (remains row lost) := by
  unfold IndexedKeeps keepsHere
  constructor <;> intro h lost small S p
  · exact (row_iff row lost S p).symm.trans (h lost small S p)
  · exact (row_iff row lost S p).trans (h lost small S p)

lemma whole_indexed (row : Fin m → Word n) (P : Finset (Word n) → Prop) :
    (∀ lost : Finset (Fin m), lost.card<4 → P (remains row lost)) ↔
    (∀ Z ⊆ support row, Z.sum (weight row) ≤ 3 → P (support row \ Z)) := by
  constructor
  · intro indexed Z sub cheap
    have loss : (eraseAll row Z).card<4 := by
      rw [PEqualNP.Outside.L_meta_57339_aux.IndexLoss.eraseAll_budget]
      omega
    simpa only [PEqualNP.Outside.L_meta_57339_aux.IndexLoss.eraseAll_remains] using indexed (eraseAll row Z) loss
  · intro weighted lost allowed
    classical
    let Z := (support row).filter (fun x => weight row x ≤ spent row lost x)
    have bill : Z.sum (weight row) ≤ 3 := by
      calc
        _ ≤ Z.sum (spent row lost) := Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ (support row).sum (spent row lost) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = lost.card := PEqualNP.Outside.L_meta_57339_aux.IndexLoss.spent_budget row lost
        _ ≤ 3 := by omega
    have value := weighted Z (Finset.filter_subset _ _) bill
    have eq : support row \ Z = remains row lost := by
      rw [PEqualNP.Outside.L_meta_57339_aux.IndexLoss.remains_filter]
      ext u
      by_cases h : u∈support row <;> simp [Z,h]
    exact eq ▸ value

theorem indexed_keeps_iff (row : Fin m → Word n) :
    IndexedKeeps row ↔ ∀ i : Fin n,
      3 < (PEqualNP.Outside.L_meta_57339_aux.PairCost.lows (support row) ({i} : Word n)).sum
        (fun x => min (weight row x) (weight row (insert i x))) := by
  have a := (row_support_iff row).trans (whole_indexed row keepsHere)
  refine a.trans ?_
  constructor
  · intro h i
    apply (PEqualNP.Outside.L_meta_57339_aux.PairCost.pairCost_singleton (support row) (weight row) 3 i).mp
    intro Z sub cheap
    exact (PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.keep_iff_pairs _).mp (h Z sub cheap) i
  · intro h Z sub cheap
    apply (PEqualNP.Outside.L_meta_57339_aux.DirectKeeps.keep_iff_pairs _).mpr
    intro i
    exact (PEqualNP.Outside.L_meta_57339_aux.PairCost.pairCost_singleton (support row) (weight row) 3 i).mpr (h i) Z sub cheap

end
end PEqualNP.Outside.L_meta_57339_aux.DirectIndex

namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
noncomputable section

def rankLayer (n : Nat) (k : Nat) : Finset (W n) := Finset.univ.filter (fun x => x.card=k)

private lemma atSize_alt (i : Fin n) (k : Nat) :
    atSize i k = (rankLayer n k).filter (fun x => i∈x) := by
  ext x
  simp only [atSize,rankLayer,high,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]

theorem incidence_count (w : W n → Nat) (k : Nat) :
    (∑ i : Fin n, (atSize i k).sum w) = k*(rankLayer n k).sum w := by
  simp only [atSize_alt,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have E : (Finset.univ.filter (fun i : Fin n => i∈x)) = x := by
    ext i
    simp
  rw [← Finset.sum_filter,E]
  simpa [Finset.sum_const] using congrArg (fun z : Nat => z*w x) (Finset.mem_filter.mp hx).2

private lemma singletonLayer (i : Fin n) : atSize i 1 = {{i}} := by
  ext x
  simp only [atSize,high,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · exact fun h => one_eq i h.1 h.2
  · rintro rfl
    simp

private lemma mass_ranks_cost (w : W n → Nat) :
    (∑ i : Fin n, charge i w) =
      6 * ((rankLayer n 1).sum w + (rankLayer n 2).sum w + (rankLayer n 3).sum w) := by
  have singleton : (∑ i : Fin n, w {i}) = 1*(rankLayer n 1).sum w := by
    simpa only [singletonLayer,Finset.sum_singleton] using incidence_count w 1
  simp only [charge,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [singleton,incidence_count w 2,incidence_count w 3]
  omega

private lemma lower_faces_bound (w : W n → Nat) :
    (rankLayer n 1).sum w + (rankLayer n 2).sum w + (rankLayer n 3).sum w
      ≤ (Finset.univ.erase (∅ : W n)).sum w := by
  have s12 : Disjoint (rankLayer n 1) (rankLayer n 2) := by
    apply Finset.disjoint_left.mpr
    intro x p q
    have a := (Finset.mem_filter.mp p).2
    have b := (Finset.mem_filter.mp q).2
    omega
  have s123 : Disjoint (rankLayer n 1 ∪ rankLayer n 2) (rankLayer n 3) := by
    apply Finset.disjoint_left.mpr
    intro x p q
    have c := (Finset.mem_filter.mp q).2
    rcases Finset.mem_union.mp p with p | p
    · have a := (Finset.mem_filter.mp p).2
      omega
    · have b := (Finset.mem_filter.mp p).2
      omega
  have positiveRank (k : Nat) (positive : 0<k) :
      rankLayer n k ⊆ (Finset.univ.erase (∅ : W n)) := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    have hc := (Finset.mem_filter.mp hx).2
    simp at hc
    omega
  have subset : (rankLayer n 1 ∪ rankLayer n 2) ∪ rankLayer n 3
      ⊆ (Finset.univ.erase (∅ : W n)) :=
    Finset.union_subset (Finset.union_subset (positiveRank 1 (by decide))
      (positiveRank 2 (by decide))) (positiveRank 3 (by decide))
  have bill := Finset.sum_le_sum_of_subset (f:=w) subset
  rw [Finset.sum_union s123,Finset.sum_union s12] at bill
  exact bill

theorem total_charge (w : W n → Nat) (decr : down w) (valid : ∀ i, 4≤margin i w) :
    14*n + 6*w ∅ ≤ 6*mass w := by
  have each : (∑ _i : Fin n, 14) ≤ ∑ i : Fin n, charge i w :=
    Finset.sum_le_sum (fun i _ => charge_lower i w decr (valid i))
  have floor : 14*n ≤ 6*((rankLayer n 1).sum w + (rankLayer n 2).sum w + (rankLayer n 3).sum w) := by
    rw [mass_ranks_cost] at each
    simpa [Finset.sum_const,Nat.mul_comm] using each
  have faces := lower_faces_bound w
  have erase : (Finset.univ.erase (∅ : W n)).sum w + w ∅ = mass w :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  omega

theorem sorted_mass_lower (w : W (4+3*q) → Nat) (decr : down w)
    (valid : ∀ i, 4≤margin i w) : 11+7*q ≤ mass w := by
  let i : Fin (4+3*q) := ⟨0,by omega⟩
  have mpos : 0<(high Finset.univ i).sum w := by
    rw [← margin_sorted w decr]
    exact (by decide : 0<4).trans_le (valid i)
  obtain ⟨x,_,pos⟩ := sum_positive_witness _ _ mpos
  have emptyPos : 0<w ∅ := pos.trans_le (down_anti decr (Finset.empty_subset x))
  have lower := total_charge w decr valid
  omega

theorem optimum_empty_le_one (w : W (4+3*q) → Nat) (decr : down w)
    (valid : ∀ i, 4≤margin i w) (cap : mass w≤11+7*q) : w ∅≤1 := by
  have lower := total_charge w decr valid
  omega

end
end PEqualNP.Outside.L_meta_57339_aux.Compression

namespace PEqualNP.Outside.L_meta_57339_aux.IndexMeasure

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.IndexLoss (support weight fiber)
open PEqualNP.Outside.L_meta_57339_aux.Compression (W mass margin layer)

noncomputable section

theorem measure_mass (row : Fin m → W n) : mass (weight row) = m := by
  have maps : Set.MapsTo row (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (↑(Finset.univ : Finset (W n)) : Set (W n)) := by
    intro x _
    exact Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise maps
  simp only [Finset.card_univ,Fintype.card_fin] at h
  refine Eq.trans ?_ h.symm
  unfold mass
  apply Finset.sum_congr rfl
  intro x hx
  unfold weight fiber
  congr 1

private lemma weight_zero (row : Fin m → W n) {x : W n}
    (out : x∉support row) : weight row x = 0 := by
  unfold weight
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  exact out (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩)

theorem measure_margin (row : Fin m → W n) (i : Fin n) :
    ((PEqualNP.Outside.L_meta_57339_aux.PairCost.lows (support row) ({i} : W n)).sum
      (fun x => min (weight row x) (weight row (insert i x)))) = margin i (weight row) := by
  unfold margin
  apply Finset.sum_subset
  · intro x hx
    have low := (Finset.mem_filter.mp hx).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.disjoint_singleton_right.mp low⟩
  · intro x hx absent
    by_cases low : x∈support row
    · have notUpper : insert i x∉support row := by
        intro upper
        have xi := (Finset.mem_filter.mp hx).2
        exact absent (Finset.mem_filter.mpr ⟨low,Finset.disjoint_singleton_right.mpr xi,
          by simpa only [Finset.union_singleton] using upper⟩)
      simp [weight_zero row notUpper]
    · simp [weight_zero row low]

end
end PEqualNP.Outside.L_meta_57339_aux.IndexMeasure

namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical

noncomputable section

private theorem compression_upper (i : Fin n) (w : W n → Nat) (m : Nat)
    (upper : ∀ x, compress i w x≤m) : ∀ x, w x≤m := by
  intro x
  by_cases has : i∈x
  · have hi : i∉x.erase i := by simp
    have step := upper (x.erase i)
    rw [compress_low i w hi,Finset.insert_erase has] at step
    exact (le_max_right _ _).trans step
  · have step := upper x
    rw [compress_low i w has] at step
    exact (le_max_left _ _).trans step

theorem down_with_ceiling (w : W n → Nat) :
    ∃ u : W n → Nat, down u ∧ mass u = mass w ∧
      (∀ i, margin i w ≤ margin i u) ∧ (∀ x, w x≤u ∅) := by
  suffices all : ∀ (k : Nat) (a : W n → Nat), potency a≤k →
      ∃ u : W n → Nat, down u ∧ mass u=mass a ∧
        (∀ i, margin i a≤margin i u) ∧ (∀ x, a x≤u ∅) from all _ w le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a bound
    by_cases decr : down a
    · exact ⟨a,decr,rfl,fun _ => le_rfl,fun x => down_anti decr (Finset.empty_subset x)⟩
    · unfold down at decr
      push_neg at decr
      obtain ⟨i,x,hi,bad⟩ := decr
      have small : potency (compress i a)<k :=
        (potency_compress_lt i a hi bad).trans_le bound
      obtain ⟨u,done,eq,pres,ceiling⟩ := ih _ small (compress i a) le_rfl
      exact ⟨u,done,eq.trans (mass_compress i a),fun j => (margin_compress i j a).trans (pres j),
        compression_upper i a _ ceiling⟩

end
end PEqualNP.Outside.L_meta_57339_aux.Compression

namespace PEqualNP.Outside.L_meta_57339_aux.ActualFloor

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Compression (W mass margin down down_with_ceiling sorted_mass_lower optimum_empty_le_one)
open PEqualNP.Outside.L_meta_57339_aux.DirectIndex (postedKeeps posted_iff indexed_keeps_iff)
open PEqualNP.Outside.L_meta_57339_aux.IndexMeasure (measure_mass measure_margin)
open PEqualNP.Outside.L_meta_57339_aux.IndexLoss (weight fiber)

noncomputable section

theorem actual_valid (row : Fin m → W n) : postedKeeps m row ↔ ∀ i, 4≤margin i (weight row) := by
  have h : postedKeeps m row ↔ ∀ i, 3<margin i (weight row) := by
    simpa only [measure_margin] using ((posted_iff row).trans (indexed_keeps_iff row))
  refine h.trans ⟨?_,?_⟩ <;> intro all i
  · have e := all i
    omega
  · have e := all i
    omega

theorem actual_floor (row : Fin m → W (4+3*q)) (valid : postedKeeps m row) :
    11+7*q≤m := by
  obtain ⟨u,decl,exactMass,above,upper⟩ := down_with_ceiling (weight row)
  have given := (actual_valid row).mp valid
  have ub (i : Fin (4+3*q)) := (given i).trans (above i)
  have h := sorted_mass_lower u decl ub
  rw [exactMass,measure_mass] at h
  exact h

theorem actual_small_weight (row : Fin m → W (4+3*q)) (valid : postedKeeps m row)
    (cap : m≤11+7*q) : ∀ x, weight row x≤1 := by
  obtain ⟨u,decl,exactMass,above,upper⟩ := down_with_ceiling (weight row)
  have given := (actual_valid row).mp valid
  have ub (i : Fin (4+3*q)) := (given i).trans (above i)
  have uCap : mass u≤11+7*q := by rwa [exactMass,measure_mass]
  have atZero := optimum_empty_le_one u decl ub uCap
  exact fun x => (upper x).trans atZero

theorem actual_no_duplicates (row : Fin m → W (4+3*q)) (valid : postedKeeps m row)
    (cap : m≤11+7*q) : Function.Injective row := by
  intro a b eq
  by_contra ne
  have sub : ({a,b} : Finset (Fin m)) ⊆ fiber row (row a) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [fiber]
    · simp [fiber,eq]
  have bill := Finset.card_le_card sub
  simp [Finset.card_insert_of_notMem,ne] at bill
  change 2≤weight row (row a) at bill
  exact (by decide : ¬ (2≤1)) (bill.trans (actual_small_weight row valid cap (row a)))

end
end PEqualNP.Outside.L_meta_57339_aux.ActualFloor

namespace PEqualNP.Outside.L_meta_57339_aux.Compression

open Classical
open scoped BigOperators
noncomputable section

def indent (A : Finset (W n)) (x : W n) : Nat := if x∈A then 1 else 0

def basePositive (B : W n) : Finset (W n) := B.powersetCard 1 ∪ B.powersetCard 2

def cubePositive (C : W n) : Finset (W n) := C.powerset.erase ∅

def pattern (B : W n) (C : Fin q → W n) (x : W n) : Nat :=
  indent {∅} x + indent (basePositive B) x + ∑ j : Fin q, indent (cubePositive (C j)) x

private lemma marked (A : Finset (W n)) {x : W n} (h : x∈A) : indent A x=1 := by
  simp [indent,h]

private lemma mass_indicator (A : Finset (W n)) :
    Finset.univ.sum (indent A) = A.card := by
  have origin : (Finset.univ.filter (fun x : W n => x∈A)) = A := by
    ext x
    simp
  unfold indent
  rw [← Finset.sum_filter,origin]
  simp

theorem mass_pattern (B : W n) (C : Fin q → W n) (bcard : B.card=4)
    (ccard : ∀ j, (C j).card=3) : mass (pattern B C)=11+7*q := by
  have baseCard : (basePositive B).card=10 := by
    unfold basePositive
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_powersetCard,Finset.card_powersetCard,bcard]
      decide
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have h := (Finset.mem_powersetCard.mp hx).2
      have h' := (Finset.mem_powersetCard.mp hy).2
      omega
  have cubeCard (j : Fin q) : (cubePositive (C j)).card=7 := by
    unfold cubePositive
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset,ccard]
    decide
  unfold mass pattern
  simp only [Finset.sum_add_distrib,mass_indicator,baseCard,Finset.card_singleton]
  rw [Finset.sum_comm]
  simp [mass_indicator,cubeCard,Nat.mul_comm]

private lemma seed_pos (B : W n) (C : Fin q → W n) : 1≤pattern B C ∅ := by
  have first : indent ({∅} : Finset (W n)) ∅=1 := by simp [indent]
  unfold pattern
  omega

private lemma base_pos (B : W n) (C : Fin q → W n) {x : W n}
    (h : x∈basePositive B) : 1≤pattern B C x := by
  have term := marked _ h
  unfold pattern
  omega

private lemma cube_pos (B : W n) (C : Fin q → W n) (j : Fin q) {x : W n}
    (h : x⊆C j) : 1≤pattern B C x := by
  by_cases empty : x=∅
  · subst x
    exact seed_pos B C
  · have markedX : x∈cubePositive (C j) :=
      Finset.mem_erase.mpr ⟨empty,Finset.mem_powerset.mpr h⟩
    have one := marked _ markedX
    have bill : indent (cubePositive (C j)) x ≤
        (∑ k : Fin q, indent (cubePositive (C k)) x) :=
      Finset.single_le_sum (f:=fun k : Fin q => indent (cubePositive (C k)) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    unfold pattern
    omega

private lemma four_candidates (w : W n → Nat) (i : Fin n) (A : Finset (W n))
    (count : 4≤A.card) (lowly : ∀ x∈A, i∉x)
    (keep : ∀ x∈A, 1≤w x ∧ 1≤w (insert i x)) : 4≤margin i w := by
  have sub : A ⊆ layer i :=
    fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lowly _ hx⟩
  have many : (∑ _x ∈ A, 1) ≤ A.sum (fun x => min (w x) (w (insert i x))) := by
    apply Finset.sum_le_sum
    intro x hx
    exact le_min (keep x hx).1 (keep x hx).2
  have add := Finset.sum_le_sum_of_subset (f:=fun x => min (w x) (w (insert i x))) sub
  have first : A.card ≤ A.sum (fun x => min (w x) (w (insert i x))) := by simpa using many
  exact count.trans (first.trans add)

private lemma base_margin (B : W n) (C : Fin q → W n) (bcard : B.card=4)
    {i : Fin n} (iB : i∈B) : 4≤margin i (pattern B C) := by
  let near := (B.erase i).image (fun j => ({j} : W n))
  let A : Finset (W n) := insert ∅ near
  have inj : Set.InjOn (fun j => ({j} : W n)) (↑(B.erase i) : Set (Fin n)) := by
    intro j _ k _ eq
    simpa using eq
  have no : (∅ : W n)∉near := by simp [near]
  have card : A.card=4 := by
    rw [show A=insert ∅ near from rfl, Finset.card_insert_of_notMem no]
    unfold near
    rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem iB,bcard]
  apply four_candidates _ _ A card.ge
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | inRaw
    · simp
    · obtain ⟨j,jB,rfl⟩ := Finset.mem_image.mp inRaw
      simpa using (Finset.mem_erase.mp jB).1.symm
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | inRaw
    · refine ⟨seed_pos B C,base_pos B C ?_⟩
      apply Finset.mem_union_left
      apply Finset.mem_powersetCard.mpr
      simpa using iB
    · obtain ⟨j,jB,rfl⟩ := Finset.mem_image.mp inRaw
      obtain ⟨ji,jB⟩ := Finset.mem_erase.mp jB
      constructor <;> apply base_pos
      · apply Finset.mem_union_left
        apply Finset.mem_powersetCard.mpr
        simpa using jB
      · apply Finset.mem_union_right
        apply Finset.mem_powersetCard.mpr
        simp [Finset.insert_subset_iff,iB,jB,ji.symm,Finset.card_insert_of_notMem]

private lemma cube_margin (B : W n) (C : Fin q → W n) (j : Fin q) (cCard : (C j).card=3)
    {i : Fin n} (iC : i∈C j) : 4≤margin i (pattern B C) := by
  let A := ((C j).erase i).powerset
  have card : A.card=4 := by
    unfold A
    rw [Finset.card_powerset,Finset.card_erase_of_mem iC,cCard]
    decide
  apply four_candidates _ _ A card.ge
  · intro x hx ix
    exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp hx) ix)).1 rfl
  · intro x hx
    have sub : x⊆C j := (Finset.mem_powerset.mp hx).trans (Finset.erase_subset _ _)
    exact ⟨cube_pos B C j sub,cube_pos B C j (Finset.insert_subset iC sub)⟩

theorem pattern_valid (B : W n) (C : Fin q → W n) (bcard : B.card=4)
    (ccard : ∀ j, (C j).card=3) (cover : ∀ i, i∈B ∨ ∃ j, i∈C j) :
    ∀ i, 4≤margin i (pattern B C) := by
  intro i
  rcases cover i with a | ⟨j,b⟩
  · exact base_margin B C bcard a
  · exact cube_margin B C j (ccard j) b


def baseAxis (q : Nat) : Fin 4 → Fin (4+3*q) := fun i => ⟨i.val,by omega⟩

def cubeAxis (q : Nat) (j : Fin q) : Fin 3 → Fin (4+3*q) :=
  fun i => ⟨4+3*j.val+i.val,by omega⟩

def canonicalBase (q : Nat) : W (4+3*q) := Finset.univ.image (baseAxis q)
def canonicalCube (q : Nat) (j : Fin q) : W (4+3*q) := Finset.univ.image (cubeAxis q j)

theorem size_canonical_base (q : Nat) : (canonicalBase q).card=4 := by
  have inj : Function.Injective (baseAxis q) := by
    intro a b e
    apply Fin.ext
    exact congrArg (fun t : Fin (4+3*q) => t.val) e
  simp [canonicalBase,Finset.card_image_of_injective _ inj]

theorem size_canonical_cube (q : Nat) (j : Fin q) : (canonicalCube q j).card=3 := by
  have inj : Function.Injective (cubeAxis q j) := by
    intro a b e
    have v := congrArg Fin.val e
    change 4+3*j.val+a.val=4+3*j.val+b.val at v
    apply Fin.ext
    omega
  simp [canonicalCube,Finset.card_image_of_injective _ inj]

theorem canonical_cover (q : Nat) (i : Fin (4+3*q)) :
    i∈canonicalBase q ∨ ∃ j, i∈canonicalCube q j := by
  by_cases short : i.val<4
  · exact Or.inl (Finset.mem_image.mpr ⟨⟨i.val,short⟩,Finset.mem_univ _,Fin.ext rfl⟩)
  · let r := (i.val-4)/3
    let s := (i.val-4)%3
    have rb : r<q := by
      dsimp [r]
      omega
    have sb : s<3 := Nat.mod_lt _ (by decide)
    let j : Fin q := ⟨r,rb⟩
    let k : Fin 3 := ⟨s,sb⟩
    refine Or.inr ⟨j,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩⟩
    apply Fin.ext
    change 4+3*r+s=i.val
    dsimp [r,s]
    omega

theorem attained_mass (q : Nat) : ∃ w : W (4+3*q) → Nat,
    mass w=11+7*q ∧ ∀ i, 4≤margin i w := by
  let B := canonicalBase q
  let C := canonicalCube q
  exact ⟨pattern B C,mass_pattern B C (size_canonical_base q) (size_canonical_cube q),
    pattern_valid B C (size_canonical_base q) (size_canonical_cube q) (canonical_cover q)⟩


end
end PEqualNP.Outside.L_meta_57339_aux.Compression

namespace PEqualNP.Outside.L_meta_57339_aux.WeightRealization

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.IndexLoss (weight fiber)
open PEqualNP.Outside.L_meta_57339_aux.Compression (W mass)

noncomputable section

abbrev Pack (w : W n → Nat) := Σ x : W n, Fin (w x)

def indexCount (w : W n → Nat) : Nat := Fintype.card (Pack w)

def packEquiv (w : W n → Nat) : Pack w ≃ Fin (indexCount w) := Fintype.equivFin _

def rows (w : W n → Nat) (k : Fin (indexCount w)) : W n :=
  ((packEquiv w).symm k).1

theorem size_rows (w : W n → Nat) : indexCount w = mass w := by
  simp [indexCount,mass,Fintype.card_sigma]

private def fiberMap (w : W n → Nat) (x : W n) :
    Fin (w x) → ↥(fiber (rows w) x) :=
  fun k => ⟨packEquiv w ⟨x,k⟩, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp [rows]⟩

private theorem fiber_inj (w : W n → Nat) (x : W n) : Function.Injective (fiberMap w x) := by
  intro a b eq
  have h : packEquiv w ⟨x,a⟩ = packEquiv w ⟨x,b⟩ :=
    congrArg Subtype.val eq
  have E := (packEquiv w).injective h
  apply Fin.ext
  let point : Pack w → Nat := fun p => p.2.val
  exact congrArg point E

private theorem fiber_surj (w : W n → Nat) (x : W n) : Function.Surjective (fiberMap w x) := by
  intro k
  have e := (Finset.mem_filter.mp k.property).2
  -- Keep the exact dependent owner equality inherited from the first coordinate.
  cases heq : (packEquiv w).symm k.val with
  | mk v f =>
    have owner : v=x := by simpa only [rows,heq] using e
    subst v
    refine ⟨f,Subtype.ext ?_⟩
    have ne := congrArg (packEquiv w) heq
    simpa [fiberMap] using ne.symm

theorem exact_rows_weight (w : W n → Nat) : weight (rows w) = w := by
  funext x
  let e : Fin (w x) ≃ ↥(fiber (rows w) x) :=
    Equiv.ofBijective (fiberMap w x) ⟨fiber_inj w x,fiber_surj w x⟩
  simpa only [Fintype.card_coe,Fintype.card_fin,weight] using (Fintype.card_congr e).symm

theorem realizes (w : W n → Nat) :
    ∃ (m : Nat) (row : Fin m → W n), m=mass w ∧ weight row=w :=
  ⟨indexCount w,rows w,size_rows w,exact_rows_weight w⟩

end
end PEqualNP.Outside.L_meta_57339_aux.WeightRealization

namespace PEqualNP.Outside.L_meta_57339_aux.OptimalSupport

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.Compression (W mass margin attained_mass)
open PEqualNP.Outside.L_meta_57339_aux.IndexLoss (fiber weight support)
open PEqualNP.Outside.L_meta_57339_aux.DirectIndex (postedKeeps)
open PEqualNP.Outside.L_meta_57339_aux.ActualFloor (actual_valid actual_floor actual_no_duplicates)
open PEqualNP.Outside.L_meta_57339_aux.IndexMeasure (measure_mass)
open PEqualNP.Outside.L_meta_57339_aux.WeightRealization (realizes)

noncomputable section

def chi (A : Finset (W n)) (x : W n) : Nat := if x∈A then 1 else 0

lemma chi_mass (A : Finset (W n)) : mass (chi A) = A.card := by
  have eq : Finset.univ.filter (fun x : W n => x∈A) = A := by ext x; simp
  unfold mass chi
  rw [← Finset.sum_filter,eq]
  simp

theorem attainable_rows (q : Nat) :
    ∃ (m : Nat) (row : Fin m → W (4+3*q)), m=11+7*q ∧ postedKeeps m row := by
  obtain ⟨w,size,valid⟩ := attained_mass q
  obtain ⟨m,row,ind,values⟩ := realizes w
  refine ⟨m,row,ind.trans size,(actual_valid row).mpr ?_⟩
  simpa only [values] using valid

lemma injection_weight (row : Fin m → W n) (inj : Function.Injective row) :
    weight row = chi (support row) := by
  funext x
  by_cases mem : x∈support row
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
    have one : fiber row x = {i} := by
      ext j
      simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · intro ej
        exact inj (ej.trans eq.symm)
      · rintro rfl
        exact eq
    simp [weight,one,chi,mem]
  · have empty : fiber row x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      exact mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩)
    simp [weight,empty,chi,mem]

lemma positive_support (row : Fin m → W n) (A : Finset (W n)) (values : weight row=chi A) :
    support row = A := by
  ext x
  constructor
  · intro hx
    have h := PEqualNP.Outside.L_meta_57339_aux.IndexLoss.weight_pos row hx
    rw [values] at h
    by_contra out
    simp [chi,out] at h
  · intro hx
    have h : weight row x=1 := by simp [values,chi,hx]
    have pos : 0<(fiber row x).card := by simpa [weight] using (by omega : 0<weight row x)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

def optimum (A : Finset (W n)) : Prop :=
  ∃ (m : Nat) (row : Fin m → W n), support row=A ∧ postedKeeps m row ∧
    ∀ (k : Nat) (other : Fin k → W n), postedKeeps k other → m≤k

theorem supports_iff (q : Nat) (A : Finset (W (4+3*q))) :
    optimum A ↔ A.card=11+7*q ∧ ∀ i, 4≤margin i (chi A) := by
  constructor
  · rintro ⟨m,row,actual,valid,opt⟩
    obtain ⟨k,other,size,works⟩ := attainable_rows q
    have smaller : m≤11+7*q := (opt k other works).trans_eq size
    have order : m=11+7*q := le_antisymm smaller (actual_floor row valid)
    have inj := actual_no_duplicates row valid smaller
    have val := injection_weight row inj
    rw [actual] at val
    have measure : mass (chi A)=m := by
      rw [← val,measure_mass]
    exact ⟨(chi_mass A).symm.trans (measure.trans order),by
      simpa only [val] using (actual_valid row).mp valid⟩
  · rintro ⟨size,valid⟩
    obtain ⟨m,row,measure,values⟩ := realizes (chi A)
    have order : m=11+7*q := measure.trans ((chi_mass A).trans size)
    have computed : postedKeeps m row := (actual_valid row).mpr (by simpa only [values] using valid)
    refine ⟨m,row,positive_support row A values,computed,?_⟩
    intro k other good
    rw [order]
    exact actual_floor other good

end
end PEqualNP.Outside.L_meta_57339_aux.OptimalSupport

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube pairLows cube_card)
noncomputable section

private lemma edge_insert_dir (x : W n) (i : Fin n) (no : i∉x) : edge x (insert i x) := by
  refine ⟨i,fun h => no (h.mpr (Finset.mem_insert_self _ _)),?_⟩
  intro j off
  have neq : j≠i := by simpa using off
  simp [Finset.mem_insert,neq]

private lemma edge_rev {x y : W n} (h : edge x y) : edge y x := by
  obtain ⟨i,no,agree⟩ := h
  exact ⟨i,fun e => no e.symm,fun j out => (agree j out).symm⟩

private lemma nonempty_direction (D : W n) (A : Rows n) (i : Fin n)
    (fit : confined D A) (h : (pairLows A i).Nonempty) : i∈D := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨xA,xi,upper⟩ := Finset.mem_filter.mp hx
  by_contra no
  exact xi ((fit x xA (insert i x) upper i no).mpr (Finset.mem_insert_self _ _))

private lemma zero_outside (D : W n) (A : Rows n) (i : Fin n) (fit : confined D A) (out : i∉D) :
    (pairLows A i).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro w h
  exact out (nonempty_direction D A i fit ⟨w,h⟩)

theorem union_matching (D T : W n) (A B : Rows n) (a : W n) (i : Fin n)
    (fitA : confined D A) (fitB : confined T B) (aA : a∈A) (aB : a∈B)
    (fresh : Disjoint D T) :
    (pairLows (A∪B) i).card=(pairLows A i).card+(pairLows B i).card := by
  have family : pairLows (A∪B) i=pairLows A i∪pairLows B i := by
    ext x
    constructor
    · intro h
      obtain ⟨xU,lo,hU⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp xU with xA | xB <;> rcases Finset.mem_union.mp hU with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xA,lo,hA⟩)
      · by_cases u : insert i x∈A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xA,lo,u⟩)
        · by_cases v : x∈B
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨v,lo,hB⟩)
          · have xx : x≠a := fun e => v (e.symm ▸ aB)
            have yy : insert i x≠a := fun e => u (e.symm ▸ aA)
            exact (nonanchor_no_cross D T A B a aA aB fitA fitB fresh xA hB xx yy
              (edge_insert_dir x i lo)).elim
      · by_cases u : insert i x∈B
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xB,lo,u⟩)
        · by_cases v : x∈A
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨v,lo,hA⟩)
          · have xx : x≠a := fun e => v (e.symm ▸ aA)
            have yy : insert i x≠a := fun e => u (e.symm ▸ aB)
            exact (nonanchor_no_cross D T A B a aA aB fitA fitB fresh hA xB yy xx
              (edge_rev (edge_insert_dir x i lo))).elim
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xB,lo,hB⟩)
    · intro h
      rcases Finset.mem_union.mp h with aSide | bSide
      · obtain ⟨xA,lo,hA⟩ := Finset.mem_filter.mp aSide
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ xA,lo,Finset.mem_union_left _ hA⟩
      · obtain ⟨xB,lo,hB⟩ := Finset.mem_filter.mp bSide
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ xB,lo,Finset.mem_union_right _ hB⟩
  have dis : Disjoint (pairLows A i) (pairLows B i) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (Finset.disjoint_left.mp fresh)
      (nonempty_direction D A i fitA ⟨x,h₁⟩) (nonempty_direction T B i fitB ⟨x,h₂⟩)
  rw [family,Finset.card_union_of_disjoint dis]

theorem cube_matching (D a : W n) (i : Fin n) (inside : i∈D) :
    (pairLows (subcube D a) i).card=2^(D.card-1) := by
  have e : pairLows (subcube D a) i=subcube (D.erase i) (a.erase i) := by
    ext x
    constructor
    · intro h
      obtain ⟨xD,lo,_⟩ := Finset.mem_filter.mp h
      apply (cube_agree _ _ _).mpr
      intro j out
      by_cases e : j=i
      · subst j
        simp [lo]
      · have outside : j∉D := fun jD => out (Finset.mem_erase.mpr ⟨e,jD⟩)
        simpa [Finset.mem_erase,e] using (cube_agree _ _ _).mp xD j outside
    · intro h
      have same := (cube_agree _ _ _).mp h
      have lo : i∉x := by
        intro z
        have f := (same i (by simp)).mp z
        simp at f
      have prep : x∈subcube D a := by
        apply (cube_agree _ _ _).mpr
        intro j out
        have ni : j≠i := fun e => out (e.symm ▸ inside)
        have old : j∉D.erase i := fun h => out (Finset.mem_erase.mp h).2
        simpa [Finset.mem_erase,ni] using same j old
      have up : insert i x∈subcube D a := by
        apply (cube_agree _ _ _).mpr
        intro j out
        have ni : j≠i := fun e => out (e.symm ▸ inside)
        simpa [Finset.mem_insert,ni] using (cube_agree _ _ _).mp prep j out
      exact Finset.mem_filter.mpr ⟨prep,lo,up⟩
  rw [e,cube_card,Finset.card_erase_of_mem inside]

private lemma tile_matching (t : Tile n) (fit : confined t.axes t.vertices)
    (kind : allowedTile t) (i : Fin n) :
    (pairLows t.vertices i).card= if i∈t.axes then 4 else 0 := by
  by_cases used : i∈t.axes
  · rw [if_pos used]
    rcases kind with ⟨_,_,known⟩ | ⟨three,c,shape⟩
    · exact known i used
    · rw [shape,cube_matching _ _ _ used,three] <;> decide
  · rw [if_neg used]
    exact zero_outside t.axes t.vertices i fit used

private lemma total_matching {L : List (Tile n)} (o : Order L) (kinds : typedOrder L) (i : Fin n) :
    (pairLows (useRows L) i).card=if i∈useAxes L then 4 else 0 := by
  induction o with
  | one t fit =>
    simpa [useRows,useAxes] using tile_matching t fit (kinds t (by simp)) i
  | more A t before fit fresh touch ih =>
    obtain ⟨a,aA,aT⟩ := touch
    have aK : typedOrder A := fun s h => kinds s (List.mem_append_left _ h)
    have tK : allowedTile t := kinds t (List.mem_append_right _ (by simp))
    have e := union_matching (useAxes A) t.axes (useRows A) t.vertices a i (assembly_confined before) fit aA aT fresh
    rw [ih aK,tile_matching t fit tK] at e
    simp only [useRows_append,useAxes_append,useRows,useAxes,Finset.union_empty]
    rw [e]
    by_cases here : i∈useAxes A
    · have notThere : i∉t.axes := fun h => (Finset.disjoint_left.mp fresh) here h
      simp [here,notThere]
    · by_cases there : i∈t.axes <;> simp [here,there]

private lemma tile_size (t : Tile n) (kind : allowedTile t) :
    t.vertices.card=1 + 10*countAxis 4 [t] + 7*countAxis 3 [t] := by
  rcases kind with ⟨four,eleven,_⟩ | ⟨three,c,e⟩
  · simp [countAxis,four,eleven]
  · simp [countAxis,three,e,cube_card]

private lemma count_append (k : Nat) (A B : List (Tile n)) :
    countAxis k (A++B)=countAxis k A+countAxis k B := by
  simp [countAxis,List.filter_append]

private lemma total_size {L : List (Tile n)} (o : Order L) (kinds : typedOrder L) :
    (useRows L).card=1+10*countAxis 4 L+7*countAxis 3 L := by
  induction o with
  | one t _ =>
    simpa [useRows] using tile_size t (kinds t (by simp))
  | more A t before fit fresh touch ih =>
    obtain ⟨a,aA,aT⟩ := touch
    have common := only_anchor_overlap (useAxes A) t.axes (useRows A) t.vertices a aA aT
      (assembly_confined before) fit fresh
    have bill := Finset.card_union_add_card_inter (useRows A) t.vertices
    rw [common,Finset.card_singleton] at bill
    have old := ih (fun r hr => kinds r (List.mem_append_left _ hr))
    have one := tile_size t (kinds t (List.mem_append_right _ (by simp)))
    simp only [useRows_append,useRows,Finset.union_empty,count_append]
    omega

theorem assembly_exact_counts (q : Nat) (A : Rows n) (build : Assembly q A) :
    A.card=11+7*q ∧ ∀ i : Fin n,(pairLows A i).card=4 := by
  obtain ⟨L,valid,row,axes,kinds,four,three⟩ := build
  have all := total_size valid kinds
  rw [row,four,three] at all
  refine ⟨by omega,?_⟩
  intro i
  have hits := total_matching valid kinds i
  simpa [row,axes] using hits

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube cube_card no_full_three_cube)
noncomputable section

private lemma full_cube_off_cut (T c a x y : W n) (three : T.card=3)
    (xC : x∈subcube T c) (yC : y∈subcube T c) (xd : x≠a) (yd : y≠a) :
    Relation.ReflTransGen (cutEdge (subcube T c) a) x y := by
  by_cases aC : a∈subcube T c
  · exact cube_minus_anchor_connected T c a x y aC xC yC xd yd
  · have enough : 2<(subcube T c).card := by rw [cube_card,three] <;> decide
    have pick : ∃ z∈subcube T c, z≠x ∧ z≠y := by
      by_contra no
      have sub : subcube T c⊆({x,y}:Rows n) := by
        intro z hz
        by_cases a : z=x
        · exact Finset.mem_insert.mpr (Or.inl a)
        · by_cases b : z=y
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr b)
          · exact (no ⟨z,hz,a,b⟩).elim
      have bound := Finset.card_le_card sub
      have two : ({x,y}:Rows n).card≤2 := by
        by_cases h : x=y
        · simp [h]
        · simp [Finset.card_insert_of_notMem,h]
      omega
    obtain ⟨z,zC,zx,zy⟩ := pick
    have old := cube_minus_anchor_connected T c z x y zC xC yC zx.symm zy.symm
    have liftsEdge {u v} (e : clippedEdge T c z u v) : cutEdge (subcube T c) a u v := by
      obtain ⟨uC,vC,_,_,adj⟩ := e
      exact ⟨uC,vC,fun h => aC (h ▸ uC),fun h => aC (h ▸ vC),adj⟩
    exact Relation.ReflTransGen.mono (fun _ _ e => liftsEdge e) x y old

theorem cube_at_glue_one_side (D E T c a : W n) (A B : Rows n)
    (old : confined D A) (new : confined E B) (aA : a∈A) (aB : a∈B)
    (dis : Disjoint D E) (three : T.card=3)
    (fits : subcube T c⊆A∪B) : subcube T c⊆A ∨ subcube T c⊆B := by
  by_cases inclA : subcube T c⊆A
  · exact Or.inl inclA
  by_cases inclB : subcube T c⊆B
  · exact Or.inr inclB
  have outside (P : Rows n) (out : ¬subcube T c⊆P) : ∃ x∈subcube T c,x∉P := by
    by_contra! no
    exact out (fun _ h => no _ h)
  obtain ⟨x,xC,xNot⟩ := outside B inclB
  obtain ⟨y,yC,yNot⟩ := outside A inclA
  have xA : x∈A := (Finset.mem_union.mp (fits xC)).resolve_right xNot
  have xa : x≠a := fun e => xNot (e.symm ▸ aB)
  have ya : y≠a := fun e => yNot (e.symm ▸ aA)
  have path := full_cube_off_cut T c a x y three xC yC xa ya
  have walk (u v : W n) (uu : u∈A)
      (r : Relation.ReflTransGen (cutEdge (subcube T c) a) u v) : v∈A := by
    induction r with
    | refl => exact uu
    | tail _ step ih =>
      obtain ⟨uc,vc,ua,va,e⟩ := step
      rcases Finset.mem_union.mp (fits vc) with vA | vB
      · exact vA
      · exact (nonanchor_no_cross D E A B a aA aB old new dis ih vB ua va e).elim
  exact (yNot (walk x y xA path)).elim

theorem cube_axis_unique (D E c a : W n) (same : subcube D c=subcube E a) : D=E := by
  have sub (U V h₁ h₂ : W n) (e : subcube U h₁=subcube V h₂) : U⊆V := by
    intro i iu
    by_contra out
    have h₁in : h₁∈subcube U h₁ := (cube_agree _ _ _).mpr (fun _ _ => Iff.rfl)
    have flipIn : flipPoint i h₁∈subcube U h₁ := by
      apply (cube_agree _ _ _).mpr
      intro j missing
      exact flip_other i j (fun eq => missing (eq.symm ▸ iu)) h₁
    rw [e] at h₁in flipIn
    have r := ((cube_agree _ _ _).mp h₁in i out).trans (((cube_agree _ _ _).mp flipIn i out).symm)
    rw [flip_self] at r
    tauto
  exact Finset.Subset.antisymm (sub D E c a same) (sub E D a c same.symm)

private lemma within_one_tile (t : Tile n) (kind : allowedTile t) (D c : W n) (three : D.card=3)
    (fits : subcube D c⊆t.vertices) :
    cubeTile t ∧ t.axes=D ∧ t.vertices=subcube D c := by
  rcases kind with ⟨four,eleven,counts⟩ | ⟨trip,a,e⟩
  · have spare : ∃ i∈t.axes,i∉D := by
      by_contra! h
      have bill := Finset.card_le_card (show t.axes⊆D from fun _ hi => h _ hi)
      omega
    obtain ⟨i,hi,out⟩ := spare
    have bad := no_full_three_cube t.vertices D c i eleven (counts i hi).ge three out
    exact (bad fits).elim
  · have en : t.vertices.card≤(subcube D c).card := by
      rw [e,cube_card,cube_card,trip,three]
    have eq : subcube D c=t.vertices := Finset.eq_of_subset_of_card_le fits en
    have axes := cube_axis_unique _ _ _ _ (e.symm.trans eq.symm)
    exact ⟨⟨trip,a,e⟩,axes,eq.symm⟩

theorem intrinsic_cube_recovery (A : List (Tile n)) (o : Order A) (kinds : typedOrder A)
    (D c : W n) (three : D.card=3) (fits : subcube D c⊆useRows A) :
    ∃ t∈A, cubeTile t ∧ t.axes=D ∧ t.vertices=subcube D c := by
  induction o with
  | one t _ =>
    have sub : subcube D c⊆t.vertices := by simpa [useRows] using fits
    exact ⟨t,by simp,within_one_tile t (kinds t (by simp)) D c three sub⟩
  | more A t before fit fresh touch ih =>
    obtain ⟨a,aA,aT⟩ := touch
    have goes : subcube D c⊆useRows A∪t.vertices := by simpa [useRows_append,useRows] using fits
    rcases cube_at_glue_one_side (useAxes A) t.axes D c a (useRows A) t.vertices
      (assembly_confined before) fit aA aT fresh three goes with earlier | this
    · have old : typedOrder A := fun r h => kinds r (List.mem_append_left _ h)
      obtain ⟨u,uA,h⟩ := ih old earlier
      exact ⟨u,List.mem_append_left _ uA,h⟩
    · have tMem : t∈A++[t] := List.mem_append_right _ (by simp)
      exact ⟨t,tMem,within_one_tile t (kinds t tMem) D c three this⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

theorem distinct_tile_axes {L : List (Tile n)} (order : Order L) (a b : Tile n)
    (aL : a∈L) (bL : b∈L) (ne : a≠b) : Disjoint a.axes b.axes := by
  induction order generalizing a b with
  | one t _ =>
    have e : a=t := by simpa using aL
    have e' : b=t := by simpa using bL
    exact (ne (e.trans e'.symm)).elim
  | more L t prev fit fresh touch ih =>
    have al : a∈L ∨ a=t := by simpa using aL
    have bl : b∈L ∨ b=t := by simpa using bL
    rcases al with inA|aEq <;> rcases bl with inB|bEq
    · exact ih _ _ inA inB ne
    · subst b
      exact Disjoint.mono_left (fun _ h => (useAxes_mem L _).mpr ⟨a,inA,h⟩) fresh
    · subst a
      exact Disjoint.mono_right (fun _ h => (useAxes_mem L _).mpr ⟨b,inB,h⟩) fresh.symm
    · exact (ne (aEq.trans bEq.symm)).elim

private lemma edge_symm_tile {x y : W n} (e : edge x y) : edge y x := by
  obtain ⟨j,no,rest⟩ := e
  exact ⟨j,fun h => no h.symm,fun i off => (rest i off).symm⟩

theorem edge_belongs_one_tile {L : List (Tile n)} (order : Order L)
    {x y : W n} (xL : x∈useRows L) (yL : y∈useRows L) (e : edge x y) :
    ∃ t∈L,x∈t.vertices ∧ y∈t.vertices := by
  induction order with
  | one t _ =>
    exact ⟨t,by simp,by simpa [useRows] using xL,by simpa [useRows] using yL⟩
  | more L t before tf fresh shared ih =>
    obtain ⟨a,aL,anchT⟩ := shared
    have xBoth : x∈useRows L ∨ x∈t.vertices := by simpa [useRows_append,useRows] using xL
    have yBoth : y∈useRows L ∨ y∈t.vertices := by simpa [useRows_append,useRows] using yL
    have crosses {v w : W n} (old : v∈useRows L) (nw : w∈t.vertices) (adj : edge v w) :
        (v∈useRows L ∧ w∈useRows L) ∨ (v∈t.vertices ∧ w∈t.vertices) := by
      by_cases wL : w∈useRows L
      · exact Or.inl ⟨old,wL⟩
      by_cases vt : v∈t.vertices
      · exact Or.inr ⟨vt,nw⟩
      have va : v≠a := fun eq => vt (eq.symm ▸ anchT)
      have wa : w≠a := fun eq => wL (eq.symm ▸ aL)
      exact (nonanchor_no_cross (useAxes L) t.axes (useRows L) t.vertices a aL anchT
        (assembly_confined before) tf fresh old nw va wa adj).elim
    have either : (x∈useRows L ∧ y∈useRows L) ∨ (x∈t.vertices ∧ y∈t.vertices) := by
      rcases xBoth with xA|xT <;> rcases yBoth with yA|yT
      · exact Or.inl ⟨xA,yA⟩
      · exact crosses xA yT e
      · rcases crosses yA xT (edge_symm_tile e) with h|h
        · exact Or.inl ⟨h.2,h.1⟩
        · exact Or.inr ⟨h.2,h.1⟩
      · exact Or.inr ⟨xT,yT⟩
    rcases either with ⟨lx,ly⟩ | ⟨tx,ty⟩
    · obtain ⟨u,uL,other⟩ := ih lx ly
      exact ⟨u,List.mem_append_left _ uL,other⟩
    · exact ⟨t,List.mem_append_right _ (by simp),tx,ty⟩

private lemma tile_eq_fields {a b : Tile n} (axe : a.axes=b.axes) (set : a.vertices=b.vertices) :
    a=b := by
  cases a with | mk Da Xa =>
    cases b with | mk Db Xb =>
      change Da=Db at axe
      change Xa=Xb at set
      cases axe
      cases set
      rfl

theorem recovered_cube_tiles {L M : List (Tile n)} (second : Order M) (kindM : typedOrder M)
    (equal : useRows L=useRows M) (t : Tile n) (tL : t∈L) (cube : cubeTile t) : t∈M := by
  obtain ⟨three,a,form⟩ := cube
  have sub : subcube t.axes a⊆useRows M := by
    rw [← form,← equal]
    exact fun u h => (useRows_mem L u).mpr ⟨t,tL,h⟩
  obtain ⟨r,rM,_,axes,vertices⟩ := intrinsic_cube_recovery M second kindM t.axes a three sub
  have eq : r=t := tile_eq_fields axes (vertices.trans form.symm)
  exact eq ▸ rM

theorem exactly_one_base {L : List (Tile n)} (kinds : typedOrder L) (one : countAxis 4 L=1) :
    ∃ b∈L, baseTile b ∧ ∀ a∈L, baseTile a → a=b := by
  let good := L.filter (fun t => t.axes.card==4)
  have size : good.length=1 := by
    unfold countAxis at one
    simpa [good,List.filter_map,Function.comp_def] using one
  obtain ⟨b,sole⟩ := List.length_eq_one_iff.mp size
  have h : b∈good := by simp [sole]
  have h' := List.mem_filter.mp h
  have k : baseTile b := by
    rcases kinds b h'.1 with yes | ⟨three,_,_⟩
    · exact yes
    · have q : b.axes.card=4 := by simpa using h'.2
      omega
  refine ⟨b,h'.1,k,?_⟩
  intro a aL base
  have proof : a∈good := List.mem_filter.mpr ⟨aL,by simp [base.1]⟩
  simpa [sole] using proof

private lemma edge_on_tile_axis (t : Tile n) (conf : confined t.axes t.vertices)
    {x y : W n} (xT : x∈t.vertices) (yT : y∈t.vertices) (i : Fin n)
    (diff : ¬(i∈x ↔ i∈y)) : i∈t.axes := by
  by_contra outside
  exact diff (conf x xT y yT i outside)

private lemma tile_confined {L : List (Tile n)} (o : Order L) (t : Tile n) (hit : t∈L) :
    confined t.axes t.vertices := by
  induction o generalizing t with
  | one r f =>
    have e : t=r := by simpa using hit
    simpa [e] using f
  | more L r prior rConf fresh meets ih =>
    rcases (show t∈L ∨ t=r from by simpa using hit) with old|e
    · exact ih _ old
    · simpa [e] using rConf

theorem base_tile_intrinsic {L M : List (Tile n)} (ol : Order L) (om : Order M)
    (axisL : useAxes L=Finset.univ) (axisM : useAxes M=Finset.univ)
    (kl : typedOrder L) (km : typedOrder M) (il : countAxis 4 L=1) (im : countAxis 4 M=1)
    (same : useRows L=useRows M) (law : BaseResilience n)
    (a b : Tile n) (aL : a∈L) (bM : b∈M) (aBase : baseTile a) (bBase : baseTile b) : a=b := by
  obtain ⟨a',a'L,a'B,aUni⟩ := exactly_one_base kl il
  obtain ⟨b',b'M,b'B,bUni⟩ := exactly_one_base km im
  have uA : ∀ t∈L, baseTile t → t=a := fun t ht cb => (aUni t ht cb).trans (aUni a aL aBase).symm
  have uB : ∀ t∈M, baseTile t → t=b := fun t ht cb => (bUni t ht cb).trans (bUni b bM bBase).symm
  have incl (U V : List (Tile n)) (ou : Order U) (ov : Order V)
      (ku : typedOrder U) (kv : typedOrder V) (vFull : useAxes V=Finset.univ)
      (eq : useRows U=useRows V) (p q : Tile n) (pU : p∈U) (pb : baseTile p)
      (uq : ∀ t∈V,baseTile t → t=q) : p.axes⊆q.axes := by
    intro i h
    have used : i∈useAxes V := by rw [vFull]; exact Finset.mem_univ _
    obtain ⟨c,cV,ic⟩ := (useAxes_mem V i).mp used
    rcases kv c cV with base|cube
    · simpa only [uq c cV base] using ic
    · have cU := recovered_cube_tiles ou ku eq.symm c cV cube
      have inequality : c≠p := by
        intro e
        subst c
        have wrong := cube.1
        have cp : p.axes.card=4 := pb.1
        omega
      exact ((Finset.disjoint_left.mp (distinct_tile_axes ou c p cU pU inequality)) ic h).elim
  have name : a.axes=b.axes := by
    have forward : a.axes⊆b.axes := incl L M ol om kl km axisM same a b aL aBase uB
    have back : b.axes⊆a.axes := incl M L om ol km kl axisL same.symm b a bM bBase uA
    exact Finset.Subset.antisymm forward back
  have rowIncl (U V : List (Tile n)) (ou : Order U) (ov : Order V)
      (eq : useRows U=useRows V) (p q : Tile n) (pU : p∈U) (qV : q∈V)
      (allowed : baseTile p) (matchAxis : p.axes=q.axes) : p.vertices⊆q.vertices := by
    intro x hx
    have nearby := (law p (tile_confined ou p pU) allowed x hx).1
    obtain ⟨y,hy,_,adj⟩ := nearby
    have xV : x∈useRows V := eq ▸ (useRows_mem U x).mpr ⟨p,pU,hx⟩
    have yV : y∈useRows V := eq ▸ (useRows_mem U y).mpr ⟨p,pU,hy⟩
    obtain ⟨t,tV,xt,yt⟩ := edge_belongs_one_tile ov xV yV adj
    obtain ⟨i,diff,rest⟩ := adj
    have it := edge_on_tile_axis t (tile_confined ov t tV) xt yt i diff
    have ip := edge_on_tile_axis p (tile_confined ou p pU) hx hy i diff
    have e : t=q := by
      by_contra ne
      exact (Finset.disjoint_left.mp (distinct_tile_axes ov t q tV qV ne)) it (matchAxis ▸ ip)
    exact e ▸ xt
  exact tile_eq_fields name (Finset.Subset.antisymm
    (rowIncl L M ol om same a b aL bM aBase name)
    (rowIncl M L om ol same.symm b a bM aL bBase name.symm))

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube cube_card)
noncomputable section

def inherited (b : W n) (t : Tile n) (v : W n) : Prop :=
  v∈t.vertices ∧ ∀ i∈t.axes, (i∈v ↔ i∈b)

theorem inherited_unique (b : W n) (t : Tile n) (tf : confined t.axes t.vertices)
    {x y : W n} (lx : inherited b t x) (ly : inherited b t y) : x=y := by
  apply Finset.ext
  intro i
  by_cases inside : i∈t.axes
  · exact (lx.2 i inside).trans (ly.2 i inside).symm
  · exact tf x lx.1 y ly.1 i inside

theorem inherited_iff_previous {L : List (Tile n)} (prior : Order L)
    (t : Tile n) (tf : confined t.axes t.vertices) (fresh : Disjoint (useAxes L) t.axes)
    (mt : meets (useRows L) t.vertices) (b : W n) (bL : b∈useRows L) {v : W n}
    (vt : v∈t.vertices) : inherited b t v ↔ v∈useRows L := by
  have compare {x : W n} (old : x∈useRows L) (inside : x∈t.vertices) : inherited b t x := by
    refine ⟨inside,?_⟩
    intro i ht
    have out : i∉useAxes L := fun h => (Finset.disjoint_left.mp fresh) h ht
    exact assembly_confined prior x old b bL i out
  constructor
  · intro hv
    obtain ⟨a,aL,atc⟩ := mt
    have eq : v=a := inherited_unique _ _ tf hv (compare aL atc)
    exact eq.symm ▸ aL
  · intro vL
    exact compare vL vt

def ownsRows (base : Tile n) (b : W n) (t : Tile n) : Rows n := by
  classical
  exact if t=base then t.vertices else t.vertices.filter (fun x => ¬ inherited b t x)

theorem own_membership (base : Tile n) (b : W n) (t : Tile n) {x : W n}
    (own : x∈ownsRows base b t) : x∈t.vertices := by
  classical
  by_cases same : t=base
  · simpa [ownsRows,same] using own
  · rw [ownsRows,if_neg same] at own
    exact (Finset.mem_filter.mp own).1

theorem new_cube_owns_difference {L : List (Tile n)} (prior : Order L)
    (t : Tile n) (tf : confined t.axes t.vertices) (fresh : Disjoint (useAxes L) t.axes)
    (mt : meets (useRows L) t.vertices) (base : Tile n) (b : W n)
    (bL : b∈useRows L) (other : t≠base) :
    ownsRows base b t=t.vertices \ useRows L := by
  classical
  rw [ownsRows,if_neg other]
  apply Finset.ext
  intro x
  rw [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · intro h
    exact ⟨h.1,fun m => h.2 ((inherited_iff_previous prior t tf fresh mt b bL h.1).mpr m)⟩
  · intro h
    exact ⟨h.1,fun m => h.2 ((inherited_iff_previous prior t tf fresh mt b bL h.1).mp m)⟩

theorem complete_ownership {L : List (Tile n)} (o : Order L) (base : Tile n)
    (root : L.head?=some base) (baseAxis : base.axes.Nonempty) (b : W n) (bb : b∈base.vertices)
    (x : W n) : x∈useRows L ↔ ∃! t : Tile n, t∈L ∧ x∈ownsRows base b t := by
  classical
  induction o with
  | one t h =>
    have same : t=base := by simpa using root
    subst t
    constructor
    · intro hit
      have own : x∈ownsRows base b base := by simpa [ownsRows,useRows] using hit
      refine ⟨base,⟨by simp,own⟩,?_⟩
      intro y hy
      simpa using hy.1
    · rintro ⟨t,⟨mem,own⟩,_⟩
      have eq : t=base := by simpa using mem
      subst t
      simpa [ownsRows,useRows] using own
  | more L t prior tf fresh mt ih =>
    have empty : L≠[] := not_nil prior
    have oldroot : L.head?=some base := by
      cases L with
      | nil => exact (empty rfl).elim
      | cons x xs => simpa using root
    have baseL : base∈L := by
      cases L with
      | nil => simp at oldroot
      | cons a A =>
        have e : a=base := by simpa using oldroot
        exact List.mem_cons.mpr (Or.inl e.symm)
    have bL : b∈useRows L := (useRows_mem L b).mpr ⟨base,baseL,bb⟩
    have beyond : t≠base := by
      intro e
      subst t
      obtain ⟨i,it⟩ := baseAxis
      have u := (useAxes_mem L i).mpr ⟨base,baseL,it⟩
      exact (Finset.disjoint_left.mp fresh) u it
    have newOnly := new_cube_owns_difference prior t tf fresh mt base b bL beyond
    have memRows : x∈useRows (L++[t]) ↔ x∈useRows L ∨ x∈t.vertices := by
      simp [useRows_append,useRows]
    have inList (y : Tile n) : y∈L++[t] ↔ y∈L ∨ y=t := by simp
    constructor
    · intro xAll
      by_cases old : x∈useRows L
      · obtain ⟨own,use,uniq⟩ := (ih oldroot).mp old
        refine ⟨own,⟨(inList _).mpr (Or.inl use.1),use.2⟩,?_⟩
        intro y hy
        rcases (inList _).mp hy.1 with inL|eq
        · exact uniq y ⟨inL,hy.2⟩
        · subst y
          have d := hy.2
          rw [newOnly] at d
          exact ((Finset.mem_sdiff.mp d).2 old).elim
      · have memT := (memRows.mp xAll).resolve_left old
        refine ⟨t,⟨(inList _).mpr (Or.inr rfl),?_⟩,?_⟩
        · rw [newOnly]
          exact Finset.mem_sdiff.mpr ⟨memT,old⟩
        · intro y hy
          rcases (inList _).mp hy.1 with was|now
          · exact (old ((useRows_mem L x).mpr ⟨y,was,own_membership _ _ _ hy.2⟩)).elim
          · exact now
    · rintro ⟨y,⟨member,owner⟩,_⟩
      exact (useRows_mem _ x).mpr ⟨y,member,own_membership _ _ _ owner⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (subcube)
noncomputable section

def fillAxes (D c p : W n) : W n := (c \ D) ∪ p

theorem fill_axes_projection (D c p : W n) (subset : p⊆D) :
    fillAxes D c p ∩ D=p := by
  apply Finset.ext
  intro i
  constructor
  · intro h
    obtain ⟨m,im⟩ := Finset.mem_inter.mp h
    rcases Finset.mem_union.mp m with hd|hp
    · exact ((Finset.mem_sdiff.mp hd).2 im).elim
    · exact hp
  · intro h
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h,subset h⟩

theorem fill_axes_inside (D c p : W n) (subset : p⊆D) :
    fillAxes D c p∈subcube D c := by
  apply (cube_agree D c _).mpr
  intro i outside
  have no : i∉p := fun h => outside (subset h)
  simp [fillAxes,outside,no]

theorem tile_slot_unique (t : Tile n) (tf : confined t.axes t.vertices)
    (p : W n) {a b : W n} (atc : a∈t.vertices) (btc : b∈t.vertices)
    (av : a∩t.axes=p) (bv : b∩t.axes=p) : a=b := by
  have eq := av.trans bv.symm
  apply Finset.ext
  intro i
  by_cases on : i∈t.axes
  · have h := Iff.of_eq (congrArg (fun x : W n => i∈x) eq)
    simpa [on] using h
  · exact tf a atc b btc i on

theorem inherited_projection (b : W n) (t : Tile n) {v : W n} :
    inherited b t v ↔ v∈t.vertices ∧ v∩t.axes=b∩t.axes := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    apply Finset.ext
    intro i
    by_cases on : i∈t.axes
    · simpa [on] using h.2 i on
    · simp [on]
  · rintro ⟨inside,eq⟩
    refine ⟨inside,?_⟩
    intro i on
    have h := Iff.of_eq (congrArg (fun x : W n => i∈x) eq)
    simpa [on] using h

def localSlots (b D : W n) : Finset (W n) :=
  D.powerset.erase (b∩D)

theorem local_slots_card (b D : W n) (three : D.card=3) :
    (localSlots b D).card=7 := by
  have use : b∩D∈D.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  rw [localSlots,Finset.card_erase_of_mem use,Finset.card_powerset,three]
  decide

theorem cube_local_slot (t : Tile n) (tf : confined t.axes t.vertices)
    (c : cubeTile t) (base : Tile n) (notRoot : t≠base) (b p : W n)
    (valid : p∈localSlots b t.axes) :
    ∃! a, a∈ownsRows base b t ∧ a∩t.axes=p := by
  classical
  obtain ⟨different,inPow⟩ := Finset.mem_erase.mp valid
  have pD := Finset.mem_powerset.mp inPow
  obtain ⟨_,seed,form⟩ := c
  let a := fillAxes t.axes seed p
  have atc : a∈t.vertices := form.symm ▸ fill_axes_inside t.axes seed p pD
  have ap : a∩t.axes=p := fill_axes_projection t.axes seed p pD
  have good : ¬inherited b t a := by
    intro hi
    exact different (ap.symm.trans ((inherited_projection b t).mp hi).2)
  have own : a∈ownsRows base b t := by
    rw [ownsRows,if_neg notRoot]
    exact Finset.mem_filter.mpr ⟨atc,good⟩
  refine ⟨a,⟨own,ap⟩,?_⟩
  intro z hz
  exact tile_slot_unique t tf p (own_membership _ _ _ hz.1) atc hz.2 ap

def newTile (D a : W n) : Tile n := ⟨D,subcube D a⟩

theorem new_tile_confined (D a : W n) :
    confined (newTile D a).axes (newTile D a).vertices := by
  intro x xT y yT i outside
  exact ((cube_agree D a x).mp xT i outside).trans (((cube_agree D a y).mp yT i outside).symm)

theorem attach_paid_cube {L : List (Tile n)} (o : Order L) (D a b : W n)
    (fresh : Disjoint (useAxes L) D) (aL : a∈useRows L) (bL : b∈useRows L) (three : D.card=3) :
    Order (L++[newTile D a]) ∧ cubeTile (newTile D a) ∧ inherited b (newTile D a) a := by
  have atc : a∈(newTile D a).vertices := (cube_agree D a a).mpr (fun _ _ => Iff.rfl)
  let t := newTile D a
  have m : meets (useRows L) t.vertices := ⟨a,aL,atc⟩
  have fit : confined t.axes t.vertices := new_tile_confined D a
  exact ⟨Order.more L t o fit fresh m,⟨three,a,rfl⟩,
    (inherited_iff_previous o t fit fresh m b bL atc).mpr aL⟩

theorem cube_is_its_anchor_tile (t : Tile n) (c : cubeTile t) {a : W n}
    (atc : a∈t.vertices) : t=newTile t.axes a := by
  obtain ⟨_,seed,set⟩ := c
  have close : agree t.axes a seed := (cube_agree t.axes seed a).mp (set ▸ atc)
  have verts : t.vertices=subcube t.axes a := by
    apply Finset.ext
    intro x
    rw [set,cube_agree,cube_agree]
    constructor
    · intro h i out
      exact (h i out).trans (close i out).symm
    · intro h i out
      exact (h i out).trans (close i out)
  cases t with | mk D R =>
    change R=subcube D a at verts
    change Tile.mk D R=Tile.mk D (subcube D a)
    rw [verts]

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.SlotTrace

open Classical

noncomputable section

variable {V Slot : Type} [LinearOrder V]

def Ready (r : V) (owner : Slot → V) (U : Finset V) (S : List Slot) (i : V) : Prop :=
  i∈U ∧ i≠r ∧ i∉S.map owner

def Least (r : V) (owner : Slot → V) (U : Finset V) (S : List Slot) (i : V) : Prop :=
  Ready r owner U S i ∧ ∀ j, Ready r owner U S j → i≤j

def endsAt (r : V) (owner : Slot → V) (S : List Slot) : Prop :=
  S=[] ∨ ∃ T s, S=T++[s] ∧ owner s=r

def Trace (r : V) (owner : Slot → V) :
    List Slot → Finset V → List (V × Slot) → Prop
  | [], U, P => U={r} ∧ P=[]
  | s::S, U, P => ∃ i Q, P=(i,s)::Q ∧ Least r owner U (s::S) i ∧
      Trace r owner S (U.erase i) Q

theorem least_leaf_exists (r : V) (owner : Slot → V) (U : Finset V) (S : List Slot)
    (card : S.length+1=U.card) (rootCode : r∈S.map owner) :
    ∃ i, Least r owner U S i := by
  classical
  let C := U.filter (fun i => i≠r ∧ i∉S.map owner)
  have nonempty : C.Nonempty := by
    by_contra no
    have included : U ⊆ (S.map owner).toFinset := by
      intro i member
      apply List.mem_toFinset.mpr
      by_cases eq : i=r
      · simpa [eq] using rootCode
      · by_contra absent
        exact no ⟨i,Finset.mem_filter.mpr ⟨member,eq,absent⟩⟩
    have first : U.card≤(S.map owner).toFinset.card := Finset.card_le_card included
    have second : (S.map owner).toFinset.card≤S.length := by
      simpa only [List.length_map] using (List.toFinset_card_le (l:=S.map owner))
    omega
  let a := C.min' nonempty
  refine ⟨a,?_,?_⟩
  · have ha : a∈C := Finset.min'_mem _ _
    exact Finset.mem_filter.mp ha
  · intro b hb
    change b∈U ∧ b≠r ∧ b∉S.map owner at hb
    have hc : b∈C := Finset.mem_filter.mpr hb
    exact Finset.min'_le C b hc

private lemma tail_ends (r : V) (owner : Slot → V) (s : Slot) (S : List Slot)
    (e : endsAt r owner (s::S)) : endsAt r owner S := by
  rcases e with bad | ⟨T,v,eq,own⟩
  · simp at bad
  · cases T with
    | nil =>
      left
      simpa using congrArg List.tail eq
    | cons t T =>
      right
      refine ⟨T,v,?_,own⟩
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail eq

private lemma root_in_code (r : V) (owner : Slot → V) (s : Slot) (S : List Slot)
    (ending : endsAt r owner (s::S)) : r∈(s::S).map owner := by
  rcases ending with no | ⟨T,v,e,own⟩
  · simp at no
  · rw [e,List.map_append]
    exact List.mem_append.mpr (Or.inr (by simp [own]))

theorem trace_exists (r : V) (owner : Slot → V) (S : List Slot) (U : Finset V)
    (root : r∈U) (card : S.length+1=U.card) (owners : ∀ s∈S,owner s∈U)
    (ending : endsAt r owner S) : ∃ P, Trace r owner S U P := by
  induction S generalizing U with
  | nil =>
    have one : U.card=1 := by simpa using card.symm
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
    have same : r=i := Finset.mem_singleton.mp (hi ▸ root)
    exact ⟨[],hi.trans (congrArg singleton same.symm),rfl⟩
  | cons s S ih =>
    obtain ⟨a,least⟩ := least_leaf_exists r owner U (s::S) card (root_in_code r owner s S ending)
    obtain ⟨aU,ane,unused⟩ := least.1
    have rootRem : r∈U.erase a := Finset.mem_erase.mpr ⟨ane.symm,root⟩
    have cardRem : S.length+1=(U.erase a).card := by
      rw [Finset.card_erase_of_mem aU]
      simp only [List.length_cons] at card
      omega
    have ownRem : ∀ t∈S, owner t∈U.erase a := by
      intro t ht
      have mem : t∈s::S := List.mem_cons.mpr (Or.inr ht)
      apply Finset.mem_erase.mpr
      refine ⟨?_,owners t mem⟩
      intro eq
      exact unused (List.mem_map.mpr ⟨t,mem,eq⟩)
    obtain ⟨Q,valid⟩ := ih _ rootRem cardRem ownRem (tail_ends r owner s S ending)
    exact ⟨(a,s)::Q,a,Q,rfl,least,valid⟩

theorem trace_unique (r : V) (owner : Slot → V) (S : List Slot) (U : Finset V)
    (P Q : List (V×Slot)) (p : Trace r owner S U P) (q : Trace r owner S U Q) : P=Q := by
  induction S generalizing U P Q with
  | nil =>
    exact p.2.trans q.2.symm
  | cons s T ih =>
    obtain ⟨i,P',rfl,low,p'⟩ := p
    obtain ⟨j,Q',rfl,larg,q'⟩ := q
    have equal : i=j := le_antisymm (low.2 j larg.1) (larg.2 i low.1)
    subst j
    exact congrArg (List.cons (i,s)) (ih _ _ _ p' q')

theorem trace_reads_code (r : V) (owner : Slot → V) (S : List Slot) (U : Finset V)
    (P : List (V×Slot)) (h : Trace r owner S U P) : P.map Prod.snd=S := by
  induction S generalizing U P with
  | nil =>
    simpa only [h.2,List.map_nil]
  | cons s T ih =>
    obtain ⟨i,P',rfl,_,proof⟩ := h
    simp only [List.map_cons,ih _ _ proof]

end
end PEqualNP.Outside.L_meta_57339_aux.SlotTrace

namespace PEqualNP.Outside.L_meta_57339_aux.SlotTrace

open Classical
noncomputable section
variable {V Slot : Type} [LinearOrder V] [DecidableEq Slot]

theorem traced_labels (r : V) (owner : Slot→V) {S : List Slot} {U : Finset V}
    {P : List (V×Slot)} (t : Trace r owner S U P) {v : V} {s : Slot} (m : (v,s)∈P) : v∈U := by
  induction S generalizing U P with
  | nil =>
    rw [t.2] at m
    simp at m
  | cons e S ih =>
    obtain ⟨i,Q,rfl,ready,trail⟩ := t
    rcases List.mem_cons.mp m with equal | later
    · have ev : v=i := congrArg Prod.fst equal
      exact ev.symm ▸ ready.1.1
    · exact Finset.mem_of_mem_erase (ih trail later)

private lemma owners_agree (r : V) (owner : Slot→V) (U : Finset V)
    (S T : List Slot) (P Q : List (V×Slot)) (lp : Trace r owner S U P) (rq : Trace r owner T U Q)
    (eq : P.toFinset=Q.toFinset) (i : V) :
    (i∈S.map owner) ↔ (i∈T.map owner) := by
  rw [← trace_reads_code r owner S U P lp,← trace_reads_code r owner T U Q rq,List.map_map,List.map_map]
  constructor <;> intro h
  · obtain ⟨s,hs,hx⟩ := List.mem_map.mp h
    have sq : s∈Q := List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hs)
    exact List.mem_map.mpr ⟨s,sq,hx⟩
  · obtain ⟨s,hs,hx⟩ := List.mem_map.mp h
    have sq : s∈P := List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr hs)
    exact List.mem_map.mpr ⟨s,sq,hx⟩

theorem exact_slots_from_set (r : V) (owner : Slot→V) (U : Finset V)
    (S T : List Slot) (P Q : List (V×Slot)) (lp : Trace r owner S U P) (rq : Trace r owner T U Q)
    (eq : P.toFinset=Q.toFinset) : S=T := by
  induction S generalizing T U P Q with
  | nil =>
    cases T with
    | nil => rfl
    | cons b T =>
      obtain ⟨j,Y,rfl,_,_⟩ := rq
      rw [lp.2] at eq
      have a : (j,b)∈((j,b)::Y).toFinset := by simp
      rw [← eq] at a
      simp at a
  | cons a S ih =>
    cases T with
    | nil =>
      obtain ⟨i,X,rfl,_,_⟩ := lp
      rw [rq.2] at eq
      have a : (i,a)∈((i,a)::X).toFinset := by simp
      rw [eq] at a
      simp at a
    | cons b T =>
      obtain ⟨i,X,rfl,iReady,lt⟩ := lp
      obtain ⟨j,Y,rfl,jReady,rt⟩ := rq
      have wholeL : Trace r owner (a::S) U ((i,a)::X) :=
        ⟨i,X,rfl,iReady,lt⟩
      have wholeR : Trace r owner (b::T) U ((j,b)::Y) :=
        ⟨j,Y,rfl,jReady,rt⟩
      have own (u) := owners_agree r owner U (a::S) (b::T) ((i,a)::X) ((j,b)::Y)
        wholeL wholeR eq u
      have iJ : Ready r owner U (b::T) i :=
        ⟨iReady.1.1,iReady.1.2.1,fun h => iReady.1.2.2 ((own i).mpr h)⟩
      have jI : Ready r owner U (a::S) j :=
        ⟨jReady.1.1,jReady.1.2.1,fun h => jReady.1.2.2 ((own j).mp h)⟩
      have eqLabel : i=j := le_antisymm (iReady.2 j jI) (jReady.2 i iJ)
      subst j
      have hit : (i,a)∈((i,b)::Y).toFinset := eq ▸ (by simp : (i,a)∈((i,a)::X).toFinset)
      have noX : ∀ c : Slot, (i,c)∉X := by
        intro c hc
        have x := traced_labels r owner lt hc
        exact (Finset.mem_erase.mp x).1 rfl
      have noY : ∀ c : Slot, (i,c)∉Y := by
        intro c hc
        have x := traced_labels r owner rt hc
        exact (Finset.mem_erase.mp x).1 rfl
      have slots : a=b := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hit) with same | notHere
        · exact congrArg Prod.snd same
        · exact (noY a notHere).elim
      subst b
      have clean : X.toFinset=Y.toFinset := by
        have erased := congrArg (fun F : Finset (V×Slot) => F.erase (i,a)) eq
        simp only [List.toFinset_cons,
          Finset.erase_insert (fun h => noX a (List.mem_toFinset.mp h)),
          Finset.erase_insert (fun h => noY a (List.mem_toFinset.mp h))] at erased
        exact erased
      exact congrArg (List.cons a) (ih _ _ _ _ lt rt clean)

end
end PEqualNP.Outside.L_meta_57339_aux.SlotTrace

namespace PEqualNP.Outside.L_meta_57339_aux.SlotTrace

open Classical
noncomputable section
variable {V Slot : Type} [LinearOrder V] [DecidableEq Slot]

def FreeTrace (r : V) (owner : Slot→V) : Finset V → List (V×Slot) → Prop
  | U, [] => U={r}
  | U, (v,s)::P => Ready r owner U (((v,s)::P).map Prod.snd) v ∧ owner s∈U ∧
      FreeTrace r owner (U.erase v) P

theorem free_labels (r : V) (owner : Slot→V) {U : Finset V} {P : List (V×Slot)}
    (free : FreeTrace r owner U P) (v : V) :
    (∃ s,(v,s)∈P) ↔ v∈U ∧ v≠r := by
  induction P generalizing U with
  | nil =>
    rw [show U={r} from free]
    simp
  | cons p P ih =>
    obtain ⟨w,t⟩ := p
    obtain ⟨ready,_,rest⟩ := free
    constructor
    · rintro ⟨s,hs⟩
      rcases List.mem_cons.mp hs with he|later
      · have e : v=w := congrArg Prod.fst he
        exact e.symm ▸ ⟨ready.1,ready.2.1⟩
      · have live := (ih rest).mp ⟨s,later⟩
        exact ⟨Finset.mem_of_mem_erase live.1,live.2⟩
    · intro h
      by_cases e : v=w
      · exact ⟨t,List.mem_cons.mpr (Or.inl (congrArg (fun v => (v,t)) e))⟩
      · obtain ⟨s,hs⟩ := (ih rest).mpr ⟨Finset.mem_erase.mpr ⟨e,h.1⟩,h.2⟩
        exact ⟨s,List.mem_cons.mpr (Or.inr hs)⟩

theorem free_size (r : V) (owner : Slot→V) {U : Finset V} {P : List (V×Slot)}
    (free : FreeTrace r owner U P) : P.length+1=U.card := by
  induction P generalizing U with
  | nil => rw [show U={r} from free]; simp
  | cons p P ih =>
    obtain ⟨w,t⟩ := p
    have e := ih free.2.2
    rw [Finset.card_erase_of_mem free.1.1] at e
    simp only [List.length_cons]
    omega

theorem free_ending (r : V) (owner : Slot→V) {U : Finset V} {P : List (V×Slot)}
    (free : FreeTrace r owner U P) : endsAt r owner (P.map Prod.snd) := by
  induction P generalizing U with
  | nil => exact Or.inl rfl
  | cons p P ih =>
    obtain ⟨w,t⟩ := p
    cases P with
    | nil =>
      have last : U.erase w={r} := free.2.2
      have owne : owner t≠w := by
        intro e
        apply free.1.2.2
        exact List.mem_map.mpr ⟨t,by simp,e⟩
      have own : owner t∈U.erase w := Finset.mem_erase.mpr ⟨owne,free.2.1⟩
      exact Or.inr ⟨[],t,rfl,Finset.mem_singleton.mp (last ▸ own)⟩
    | cons p P =>
      have e := ih free.2.2
      rcases e with bad | ⟨tail,last,eq,own⟩
      · simp at bad
      · exact Or.inr ⟨t::tail,last,by simpa only [List.map_cons,List.cons_append] using congrArg (List.cons t) eq,own⟩

theorem trace_is_free (r : V) (owner : Slot→V) (S : List Slot) (U : Finset V)
    (P : List (V×Slot)) (valid : Trace r owner S U P) (live : ∀ s∈S,owner s∈U) :
    FreeTrace r owner U P := by
  induction S generalizing U P with
  | nil => rw [valid.2]; exact valid.1
  | cons s S ih =>
    obtain ⟨i,Q,rfl,least,tail⟩ := valid
    have leaf := least.1
    have remaining : ∀ t∈S,owner t∈U.erase i := by
      intro t hit
      have m : t∈s::S := List.mem_cons.mpr (Or.inr hit)
      exact Finset.mem_erase.mpr ⟨fun eq => leaf.2.2 (List.mem_map.mpr ⟨t,m,eq⟩),live t m⟩
    refine ⟨?_,live s (by simp),ih _ _ tail remaining⟩
    change Ready r owner U (s::Q.map Prod.snd) i
    rwa [trace_reads_code r owner S (U.erase i) Q tail]

private lemma removed_comm (A : Finset V) (a b : V) :
    (A.erase a).erase b=(A.erase b).erase a := by
  ext i
  simp only [Finset.mem_erase]
  tauto

theorem free_erase_leaf (r : V) (owner : Slot→V) {U : Finset V} {P : List (V×Slot)}
    (free : FreeTrace r owner U P) (v : V) (s : Slot)
    (hit : (v,s)∈P) (leaf : v∉(P.map Prod.snd).map owner) :
    FreeTrace r owner (U.erase v) (P.erase (v,s)) := by
  induction P generalizing U with
  | nil => simp at hit
  | cons p P ih =>
    obtain ⟨w,t⟩ := p
    obtain ⟨ready,live,rest⟩ := free
    rcases List.mem_cons.mp hit with first|later
    · cases first
      simpa only [List.erase_cons_head] using rest
    · have present := ((free_labels r owner rest v).mp ⟨s,later⟩).1
      have di : v≠w := (Finset.mem_erase.mp present).1
      have diff : (w,t)≠(v,s) := fun e => di (congrArg Prod.fst e).symm
      have headSurvives : owner t≠v := by
        intro he
        exact leaf (List.mem_map.mpr ⟨t,by simp,he⟩)
      have leafTail : v∉(P.map Prod.snd).map owner := by
        intro m
        obtain ⟨k,km,e⟩ := List.mem_map.mp m
        exact leaf (List.mem_map.mpr ⟨k,List.mem_cons.mpr (Or.inr km),e⟩)
      have eraseHead : (((w,t)::P).erase (v,s))=(w,t)::P.erase (v,s) := by
        apply List.erase_cons_tail
        simpa using diff
      rw [eraseHead]
      refine ⟨⟨Finset.mem_erase.mpr ⟨di.symm,ready.1⟩,ready.2.1,?_⟩,
        Finset.mem_erase.mpr ⟨headSurvives,live⟩,?_⟩
      · intro h
        apply ready.2.2
        obtain ⟨k,km,e⟩ := List.mem_map.mp h
        obtain ⟨p,pm,ep⟩ := List.mem_map.mp km
        have original : p∈(w,t)::P := by
          rcases List.mem_cons.mp pm with atHead|atTail
          · exact List.mem_cons.mpr (Or.inl atHead)
          · exact List.mem_cons.mpr (Or.inr (List.mem_of_mem_erase atTail))
        exact List.mem_map.mpr ⟨k,List.mem_map.mpr ⟨p,original,ep⟩,e⟩
      · rw [removed_comm U v w]
        exact ih rest later leafTail

private theorem canonicalize_aux (r : V) (owner : Slot→V) (n : Nat) :
    ∀ (U : Finset V) (P : List (V×Slot)), P.length≤n → FreeTrace r owner U P →
      ∃ S Q, Trace r owner S U Q ∧ Q.toFinset=P.toFinset := by
  induction n with
  | zero =>
    intro U P small f
    have empty := List.eq_nil_of_length_eq_zero (show P.length=0 by omega)
    subst P
    exact ⟨[],[],⟨f,rfl⟩,rfl⟩
  | succ n ih =>
    intro U P bound f
    cases P with
    | nil => exact ⟨[],[],⟨f,rfl⟩,rfl⟩
    | cons p P =>
      let all := p::P
      let S := all.map Prod.snd
      have size : S.length+1=U.card := by
        change (all.map Prod.snd).length+1=U.card
        rw [List.length_map]
        exact free_size r owner f
      have last : r∈S.map owner := by
        rcases free_ending r owner f with wrong|⟨T,t,rew,fin⟩
        · simp at wrong
        · change r∈(all.map Prod.snd).map owner
          rw [show all.map Prod.snd=T++[t] from rew,List.map_append]
          simp [fin]
      obtain ⟨i,ready⟩ := least_leaf_exists r owner U S size last
      obtain ⟨s,hit⟩ := (free_labels r owner f i).mpr ⟨ready.1.1,ready.1.2.1⟩
      have after : FreeTrace r owner (U.erase i) (all.erase (i,s)) :=
        free_erase_leaf r owner f i s hit ready.1.2.2
      have hit' : (i,s)∈all := hit
      have shorter : (all.erase (i,s)).length≤n := by
        rw [List.length_erase_of_mem hit']
        have m : all.length≤n+1 := bound
        omega
      obtain ⟨T,Q,qTrace,qPairs⟩ := ih (U.erase i) (all.erase (i,s)) shorter after
      have samePairs : ((i,s)::Q).toFinset=all.toFinset := by
        apply Finset.ext
        intro a
        simp only [List.mem_toFinset]
        constructor
        · intro m
          rcases List.mem_cons.mp m with h|h
          · exact h.symm ▸ hit'
          · exact List.mem_of_mem_erase (List.mem_toFinset.mp (qPairs ▸ List.mem_toFinset.mpr h))
        · intro m
          by_cases h : a=(i,s)
          · exact List.mem_cons.mpr (Or.inl h)
          · have re : a∈all.erase (i,s) := (List.mem_erase_of_ne h).mpr m
            exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp (qPairs.symm ▸ List.mem_toFinset.mpr re)))
      have sameOwner (v : V) : v∈((s::T).map owner) ↔ v∈S.map owner := by
        rw [← trace_reads_code _ _ _ _ _ qTrace]
        change v∈((((i,s)::Q).map Prod.snd).map owner) ↔ v∈(all.map Prod.snd).map owner
        rw [List.map_map,List.map_map]
        constructor
        · intro m
          obtain ⟨p,pm,eq⟩ := List.mem_map.mp m
          exact List.mem_map.mpr ⟨p,List.mem_toFinset.mp (samePairs ▸ List.mem_toFinset.mpr pm),eq⟩
        · intro m
          obtain ⟨p,pm,eq⟩ := List.mem_map.mp m
          exact List.mem_map.mpr ⟨p,List.mem_toFinset.mp (samePairs.symm ▸ List.mem_toFinset.mpr pm),eq⟩
      have readyNew : Least r owner U (s::T) i := by
        refine ⟨⟨ready.1.1,ready.1.2.1,fun m => ready.1.2.2 ((sameOwner i).mp m)⟩,?_⟩
        intro j jr
        exact ready.2 j ⟨jr.1,jr.2.1,fun m => jr.2.2 ((sameOwner j).mpr m)⟩
      exact ⟨s::T,(i,s)::Q,⟨i,Q,rfl,readyNew,qTrace⟩,samePairs⟩

theorem canonicalize_free (r : V) (owner : Slot→V)
    (U : Finset V) (P : List (V×Slot)) (f : FreeTrace r owner U P) :
    ∃ S Q, Trace r owner S U Q ∧ Q.toFinset=P.toFinset :=
  canonicalize_aux r owner P.length U P (Nat.le_refl _) f

end
end PEqualNP.Outside.L_meta_57339_aux.SlotTrace

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace (FreeTrace Ready)
noncomputable section
variable {V Slot : Type} [LinearOrder V]

def tileRole (r : V) (A : V→W n) (base : Tile n) (v : V) (t : Tile n) : Prop :=
  t.axes=A v ∧ (if v=r then t=base else cubeTile t)

def RootedLayout (r : V) (A : V→W n) (base : Tile n) (U : Finset V)
    (L : List (V×Tile n)) : Prop :=
  Order (L.map Prod.snd) ∧ L.head?=some (r,base) ∧ (L.map Prod.fst).Nodup ∧
    (∀ v, v∈L.map Prod.fst ↔ v∈U) ∧ ∀ p∈L, tileRole r A base p.1 p.2

def ReadsLayout (owner : Slot→V) (base : Tile n) (b : W n)
    (Pick : Slot→Tile n→W n→Prop) (L : List (V×Tile n)) (P : List (V×Slot)) : Prop :=
  ∀ p∈P, ∃ t u a, (p.1,t)∈L ∧ (owner p.2,u)∈L ∧
    a∈ownsRows base b u ∧ Pick p.2 u a ∧ inherited b t a

private lemma label_entry {r : V} {A : V→W n} {base : Tile n}
    {U : Finset V} {L : List (V×Tile n)} (layout : RootedLayout r A base U L)
    {v : V} (live : v∈U) : ∃ t, (v,t)∈L := by
  obtain ⟨p,hit,h⟩ := List.mem_map.mp ((layout.2.2.2.1 v).mpr live)
  cases p with | mk j t =>
    have jv : j=v := h
    subst j
    exact ⟨t,hit⟩

private lemma rooted_first_mem {L : List (V×Tile n)} {r : V} {base : Tile n}
    (h : L.head?=some (r,base)) : (r,base)∈L := by
  cases L with
  | nil => simp at h
  | cons a L =>
    have eq : a=(r,base) := by simpa using h
    exact List.mem_cons.mpr (Or.inl eq.symm)

private lemma tile_entry {L : List (V×Tile n)} {i : V} {t : Tile n}
    (h : (i,t)∈L) : t∈L.map Prod.snd := List.mem_map.mpr ⟨(i,t),h,rfl⟩

theorem decode_parent_rows (r : V) (A : V→W n) (base : Tile n) (b : W n)
    (rootFit : confined base.axes base.vertices) (rootAxis : base.axes=A r) (bb : b∈base.vertices)
    (three : ∀ i, i≠r → (A i).card=3) (disjoint : ∀ i j, i≠j → Disjoint (A i) (A j))
    (owner : Slot→V) (Pick : Slot→Tile n→W n→Prop)
    (pick : ∀ s t, tileRole r A base (owner s) t → ∃ a, a∈ownsRows base b t ∧ Pick s t a)
    (U : Finset V) (P : List (V×Slot)) (f : FreeTrace r owner U P) :
    ∃ L, RootedLayout r A base U L ∧ ReadsLayout owner base b Pick L P := by
  induction P generalizing U with
  | nil =>
    have state : U={r} := f
    subst U
    refine ⟨[(r,base)],?_,?_⟩
    · refine ⟨Order.one base rootFit,rfl,by simp,?_,?_⟩
      · intro v
        simp
      · intro p ph
        have e : p=(r,base) := by simpa using ph
        subst p
        simp [tileRole,rootAxis]
    · intro p h
      simp at h
  | cons entry P ih =>
    obtain ⟨i,s⟩ := entry
    obtain ⟨ready,ownerLive,rest⟩ := f
    have ino : i≠r := ready.2.1
    have iu : i∈U := ready.1
    have ownNe : owner s≠i := by
      intro e
      exact ready.2.2 (List.mem_map.mpr ⟨s,by simp,e⟩)
    have ownLive : owner s∈U.erase i := Finset.mem_erase.mpr ⟨ownNe,ownerLive⟩
    obtain ⟨L,state,rows⟩ := ih (U.erase i) rest
    obtain ⟨parent,parMem⟩ := label_entry state ownLive
    have role := state.2.2.2.2 (owner s,parent) parMem
    obtain ⟨a,ownA,aSlot⟩ := pick s parent role
    have aL : a∈useRows (L.map Prod.snd) :=
      (useRows_mem _ _).mpr ⟨parent,tile_entry parMem,own_membership _ _ _ ownA⟩
    have baseL : base∈L.map Prod.snd := tile_entry (rooted_first_mem state.2.1)
    have bL : b∈useRows (L.map Prod.snd) := (useRows_mem _ _).mpr ⟨base,baseL,bb⟩
    have fresh : Disjoint (useAxes (L.map Prod.snd)) (A i) := by
      apply Finset.disjoint_left.mpr
      intro j jL ji
      obtain ⟨tile,tL,jt⟩ := (useAxes_mem _ _).mp jL
      obtain ⟨p,pm,pe⟩ := List.mem_map.mp tL
      have plive : p.1∈U.erase i := (state.2.2.2.1 p.1).mp (List.mem_map.mpr ⟨p,pm,rfl⟩)
      have no : p.1≠i := (Finset.mem_erase.mp plive).1
      have jAxis : j∈A p.1 := (state.2.2.2.2 p pm).1 ▸ (pe.symm ▸ jt)
      exact (Finset.disjoint_left.mp (disjoint _ _ no)) jAxis ji
    obtain ⟨appendGood,isCube,atAnchor⟩ :=
      attach_paid_cube state.1 (A i) a b fresh aL bL (three i ino)
    let t := newTile (A i) a
    let M := L++[(i,t)]
    have extend (p : V×Tile n) (h : p∈L) : p∈M := List.mem_append.mpr (Or.inl h)
    have newest : (i,t)∈M := List.mem_append.mpr (Or.inr (by simp))
    refine ⟨M,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · simpa only [M,List.map_append,List.map_cons,List.map_nil] using appendGood
      · have hh := state.2.1
        cases L with
        | nil => simp at hh
        | cons p rest =>
          change ((p::rest)++[(i,t)]).head?=some (r,base)
          simpa using hh
      · have seen : i∉L.map Prod.fst := by
          intro h
          exact (Finset.mem_erase.mp ((state.2.2.2.1 i).mp h)).1 rfl
        change (((L++[(i,t)]).map Prod.fst)).Nodup
        rw [List.map_append]
        apply List.nodup_append.mpr
        refine ⟨state.2.2.1,by simp,?_⟩
        intro u ut v vv e
        have ve : v=i := by simpa using vv
        exact seen ((e.trans ve) ▸ ut)
      · intro v
        change v∈(L++[(i,t)]).map Prod.fst ↔ v∈U
        simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
          state.2.2.2.1,Finset.mem_erase]
        constructor
        · rintro (h|e)
          · exact h.2
          · exact e.symm ▸ iu
        · intro h
          by_cases e : v=i
          · exact Or.inr e
          · exact Or.inl ⟨e,h⟩
      · intro p m
        rcases List.mem_append.mp m with past|here
        · exact state.2.2.2.2 p past
        · have e : p=(i,t) := by simpa using here
          subst p
          exact ⟨rfl,by simpa [ino] using isCube⟩
    · intro p h
      rcases List.mem_cons.mp h with front|tail
      · subst p
        exact ⟨t,parent,a,newest,extend _ parMem,ownA,aSlot,atAnchor⟩
      · obtain ⟨t,u,a,oldT,oldU,oldA,oldPick,oldAnchor⟩ := rows p tail
        exact ⟨t,u,a,extend _ oldT,extend _ oldU,oldA,oldPick,oldAnchor⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace (FreeTrace free_labels)
noncomputable section
variable {V Slot : Type} [LinearOrder V]

private lemma separate_labels (A : V→W n)
    (apart : ∀ i j, i≠j → Disjoint (A i) (A j))
    (pos : ∀ i,(A i).Nonempty) {i j : V} (equal : A i=A j) : i=j := by
  by_contra wrong
  obtain ⟨k,ki⟩ := pos i
  exact (Finset.disjoint_left.mp (apart i j wrong)) ki (equal ▸ ki)

theorem equal_label_tile {r : V} {A : V→W n} {base : Tile n} {U : Finset V}
    {L : List (V×Tile n)} (layout : RootedLayout r A base U L) (pos : ∀ i,(A i).Nonempty)
    (i : V) {t u : Tile n} (ht : (i,t)∈L) (hu : (i,u)∈L) : t=u := by
  by_contra different
  have sides := distinct_tile_axes layout.1 t u (tile_entry ht) (tile_entry hu) different
  obtain ⟨k,ki⟩ := pos i
  have ta := (layout.2.2.2.2 (i,t) ht).1
  have ua := (layout.2.2.2.2 (i,u) hu).1
  exact (Finset.disjoint_left.mp sides) (ta.symm ▸ ki) (ua.symm ▸ ki)

private lemma rooted_typed_order {r : V} {A : V→W n} {base : Tile n} {U : Finset V}
    {L : List (V×Tile n)} (layout : RootedLayout r A base U L) (baseRole : baseTile base) :
    typedOrder (L.map Prod.snd) := by
  intro t ht
  obtain ⟨p,hp,ep⟩ := List.mem_map.mp ht
  have result := (layout.2.2.2.2 p hp).2
  by_cases isRoot : p.1=r
  · have eq : p.2=base := by simpa [isRoot] using result
    exact Or.inl ((ep.symm.trans eq).symm ▸ baseRole)
  · have kind : cubeTile p.2 := by simpa [isRoot] using result
    exact Or.inr (ep ▸ kind)

theorem equal_support_transfer {r : V} {A : V→W n} {base : Tile n} {U : Finset V}
    {L M : List (V×Tile n)} (ll : RootedLayout r A base U L) (mm : RootedLayout r A base U M)
    (baseRole : baseTile base) (pos : ∀ i,(A i).Nonempty)
    (apart : ∀ i j, i≠j → Disjoint (A i) (A j))
    (same : useRows (L.map Prod.snd)=useRows (M.map Prod.snd)) (v : V) (t : Tile n)
    (mem : (v,t)∈L) : (v,t)∈M := by
  have role := ll.2.2.2.2 (v,t) mem
  by_cases root : v=r
  · subst v
    have eq : t=base := by simpa using role.2
    subst t
    exact rooted_first_mem mm.2.1
  · have cube : cubeTile t := by simpa [root] using role.2
    have next : t∈M.map Prod.snd :=
      recovered_cube_tiles mm.1 (rooted_typed_order mm baseRole) same t (tile_entry mem) cube
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp next
    have e : A v=A p.1 := role.1.symm.trans (eq ▸ (mm.2.2.2.2 p pm).1)
    have vEq : v=p.1 := separate_labels A apart pos e
    have ep : (v,t)=p := Prod.ext vEq eq.symm
    exact ep.symm ▸ pm

private lemma rooted_head_tiles {r : V} {base : Tile n} {M : List (V×Tile n)}
    (h : M.head?=some (r,base)) : (M.map Prod.snd).head?=some base := by
  cases M with
  | nil => simp at h
  | cons p M =>
    have eq : p=(r,base) := by simpa using h
    simp [eq]

theorem equal_support_yields_pairs {r : V} {A : V→W n} {base : Tile n} (b : W n)
    (baseRole : baseTile base) (bb : b∈base.vertices)
    (pos : ∀ i,(A i).Nonempty) (apart : ∀ i j,i≠j → Disjoint (A i) (A j))
    (owner : Slot→V) (Pick : Slot→Tile n→W n→Prop)
    (pick_unique : ∀ s s' t a,owner s=owner s' → Pick s t a → Pick s' t a → s=s')
    {U : Finset V} {L M : List (V×Tile n)} {P Q : List (V×Slot)}
    (ll : RootedLayout r A base U L) (mm : RootedLayout r A base U M)
    (pl : ReadsLayout owner base b Pick L P) (qm : ReadsLayout owner base b Pick M Q)
    (fp : FreeTrace r owner U P) (fq : FreeTrace r owner U Q)
    (same : useRows (L.map Prod.snd)=useRows (M.map Prod.snd)) : P.toFinset=Q.toFinset := by
  have subset (X Y : List (V×Tile n)) (last first : List (V×Slot))
      (xx : RootedLayout r A base U X) (yy : RootedLayout r A base U Y)
      (pw : ReadsLayout owner base b Pick X last) (qw : ReadsLayout owner base b Pick Y first)
      (lp : FreeTrace r owner U last) (rq : FreeTrace r owner U first)
      (same : useRows (X.map Prod.snd)=useRows (Y.map Prod.snd)) : last.toFinset⊆first.toFinset := by
    intro p inS
    obtain ⟨v,s⟩ := p
    have input : (v,s)∈last := List.mem_toFinset.mp inS
    have live := (free_labels r owner lp v).mp ⟨s,input⟩
    obtain ⟨s',out⟩ := (free_labels r owner rq v).mpr live
    obtain ⟨c,e,a,cX,eX,aE,design,attachment⟩ := pw (v,s) input
    obtain ⟨c',e',a',cY,eY,aE',design',attachment'⟩ := qw (v,s') out
    have cY' : (v,c)∈Y := equal_support_transfer xx yy baseRole pos apart same _ _ cX
    have eY' : (owner s,e)∈Y := equal_support_transfer xx yy baseRole pos apart same _ _ eX
    have childEq := equal_label_tile yy pos v cY' cY
    subst c'
    have fit : confined c.axes c.vertices := tile_confined yy.1 c (tile_entry cY')
    have anchorEq := inherited_unique b c fit attachment attachment'
    subst a'
    have seen : a∈useRows (Y.map Prod.snd) :=
      (useRows_mem _ _).mpr ⟨e,tile_entry eY',own_membership _ _ _ aE⟩
    have ax : base.axes.Nonempty := by
      rw [(yy.2.2.2.2 (r,base) (rooted_first_mem yy.2.1)).1]
      exact pos r
    obtain ⟨t,_,unique⟩ := (complete_ownership yy.1 base
      (rooted_head_tiles yy.2.1) ax b bb a).mp seen
    have firstEq : e=t := unique e ⟨tile_entry eY',aE⟩
    have otherEq : e'=t := unique e' ⟨tile_entry eY,aE'⟩
    have parentEq := firstEq.trans otherEq.symm
    rw [← parentEq] at eY design'
    have labelEq : owner s=owner s' := separate_labels A apart pos
      ((yy.2.2.2.2 (owner s,e) eY').1.symm.trans (yy.2.2.2.2 (owner s',e) eY).1)
    have selEq := pick_unique s s' e a labelEq design design'
    subst s'
    exact List.mem_toFinset.mpr out
  exact Finset.Subset.antisymm (subset L M P Q ll mm pl qm fp fq same)
    (subset M L Q P mm ll qm pl fq fp same.symm)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace (FreeTrace)
noncomputable section
variable {V Slot : Type} [LinearOrder V]

theorem same_rows_same_label_tiles {r : V} {A : V→W n} {base : Tile n} (b : W n)
    (positive : ∀ j,(A j).Nonempty)
    (owner : Slot→V) (Pick : Slot→Tile n→W n→Prop)
    (determined : ∀ s t, tileRole r A base (owner s) t → confined t.axes t.vertices →
      ∀ a a', Pick s t a → Pick s t a' → a=a')
    {Whole : Finset V} {L M : List (V×Tile n)}
    (ll : RootedLayout r A base Whole L) (mm : RootedLayout r A base Whole M)
    {U : Finset V} {P : List (V×Slot)}
    (f : FreeTrace r owner U P) (readL : ReadsLayout owner base b Pick L P)
    (readM : ReadsLayout owner base b Pick M P) (i : V) (live : i∈U)
    (t u : Tile n) (hitL : (i,t)∈L) (hitM : (i,u)∈M) : t=u := by
  induction P generalizing U i t u with
  | nil =>
    have ui : U={r} := f
    have ir : i=r := Finset.mem_singleton.mp (ui ▸ live)
    subst i
    have first : t=base := by simpa using (ll.2.2.2.2 _ hitL).2
    have second : u=base := by simpa using (mm.2.2.2.2 _ hitM).2
    exact first.trans second.symm
  | cons entry P ih =>
    obtain ⟨j,s⟩ := entry
    obtain ⟨ready,ownerLive,rest⟩ := f
    have rl : ReadsLayout owner base b Pick L P := fun p h => readL p (List.mem_cons.mpr (Or.inr h))
    have rm : ReadsLayout owner base b Pick M P := fun p h => readM p (List.mem_cons.mpr (Or.inr h))
    by_cases atTop : i=j
    · subst i
      obtain ⟨c,p,a,cL,pL,ap,aslot,atC⟩ := readL (j,s) (by simp)
      obtain ⟨d,p',a',dM,pM,a'p,a'slot,atD⟩ := readM (j,s) (by simp)
      have joinL := equal_label_tile ll positive j hitL cL
      have joinM := equal_label_tile mm positive j hitM dM
      subst c
      subst d
      have ne : owner s≠j := by
        intro eq
        exact ready.2.2 (List.mem_map.mpr ⟨s,by simp,eq⟩)
      have stays : owner s∈U.erase j := Finset.mem_erase.mpr ⟨ne,ownerLive⟩
      have parentEq := ih rest rl rm (owner s) stays p p' pL pM
      subst p'
      have roleP := ll.2.2.2.2 (owner s,p) pL
      have tileFit := tile_confined ll.1 p (tile_entry pL)
      have aeq := determined s p roleP tileFit a a' aslot a'slot
      subst a'
      have roleT := ll.2.2.2.2 (j,t) hitL
      have roleU := mm.2.2.2.2 (j,u) hitM
      have no : j≠r := ready.2.1
      have cubeT : cubeTile t := by simpa [no] using roleT.2
      have cubeU : cubeTile u := by simpa [no] using roleU.2
      calc
        t = newTile t.axes a := cube_is_its_anchor_tile t cubeT atC.1
        _ = newTile u.axes a := congrArg (fun T => newTile T a) (roleT.1.trans roleU.1.symm)
        _ = u := (cube_is_its_anchor_tile u cubeU atD.1).symm
    · have stays : i∈U.erase j := Finset.mem_erase.mpr ⟨atTop,live⟩
      exact ih rest rl rm i stays t u hitL hitM

theorem same_parent_rows_same_support {r : V} {A : V→W n} {base : Tile n} (b : W n)
    (positive : ∀ j,(A j).Nonempty)
    (owner : Slot→V) (Pick : Slot→Tile n→W n→Prop)
    (determined : ∀ s t, tileRole r A base (owner s) t → confined t.axes t.vertices →
      ∀ a a', Pick s t a → Pick s t a' → a=a')
    {U : Finset V} {L M : List (V×Tile n)}
    (ll : RootedLayout r A base U L) (mm : RootedLayout r A base U M)
    {P : List (V×Slot)} (f : FreeTrace r owner U P)
    (readL : ReadsLayout owner base b Pick L P) (readM : ReadsLayout owner base b Pick M P) :
    useRows (L.map Prod.snd)=useRows (M.map Prod.snd) := by
  have forward (L M : List (V×Tile n))
      (ll : RootedLayout r A base U L) (mm : RootedLayout r A base U M)
      (readL : ReadsLayout owner base b Pick L P) (readM : ReadsLayout owner base b Pick M P) :
      useRows (L.map Prod.snd)⊆useRows (M.map Prod.snd) := by
    intro x hx
    obtain ⟨t,tIn,xT⟩ := (useRows_mem _ _).mp hx
    obtain ⟨p,pL,pEq⟩ := List.mem_map.mp tIn
    have pair : (p.1,t)∈L := (show p=(p.1,t) from Prod.ext rfl pEq) ▸ pL
    have on : p.1∈U := (ll.2.2.2.1 p.1).mp (List.mem_map.mpr ⟨p,pL,rfl⟩)
    obtain ⟨u,uIn⟩ := label_entry mm on
    have eq := same_rows_same_label_tiles b positive owner Pick determined ll mm f readL readM p.1 on
      t u pair uIn
    exact (useRows_mem _ _).mpr ⟨u,tile_entry uIn,eq ▸ xT⟩
  exact Finset.Subset.antisymm (forward L M ll mm readL readM) (forward M L mm ll readM readL)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.WordCard

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace
noncomputable section

abbrev Slot (q : Nat) := Fin 11 ⊕ (Fin q × Fin 7)

abbrev Code (r : Nat) := (Fin r → Slot (r+1)) × Fin 11

def owns (q : Nat) : Slot q → Fin (q+1)
  | .inl _ => 0
  | .inr (v,_) => v.succ

def traceWord (r : Nat) (code : Code r) : List (Slot (r+1)) :=
  List.ofFn code.1 ++ [Sum.inl code.2]

theorem trace_word_injective (r : Nat) : Function.Injective (traceWord r) := by
  intro a b eq
  change List.ofFn a.1 ++ [Sum.inl a.2] = List.ofFn b.1 ++ [Sum.inl b.2] at eq
  have lens : ([Sum.inl a.2] : List (Slot (r+1))).length =
      ([Sum.inl b.2] : List (Slot (r+1))).length := rfl
  obtain ⟨heads, tails⟩ := List.append_inj' eq lens
  apply Prod.ext
  · exact List.ofFn_injective heads
  · simpa using tails

private lemma valid_trace_word (r : Nat) (code : Code r) :
    ∃ pairs, Trace (0 : Fin (r+2)) (owns (r+1)) (traceWord r code) Finset.univ pairs := by
  have root : (0 : Fin (r+2))∈Finset.univ := Finset.mem_univ _
  have size : (traceWord r code).length+1=(Finset.univ : Finset (Fin (r+2))).card := by
    simp [traceWord]
  have own : ∀ s∈traceWord r code,owns (r+1) s∈Finset.univ := fun _ _ => Finset.mem_univ _
  exact trace_exists _ _ _ _ root size own (Or.inr ⟨List.ofFn code.1,Sum.inl code.2,rfl,rfl⟩)

def tracePairs (r : Nat) (code : Code r) : List (Fin (r+2) × Slot (r+1)) :=
  Classical.choose (valid_trace_word r code)

theorem trace_pairs_spec (r : Nat) (code : Code r) :
    Trace (0 : Fin (r+2)) (owns (r+1)) (traceWord r code) Finset.univ (tracePairs r code) :=
  Classical.choose_spec (valid_trace_word r code)

def payload (r : Nat) (code : Code r) : Finset (Fin (r+2) × Slot (r+1)) :=
  (tracePairs r code).toFinset

theorem payload_injective (r : Nat) : Function.Injective (payload r) := by
  intro a b eq
  apply trace_word_injective r
  exact exact_slots_from_set _ _ _ _ _ _ _
    (trace_pairs_spec r a) (trace_pairs_spec r b) eq

theorem code_card (r : Nat) : Fintype.card (Code r) = 11*(11+7*(r+1))^r := by
  unfold Code
  rw [Fintype.card_prod,Fintype.card_fun]
  have slot : Fintype.card (Slot (r+1))=11+(r+1)*7 := by
    unfold Slot
    simp [Fintype.card_sum,Fintype.card_prod]
  rw [slot]
  simp only [Fintype.card_fin, Nat.mul_comm 7 (r+1), Nat.mul_comm 11]

end
end PEqualNP.Outside.L_meta_57339_aux.WordCard

namespace PEqualNP.Outside.L_meta_57339_aux.WordCard

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace
noncomputable section

theorem every_origin_word (r : Nat) (S : List (Slot (r+1)))
    (len : S.length=r+1) (last : endsAt (0 : Fin (r+2)) (owns (r+1)) S) :
    ∃ c : Code r, traceWord r c=S := by
  rcases last with no|⟨T,s,form,owner⟩
  · rw [no] at len
    simp at len
  · have header : T.length=r := by
      rw [form,List.length_append] at len
      simp only [List.length_cons,List.length_nil,Nat.zero_add] at len
      omega
    cases s with
    | inl k =>
      let f : Fin r→Slot (r+1) := fun i => T.get (Fin.cast header.symm i)
      refine ⟨(f,k),?_⟩
      change List.ofFn f++[Sum.inl k]=S
      have head : List.ofFn f=T := by
        rw [← List.ofFn_congr header T.get,List.ofFn_get]
      rw [head,form]
    | inr p =>
      obtain ⟨i,k⟩ := p
      exact (Fin.succ_ne_zero i owner).elim

theorem canonical_code_of_free (r : Nat) (P : List (Fin (r+2) × Slot (r+1)))
    (free : FreeTrace 0 (owns (r+1)) Finset.univ P) :
    ∃ c : Code r, payload r c=P.toFinset := by
  obtain ⟨S,Q,tr,sets⟩ := canonicalize_free (0 : Fin (r+2)) (owns (r+1)) Finset.univ P free
  have qt : FreeTrace 0 (owns (r+1)) Finset.univ Q :=
    trace_is_free _ _ _ _ _ tr (fun _ _ => Finset.mem_univ _)
  have size := free_size _ _ qt
  have reads : Q.map Prod.snd=S := trace_reads_code _ _ _ _ _ tr
  have wordSize : S.length=r+1 := by
    have h := congrArg List.length reads
    rw [List.length_map] at h
    simp only [Finset.card_univ,Fintype.card_fin] at size
    omega
  have last := free_ending _ _ qt
  rw [reads] at last
  obtain ⟨c,m⟩ := every_origin_word r S wordSize last
  have exactTrace : Trace (0 : Fin (r+2)) (owns (r+1)) (traceWord r c) Finset.univ Q := m.symm ▸ tr
  have eq := trace_unique _ _ _ _ _ _ (trace_pairs_spec r c) exactTrace
  refine ⟨c,?_⟩
  exact (congrArg List.toFinset eq).trans sets

theorem code_free (r : Nat) (c : Code r) :
    FreeTrace 0 (owns (r+1)) Finset.univ (tracePairs r c) :=
  trace_is_free _ _ _ _ _ (trace_pairs_spec r c) (fun _ _ => Finset.mem_univ _)

end
end PEqualNP.Outside.L_meta_57339_aux.WordCard

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.WordCard (Slot owns)
noncomputable section

structure Selector (q : Nat) (A : Fin (q+1)→W n) (base : Tile n) (b : W n) where
  basePoint : Fin 11 ≃ ↥base.vertices
  cubePattern : ∀ i : Fin q, Fin 7 ≃ ↥(localSlots b (A i.succ))

def mkSelector (q : Nat) (A : Fin (q+1)→W n) (base : Tile n) (b : W n)
    (eleven : base.vertices.card=11) (three : ∀ i : Fin q,(A i.succ).card=3) :
    Selector q A base b :=
  ⟨(Finset.equivFinOfCardEq eleven).symm,
   fun i => (Finset.equivFinOfCardEq (local_slots_card b (A i.succ) (three i))).symm⟩

def selectedVertex {q : Nat} {A : Fin (q+1)→W n} {base : Tile n} {b : W n}
    (sc : Selector q A base b) : Slot q → Tile n → W n → Prop
  | .inl k, _, a => a=(sc.basePoint k).1
  | .inr (i,k), t, a => a∈t.vertices ∧ a∩A i.succ=(sc.cubePattern i k).1

theorem selected_owns_exists {q : Nat} {A : Fin (q+1)→W n} {base : Tile n} {b : W n}
    (sc : Selector q A base b) (rootAxis : base.axes=A 0)
    (baseFour : base.axes.card=4) (three : ∀ i : Fin q, (A i.succ).card=3)
    (s : Slot q) (t : Tile n) (role : tileRole 0 A base (owns q s) t) :
    ∃ a, a∈ownsRows base b t ∧ selectedVertex sc s t a := by
  cases s with
  | inl k =>
    have eq : t=base := by simpa [tileRole,owns] using role.2
    subst t
    exact ⟨(sc.basePoint k).1,by simpa [ownsRows] using (sc.basePoint k).2,rfl⟩
  | inr ik =>
    obtain ⟨i,k⟩ := ik
    have axes : t.axes=A i.succ := role.1
    have cube : cubeTile t := by simpa [owns,Fin.succ_ne_zero] using role.2
    have notBase : t≠base := by
      intro e
      subst t
      have h := three i
      rw [← axes] at h
      omega
    have conf : confined t.axes t.vertices := by
      obtain ⟨_,a,e⟩ := cube
      intro x hx y hy j off
      have hx' : x∈PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic.subcube t.axes a := e ▸ hx
      have hy' : y∈PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic.subcube t.axes a := e ▸ hy
      exact ((cube_agree t.axes a x).mp hx' j off).trans
        (((cube_agree t.axes a y).mp hy' j off).symm)
    have p : (sc.cubePattern i k).1∈localSlots b t.axes := by
      rw [axes]
      exact (sc.cubePattern i k).2
    obtain ⟨a,⟨ownership,proj⟩,_⟩ := cube_local_slot t conf cube base notBase b _ p
    exact ⟨a,ownership,own_membership _ _ _ ownership,by simpa only [axes] using proj⟩

theorem same_selected_vertex {q : Nat} {A : Fin (q+1)→W n} {base : Tile n} {b : W n}
    (sc : Selector q A base b) (s : Slot q) (t : Tile n) (tf : confined t.axes t.vertices)
    (role : tileRole 0 A base (owns q s) t) {a a' : W n}
    (aS : selectedVertex sc s t a) (a'S : selectedVertex sc s t a') : a=a' := by
  cases s with
  | inl k =>
    exact aS.trans a'S.symm
  | inr ik =>
    obtain ⟨i,k⟩ := ik
    have axes : t.axes=A i.succ := role.1
    exact tile_slot_unique t tf (sc.cubePattern i k).1 aS.1 a'S.1
      (by simpa only [axes] using aS.2) (by simpa only [axes] using a'S.2)

theorem selected_unique_slot {q : Nat} {A : Fin (q+1)→W n} {base : Tile n} {b : W n}
    (sc : Selector q A base b) (s s' : Slot q) (t : Tile n) {a : W n}
    (ownerEq : owns q s=owns q s') (here : selectedVertex sc s t a) (there : selectedVertex sc s' t a) :
    s=s' := by
  cases s with
  | inl k =>
    cases s' with
    | inl l =>
      have p : (sc.basePoint k).1=(sc.basePoint l).1 := here.symm.trans there
      exact congrArg Sum.inl (sc.basePoint.injective (Subtype.ext p))
    | inr uv =>
      obtain ⟨i,l⟩ := uv
      exact (Fin.succ_ne_zero i ownerEq.symm).elim
  | inr uv =>
    obtain ⟨i,k⟩ := uv
    cases s' with
    | inl l => exact (Fin.succ_ne_zero i ownerEq).elim
    | inr vw =>
      obtain ⟨j,l⟩ := vw
      have eq : i=j := Fin.succ_injective _ ownerEq
      subst j
      have p : (sc.cubePattern i k).1=(sc.cubePattern i l).1 := here.2.symm.trans there.2
      have e : k=l := (sc.cubePattern i).injective (Subtype.ext p)
      subst l
      rfl

theorem selected_slot_of_owned {q : Nat} {A : Fin (q+1)→W n} {base : Tile n} {b : W n}
    (sc : Selector q A base b) (baseFour : base.axes.card=4)
    (v : Fin (q+1)) (t : Tile n) (role : tileRole 0 A base v t)
    {a : W n} (owned : a∈ownsRows base b t) :
    ∃ s : Slot q, owns q s=v ∧ selectedVertex sc s t a := by
  revert role
  refine Fin.cases ?_ (fun i => ?_) v
  · intro rt
    have e : t=base := by simpa using rt.2
    subst t
    have hit : a∈base.vertices := own_membership _ _ _ owned
    obtain ⟨k,hk⟩ := sc.basePoint.surjective ⟨a,hit⟩
    exact ⟨Sum.inl k,rfl,(congrArg Subtype.val hk).symm⟩
  · intro rt
    have c : cubeTile t := by simpa [Fin.succ_ne_zero] using rt.2
    have xT : a∈t.vertices := own_membership _ _ _ owned
    have notRoot : t≠base := by
      intro e
      subst t
      have c3 := c.1
      omega
    have ex : a∩A i.succ∈localSlots b (A i.succ) := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      intro eq
      have hin : inherited b t a := (inherited_projection b t).mpr
        ⟨xT,by simpa only [rt.1] using eq⟩
      have no : ¬inherited b t a := by
        rw [ownsRows,if_neg notRoot] at owned
        exact (Finset.mem_filter.mp owned).2
      exact no hin
    obtain ⟨k,hk⟩ := (sc.cubePattern i).surjective ⟨a∩A i.succ,ex⟩
    exact ⟨Sum.inr (i,k),rfl,xT,(congrArg Subtype.val hk).symm⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.SlotTrace (FreeTrace Ready)
noncomputable section
variable {V Slot : Type} [LinearOrder V]

private lemma expose_last_tile {T : List (Tile n)} (o : Order T) (L : List (Tile n)) (x : Tile n)
    (e : T=L++[x]) (nonempty : L≠[]) :
    Order L ∧ confined x.axes x.vertices ∧ Disjoint (useAxes L) x.axes ∧ meets (useRows L) x.vertices := by
  cases o with
  | one t fit =>
    have z : L.length=0 := by
      have lengths := congrArg List.length e
      simp only [List.length_cons,List.length_nil,List.length_append] at lengths
      omega
    exact (nonempty (List.eq_nil_of_length_eq_zero z)).elim
  | more K t prior felt fresh join =>
    obtain ⟨sides,bottom⟩ := List.append_inj' e (show ([t] : List (Tile n)).length=[x].length from rfl)
    have et : t=x := by simpa using bottom
    subst K
    subst t
    exact ⟨prior,felt,fresh,join⟩

private lemma encode_head_tiles {r : V} {base : Tile n} {L : List (V×Tile n)}
    (h : L.head?=some (r,base)) : (L.map Prod.snd).head?=some base := by
  cases L with
  | nil => simp at h
  | cons p M =>
    have eq : p=(r,base) := by simpa using h
    simp [eq]

theorem encode_parent_rows (r : V) (A : V→W n) (base : Tile n) (b : W n)
    (baseAxes : base.axes.Nonempty) (bb : b∈base.vertices)
    (owner : Slot→V) (Pick : Slot→Tile n→W n→Prop)
    (code : ∀ i t a, tileRole r A base i t → a∈ownsRows base b t →
      ∃ s, owner s=i ∧ Pick s t a)
    (L : List (V×Tile n)) (U : Finset V) (layout : RootedLayout r A base U L) :
    ∃ P, FreeTrace r owner U P ∧ ReadsLayout owner base b Pick L P := by
  revert U
  refine List.reverseRecOn L ?_ ?_
  · intro U f
    have impossible := f.2.1
    simp at impossible
  · intro L elem ih U state
    obtain ⟨i,t⟩ := elem
    by_cases emp : L=[]
    · subst L
      have bEq : (i,t)=(r,base) := by simpa using state.2.1
      have ui : U={r} := by
        apply Finset.ext
        intro v
        rw [← state.2.2.2.1 v]
        simp [bEq]
      exact ⟨[],ui,by simp [ReadsLayout]⟩
    · have head : L.head?=some (r,base) := by
        cases L with
        | nil => exact (emp rfl).elim
        | cons h T => simpa using state.2.1
      have all := state.1
      have physical : List.map Prod.snd (L++[(i,t)])=(L.map Prod.snd)++[t] := by simp
      have good := expose_last_tile all _ t physical (by simpa using emp)
      have previous : (L.map Prod.fst).Nodup ∧ i∉L.map Prod.fst := by
        have both := state.2.2.1
        rw [List.map_append] at both
        obtain ⟨no,_,cross⟩ := List.nodup_append.mp both
        exact ⟨no,fun hit => cross i hit i (by simp) rfl⟩
      have joined (v : V) : v∈(L++[(i,t)]).map Prod.fst ↔ v∈L.map Prod.fst ∨ v=i := by simp
      have ii : i∈U := (state.2.2.2.1 i).mp ((joined i).mpr (Or.inr rfl))
      have old_eq (v : V) : v∈L.map Prod.fst ↔ v∈U.erase i := by
        constructor
        · intro hit
          have ne : v≠i := fun eq => previous.2 (eq ▸ hit)
          exact Finset.mem_erase.mpr ⟨ne,(state.2.2.2.1 v).mp ((joined v).mpr (Or.inl hit))⟩
        · intro hit
          have h := Finset.mem_erase.mp hit
          exact ((joined v).mp ((state.2.2.2.1 v).mpr h.2)).resolve_right h.1
      have later : RootedLayout r A base (U.erase i) L :=
        ⟨good.1,head,previous.1,old_eq,fun p h => state.2.2.2.2 p (List.mem_append.mpr (Or.inl h))⟩
      have rootPrev : (r,base)∈L := rooted_first_mem head
      have rootEarlier : r∈L.map Prod.fst := List.mem_map.mpr ⟨(r,base),rootPrev,rfl⟩
      have ino : i≠r := fun eq => previous.2 (eq.symm ▸ rootEarlier)
      have bL : b∈useRows (L.map Prod.snd) := (useRows_mem _ _).mpr ⟨base,tile_entry rootPrev,bb⟩
      obtain ⟨a,aL,aT⟩ := good.2.2.2
      have anchor := (inherited_iff_previous good.1 t good.2.1 good.2.2.1
        good.2.2.2 b bL aT).mpr aL
      obtain ⟨par,⟨parL,ownA⟩,_⟩ :=
        (complete_ownership good.1 base (encode_head_tiles head) baseAxes b bb a).mp aL
      obtain ⟨parent,pL,pEq⟩ := List.mem_map.mp parL
      have ep : parent=(parent.1,par) := Prod.ext rfl pEq
      have parentMem : (parent.1,par)∈L := ep ▸ pL
      have pRole : tileRole r A base parent.1 par := later.2.2.2.2 _ parentMem
      obtain ⟨s,sOwn,sPick⟩ := code parent.1 par a pRole ownA
      have ownerIn : owner s∈U.erase i :=
        (old_eq _).mp (sOwn.symm ▸ List.mem_map.mpr ⟨(parent.1,par),parentMem,rfl⟩)
      have sParent : (owner s,par)∈L := sOwn.symm ▸ parentMem
      obtain ⟨Q,tail,reads⟩ := ih (U.erase i) later
      have unused : i∉(((i,s)::Q).map Prod.snd).map owner := by
        intro h
        obtain ⟨j,jm,oj⟩ := List.mem_map.mp h
        obtain ⟨p,pm,jp⟩ := List.mem_map.mp jm
        have projected : owner p.2=i := jp.symm ▸ oj
        rcases List.mem_cons.mp pm with now|past
        · have owns : owner s=i := by simpa [now] using projected
          exact (Finset.mem_erase.mp ownerIn).1 owns
        · obtain ⟨r',o,w,oldR,oldO,_,_,_⟩ := reads p past
          have label : owner p.2∈L.map Prod.fst := List.mem_map.mpr ⟨(owner p.2,o),oldO,rfl⟩
          exact previous.2 (projected ▸ label)
      refine ⟨(i,s)::Q,⟨⟨ii,ino,unused⟩,Finset.mem_of_mem_erase ownerIn,tail⟩,?_⟩
      intro p h
      rcases List.mem_cons.mp h with this|past
      · subst p
        exact ⟨t,par,a,by simp,List.mem_append.mpr (Or.inl sParent),ownA,sPick,anchor⟩
      · obtain ⟨u,v,a,ul,vl,x,y,z⟩ := reads p past
        exact ⟨u,v,a,List.mem_append.mpr (Or.inl ul),List.mem_append.mpr (Or.inl vl),x,y,z⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.WordCard
noncomputable section

structure FamilyData (q n : Nat) where
  axes : Fin (q+1)→W n
  root : Tile n
  anchor : W n
  baseRole : baseTile root
  rootFit : confined root.axes root.vertices
  rootAxis : root.axes=axes 0
  anchorMem : anchor∈root.vertices
  three : ∀ i : Fin q,(axes i.succ).card=3
  apart : ∀ i j,i≠j → Disjoint (axes i) (axes j)

theorem family_pos (D : FamilyData q n) (i : Fin (q+1)) : (D.axes i).Nonempty := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [← D.rootAxis]
    exact Finset.card_pos.mp (by rw [D.baseRole.1]; decide)
  · apply Finset.card_pos.mp
    rw [D.three]
    decide

theorem family_three (D : FamilyData q n) (i : Fin (q+1)) (ne : i≠0) :
    (D.axes i).card=3 := by
  revert ne
  refine Fin.cases ?_ (fun j => ?_) i
  · intro impossible
    exact (impossible rfl).elim
  · intro _
    exact D.three j

def family (D : FamilyData q n) : Finset (Rows n) :=
  Finset.univ.filter (fun S => ∃ L, RootedLayout 0 D.axes D.root Finset.univ L ∧
    useRows (L.map Prod.snd)=S)

def familySelector (D : FamilyData q n) : Selector q D.axes D.root D.anchor :=
  mkSelector q D.axes D.root D.anchor D.baseRole.2.1 D.three

private theorem real_layout_exists (r : Nat) (D : FamilyData (r+1) n) (c : Code r) :
    ∃ L, RootedLayout 0 D.axes D.root Finset.univ L ∧
      ReadsLayout (owns (r+1)) D.root D.anchor (selectedVertex (familySelector D)) L
        (tracePairs r c) :=
  decode_parent_rows 0 D.axes D.root D.anchor D.rootFit D.rootAxis D.anchorMem
    (family_three D) D.apart (owns (r+1)) (selectedVertex (familySelector D))
    (selected_owns_exists (familySelector D) D.rootAxis D.baseRole.1 D.three)
    Finset.univ (tracePairs r c) (code_free r c)

def realize_layout (r : Nat) (D : FamilyData (r+1) n) (c : Code r) : List (Fin (r+2)×Tile n) :=
  Classical.choose (real_layout_exists r D c)

theorem realize_layout_spec (r : Nat) (D : FamilyData (r+1) n) (c : Code r) :
    RootedLayout 0 D.axes D.root Finset.univ (realize_layout r D c) ∧
    ReadsLayout (owns (r+1)) D.root D.anchor (selectedVertex (familySelector D))
      (realize_layout r D c) (tracePairs r c) :=
  Classical.choose_spec (real_layout_exists r D c)

def realize_family (r : Nat) (D : FamilyData (r+1) n) (c : Code r) : Rows n :=
  useRows ((realize_layout r D c).map Prod.snd)

theorem realize_family_injective (r : Nat) (D : FamilyData (r+1) n) :
    Function.Injective (realize_family r D) := by
  intro a b eq
  have la := realize_layout_spec r D a
  have lb := realize_layout_spec r D b
  apply payload_injective r
  have exactRows := equal_support_yields_pairs D.anchor D.baseRole D.anchorMem (family_pos D) D.apart
    (owns (r+1)) (selectedVertex (familySelector D))
    (fun s t k x he u v => selected_unique_slot (familySelector D) s t k he u v)
    la.1 lb.1 la.2 lb.2 (code_free r a) (code_free r b) eq
  apply Finset.ext
  intro p
  unfold payload
  have hits := Iff.of_eq (congrArg (fun R : Finset (Fin (r+2)×Slot (r+1)) => p∈R) exactRows)
  simpa only [List.mem_toFinset] using hits

theorem realize_family_image (r : Nat) (D : FamilyData (r+1) n) :
    Finset.univ.image (realize_family r D)=family D := by
  classical
  apply Finset.ext
  intro S
  constructor
  · intro h
    obtain ⟨c,_,eq⟩ := Finset.mem_image.mp h
    have h := realize_layout_spec r D c
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,realize_layout r D c,h.1,eq⟩
  · intro h
    obtain ⟨L,layout,rows⟩ := (Finset.mem_filter.mp h).2
    let pick := selectedVertex (familySelector D)
    have slot_enumerator (i : Fin (r+2)) (t : Tile n) (a : W n)
        (role : tileRole 0 D.axes D.root i t) (own : a∈ownsRows D.root D.anchor t) :
        ∃ s, owns (r+1) s=i ∧ pick s t a :=
      selected_slot_of_owned (familySelector D) D.baseRole.1 i t role own
    have pos : D.root.axes.Nonempty := Finset.card_pos.mp (by rw [D.baseRole.1]; decide)
    obtain ⟨P,free,read⟩ := encode_parent_rows 0 D.axes D.root D.anchor pos D.anchorMem
      (owns (r+1)) pick slot_enumerator L Finset.univ layout
    obtain ⟨c,encoded⟩ := canonical_code_of_free r P free
    have finds : ReadsLayout (owns (r+1)) D.root D.anchor pick L (tracePairs r c) := by
      intro p x
      apply read p
      exact List.mem_toFinset.mp (encoded ▸ (List.mem_toFinset.mpr x : p∈payload r c))
    have actual := realize_layout_spec r D c
    have determine (s : Slot (r+1)) (t : Tile n)
        (role : tileRole 0 D.axes D.root (owns (r+1) s) t) (fit : confined t.axes t.vertices)
        (a b : W n) (x : pick s t a) (y : pick s t b) : a=b :=
      same_selected_vertex (familySelector D) s t fit role x y
    have eq := same_parent_rows_same_support D.anchor (family_pos D) (owns (r+1)) pick determine
      actual.1 layout (code_free r c) actual.2 finds
    exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,eq.trans rows⟩

theorem family_count_succ (r : Nat) (D : FamilyData (r+1) n) :
    (family D).card=11*(11+7*(r+1))^r := by
  rw [← realize_family_image r D,Finset.card_image_of_injective _ (realize_family_injective r D),
    Finset.card_univ,code_card]

theorem family_zero_single (D : FamilyData 0 n) : family D={D.root.vertices} := by
  apply Finset.ext
  intro S
  constructor
  · intro h
    obtain ⟨L,layout,eq⟩ := (Finset.mem_filter.mp h).2
    have same : useRows (L.map Prod.snd)=D.root.vertices := by
      apply Finset.ext
      intro x
      constructor
      · intro hit
        obtain ⟨t,tL,xt⟩ := (useRows_mem _ _).mp hit
        obtain ⟨v,vL,set⟩ := List.mem_map.mp tL
        have zero : v.1=0 := by
          apply Fin.ext
          have h := v.1.isLt
          change v.1.val < 1 at h
          change v.1.val=0
          omega
        have rt : v.2=D.root := by simpa [zero] using (layout.2.2.2.2 v vL).2
        exact (set.symm.trans rt) ▸ xt
      · intro hit
        exact (useRows_mem _ _).mpr ⟨D.root,tile_entry (rooted_first_mem layout.2.1),hit⟩
    exact Finset.mem_singleton.mpr (eq.symm.trans same)
  · intro h
    have eq : S=D.root.vertices := Finset.mem_singleton.mp h
    subst S
    let L : List (Fin 1×Tile n) := [(0,D.root)]
    have build : RootedLayout 0 D.axes D.root Finset.univ L := by
      refine ⟨Order.one D.root D.rootFit,rfl,by simp [L],?_,?_⟩
      · intro v
        have zero : v=0 := by
          apply Fin.ext
          have h := v.isLt
          change v.val < 1 at h
          change v.val=0
          omega
        simp [L,zero]
      · intro p pm
        have e : p=((0:Fin 1),D.root) := by simpa [L] using pm
        subst p
        exact ⟨D.rootAxis,by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,L,build,?_⟩
    simp [L,useRows]

theorem family_count_zero (D : FamilyData 0 n) : (family D).card=1 := by
  rw [family_zero_single]
  simp

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

private theorem axis_mask_count {q n : Nat} {A : Fin (q+1)→W n} {base : Tile n}
    {L : List (Fin (q+1)×Tile n)} (lay : RootedLayout 0 A base Finset.univ L)
    (k : Nat) (mark : Fin (q+1)→Bool)
    (locally : ∀ p∈L, (p.2.axes.card==k)=mark p.1) :
    countAxis k (L.map Prod.snd)=(Finset.univ.filter (fun i => mark i)).card := by
  classical
  have eq : countAxis k (L.map Prod.snd)=((L.map Prod.fst).filter mark).length := by
    unfold countAxis
    rw [List.map_map,List.filter_map,List.length_map,List.filter_map,List.length_map]
    apply congrArg List.length
    exact List.filter_congr locally
  have names : (L.map Prod.fst).toFinset=(Finset.univ : Finset (Fin (q+1))) := by
    apply Finset.ext
    intro i
    exact List.mem_toFinset.trans (lay.2.2.2.1 i)
  rw [eq,← List.toFinset_card_of_nodup (lay.2.2.1.filter mark),List.toFinset_filter,names]

theorem root_layout_counts (q : Nat) (D : FamilyData q n) {L : List (Fin (q+1)×Tile n)}
    (lay : RootedLayout 0 D.axes D.root Finset.univ L) :
    countAxis 4 (L.map Prod.snd)=1 ∧ countAxis 3 (L.map Prod.snd)=q := by
  classical
  have layout_axes (p : Fin (q+1)×Tile n) (inL : p∈L) :
      (p.1=0 → p.2.axes.card=4) ∧ (p.1≠0 → p.2.axes.card=3) := by
    have role := lay.2.2.2.2 p inL
    constructor
    · intro zero
      have e : p.2=D.root := by simpa [zero] using role.2
      rw [e]
      exact D.baseRole.1
    · intro no
      have c : cubeTile p.2 := by simpa [no] using role.2
      exact c.1
  have first : countAxis 4 (L.map Prod.snd) =
      (Finset.univ.filter (fun i : Fin (q+1) => decide (i=0))).card := by
    apply axis_mask_count lay
    intro p hp
    by_cases h : p.1=0
    · simp [h,(layout_axes p hp).1 h]
    · simp [h,(layout_axes p hp).2 h]
  have other : countAxis 3 (L.map Prod.snd) =
      (Finset.univ.filter (fun i : Fin (q+1) => decide (i≠0))).card := by
    apply axis_mask_count lay
    intro p hp
    by_cases h : p.1=0
    · simp [h,(layout_axes p hp).1 h]
    · simp [h,(layout_axes p hp).2 h]
  have one : (Finset.univ.filter (fun i : Fin (q+1) => decide (i=0))) = {0} := by
    apply Finset.ext
    intro i
    simp
  have nonzero : (Finset.univ.filter (fun i : Fin (q+1) => decide (i≠0))) =
      (Finset.univ : Finset (Fin (q+1))).erase 0 := by
    apply Finset.ext
    intro i
    simp
  rw [one,Finset.card_singleton] at first
  rw [nonzero,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at other
  exact ⟨first,by simpa using other⟩

theorem rooted_axis_cover {q : Nat} (D : FamilyData q n) {L : List (Fin (q+1)×Tile n)}
    (state : RootedLayout 0 D.axes D.root Finset.univ L) (full : ∀ k,∃ i,k∈D.axes i) :
    useAxes (L.map Prod.snd)=Finset.univ := by
  apply Finset.ext
  intro k
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    obtain ⟨i,ki⟩ := full k
    obtain ⟨t,tL⟩ := label_entry state (Finset.mem_univ i)
    exact (useAxes_mem _ _).mpr ⟨t,tile_entry tL,(state.2.2.2.2 (i,t) tL).1.symm ▸ ki⟩

theorem family_is_assembly {q : Nat} (D : FamilyData q n) (full : ∀ k,∃ i,k∈D.axes i)
    (S : Rows n) (present : S∈family D) : Assembly q S := by
  have h := (Finset.mem_filter.mp present).2
  obtain ⟨L,state,set⟩ := h
  obtain ⟨four,three⟩ := root_layout_counts q D state
  have typed : typedOrder (L.map Prod.snd) := rooted_typed_order state D.baseRole
  exact ⟨L.map Prod.snd,state.1,set,rooted_axis_cover D state full,typed,four,three⟩

structure Presentation (q : Nat) (S : Rows n) where
  graph : List (Tile n)
  proofOrder : Order graph
  returns : useRows graph=S
  axisCover : useAxes graph=Finset.univ
  kinds : typedOrder graph
  oneBase : countAxis 4 graph=1
  cubeCount : countAxis 3 graph=q
  base : Tile n
  first : graph.head?=some base
  baseKind : baseTile base
  onlyBase : ∀ t∈graph,baseTile t → t=base

private theorem count_axis_perm {L M : List (Tile n)} (p : L.Perm M) (k : Nat) :
    countAxis k L=countAxis k M := by
  unfold countAxis
  exact ((p.map Tile.axes).filter (fun A => A.card==k)).length_eq

theorem present_from_assembly (q : Nat) (S : Rows n) (h : Assembly q S) :
    Nonempty (Presentation q S) := by
  obtain ⟨L,ord,rows,axes,types,one,three⟩ := h
  obtain ⟨base,baseL,btype,uniq⟩ := exactly_one_base types one
  obtain ⟨Y,yo,perm,first⟩ := reroot ord base baseL
  have memTransfer : ∀ t∈Y,t∈L := fun t member => perm.mem_iff.mp member
  exact ⟨⟨Y,yo,(useRows_perm perm).trans rows,(useAxes_perm perm).trans axes,
    fun t hit => types t (memTransfer t hit),(count_axis_perm perm 4).trans one,
    (count_axis_perm perm 3).trans three,base,first,btype,
    fun t hit b => uniq t (memTransfer t hit) b⟩⟩

theorem presentation_base_mem {q : Nat} {S : Rows n} (P : Presentation q S) :
    P.base∈P.graph := by
  have first := P.first
  generalize eq : P.graph=G at first ⊢
  cases G with
  | nil => simp at first
  | cons t G =>
    have a : t=P.base := by simpa using first
    simp [a]

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

abbrev ExactPattern := {A : Rows 4 // A.card=11 ∧ ∀ i : Fin 4,(pairLows A i).card=4}
abbrev OutsideBits (D : W n) := {o : W n // Disjoint o D}

def placedBase (D : W n) (e : Fin 4≃Crop D) (o : OutsideBits D) (A : ExactPattern) : Tile n :=
  ⟨D,A.val.image (extendPoint D e o.val)⟩

theorem placed_base_confined (D : W n) (e : Fin 4≃Crop D) (o : OutsideBits D) (A : ExactPattern) :
    confined (placedBase D e o A).axes (placedBase D e o A).vertices := by
  intro x hx y hy j out
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  exact (extended_out D e o.val u j out).trans (extended_out D e o.val v j out).symm

theorem projected_extended (D : W n) (e : Fin 4≃Crop D) (o : W n) (x : W 4) :
    project D e (extendPoint D e o x)=x := by
  apply Finset.ext
  intro i
  exact (projected_mem D e _ i).trans (extended_mem D e o x i)

theorem placed_crops (D : W n) (e : Fin 4≃Crop D) (o : OutsideBits D) (A : ExactPattern) :
    (placedBase D e o A).vertices.image (project D e)=A.val := by
  change (A.val.image (extendPoint D e o.val)).image (project D e)=A.val
  rw [Finset.image_image]
  have combine : (project D e ∘ extendPoint D e o.val : W 4→W 4)=id :=
    funext (projected_extended D e o.val)
  rw [combine,Finset.image_id]

theorem placed_base_exact (D : W n) (e : Fin 4≃Crop D) (four : D.card=4)
    (o : OutsideBits D) (A : ExactPattern) : baseTile (placedBase D e o A) := by
  have inject : Function.Injective (extendPoint D e o.val) := by
    intro x y h
    exact (projected_extended D e o.val x).symm.trans
      ((congrArg (project D e) h).trans (projected_extended D e o.val y))
  refine ⟨four,?_ ,?_⟩
  · change (A.val.image (extendPoint D e o.val)).card=11
    rw [Finset.card_image_of_injective _ inject]
    exact A.property.1
  · intro i id
    obtain ⟨j,hj⟩ := e.surjective ⟨i,id⟩
    have count := projected_pair_count D e (placedBase D e o A).vertices
      (placed_base_confined D e o A) j
    rw [placed_crops,hj] at count
    exact count.symm.trans (A.property.2 j)

theorem placed_base_injective (D : W n) (e : Fin 4≃Crop D)
    (o p : OutsideBits D) (A B : ExactPattern) (same : placedBase D e o A=placedBase D e p B) :
    o=p ∧ A=B := by
  have vert : (placedBase D e o A).vertices=(placedBase D e p B).vertices := congrArg Tile.vertices same
  have prop := congrArg (fun v : Rows n => v.image (project D e)) vert
  rw [placed_crops,placed_crops] at prop
  have patterns : A=B := Subtype.ext prop
  refine ⟨?_,patterns⟩
  apply Subtype.ext
  apply Finset.ext
  intro j
  by_cases inside : j∈D
  · have x : j∉o.val := fun h => (Finset.disjoint_left.mp o.property) h inside
    have y : j∉p.val := fun h => (Finset.disjoint_left.mp p.property) h inside
    simp [x,y]
  · have pos : 0<A.val.card := by rw [A.property.1]; decide
    obtain ⟨x,xA⟩ := Finset.card_pos.mp pos
    have own : extendPoint D e o.val x∈(placedBase D e o A).vertices :=
      Finset.mem_image_of_mem _ xA
    have other : extendPoint D e o.val x∈(placedBase D e p B).vertices := vert ▸ own
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp other
    have memb : j∈extendPoint D e p.val y ↔ j∈extendPoint D e o.val x :=
      Iff.of_eq (congrArg (fun x : W n => j∈x) eq)
    exact (extended_out D e o.val x j inside).symm.trans
      (memb.symm.trans (extended_out D e p.val y j inside))

private theorem tile_eq_of_rows {t u : Tile n} (axes : t.axes=u.axes) (rows : t.vertices=u.vertices) :
    t=u := by
  cases t with | mk a b =>
    cases u with | mk c d =>
      change a=c at axes
      change b=d at rows
      subst c
      subst d
      rfl

theorem every_base_placement (t : Tile n) (e : Fin 4≃Crop t.axes)
    (fit : confined t.axes t.vertices) (good : baseTile t) :
    ∃ o : OutsideBits t.axes, ∃ A : ExactPattern, placedBase t.axes e o A=t := by
  have pos : 0<t.vertices.card := by rw [good.2.1]; decide
  obtain ⟨a,aa⟩ := Finset.card_pos.mp pos
  let o : OutsideBits t.axes := ⟨a\t.axes,Finset.disjoint_left.mpr
    (fun i hi id => (Finset.mem_sdiff.mp hi).2 id)⟩
  let rows := t.vertices.image (project t.axes e)
  have inj : Set.InjOn (project t.axes e) (↑t.vertices : Set (W n)) :=
    fun x hx y hy g => project_inj_confined t.axes e (fit x hx y hy) g
  have sz : rows.card=11 := by
    rw [show rows=t.vertices.image (project t.axes e) from rfl,Finset.card_image_of_injOn inj]
    exact good.2.1
  have sc : ∀ j : Fin 4,(pairLows rows j).card=4 := by
    intro j
    exact (projected_pair_count t.axes e t.vertices fit j).trans (good.2.2 (e j).val (e j).property)
  let A : ExactPattern := ⟨rows,sz,sc⟩
  refine ⟨o,A,tile_eq_of_rows rfl ?_⟩
  have same : ∀ x∈t.vertices, extendPoint t.axes e o.val (project t.axes e x)=x := by
    intro x hx
    have out : agree t.axes x o.val := by
      intro j jn
      simpa [o,jn] using fit x hx a aa j jn
    exact stretch_recover t.axes e o.val x out
  change rows.image (extendPoint t.axes e o.val)=t.vertices
  rw [show rows=t.vertices.image (project t.axes e) from rfl,Finset.image_image]
  apply Finset.ext
  intro x
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
    have e : y=x := (same y hy).symm.trans eq
    exact e ▸ hy
  · intro h
    exact Finset.mem_image.mpr ⟨x,h,same x h⟩

def awayAxes (D : W n) : W n := Finset.univ\D

def toAway (D : W n) (o : OutsideBits D) : Finset ↥(awayAxes D) :=
  Finset.univ.filter (fun j => j.val∈o.val)

def fromAway (D : W n) (P : Finset ↥(awayAxes D)) : OutsideBits D :=
  ⟨P.image Subtype.val,Finset.disjoint_left.mpr (by
    intro i h atBase
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    exact (Finset.mem_sdiff.mp j.property).2 (e.symm ▸ atBase))⟩

def outsideEquiv (D : W n) : OutsideBits D≃Finset ↥(awayAxes D) := by
  refine ⟨toAway D,fromAway D,?_,?_⟩
  · intro o
    apply Subtype.ext
    apply Finset.ext
    intro i
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
      exact eq ▸ (Finset.mem_filter.mp hj).2
    · intro h
      have out : i∉D := fun inside => (Finset.disjoint_left.mp o.property) h inside
      let j : ↥(awayAxes D) := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  · intro P
    apply Finset.ext
    intro j
    constructor
    · intro h
      have inside : j.val∈P.image Subtype.val := (Finset.mem_filter.mp h).2
      obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp inside
      have e : k=j := Subtype.ext eq
      exact e ▸ hk
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ h⟩

theorem outside_bits_card (D : W n) :
    Fintype.card (OutsideBits D)=2^(n-D.card) := by
  classical
  rw [Fintype.card_congr (outsideEquiv D),Fintype.card_finset,Fintype.card_coe]
  simp [awayAxes,Finset.card_sdiff_of_subset (Finset.subset_univ D)]

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes

open Classical
open scoped BigOperators
noncomputable section

abbrev W (n : Nat) := Finset (Fin n)
abbrev BaseAxes (n : Nat) := {D : W n // D.card=4}

def residual {n : Nat} (D : W n) : W n := Finset.univ\D

abbrev AxisWords (q : Nat) {n : Nat} (D : W n) := (Fin q × Fin 3) ≃ ↥(residual D)
abbrev Offset {n : Nat} (D : W n) := Finset ↥(residual D)

def directionFamily {q n : Nat} (D : W n) (e : AxisWords q D) : Fin (q+1)→W n :=
  Fin.cases D (fun i => Finset.univ.image (fun j : Fin 3 => (e (i,j)).val))

theorem base_directions {q n : Nat} (D : W n) (e : AxisWords q D) :
    directionFamily D e 0=D := by simp [directionFamily]

theorem cube_directions {q n : Nat} (D : W n) (e : AxisWords q D) (i : Fin q) :
    directionFamily D e i.succ=Finset.univ.image (fun j : Fin 3 => (e (i,j)).val) := by
  simp [directionFamily]

theorem three_directions {q n : Nat} (D : W n) (e : AxisWords q D) (i : Fin q) :
    (directionFamily D e i.succ).card=3 := by
  rw [cube_directions,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro a b eq
  exact congrArg Prod.snd (e.injective (Subtype.ext eq))

theorem distinct_directions {q n : Nat} (D : W n) (e : AxisWords q D) :
    ∀ i j, i≠j → Disjoint (directionFamily D e i) (directionFamily D e j) := by
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · intro q
      exact (q rfl).elim
    · intro _
      rw [base_directions,cube_directions]
      apply Finset.disjoint_left.mpr
      intro k kb kc
      obtain ⟨x,_,ex⟩ := Finset.mem_image.mp kc
      have away : (e (b,x)).val∉D := (Finset.mem_sdiff.mp (e (b,x)).property).2
      exact away (ex.symm ▸ kb)
  · intro j
    refine Fin.cases ?_ (fun b => ?_) j
    · intro _
      rw [base_directions,cube_directions]
      apply Finset.disjoint_left.mpr
      intro k kb kc
      obtain ⟨x,_,ex⟩ := Finset.mem_image.mp kb
      have away : (e (a,x)).val∉D := (Finset.mem_sdiff.mp (e (a,x)).property).2
      exact away (ex.symm ▸ kc)
    · intro different
      rw [cube_directions,cube_directions]
      apply Finset.disjoint_left.mpr
      intro k ka kb
      obtain ⟨x,_,ex⟩ := Finset.mem_image.mp ka
      obtain ⟨y,_,ey⟩ := Finset.mem_image.mp kb
      have h : a=b := congrArg Prod.fst (e.injective (Subtype.ext (ex.trans ey.symm)))
      exact different (congrArg Fin.succ h)

theorem cover_directions {q n : Nat} (D : W n) (e : AxisWords q D) (k : Fin n) :
    ∃ i, k∈directionFamily D e i := by
  by_cases root : k∈D
  · exact ⟨0,by simpa only [base_directions] using root⟩
  · let z : ↥(residual D) := ⟨k,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,root⟩⟩
    obtain ⟨p,eq⟩ := e.surjective z
    exact ⟨p.1.succ,by
      rw [cube_directions]
      exact Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,congrArg Subtype.val eq⟩⟩

theorem card_origin_axes (n : Nat) : Fintype.card (BaseAxes n)=Nat.choose n 4 := by
  classical
  let F : Finset (W n) := (Finset.univ : W n).powersetCard 4
  let f : BaseAxes n ≃ ↥F :=
    ⟨fun d => ⟨d.1,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,d.2⟩⟩,
      fun d => ⟨d.1,(Finset.mem_powersetCard.mp d.2).2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr f,Fintype.card_coe]
  change ((Finset.univ : W n).powersetCard 4).card=_
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem residual_card (q : Nat) (D : BaseAxes (4+3*q)) : (residual D.1).card=3*q := by
  have h := Finset.card_sdiff_of_subset (Finset.subset_univ D.1)
  simpa [residual,Finset.card_univ,Fintype.card_fin,D.2] using h

theorem axis_words_card (q : Nat) (D : BaseAxes (4+3*q)) :
    Fintype.card (AxisWords q D.1)=Nat.factorial (3*q) := by
  classical
  have hDom : Fintype.card (Fin q×Fin 3)=3*q := by
    simp [Fintype.card_prod,Nat.mul_comm]
  have hRange : Fintype.card ↥(residual D.1)=3*q := by
    rw [Fintype.card_coe,residual_card]
  let e : AxisWords q D.1 :=
    (Fintype.equivFinOfCardEq hDom).trans (Fintype.equivFinOfCardEq hRange).symm
  rw [Fintype.card_equiv e,hDom]

variable {T I : Type} [DecidableEq T] [DecidableEq I]

abbrev Deco (q : Nat) (B : Finset T) (axes : T→Finset I) :=
  Σ e : Fin q ≃ ↥B, (i : Fin q) → Fin 3 ≃ ↥(axes (e i).val)

theorem decoration_card (q : Nat) (B : Finset T) (axes : T→Finset I)
    (size : B.card=q) (sets : ∀ t∈B,(axes t).card=3) :
    Fintype.card (Deco q B axes) = 6^q * Nat.factorial q := by
  classical
  have label : Fintype.card (Fin q ≃ ↥B)=Nat.factorial q := by
    let e : Fin q ≃ ↥B := (Finset.equivFinOfCardEq size).symm
    rw [Fintype.card_equiv e,Fintype.card_fin]
  have each (e : Fin q≃↥B) (i : Fin q) :
      Fintype.card (Fin 3≃ ↥(axes (e i).val))=6 := by
    let inside : Fin 3≃↥(axes (e i).val) :=
      (Finset.equivFinOfCardEq (sets _ (e i).property)).symm
    rw [Fintype.card_equiv inside,Fintype.card_fin]
    decide
  unfold Deco
  rw [Fintype.card_sigma]
  simp [Fintype.card_pi,each,label,Nat.mul_comm]

end
end PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes (BaseAxes AxisWords card_origin_axes axis_words_card)
noncomputable section

instance tileFinite57339 (n : Nat) : Finite (Tile n) :=
  Finite.of_injective (fun t : Tile n => (t.axes,t.vertices)) (by
    intro a b e
    exact tile_eq_of_rows (congrArg Prod.fst e) (congrArg Prod.snd e))

abbrev AmbientBase (n : Nat) := {t : Tile n // baseTile t ∧ confined t.axes t.vertices}

noncomputable instance finiteAmbientBase57339 (n : Nat) : Fintype (AmbientBase n) :=
  Fintype.ofFinite _

abbrev RootChoice (n : Nat) :=
  Σ D : BaseAxes n, ExactPattern × OutsideBits D.val

def chooseAxisEnumeration (D : BaseAxes n) : Fin 4≃Crop D.val :=
  (Finset.equivFinOfCardEq D.property).symm

def baseFromCoordinates (p : RootChoice n) : AmbientBase n :=
  let e := chooseAxisEnumeration p.1
  ⟨placedBase p.1.val e p.2.2 p.2.1,
    placed_base_exact p.1.val e p.1.property p.2.2 p.2.1,
    placed_base_confined p.1.val e p.2.2 p.2.1⟩

theorem base_coordinate_bijection (n : Nat) : Function.Bijective (baseFromCoordinates (n:=n)) := by
  constructor
  · intro ⟨a,o⟩ ⟨b,p⟩ eq
    have ab : a.val=b.val := congrArg (fun u : AmbientBase n => u.val.axes) eq
    have e : a=b := Subtype.ext ab
    subst b
    have vals := congrArg Subtype.val eq
    have pts : o.2=p.2 ∧ o.1=p.1 := placed_base_injective a.val (chooseAxisEnumeration a) _ _ _ _ vals
    have pair : o=p := Prod.ext pts.2 pts.1
    subst p
    rfl
  · intro ⟨t,good,fit⟩
    let d : BaseAxes n := ⟨t.axes,good.1⟩
    let e := chooseAxisEnumeration d
    obtain ⟨shape,pattern,eq⟩ := every_base_placement t e fit good
    exact ⟨⟨d,pattern,shape⟩,Subtype.ext eq⟩

theorem ambient_base_card (q : Nat) (patterns : Fintype.card ExactPattern=400) :
    Fintype.card (AmbientBase (4+3*q))=400*Nat.choose (4+3*q) 4*2^(3*q) := by
  classical
  let e := Equiv.ofBijective (baseFromCoordinates (n:=4+3*q)) (base_coordinate_bijection _)
  rw [← Fintype.card_congr e]
  unfold RootChoice
  rw [Fintype.card_sigma]
  have f (D : BaseAxes (4+3*q)) :
      Fintype.card (ExactPattern×OutsideBits D.val)=400*2^(3*q) := by
    rw [Fintype.card_prod,patterns,outside_bits_card,D.property]
    have arithmetic : (4+3*q)-4=3*q := by omega
    rw [arithmetic]
  simp [f,card_origin_axes,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

abbrev CountTag (q : Nat) := Σ t : AmbientBase (4+3*q), AxisWords q t.val.axes

theorem count_tag_card (q : Nat) (patterns : Fintype.card ExactPattern=400) :
    Fintype.card (CountTag q) =
      400*Nat.choose (4+3*q) 4*Nat.factorial (3*q)*2^(3*q) := by
  classical
  unfold CountTag
  rw [Fintype.card_sigma]
  have each (a : AmbientBase (4+3*q)) :
      Fintype.card (AxisWords q a.val.axes)=Nat.factorial (3*q) :=
    axis_words_card q ⟨a.val.axes,a.property.1.1⟩
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ambient_base_card q patterns]
  ac_rfl

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

def cubePool (L : List (Tile n)) : Finset (Tile n) :=
  (L.filter (fun t => t.axes.card==3)).toFinset

theorem tile_pool_mem (L : List (Tile n)) (t : Tile n) :
    t∈cubePool L ↔ t∈L ∧ t.axes.card=3 := by
  simp [cubePool,List.mem_filter]

private lemma role_positive {t : Tile n} (h : allowedTile t) : t.axes.Nonempty := by
  rcases h with pb|pc
  · exact Finset.card_pos.mp (by rw [pb.1]; decide)
  · exact Finset.card_pos.mp (by rw [pc.1]; decide)

theorem typed_order_nodup {L : List (Tile n)} (o : Order L) (roles : typedOrder L) :
    L.Nodup := by
  induction o with
  | one t fit => simp
  | more L t prior hf fresh shared ih =>
    have tL : t∈L++[t] := by simp
    have tc := roles t tL
    have old : L.Nodup := ih (fun y hy => roles y (List.mem_append.mpr (Or.inl hy)))
    refine List.nodup_append.mpr ⟨old,by simp,?_⟩
    intro a ha b hb e
    have bt : b=t := by simpa using hb
    subst b
    subst a
    obtain ⟨i,it⟩ := role_positive tc
    have old : i∈useAxes L := (useAxes_mem L i).mpr ⟨t,ha,it⟩
    exact (Finset.disjoint_left.mp fresh) old it

theorem pool_card_of_order {L : List (Tile n)} (o : Order L) (roles : typedOrder L) (q : Nat)
    (count : countAxis 3 L=q) : (cubePool L).card=q := by
  unfold cubePool
  rw [List.toFinset_card_of_nodup ((typed_order_nodup o roles).filter _)]
  simpa [countAxis,List.filter_map,Function.comp_def] using count

theorem pool_invariant {L M : List (Tile n)} (ol : Order L) (om : Order M)
    (kl : typedOrder L) (km : typedOrder M) (same : useRows L=useRows M) :
    cubePool L=cubePool M := by
  apply Finset.ext
  intro t
  rw [tile_pool_mem,tile_pool_mem]
  have recover (U V : List (Tile n)) (ov : Order V) (ku : typedOrder U) (kv : typedOrder V)
      (e : useRows U=useRows V) (source : t∈U ∧ t.axes.card=3) : t∈V ∧ t.axes.card=3 := by
    refine ⟨?_,source.2⟩
    apply recovered_cube_tiles ov kv e t source.1
    rcases ku t source.1 with b|c
    · have x := b.1
      have y := source.2
      omega
    · exact c
  exact ⟨recover L M om kl km same,recover M L ol km kl same.symm⟩

theorem axis_is_triple_of_pool {L : List (Tile n)} {t : Tile n} (inPool : t∈cubePool L) :
    t.axes.card=3 := ((tile_pool_mem L t).mp inPool).2

theorem pool_element_is_cube {L : List (Tile n)} (roles : typedOrder L) {t : Tile n}
    (inPool : t∈cubePool L) : cubeTile t := by
  obtain ⟨tL,three⟩ := (tile_pool_mem L t).mp inPool
  rcases roles t tL with root|cube
  · have four := root.1
    omega
  · exact cube

theorem nonpool_element_is_base {L : List (Tile n)} (roles : typedOrder L) {t : Tile n}
    (tL : t∈L) (out : t∉cubePool L) : baseTile t := by
  rcases roles t tL with b|c
  · exact b
  · exact (out ((tile_pool_mem L t).mpr ⟨tL,c.1⟩)).elim

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
noncomputable section

def labelFromPool {q n : Nat} (F : Finset (Tile n)) (e : Fin q ≃ ↥F) (t : Tile n) : Fin (q+1) := by
  classical
  exact if h : t∈F then (e.symm ⟨t,h⟩).succ else 0

def axisFromPool {q n : Nat} (F : Finset (Tile n)) (e : Fin q≃ ↥F) (base : Tile n) : Fin (q+1)→W n :=
  Fin.cases base.axes (fun i => (e i).val.axes)

private theorem label_of_in {q n : Nat} (F : Finset (Tile n)) (e : Fin q ≃ ↥F)
    (t : Tile n) (h : t∈F) : labelFromPool F e t=(e.symm ⟨t,h⟩).succ := by
  simp [labelFromPool,h]

private theorem label_of_out {q n : Nat} (F : Finset (Tile n)) (e : Fin q ≃ ↥F)
    (t : Tile n) (h : t∉F) : labelFromPool F e t=0 := by
  simp [labelFromPool,h]

def namedTiles {q n : Nat} (L : List (Tile n)) (F : Finset (Tile n))
    (e : Fin q≃ ↥F) : List (Fin (q+1)×Tile n) :=
  L.map (fun t => (labelFromPool F e t,t))

theorem named_tiles_forget {q n : Nat} (L : List (Tile n)) (F : Finset (Tile n))
    (e : Fin q≃ ↥F) : (namedTiles L F e).map Prod.snd=L := by
  simp [namedTiles,List.map_map,Function.comp_def]

theorem named_tile_universe {q n : Nat} (L : List (Tile n)) (order : Order L)
    (roles : typedOrder L) (base : Tile n) (first : L.head?=some base)
    (baseRole : baseTile base) (single : ∀ t∈L,baseTile t → t=base)
    (e : Fin q≃ ↥(cubePool L)) :
    RootedLayout 0 (axisFromPool (cubePool L) e base) base Finset.univ
      (namedTiles L (cubePool L) e) := by
  classical
  let F := cubePool L
  let label := labelFromPool F e
  let named := namedTiles L F e
  have baseOut : base∉F := by
    intro h
    have wrong := axis_is_triple_of_pool h
    have four := baseRole.1
    omega
  have baseZero : label base=0 := label_of_out F e base baseOut
  have baseL : base∈L := by
    cases L with
    | nil => simp at first
    | cons t R =>
      have h : t=base := by simpa using first
      simp [h]
  have axes_of_t (t : Tile n) (ht : t∈L) : tileRole 0 (axisFromPool F e base) base (label t) t := by
    by_cases inside : t∈F
    · have eq : label t=(e.symm ⟨t,inside⟩).succ := label_of_in F e t inside
      have c : cubeTile t := pool_element_is_cube roles inside
      refine ⟨?_,?_⟩
      · rw [eq]
        simp [axisFromPool]
      · simpa [eq,Fin.succ_ne_zero] using c
    · have eq : t=base := single _ ht (nonpool_element_is_base roles ht inside)
      subst t
      exact ⟨by simp [axisFromPool,baseZero],by simp [baseZero]⟩
  have labelInj : Set.InjOn label (↑L.toFinset : Set (Tile n)) := by
    intro t tv0 a au0 same
    have au : a∈L := List.mem_toFinset.mp au0
    have tv : t∈L := List.mem_toFinset.mp tv0
    by_cases ti : a∈F <;> by_cases ui : t∈F
    · have et : label t=(e.symm ⟨t,ui⟩).succ := label_of_in F e t ui
      have ea : label a=(e.symm ⟨a,ti⟩).succ := label_of_in F e a ti
      rw [et,ea] at same
      exact congrArg Subtype.val (e.symm.injective (Fin.succ_injective _ same))
    · have et : label t=0 := label_of_out F e t ui
      have ea : label a=(e.symm ⟨a,ti⟩).succ := label_of_in F e a ti
      rw [et,ea] at same
      exact (Fin.succ_ne_zero _ same.symm).elim
    · have et : label t=(e.symm ⟨t,ui⟩).succ := label_of_in F e t ui
      have ea : label a=0 := label_of_out F e a ti
      rw [et,ea] at same
      exact (Fin.succ_ne_zero _ same).elim
    · exact (single t tv (nonpool_element_is_base roles tv ui)).trans
        (single a au (nonpool_element_is_base roles au ti)).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [named,named_tiles_forget] using order
  · cases L with
    | nil => simp at first
    | cons t rem =>
      have eq : t=base := by simpa using first
      subst t
      change some (label base,base)=some (0,base)
      rw [baseZero]
  · change ((namedTiles L F e).map Prod.fst).Nodup
    rw [namedTiles,List.map_map]
    change (L.map label).Nodup
    exact (typed_order_nodup order roles).map_on
      (fun t p u v same => labelInj (List.mem_toFinset.mpr p) (List.mem_toFinset.mpr v) same)
  · intro v
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      change v∈(L.map (fun t=> (label t,t))).map Prod.fst
      rw [List.map_map]
      change v∈L.map label
      refine Fin.cases ?_ (fun i => ?_) v
      · exact List.mem_map.mpr ⟨base,baseL,baseZero⟩
      · have tL : (e i).val∈L := ((tile_pool_mem L _).mp (e i).property).1
        have suc : label (e i).val=i.succ := by
          change labelFromPool F e (e i).val=i.succ
          rw [label_of_in F e (e i).val (e i).property]
          simp
        exact List.mem_map.mpr ⟨(e i).val,tL,suc⟩
  · intro p pm
    obtain ⟨t,ht,tp⟩ := List.mem_map.mp pm
    rw [← tp]
    exact axes_of_t t ht

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes
noncomputable section

structure DirectionPartition (D : W n) (F : Finset (Tile n)) where
  triple : ∀ t∈F,t.axes.card=3
  rootSeparate : ∀ t∈F,Disjoint D t.axes
  separate : ∀ t∈F,∀ u∈F,t≠u → Disjoint t.axes u.axes
  covers : ∀ i : Fin n,i∉D → ∃ t∈F,i∈t.axes

def fitsWord {q n : Nat} (D : W n) (F : Finset (Tile n)) (w : AxisWords q D) : Prop :=
  ∀ j : Fin q, ∃ t∈F, directionFamily D w j.succ=t.axes

abbrev CompatibleWords (q : Nat) (D : W n) (F : Finset (Tile n)) :=
  {w : AxisWords q D // fitsWord D F w}

private theorem pool_other_axes {D : W n} {F : Finset (Tile n)} (part : DirectionPartition D F)
    {t u : Tile n} (ht : t∈F) (hu : u∈F) (eq : t.axes=u.axes) : t=u := by
  by_contra h
  have pos : 0<t.axes.card := by rw [part.triple _ ht]; decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  exact (Finset.disjoint_left.mp (part.separate t ht u hu h)) hi (eq ▸ hi)

def wordFromDecoration (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F)
    (p : Deco q F Tile.axes) : AxisWords q D := by
  let functor (x : Fin q×Fin 3) : ↥(PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes.residual D) := by
    let i := (p.2 x.1 x.2).val
    have off : i∉D := fun h =>
      (Finset.disjoint_left.mp (part.rootSeparate _ (p.1 x.1).property)) h (p.2 x.1 x.2).property
    exact ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off⟩⟩
  refine Equiv.ofBijective functor ⟨?_,?_⟩
  · intro ⟨i,k⟩ ⟨j,l⟩ same
    have equal : (p.2 i k).val=(p.2 j l).val := congrArg Subtype.val same
    have ij : i=j := by
      by_contra different
      have ti : (p.1 i).val ≠ (p.1 j).val := fun eq => different (p.1.injective (Subtype.ext eq))
      have axes := part.separate _ (p.1 i).property _ (p.1 j).property ti
      exact (Finset.disjoint_left.mp axes) (p.2 i k).property (equal.symm ▸ (p.2 j l).property)
    subst j
    have eq := (p.2 i).injective (Subtype.ext equal)
    exact Prod.ext rfl eq
  · intro a
    obtain ⟨t,tF,atc⟩ := part.covers a.val (Finset.mem_sdiff.mp a.property).2
    obtain ⟨i,which⟩ := p.1.surjective ⟨t,tF⟩
    have tag : (p.1 i).val=t := congrArg Subtype.val which
    obtain ⟨j,pick⟩ := (p.2 i).surjective ⟨a.val,tag.symm ▸ atc⟩
    have val : (p.2 i j).val=a.val := congrArg (fun z : ↥(p.1 i).val.axes => z.val) pick
    exact ⟨(i,j),Subtype.ext val⟩

theorem word_decoration_val (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F)
    (p : Deco q F Tile.axes) (i : Fin q) (j : Fin 3) :
    (wordFromDecoration D F part p (i,j)).val=(p.2 i j).val := rfl

theorem word_bank_tile (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F)
    (p : Deco q F Tile.axes) (i : Fin q) :
    directionFamily D (wordFromDecoration D F part p) i.succ=(p.1 i).val.axes := by
  rw [cube_directions]
  apply Finset.ext
  intro j
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp h
    rw [word_decoration_val] at eq
    exact eq ▸ (p.2 i k).property
  · intro h
    obtain ⟨k,eq⟩ := (p.2 i).surjective ⟨j,h⟩
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    change (wordFromDecoration D F part p (i,k)).val=j
    rw [word_decoration_val]
    exact congrArg Subtype.val eq

def compatibleFromDecoration (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F)
    (p : Deco q F Tile.axes) : CompatibleWords q D F :=
  ⟨wordFromDecoration D F part p,fun i => ⟨(p.1 i).val,(p.1 i).property,word_bank_tile D F part p i⟩⟩

theorem compatible_map_injective (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F) :
    Function.Injective (compatibleFromDecoration (q:=q) D F part) := by
  intro ⟨labels,inside⟩ ⟨other,more⟩ equal
  have wEq : wordFromDecoration D F part ⟨labels,inside⟩=
      wordFromDecoration D F part ⟨other,more⟩ := congrArg Subtype.val equal
  have first : labels=other := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have s := word_bank_tile D F part (⟨labels,inside⟩ : Deco q F Tile.axes) i
    have t := word_bank_tile D F part (⟨other,more⟩ : Deco q F Tile.axes) i
    rw [wEq] at s
    exact pool_other_axes part (labels i).property (other i).property (s.symm.trans t)
  subst other
  have last : inside=more := by
    funext i
    apply Equiv.ext
    intro j
    apply Subtype.ext
    simpa only [word_decoration_val] using congrArg (fun w : AxisWords q D => (w (i,j)).val) wEq
  subst more
  rfl

theorem compatible_map_surjective (D : W n) (F : Finset (Tile n)) (part : DirectionPartition D F) :
    Function.Surjective (compatibleFromDecoration (q:=q) D F part) := by
  intro ⟨w,cert⟩
  have chooseTile (i : Fin q) : ∃ t : ↥F, directionFamily D w i.succ=t.val.axes := by
    obtain ⟨t,tF,ok⟩ := cert i
    exact ⟨⟨t,tF⟩,ok⟩
  let a (i : Fin q) : ↥F := Classical.choose (chooseTile i)
  have axis (i : Fin q) : directionFamily D w i.succ=(a i).val.axes :=
    Classical.choose_spec (chooseTile i)
  have bij : Function.Bijective a := by
    constructor
    · intro i j atEq
      by_contra different
      have dis := distinct_directions D w i.succ j.succ
        (fun e => different (Fin.succ_injective _ e))
      rw [axis,axis,atEq] at dis
      have pos : 0<(a j).val.axes.card := by rw [part.triple _ (a j).property]; decide
      obtain ⟨k,hit⟩ := Finset.card_pos.mp pos
      exact (Finset.disjoint_left.mp dis) hit hit
    · intro t
      have pos : 0<t.val.axes.card := by rw [part.triple _ t.property]; decide
      obtain ⟨k,kt⟩ := Finset.card_pos.mp pos
      obtain ⟨i,ki⟩ := cover_directions D w k
      revert ki
      refine Fin.cases ?_ (fun j => ?_) i
      · intro cul
        rw [base_directions] at cul
        exact ((Finset.disjoint_left.mp (part.rootSeparate _ t.property)) cul kt).elim
      · intro hit
        have ka : k∈(a j).val.axes := axis j ▸ hit
        have sa : (a j).val=t.val := by
          by_contra other
          exact (Finset.disjoint_left.mp (part.separate _ (a j).property _ t.property other)) ka kt
        exact ⟨j,Subtype.ext sa⟩
  let lab : Fin q≃↥F := Equiv.ofBijective a bij
  let inner (i : Fin q) : Fin 3≃↥(lab i).val.axes := by
    let slots (j : Fin 3) : ↥(lab i).val.axes := by
      refine ⟨(w (i,j)).val,?_⟩
      change (w (i,j)).val∈(a i).val.axes
      rw [← axis i,cube_directions]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine Equiv.ofBijective slots ⟨?_,?_⟩
    · intro j k s
      have sv := congrArg (fun z : ↥(lab i).val.axes => z.val) s
      have hw : w (i,j)=w (i,k) := Subtype.ext sv
      exact congrArg Prod.snd (w.injective hw)
    · intro z
      have h : z.val∈directionFamily D w i.succ := (axis i).symm ▸ z.property
      rw [cube_directions] at h
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
      exact ⟨j,Subtype.ext eq⟩
  refine ⟨⟨lab,inner⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro ⟨i,j⟩
  apply Subtype.ext
  change (wordFromDecoration D F part (⟨lab,inner⟩ : Deco q F Tile.axes) (i,j)).val=(w (i,j)).val
  rw [word_decoration_val] <;> rfl

theorem compatible_words_card (q : Nat) (D : W n) (F : Finset (Tile n))
    (part : DirectionPartition D F) (size : F.card=q) :
    Fintype.card (CompatibleWords q D F)=6^q*Nat.factorial q := by
  classical
  let e := Equiv.ofBijective (compatibleFromDecoration (q:=q) D F part)
    ⟨compatible_map_injective D F part,compatible_map_surjective D F part⟩
  rw [← Fintype.card_congr e,decoration_card q F Tile.axes size part.triple]

theorem physical_direction_partition {L : List (Tile n)} (o : Order L) (typed : typedOrder L)
    (full : useAxes L=Finset.univ) (base : Tile n) (rootMem : base∈L)
    (kind : baseTile base) (sole : ∀ t∈L,baseTile t → t=base) :
    DirectionPartition base.axes (cubePool L) := by
  refine ⟨fun t h => axis_is_triple_of_pool h,?_,?_,?_⟩
  · intro t ht
    obtain ⟨tL,x⟩ := (tile_pool_mem L t).mp ht
    have no : base≠t := by
      intro e
      subst t
      have four := kind.1
      omega
    exact distinct_tile_axes o base t rootMem tL no
  · intro t ht u hu no
    exact distinct_tile_axes o t u ((tile_pool_mem L t).mp ht).1 ((tile_pool_mem L u).mp hu).1 no
  · intro i hi
    have someMatch : i∈useAxes L := by simp [full]
    obtain ⟨t,tL,ti⟩ := (useAxes_mem L i).mp someMatch
    rcases typed t tL with p|c
    · have e := sole t tL p
      exact (hi (e ▸ ti)).elim
    · exact ⟨t,(tile_pool_mem L t).mpr ⟨tL,c.1⟩,ti⟩

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.DecoratedAxes
noncomputable section

private lemma ambient_origin_nonempty {n : Nat} (b : AmbientBase n) : b.val.vertices.Nonempty := by
  apply Finset.card_pos.mp
  rw [b.property.1.2.1]
  decide

def tagData (q : Nat) (t : CountTag q) : FamilyData q (4+3*q) :=
  ⟨directionFamily t.1.val.axes t.2,t.1.val,Classical.choose (ambient_origin_nonempty t.1),
   t.1.property.1,t.1.property.2,(base_directions t.1.val.axes t.2).symm,
   Classical.choose_spec (ambient_origin_nonempty t.1),three_directions t.1.val.axes t.2,
   distinct_directions t.1.val.axes t.2⟩

def tagFamily (q : Nat) (t : CountTag q) : Finset (Rows (4+3*q)) := family (tagData q t)

theorem tag_family_assembly (q : Nat) (t : CountTag q) {S : Rows (4+3*q)}
    (showcase : S∈tagFamily q t) : Assembly q S :=
  family_is_assembly (tagData q t) (cover_directions t.1.val.axes t.2) S showcase

def presentationBase {q : Nat} {S : Rows (4+3*q)} (P : Presentation q S) :
    AmbientBase (4+3*q) :=
  ⟨P.base,P.baseKind,tile_confined P.proofOrder P.base (presentation_base_mem P)⟩

theorem tagged_base_unique (q : Nat) (S : Rows (4+3*q)) (P : Presentation q S)
    (law : BaseResilience (4+3*q)) (t : CountTag q) (hits : S∈tagFamily q t) :
    t.1=presentationBase P := by
  have h : ∃ L, RootedLayout 0 (tagData q t).axes (tagData q t).root Finset.univ L ∧
       useRows (L.map Prod.snd)=S := (Finset.mem_filter.mp hits).2
  obtain ⟨L,layout,set⟩ := h
  have cover := rooted_axis_cover (tagData q t) layout (cover_directions t.1.val.axes t.2)
  have types := rooted_typed_order layout t.1.property.1
  have baseMem : t.1.val∈L.map Prod.snd := tile_entry (rooted_first_mem layout.2.1)
  apply Subtype.ext
  exact base_tile_intrinsic layout.1 P.proofOrder cover P.axisCover types P.kinds
    (root_layout_counts q (tagData q t) layout).1 P.oneBase (set.trans P.returns.symm) law
    t.1.val P.base baseMem (presentation_base_mem P) t.1.property.1 P.baseKind

theorem fit_tag_family (q : Nat) (S : Rows (4+3*q)) (P : Presentation q S)
    (w : AxisWords q P.base.axes) :
    S∈tagFamily q ⟨presentationBase P,w⟩ ↔ fitsWord P.base.axes (cubePool P.graph) w := by
  let t : CountTag q := ⟨presentationBase P,w⟩
  let D := tagData q t
  change S∈family D ↔ _
  constructor
  · intro hb j
    obtain ⟨L,layout,set⟩ := (Finset.mem_filter.mp hb).2
    have typed := rooted_typed_order layout P.baseKind
    have pool := pool_invariant layout.1 P.proofOrder typed P.kinds (set.trans P.returns.symm)
    obtain ⟨u,hit⟩ := label_entry layout (Finset.mem_univ j.succ)
    have role := layout.2.2.2.2 (j.succ,u) hit
    have cubic : cubeTile u := by simpa [Fin.succ_ne_zero] using role.2
    have here : u∈cubePool (L.map Prod.snd) :=
      (tile_pool_mem _ _).mpr ⟨tile_entry hit,cubic.1⟩
    have axes : u.axes=directionFamily P.base.axes w j.succ := role.1
    exact ⟨u,pool ▸ here,axes.symm⟩
  · intro hb
    let pool := cubePool P.graph
    let part := physical_direction_partition P.proofOrder P.kinds P.axisCover P.base
      (presentation_base_mem P) P.baseKind P.onlyBase
    obtain ⟨d,e⟩ := compatible_map_surjective (q:=q) P.base.axes pool part ⟨w,hb⟩
    have sameWord : wordFromDecoration P.base.axes pool part d=w := congrArg Subtype.val e
    have labels := named_tile_universe P.graph P.proofOrder P.kinds P.base P.first P.baseKind P.onlyBase d.1
    have matchAxis : axisFromPool pool d.1 P.base=D.axes := by
      funext j
      change axisFromPool pool d.1 P.base j=directionFamily P.base.axes w j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact (base_directions P.base.axes w).symm
      · rw [← sameWord,word_bank_tile]
        rfl
    have repaired : RootedLayout 0 D.axes D.root Finset.univ (namedTiles P.graph pool d.1) :=
      matchAxis ▸ labels
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,namedTiles P.graph pool d.1,repaired,?_⟩
    rw [named_tiles_forget]
    exact P.returns

abbrev TagsFor (q : Nat) (S : Rows (4+3*q)) := {t : CountTag q // S∈tagFamily q t}

def tagFromCompatible (q : Nat) (S : Rows (4+3*q)) (P : Presentation q S)
    (c : CompatibleWords q P.base.axes (cubePool P.graph)) : TagsFor q S :=
  ⟨⟨presentationBase P,c.val⟩,(fit_tag_family q S P c.val).mpr c.property⟩

theorem tag_fiber_card (q : Nat) (S : Rows (4+3*q)) (P : Presentation q S)
    (law : BaseResilience (4+3*q)) : Fintype.card (TagsFor q S)=6^q*Nat.factorial q := by
  classical
  have bij : Function.Bijective (tagFromCompatible q S P) := by
    constructor
    · intro a b eq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      apply Subtype.ext
      have coordinate := congrArg (fun z : TagsFor q S => (z.val.2 x).val) eq
      change (a.val x).val=(b.val x).val at coordinate
      exact coordinate
    · intro ⟨⟨r,w⟩,hits⟩
      have b : r=presentationBase P := tagged_base_unique q S P law ⟨r,w⟩ hits
      subst r
      let code : CompatibleWords q P.base.axes (cubePool P.graph) :=
        ⟨w,(fit_tag_family q S P w).mp hits⟩
      exact ⟨code,Subtype.ext rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective (tagFromCompatible q S P) bij)]
  exact compatible_words_card q P.base.axes (cubePool P.graph)
    (physical_direction_partition P.proofOrder P.kinds P.axisCover P.base (presentation_base_mem P)
      P.baseKind P.onlyBase) (pool_card_of_order P.proofOrder P.kinds q P.cubeCount)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open scoped BigOperators
noncomputable section

def allAssemblies (q : Nat) : Finset (Rows (4+3*q)) :=
  Finset.univ.filter (Assembly q)

abbrev BuildOccurrences (q : Nat) := Σ t : CountTag q, ↥(tagFamily q t)
abbrev SupportOccurrences (q : Nat) := Σ S : ↥(allAssemblies q), TagsFor q S.val

def swapCounting (q : Nat) : BuildOccurrences q≃SupportOccurrences q := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨t,⟨S,hit⟩⟩
    have listed : S∈allAssemblies q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,tag_family_assembly q t hit⟩
    exact ⟨⟨S,listed⟩,⟨t,hit⟩⟩
  · rintro ⟨⟨S,_⟩,⟨t,hit⟩⟩
    exact ⟨t,⟨S,hit⟩⟩
  · rintro ⟨t,⟨S,hit⟩⟩
    rfl
  · rintro ⟨⟨S,h⟩,⟨t,hit⟩⟩
    rfl

def parentFactor (q : Nat) : Nat :=
  if q=0 then 1 else 11*(11+7*q)^(q-1)

theorem tag_family_card (q : Nat) (t : CountTag q) :
    (tagFamily q t).card=parentFactor q := by
  cases q with
  | zero =>
    simpa [tagFamily,parentFactor] using family_count_zero (tagData 0 t)
  | succ r =>
    simpa only [tagFamily,parentFactor,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using
      family_count_succ r (tagData (r+1) t)

theorem build_occurrences_card (q : Nat) (patterns : Fintype.card ExactPattern=400) :
    Fintype.card (BuildOccurrences q)=
      400*Nat.choose (4+3*q) 4*Nat.factorial (3*q)*2^(3*q)*parentFactor q := by
  classical
  unfold BuildOccurrences
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,tag_family_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [count_tag_card q patterns]
  simp

theorem support_occurrences_card (q : Nat) (law : BaseResilience (4+3*q)) :
    Fintype.card (SupportOccurrences q)=(allAssemblies q).card*(6^q*Nat.factorial q) := by
  classical
  have each (S : ↥(allAssemblies q)) : Fintype.card (TagsFor q S.val)=6^q*Nat.factorial q := by
    have proof : Assembly q S.val := (Finset.mem_filter.mp S.property).2
    let P := Classical.choice (present_from_assembly q S.val proof)
    exact tag_fiber_card q S.val P law
  unfold SupportOccurrences
  rw [Fintype.card_sigma]
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
  simp

theorem assembly_card_formula (q : Nat) (patterns : Fintype.card ExactPattern=400)
    (law : BaseResilience (4+3*q)) :
    (allAssemblies q).card*(6^q*Nat.factorial q)=
      400*Nat.choose (4+3*q) 4*Nat.factorial (3*q)*2^(3*q)*parentFactor q := by
  rw [← support_occurrences_card q law,← Fintype.card_congr (swapCounting q)]
  exact build_occurrences_card q patterns

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.Base400

-- Exact combination recurrence in the 16 cube-vertex positions.
def pick : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 => pick n (k+1) ++ (pick n k).map (fun v => v + 2^n)

def directions : List (Nat × Nat) := [(1,21845),(2,13107),(4,3855),(8,255)]

def spans (m : Nat) : Bool :=
  directions.all (fun (delta, low) => ((m &&& (m >>> delta)) &&& low) != 0)

def addNeighbors (r : Nat) : Nat :=
  directions.foldl (fun a (delta,low) =>
    a ||| (((r &&& low) <<< delta) ||| ((r >>> delta) &&& low))) r

def grow : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | k+1, a, r => grow k a (a &&& addNeighbors r)

def connected (a : Nat) : Bool :=
  let first := ((List.range 16).find? (fun i => a.testBit i)).getD 0
  grow 16 a (1 <<< first) == a

def survivesAnyVertex (a : Nat) : Bool :=
  connected a &&
    (List.range 16).all (fun v => !(a.testBit v) || connected (a ^^^ (1 <<< v)))

def mask (xs : List Nat) : Nat :=
  xs.foldl (fun m v => m ||| (1 <<< v)) 0

def starHoles : Nat := mask [0,1,2,4,8]
def pathHoles : Nat := mask [0,1,3,7,15]
def forkHoles : Nat := mask [0,1,2,4,12]


end PEqualNP.Outside.L_meta_57339_aux.Base400


namespace PEqualNP.Outside.L_meta_57339_aux.Base400

def axisPerms : List (List Nat) :=
  [[0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1],
   [0,3,1,2], [0,3,2,1], [1,0,2,3], [1,0,3,2],
   [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0],
   [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0],
   [2,3,0,1], [2,3,1,0], [3,0,1,2], [3,0,2,1],
   [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0]]

def shuffled (p : List Nat) (u : Nat) : Nat :=
  (List.range 4).foldl (fun a j =>
    if u.testBit j then a ||| (1 <<< (p[j]?.getD 0)) else a) 0

def placedMask (m : Nat) (p : List Nat) (t : Nat) : Nat :=
  (List.range 16).foldl (fun a u =>
    if m.testBit u then a ||| (1 <<< ((shuffled p u) ^^^ t)) else a) 0

def seeds : List Nat := [starHoles,pathHoles,forkHoles]

def orbit : List Nat :=
  seeds.flatMap (fun r => axisPerms.flatMap (fun p => (List.range 16).map (placedMask r p)))


structure Record where
  word : Nat
  kind : Nat
  perm : Nat
  delta : Nat

def recordGood (r : Record) : Bool :=
  r.kind < 3 && r.perm < 24 && r.delta < 16 &&
    placedMask (seeds[r.kind]?.getD 0) (axisPerms[r.perm]?.getD []) r.delta == r.word

def columnDrop (base : Nat) : Nat → Nat → List (List Nat)
  | 0,k => [pick base k]
  | _+1,0 => [[0]]
  | t+1,k+1 =>
    columnDrop base t (k+1) ++
      (columnDrop base t k).map (fun C => C.map (fun m => m+2^(base+t)))

private theorem flatten_map_chunks {A B : Type} (f : A→B) (S : List (List A)) :
    (S.map (fun L => L.map f)).flatten = S.flatten.map f := by
  exact (List.map_flatten (f:=f) (L:=S)).symm

theorem column_flatten (base k h : Nat) : (columnDrop base h k).flatten=pick (base+h) k := by
  induction h generalizing k with
  | zero => simp [columnDrop]
  | succ h ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change ((columnDrop base h (k+1)) ++
        (columnDrop base h k).map (fun C : List Nat => C.map (fun m => m+2^(base+h)))).flatten =
          pick ((base+h)+1) (k+1)
      rw [List.flatten_append,flatten_map_chunks,ih (k+1),ih k]
      rfl

def directColumn (base : Nat) : Nat→Nat→Nat→List Nat
  | 0,k,_ => pick base k
  | _+1,0,_ => []
  | t+1,k+1,j =>
    if j<2^t then directColumn base t (k+1) j
    else (directColumn base t k (j-2^t)).map (fun v => v+2^(base+t))

theorem column_width (base tail k : Nat) (fit : tail≤k) :
    (columnDrop base tail k).length=2^tail := by
  induction tail generalizing k with
  | zero => simp [columnDrop]
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a : t≤k := by omega
      have b : t≤k+1 := by omega
      rw [columnDrop,List.length_append,List.length_map,ih _ b,ih _ a,Nat.pow_succ]
      omega

private theorem optional_column_map (f : Nat→Nat) (p : Option (List Nat)) :
    (p.map (List.map f)).getD [] = (p.getD []).map f := by
  cases p <;> rfl

theorem direct_column_lookup (base tail k j : Nat) (fit : tail≤k) (idx : j<2^tail) :
    directColumn base tail k j=((columnDrop base tail k)[j]?).getD [] := by
  induction tail generalizing k j with
  | zero =>
    have eq : j=0 := by simp at idx; omega
    subst j
    rfl
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a : t≤k := by omega
      have b : t≤k+1 := by omega
      have len : (columnDrop base t (k+1)).length=2^t := column_width _ _ _ b
      rw [directColumn,columnDrop]
      by_cases left : j<2^t
      · rw [if_pos left,List.getElem?_append_left (by simpa only [len] using left)]
        exact ih _ _ b left
      · have low : 2^t≤j := by omega
        have range : j-2^t<2^t := by rw [Nat.pow_succ] at idx; omega
        rw [if_neg left,List.getElem?_append_right (by simpa only [len] using low),len,
          List.getElem?_map,optional_column_map,← ih k (j-2^t) a range]


def masksAt (j : Nat) : List Nat := (directColumn 12 4 5 j).filter spans

def r0 : List Record :=
  [⟨279,0,0,0⟩, ⟨283,2,16,0⟩, ⟨285,2,17,0⟩, ⟨295,2,10,0⟩, ⟨299,2,8,1⟩,
   ⟨309,2,11,0⟩, ⟨327,2,4,0⟩, ⟨333,2,2,2⟩, ⟨339,2,5,0⟩, ⟨369,2,0,4⟩,
   ⟨395,1,14,7⟩, ⟨397,1,12,7⟩, ⟨419,1,8,7⟩, ⟨433,1,6,7⟩, ⟨453,1,2,7⟩,
   ⟨465,1,0,7⟩, ⟨535,2,8,0⟩, ⟨539,2,10,1⟩, ⟨551,2,16,1⟩, ⟨555,0,0,1⟩,
   ⟨558,2,17,1⟩, ⟨570,2,11,1⟩, ⟨583,1,14,6⟩, ⟨590,1,12,6⟩, ⟨595,1,8,6⟩,
   ⟨626,1,6,6⟩, ⟨651,2,4,1⟩, ⟨654,2,2,3⟩, ⟨675,2,5,1⟩, ⟨690,2,0,5⟩,
   ⟨714,1,2,6⟩, ⟨738,1,0,6⟩, ⟨789,2,9,0⟩, ⟨810,2,9,1⟩, ⟨837,1,4,9⟩,
   ⟨849,1,5,9⟩, ⟨906,1,4,8⟩, ⟨930,1,5,8⟩, ⟨1047,2,2,0⟩, ⟨1053,2,4,2⟩,
   ⟨1063,1,12,5⟩, ⟨1070,1,14,5⟩, ⟨1077,1,2,5⟩, ⟨1095,2,17,2⟩, ⟨1101,0,0,2⟩,
   ⟨1102,2,16,2⟩, ⟨1116,2,5,2⟩, ⟨1140,1,0,5⟩, ⟨1165,2,10,2⟩, ⟨1166,2,8,3⟩,
   ⟨1196,1,8,5⟩, ⟨1221,2,11,2⟩, ⟨1236,2,0,6⟩, ⟨1252,1,6,5⟩, ⟨1299,2,3,0⟩,
   ⟨1315,1,10,10⟩, ⟨1329,1,3,5⟩, ⟨1356,2,3,2⟩, ⟨1420,1,10,8⟩, ⟨1476,1,3,7⟩,
   ⟨1809,2,1,8⟩, ⟨1826,1,7,10⟩, ⟨1860,1,1,9⟩, ⟨2075,1,12,4⟩, ⟨2077,1,14,4⟩,
   ⟨2091,2,2,1⟩, ⟨2094,2,4,3⟩, ⟨2106,1,2,4⟩, ⟨2125,2,8,2⟩, ⟨2126,2,10,3⟩,
   ⟨2140,1,8,4⟩, ⟨2187,2,17,3⟩, ⟨2189,2,16,3⟩, ⟨2190,0,0,3⟩, ⟨2220,2,5,3⟩,
   ⟨2232,1,0,4⟩, ⟨2250,2,11,3⟩, ⟨2264,1,6,4⟩, ⟨2280,2,0,7⟩, ⟨2579,1,10,11⟩,
   ⟨2595,2,3,1⟩, ⟨2610,1,3,4⟩, ⟨2636,1,10,9⟩, ⟨2700,2,3,3⟩, ⟨2760,1,3,6⟩,
   ⟨2833,1,7,11⟩, ⟨2850,2,1,9⟩, ⟨2952,1,1,8⟩, ⟨3093,1,4,11⟩, ⟨3114,1,4,10⟩,
   ⟨3141,2,9,2⟩, ⟨3156,1,5,11⟩, ⟨3210,2,9,3⟩, ⟨3240,1,5,10⟩, ⟨3345,1,1,11⟩,
   ⟨3396,2,1,10⟩, ⟨3464,1,7,8⟩, ⟨3618,1,1,10⟩, ⟨3652,1,7,9⟩, ⟨3720,2,1,11⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_0 : masksAt 0 = r0.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_0a : (r0.take 50).all recordGood = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_0b : (r0.drop 50).all recordGood = true := by decide +kernel
theorem checked_0 : r0.all recordGood = true := by
  have full : r0.take 50++r0.drop 50=r0 := List.take_append_drop 50 r0
  rw [← full,List.all_append,checked_0a,checked_0b] <;> rfl
def r1 : List Record :=
  [⟨4119,2,0,0⟩, ⟨4123,1,6,3⟩, ⟨4125,1,0,3⟩, ⟨4149,2,5,4⟩, ⟨4154,1,8,3⟩,
   ⟨4179,2,11,4⟩, ⟨4188,1,2,3⟩, ⟨4209,0,0,4⟩, ⟨4210,2,10,4⟩, ⟨4212,2,4,4⟩,
   ⟨4273,2,16,4⟩, ⟨4274,2,8,5⟩, ⟨4280,1,14,3⟩, ⟨4305,2,17,4⟩, ⟨4308,2,2,6⟩,
   ⟨4312,1,12,3⟩, ⟨4359,2,1,0⟩, ⟨4363,1,7,3⟩, ⟨4365,1,1,3⟩, ⟨4464,2,1,4⟩,
   ⟨4528,1,7,7⟩, ⟨4560,1,1,7⟩, ⟨4869,2,3,8⟩, ⟨4874,1,10,3⟩, ⟨4944,1,3,9⟩,
   ⟨5379,2,9,8⟩, ⟨5388,1,4,3⟩, ⟨5424,1,5,5⟩, ⟨5889,0,0,8⟩, ⟨5890,2,8,8⟩,
   ⟨5892,2,2,8⟩, ⟨5904,2,0,8⟩, ⟨6913,2,16,8⟩, ⟨6914,2,10,9⟩, ⟨6920,1,12,12⟩,
   ⟨6928,1,6,11⟩, ⟨7425,2,17,8⟩, ⟨7428,2,4,10⟩, ⟨7432,1,14,12⟩, ⟨7440,1,0,11⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_1 : masksAt 1 = r1.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_1 : r1.all recordGood = true := by decide +kernel
def r2 : List Record :=
  [⟨8231,1,6,2⟩, ⟨8235,2,0,1⟩, ⟨8238,1,0,2⟩, ⟨8245,1,8,2⟩, ⟨8250,2,5,5⟩,
   ⟨8305,2,8,4⟩, ⟨8306,2,16,5⟩, ⟨8308,1,14,2⟩, ⟨8355,2,11,5⟩, ⟨8364,1,2,2⟩,
   ⟨8369,2,10,5⟩, ⟨8370,0,0,5⟩, ⟨8376,2,4,5⟩, ⟨8418,2,17,5⟩, ⟨8420,1,12,2⟩,
   ⟨8424,2,2,7⟩, ⟨8711,1,7,2⟩, ⟨8715,2,1,1⟩, ⟨8718,1,1,2⟩, ⟨8816,1,7,6⟩,
   ⟨8880,2,1,5⟩, ⟨8928,1,1,6⟩, ⟨8965,1,10,2⟩, ⟨8970,2,3,9⟩, ⟨9120,1,3,8⟩,
   ⟨9985,2,10,8⟩, ⟨9986,2,16,9⟩, ⟨9988,1,12,13⟩, ⟨10016,1,6,10⟩, ⟨10755,2,9,9⟩,
   ⟨10764,1,4,2⟩, ⟨10800,1,5,4⟩, ⟨11009,2,8,9⟩, ⟨11010,0,0,9⟩, ⟨11016,2,2,9⟩,
   ⟨11040,2,0,9⟩, ⟨11778,2,17,9⟩, ⟨11780,1,14,13⟩, ⟨11784,2,4,11⟩, ⟨11808,1,0,10⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_2 : masksAt 2 = r2.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_2 : r2.all recordGood = true := by decide +kernel
def r3 : List Record :=
  [⟨12309,1,5,13⟩, ⟨12330,1,5,12⟩, ⟨12369,2,9,4⟩, ⟨12372,1,4,13⟩, ⟨12450,2,9,5⟩,
   ⟨12456,1,4,12⟩, ⟨12549,1,3,13⟩, ⟨12624,2,3,12⟩, ⟨12704,1,10,7⟩, ⟨12810,1,3,12⟩,
   ⟨12880,1,10,6⟩, ⟨12960,2,3,13⟩, ⟨13569,2,11,8⟩, ⟨13572,1,2,13⟩, ⟨13584,2,5,12⟩,
   ⟨13600,1,8,10⟩, ⟨14850,2,11,9⟩, ⟨14856,1,2,12⟩, ⟨14864,1,8,11⟩, ⟨14880,2,5,13⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_3 : masksAt 3 = r3.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_3 : r3.all recordGood = true := by decide +kernel
def r4 : List Record :=
  [⟨16455,1,0,1⟩, ⟨16461,2,0,2⟩, ⟨16462,1,6,1⟩, ⟨16467,1,2,1⟩, ⟨16476,2,11,6⟩,
   ⟨16497,2,2,4⟩, ⟨16498,1,12,1⟩, ⟨16500,2,17,6⟩, ⟨16581,2,5,6⟩, ⟨16586,1,8,1⟩,
   ⟨16593,2,4,6⟩, ⟨16596,0,0,6⟩, ⟨16600,2,10,6⟩, ⟨16610,1,14,1⟩, ⟨16612,2,16,6⟩,
   ⟨16616,2,8,7⟩, ⟨17415,1,1,1⟩, ⟨17421,2,1,2⟩, ⟨17422,1,7,1⟩, ⟨17520,1,1,5⟩,
   ⟨17616,2,1,6⟩, ⟨17632,1,7,5⟩, ⟨17667,1,4,1⟩, ⟨17676,2,9,10⟩, ⟨17856,1,5,7⟩,
   ⟨18177,2,4,8⟩, ⟨18178,1,14,14⟩, ⟨18180,2,17,10⟩, ⟨18240,1,0,9⟩, ⟨19461,2,3,10⟩,
   ⟨19466,1,10,1⟩, ⟨19536,1,3,11⟩, ⟨19713,2,2,10⟩, ⟨19716,0,0,10⟩, ⟨19720,2,8,10⟩,
   ⟨19776,2,0,10⟩, ⟨19970,1,12,14⟩, ⟨19972,2,16,10⟩, ⟨19976,2,10,11⟩, ⟨20032,1,6,9⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_4 : masksAt 4 = r4.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_4 : r4.all recordGood = true := by decide +kernel
def r5 : List Record :=
  [⟨20499,1,3,1⟩, ⟨20529,2,3,4⟩, ⟨20530,1,10,14⟩, ⟨20556,1,3,3⟩, ⟨20676,2,3,6⟩,
   ⟨20680,1,10,12⟩, ⟨20739,1,5,1⟩, ⟨20784,2,9,12⟩, ⟨20928,1,4,7⟩, ⟨21249,2,5,8⟩,
   ⟨21250,1,8,14⟩, ⟨21264,2,11,12⟩, ⟨21312,1,2,9⟩, ⟨21516,1,5,3⟩, ⟨21552,1,4,5⟩,
   ⟨21696,2,9,14⟩, ⟨23556,2,5,10⟩, ⟨23560,1,8,12⟩, ⟨23568,1,2,11⟩, ⟨23616,2,11,14⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_5 : masksAt 5 = r5.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_5 : r5.all recordGood = true := by decide +kernel
def r6 : List Record :=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_6 : masksAt 6 = r6.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_6 : r6.all recordGood = true := by decide +kernel
def r7 : List Record :=
  [⟨28689,2,1,12⟩, ⟨28706,1,7,14⟩, ⟨28740,1,1,13⟩, ⟨28929,2,0,12⟩, ⟨28944,0,0,12⟩,
   ⟨28960,2,8,12⟩, ⟨28992,2,2,12⟩, ⟨29186,1,6,14⟩, ⟨29200,2,10,12⟩, ⟨29216,2,16,13⟩,
   ⟨29248,1,12,9⟩, ⟨29700,1,0,13⟩, ⟨29712,2,4,12⟩, ⟨29728,1,14,10⟩, ⟨29760,2,17,14⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_7 : masksAt 7 = r7.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_7 : r7.all recordGood = true := by decide +kernel
def r8 : List Record :=
  [⟨32907,1,0,0⟩, ⟨32909,1,6,0⟩, ⟨32910,2,0,3⟩, ⟨32931,1,2,0⟩, ⟨32940,2,11,7⟩,
   ⟨32945,1,12,0⟩, ⟨32946,2,2,5⟩, ⟨32952,2,17,7⟩, ⟨32965,1,8,0⟩, ⟨32970,2,5,7⟩,
   ⟨32977,1,14,0⟩, ⟨32980,2,8,6⟩, ⟨32984,2,16,7⟩, ⟨32994,2,4,7⟩, ⟨32996,2,10,7⟩,
   ⟨33000,0,0,7⟩, ⟨34827,1,1,0⟩, ⟨34829,1,7,0⟩, ⟨34830,2,1,3⟩, ⟨34992,1,1,4⟩,
   ⟨35024,1,7,4⟩, ⟨35040,2,1,7⟩, ⟨35331,1,4,0⟩, ⟨35340,2,9,11⟩, ⟨35520,1,5,6⟩,
   ⟨35585,1,14,15⟩, ⟨35586,2,4,9⟩, ⟨35592,2,17,11⟩, ⟨35712,1,0,8⟩, ⟨35845,1,10,0⟩,
   ⟨35850,2,3,11⟩, ⟨36000,1,3,10⟩, ⟨36097,1,12,15⟩, ⟨36100,2,10,10⟩, ⟨36104,2,16,11⟩,
   ⟨36224,1,6,8⟩, ⟨36354,2,2,11⟩, ⟨36356,2,8,11⟩, ⟨36360,0,0,11⟩, ⟨36480,2,0,11⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_8 : masksAt 8 = r8.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_8 : r8.all recordGood = true := by decide +kernel
def r9 : List Record :=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_9 : masksAt 9 = r9.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_9 : r9.all recordGood = true := by decide +kernel
def r10 : List Record :=
  [⟨40995,1,3,0⟩, ⟨41009,1,10,15⟩, ⟨41010,2,3,5⟩, ⟨41100,1,3,2⟩, ⟨41156,1,10,13⟩,
   ⟨41160,2,3,7⟩, ⟨41475,1,5,0⟩, ⟨41520,2,9,13⟩, ⟨41664,1,4,6⟩, ⟨41729,1,8,15⟩,
   ⟨41730,2,5,9⟩, ⟨41760,2,11,13⟩, ⟨41856,1,2,8⟩, ⟨43020,1,5,2⟩, ⟨43056,1,4,4⟩,
   ⟨43200,2,9,15⟩, ⟨44036,1,8,13⟩, ⟨44040,2,5,11⟩, ⟨44064,1,2,10⟩, ⟨44160,2,11,15⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_10 : masksAt 10 = r10.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_10 : r10.all recordGood = true := by decide +kernel
def r11 : List Record :=
  [⟨45073,1,7,15⟩, ⟨45090,2,1,13⟩, ⟨45192,1,1,12⟩, ⟨45313,1,6,15⟩, ⟨45328,2,16,12⟩,
   ⟨45344,2,10,13⟩, ⟨45440,1,12,8⟩, ⟨45570,2,0,13⟩, ⟨45584,2,8,13⟩, ⟨45600,0,0,13⟩,
   ⟨45696,2,2,13⟩, ⟨47112,1,0,12⟩, ⟨47120,1,14,11⟩, ⟨47136,2,4,13⟩, ⟨47232,2,17,15⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_11 : masksAt 11 = r11.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_11 : r11.all recordGood = true := by decide +kernel
def r12 : List Record :=
  [⟨49221,1,5,15⟩, ⟨49233,1,4,15⟩, ⟨49236,2,9,6⟩, ⟨49290,1,5,14⟩, ⟨49314,1,4,14⟩,
   ⟨49320,2,9,7⟩, ⟨50181,1,3,15⟩, ⟨50256,2,3,14⟩, ⟨50336,1,10,5⟩, ⟨50433,1,2,15⟩,
   ⟨50436,2,11,10⟩, ⟨50496,2,5,14⟩, ⟨50560,1,8,8⟩, ⟨51210,1,3,14⟩, ⟨51280,1,10,4⟩,
   ⟨51360,2,3,15⟩, ⟨51714,1,2,14⟩, ⟨51720,2,11,11⟩, ⟨51776,1,8,9⟩, ⟨51840,2,5,15⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_12 : masksAt 12 = r12.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_12 : r12.all recordGood = true := by decide +kernel
def r13 : List Record :=
  [⟨53265,1,1,15⟩, ⟨53316,2,1,14⟩, ⟨53384,1,7,12⟩, ⟨53505,1,0,15⟩, ⟨53520,2,17,12⟩,
   ⟨53568,2,4,14⟩, ⟨53632,1,14,8⟩, ⟨54276,2,0,14⟩, ⟨54288,2,2,14⟩, ⟨54336,0,0,14⟩,
   ⟨54400,2,8,14⟩, ⟨55304,1,6,12⟩, ⟨55312,1,12,11⟩, ⟨55360,2,10,14⟩, ⟨55424,2,16,15⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_13 : masksAt 13 = r13.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_13 : r13.all recordGood = true := by decide +kernel
def r14 : List Record :=
  [⟨57378,1,1,14⟩, ⟨57412,1,7,13⟩, ⟨57480,2,1,15⟩, ⟨57858,1,0,14⟩, ⟨57888,2,17,13⟩,
   ⟨57920,1,14,9⟩, ⟨57984,2,4,15⟩, ⟨58372,1,6,13⟩, ⟨58400,1,12,10⟩, ⟨58432,2,16,14⟩,
   ⟨58496,2,10,15⟩, ⟨59400,2,0,15⟩, ⟨59424,2,2,15⟩, ⟨59456,2,8,15⟩, ⟨59520,0,0,15⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_14 : masksAt 14 = r14.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_14 : r14.all recordGood = true := by decide +kernel
def r15 : List Record :=
  []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem matching_15 : masksAt 15 = r15.map Record.word := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 500000 in
theorem checked_15 : r15.all recordGood = true := by decide +kernel

def chart : List (List Record) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]

theorem chunk_resolution (j : Nat) (h : j<16) :
    masksAt j=((chart[j]?.getD []).map Record.word) ∧ (chart[j]?.getD []).all recordGood=true := by
  let R : Nat → Prop := fun k => masksAt k=((chart[k]?.getD []).map Record.word) ∧ (chart[k]?.getD []).all recordGood=true
  have h0 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.empty R
  have h1 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 0 h0 (show R 0 from ⟨matching_0,checked_0⟩)
  have h2 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 1 h1 (show R 1 from ⟨matching_1,checked_1⟩)
  have h3 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 2 h2 (show R 2 from ⟨matching_2,checked_2⟩)
  have h4 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 3 h3 (show R 3 from ⟨matching_3,checked_3⟩)
  have h5 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 4 h4 (show R 4 from ⟨matching_4,checked_4⟩)
  have h6 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 5 h5 (show R 5 from ⟨matching_5,checked_5⟩)
  have h7 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 6 h6 (show R 6 from ⟨matching_6,checked_6⟩)
  have h8 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 7 h7 (show R 7 from ⟨matching_7,checked_7⟩)
  have h9 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 8 h8 (show R 8 from ⟨matching_8,checked_8⟩)
  have h10 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 9 h9 (show R 9 from ⟨matching_9,checked_9⟩)
  have h11 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 10 h10 (show R 10 from ⟨matching_10,checked_10⟩)
  have h12 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 11 h11 (show R 11 from ⟨matching_11,checked_11⟩)
  have h13 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 12 h12 (show R 12 from ⟨matching_12,checked_12⟩)
  have h14 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 13 h13 (show R 13 from ⟨matching_13,checked_13⟩)
  have h15 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 14 h14 (show R 14 from ⟨matching_14,checked_14⟩)
  have h16 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 15 h15 (show R 15 from ⟨matching_15,checked_15⟩)
  exact h16 j h

theorem exact_base_mask_count :
    (((pick 16 5).filter spans).length = 400) := by
  have rawWidth : (columnDrop 12 4 5).length=16 :=
    column_width 12 4 5 (by decide)
  have chartWidth : chart.length=16 := rfl
  have same : (columnDrop 12 4 5).map (List.filter spans)=
      chart.map (List.map Record.word) := by
    refine List.ext_getElem (by rw [List.length_map,List.length_map,rawWidth,chartWidth]) ?_
    intro j first second
    have lj : j < (columnDrop 12 4 5).length := by simpa only [List.length_map] using first
    have cj : j < chart.length := by simpa only [List.length_map] using second
    have cap : j<16 := by simpa only [rawWidth] using lj
    have equival := (chunk_resolution j cap).1
    unfold masksAt at equival
    rw [direct_column_lookup 12 4 5 j (by decide) cap,
      List.getElem?_eq_getElem lj,List.getElem?_eq_getElem cj] at equival
    simpa only [List.getElem_map,Option.getD_some] using equival
  rw [← column_flatten 12 5 4,List.filter_flatten,same]
  simp only [List.length_flatten,List.map_map,Function.comp_def,List.length_map]
  decide +kernel

theorem mask_origin (m : Nat) (good : m∈(pick 16 5).filter spans) :
    ∃ r∈seeds, ∃ p∈axisPerms, ∃ t∈List.range 16, placedMask r p t=m := by
  obtain ⟨hraw,span⟩ := List.mem_filter.mp good
  have inRaw : m∈(columnDrop 12 4 5).flatten := by
    rw [column_flatten]
    exact hraw
  obtain ⟨L,lIn,mIn⟩ := List.mem_flatten.mp inRaw
  obtain ⟨j,jb,atIndex⟩ := List.mem_iff_getElem.mp lIn
  have cap : j<16 := by
    have len : (columnDrop 12 4 5).length=16 := column_width 12 4 5 (by decide)
    rwa [len] at jb
  have select : (columnDrop 12 4 5)[j]?.getD []=L := by
    rw [List.getElem?_eq_getElem jb]
    exact atIndex
  have z : m∈masksAt j := by
    rw [masksAt,direct_column_lookup 12 4 5 j (by decide) cap,select]
    exact List.mem_filter.mpr ⟨mIn,span⟩
  obtain ⟨chartEq,cert⟩ := chunk_resolution j cap
  rw [chartEq] at z
  obtain ⟨r,rr,rm⟩ := List.mem_map.mp z
  have evidence := (List.all_eq_true.mp cert) r rr
  have turn : r.kind<3 ∧ r.perm<24 ∧ r.delta<16 ∧
      placedMask (seeds[r.kind]?.getD 0) (axisPerms[r.perm]?.getD []) r.delta=r.word := by
    simpa [recordGood,and_assoc] using evidence
  obtain ⟨kind,perm,delta,placed⟩ := turn
  have kk : r.kind<seeds.length := by exact kind
  have pp : r.perm<axisPerms.length := by exact perm
  refine ⟨seeds[r.kind]?.getD 0,?_,axisPerms[r.perm]?.getD [],?_,r.delta,?_ ,placed.trans rm⟩
  · rw [List.getElem?_eq_getElem kk]; exact List.getElem_mem kk
  · rw [List.getElem?_eq_getElem pp]; exact List.getElem_mem pp
  · exact List.mem_range.mpr delta

end PEqualNP.Outside.L_meta_57339_aux.Base400


namespace PEqualNP.Outside.L_meta_57339_aux.SeedPaths

open PEqualNP.Outside.L_meta_57339_aux.Base400 (starHoles pathHoles forkHoles)

structure Tree where
  hub : Nat
  parents : List Nat

def alive (m a x : Nat) : Bool := x < 16 && x != a && !(m.testBit x)
def link (x y : Nat) : Bool := ([1,2,4,8] : List Nat).contains (x ^^^ y)

def walkOK (m a : Nat) (t : Tree) : Nat → Nat → Bool
  | 0,x => alive m a x && x==t.hub
  | k+1,x => alive m a x &&
      (if x==t.hub then true else
        let y := t.parents[x]?.getD x
        link x y && walkOK m a t k y)

inductive Trail (m a : Nat) : Nat → Nat → Prop
  | nil (x : Nat) : alive m a x=true → Trail m a x x
  | cons (x y z : Nat) : alive m a x=true → link x y=true → Trail m a y z → Trail m a x z

theorem walk_sound (m a : Nat) (t : Tree) (k x : Nat) :
    walkOK m a t k x=true → Trail m a x t.hub := by
  induction k generalizing x with
  | zero =>
    intro cert
    have both := Bool.and_eq_true_iff.mp cert
    have same : x=t.hub := by simpa using both.2
    subst x
    exact .nil _ both.1
  | succ k ih =>
    intro cert
    have both := Bool.and_eq_true_iff.mp cert
    by_cases rooted : x=t.hub
    · subst x
      exact .nil _ both.1
    · have remain : link x (t.parents[x]?.getD x)=true ∧
          walkOK m a t k (t.parents[x]?.getD x)=true := by
        have eq : (x==t.hub)=false := by simp [rooted]
        simpa [eq, Bool.and_eq_true_iff] using both.2
      exact .cons _ _ _ both.1 remain.1 (ih _ remain.2)

def rootCheck (m : Nat) (D : List Tree) : Bool :=
  (List.range 16).all (fun a =>
    if m.testBit a then true else
      let t := D[a]?.getD ⟨0,[]⟩
      ((List.range 16).any (fun y => alive m a y && link a y)) &&
      ((List.range 16).all (fun x =>
        if alive m a x then walkOK m a t 16 x else true)))

def chart0 : List Tree :=
  [⟨0,[]⟩,
   ⟨0,[]⟩,
   ⟨0,[]⟩,
   ⟨5,[0,1,2,3,4,5,7,5,8,13,14,15,13,5,6,7]⟩,
   ⟨0,[]⟩,
   ⟨3,[0,1,2,3,4,5,7,3,8,11,11,3,14,15,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,6,3,8,11,11,3,13,5,15,7]⟩,
   ⟨3,[0,1,2,3,4,13,14,7,8,11,11,3,14,9,10,11]⟩,
   ⟨0,[]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,9,11,3,14,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,10,3,14,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,13,14,11,14,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,11,3,12,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,11,3,14,13,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,11,3,13,5,14,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,11,3,14,5,6,15]⟩]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 650000 in
theorem check0 : rootCheck starHoles chart0=true := by decide +kernel

def chart1 : List Tree :=
  [⟨0,[]⟩,
   ⟨0,[]⟩,
   ⟨4,[0,1,2,3,4,4,4,7,12,13,14,9,4,5,6,15]⟩,
   ⟨0,[]⟩,
   ⟨2,[0,1,2,3,4,13,2,7,10,11,2,10,14,12,6,15]⟩,
   ⟨2,[0,1,2,3,6,5,2,7,10,11,2,10,4,12,6,15]⟩,
   ⟨2,[0,1,2,3,12,13,6,7,10,11,2,10,8,9,10,15]⟩,
   ⟨0,[]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,8,11,2,10,4,5,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,10,9,2,10,4,5,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,12,13,10,9,4,5,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,10,8,2,11,4,5,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,10,11,2,10,12,5,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,10,11,2,10,4,13,6,15]⟩,
   ⟨2,[0,1,2,3,6,4,2,7,10,11,2,10,4,5,14,15]⟩,
   ⟨0,[]⟩]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 650000 in
theorem check1 : rootCheck pathHoles chart1=true := by decide +kernel

def chart2 : List Tree :=
  [⟨0,[]⟩,
   ⟨0,[]⟩,
   ⟨0,[]⟩,
   ⟨5,[0,1,2,3,4,5,7,5,9,13,14,15,12,5,6,7]⟩,
   ⟨0,[]⟩,
   ⟨3,[0,1,2,3,4,5,7,3,10,11,11,3,12,15,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,6,3,10,11,11,3,12,5,15,7]⟩,
   ⟨3,[0,1,2,3,4,13,14,7,10,11,11,3,12,9,10,11]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,8,11,11,3,12,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,10,9,11,3,12,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,9,11,10,3,12,5,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,10,13,14,11,12,5,6,7]⟩,
   ⟨0,[]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,10,11,11,3,12,13,6,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,10,11,11,3,12,5,14,7]⟩,
   ⟨3,[0,1,2,3,4,7,7,3,10,11,11,3,12,5,6,15]⟩]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 650000 in
theorem check2 : rootCheck forkHoles chart2=true := by decide +kernel

theorem numerical_template_paths (m a : Nat) (source : m∈[starHoles,pathHoles,forkHoles])
    (aBound : a<16) (aPresent : m.testBit a=false) :
    (∃ y, alive m a y=true ∧ link a y=true) ∧
    ∃ hub, ∀ x, alive m a x=true → Trail m a x hub := by
  have chart : ∃ D, rootCheck m D=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at source
    rcases source with h | h | h <;> subst m
    · exact ⟨chart0,check0⟩
    · exact ⟨chart1,check1⟩
    · exact ⟨chart2,check2⟩
  obtain ⟨D,checked⟩ := chart
  unfold rootCheck at checked
  have c := (List.all_eq_true.mp checked) a (List.mem_range.mpr aBound)
  rw [aPresent] at c
  have check : ((List.range 16).any (fun y => alive m a y && link a y))=true ∧
      ((List.range 16).all (fun x => if alive m a x then walkOK m a (D[a]?.getD ⟨0,[]⟩) 16 x else true))=true :=
    Bool.and_eq_true_iff.mp c
  constructor
  · obtain ⟨y,_,hy⟩ := List.any_eq_true.mp check.1
    exact ⟨y,Bool.and_eq_true_iff.mp hy⟩
  · let t := D[a]?.getD ⟨0,[]⟩
    refine ⟨t.hub,?_⟩
    intro x xLive
    have facts : x<16 ∧ x≠a ∧ m.testBit x=false := by
      simpa [alive,Bool.and_eq_true_iff,and_assoc] using xLive
    have bound := facts.1
    have steps := (List.all_eq_true.mp check.2) x (List.mem_range.mpr bound)
    rw [xLive] at steps
    exact walk_sound m a t 16 x steps

end PEqualNP.Outside.L_meta_57339_aux.SeedPaths

namespace PEqualNP.Outside.L_meta_57339_aux.PermCube

open PEqualNP.Outside.L_meta_57339_aux.Base400 (axisPerms shuffled placedMask)
open PEqualNP.Outside.L_meta_57339_aux.SeedPaths (link)

def inversePerms : List (List Nat) :=
  [[0,1,2,3], [0,1,3,2], [0,2,1,3], [0,3,1,2], [0,2,3,1], [0,3,2,1], [1,0,2,3], [1,0,3,2], [2,0,1,3], [3,0,1,2], [2,0,3,1], [3,0,2,1], [1,2,0,3], [1,3,0,2], [2,1,0,3], [3,1,0,2], [2,3,0,1], [3,2,0,1], [1,2,3,0], [1,3,2,0], [2,1,3,0], [3,1,2,0], [2,3,1,0], [3,2,1,0]]

def goodPerm (p q : List Nat) : Bool :=
  (List.range 16).all (fun x => shuffled p x<16 &&
    shuffled q (shuffled p x)==x &&
    ([1,2,4,8] : List Nat).all (fun d =>
      link (shuffled p x) (shuffled p (x^^^d))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert0 : goodPerm (axisPerms[0]?.getD []) (inversePerms[0]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert1 : goodPerm (axisPerms[1]?.getD []) (inversePerms[1]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert2 : goodPerm (axisPerms[2]?.getD []) (inversePerms[2]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert3 : goodPerm (axisPerms[3]?.getD []) (inversePerms[3]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert4 : goodPerm (axisPerms[4]?.getD []) (inversePerms[4]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert5 : goodPerm (axisPerms[5]?.getD []) (inversePerms[5]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert6 : goodPerm (axisPerms[6]?.getD []) (inversePerms[6]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert7 : goodPerm (axisPerms[7]?.getD []) (inversePerms[7]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert8 : goodPerm (axisPerms[8]?.getD []) (inversePerms[8]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert9 : goodPerm (axisPerms[9]?.getD []) (inversePerms[9]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert10 : goodPerm (axisPerms[10]?.getD []) (inversePerms[10]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert11 : goodPerm (axisPerms[11]?.getD []) (inversePerms[11]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert12 : goodPerm (axisPerms[12]?.getD []) (inversePerms[12]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert13 : goodPerm (axisPerms[13]?.getD []) (inversePerms[13]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert14 : goodPerm (axisPerms[14]?.getD []) (inversePerms[14]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert15 : goodPerm (axisPerms[15]?.getD []) (inversePerms[15]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert16 : goodPerm (axisPerms[16]?.getD []) (inversePerms[16]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert17 : goodPerm (axisPerms[17]?.getD []) (inversePerms[17]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert18 : goodPerm (axisPerms[18]?.getD []) (inversePerms[18]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert19 : goodPerm (axisPerms[19]?.getD []) (inversePerms[19]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert20 : goodPerm (axisPerms[20]?.getD []) (inversePerms[20]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert21 : goodPerm (axisPerms[21]?.getD []) (inversePerms[21]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert22 : goodPerm (axisPerms[22]?.getD []) (inversePerms[22]?.getD [])=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 180000 in
private theorem cert23 : goodPerm (axisPerms[23]?.getD []) (inversePerms[23]?.getD [])=true := by decide +kernel

private theorem at_perm (j : Nat) (h : j<24) :
    goodPerm (axisPerms[j]?.getD []) (inversePerms[j]?.getD [])=true := by
  let R : Nat → Prop := fun k => goodPerm (axisPerms[k]?.getD []) (inversePerms[k]?.getD [])=true
  have h0 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.empty R
  have h1 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 0 h0 (show R 0 from cert0)
  have h2 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 1 h1 (show R 1 from cert1)
  have h3 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 2 h2 (show R 2 from cert2)
  have h4 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 3 h3 (show R 3 from cert3)
  have h5 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 4 h4 (show R 4 from cert4)
  have h6 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 5 h5 (show R 5 from cert5)
  have h7 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 6 h6 (show R 6 from cert6)
  have h8 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 7 h7 (show R 7 from cert7)
  have h9 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 8 h8 (show R 8 from cert8)
  have h10 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 9 h9 (show R 9 from cert9)
  have h11 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 10 h10 (show R 10 from cert10)
  have h12 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 11 h11 (show R 11 from cert11)
  have h13 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 12 h12 (show R 12 from cert12)
  have h14 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 13 h13 (show R 13 from cert13)
  have h15 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 14 h14 (show R 14 from cert14)
  have h16 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 15 h15 (show R 15 from cert15)
  have h17 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 16 h16 (show R 16 from cert16)
  have h18 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 17 h17 (show R 17 from cert17)
  have h19 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 18 h18 (show R 18 from cert18)
  have h20 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 19 h19 (show R 19 from cert19)
  have h21 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 20 h20 (show R 20 from cert20)
  have h22 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 21 h21 (show R 21 from cert21)
  have h23 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 22 h22 (show R 22 from cert22)
  have h24 := PEqualNP.Outside.L_meta_57339_aux.BoundedCertificate.snoc R 23 h23 (show R 23 from cert23)
  exact h24 j h

theorem certified_perm (p : List Nat) (h : p∈axisPerms) :
    (∀ x, x<16 → shuffled p x<16) ∧
    (∀ x y, x<16 → y<16 → shuffled p x=shuffled p y → x=y) ∧
    (∀ x y, x<16 → link x y=true → link (shuffled p x) (shuffled p y)=true) := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
  have bound : j<24 := hj
  let q := inversePerms[j]?.getD []
  have checked := at_perm j bound
  rw [List.getElem?_eq_getElem hj] at checked
  change goodPerm (axisPerms[j]'hj) q=true at checked
  rw [eq] at checked
  have row (x) (xb : x<16) :
      shuffled p x<16 ∧ shuffled q (shuffled p x)=x ∧
        ∀ d∈([1,2,4,8] : List Nat), link (shuffled p x) (shuffled p (x^^^d))=true := by
    simpa [goodPerm,Bool.and_eq_true_iff,List.all_eq_true,and_assoc] using
      (List.all_eq_true.mp checked) x (List.mem_range.mpr xb)
  refine ⟨fun x xb => (row x xb).1,?_,?_⟩
  · intro x y xb yb same
    rw [← (row x xb).2.1,← (row y yb).2.1,same]
  · intro x y xb near
    have d : x^^^y ∈ ([1,2,4,8] : List Nat) := by simpa [link] using near
    have e : x^^^(x^^^y)=y := by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    simpa only [e] using (row x xb).2.2 (x^^^y) d

def move (p : List Nat) (t x : Nat) : Nat := shuffled p x ^^^ t

theorem move_bound (p : List Nat) (ok : p∈axisPerms) (t x : Nat) (tb : t<16) (xb : x<16) :
    move p t x<16 := Nat.xor_lt_two_pow (n:=4) ((certified_perm p ok).1 x xb) tb

theorem move_injective (p : List Nat) (ok : p∈axisPerms) (t x y : Nat) (xb : x<16) (yb : y<16)
    (eq : move p t x=move p t y) : x=y := by
  have k := congrArg (fun s => s^^^t) eq
  apply (certified_perm p ok).2.1 x y xb yb
  simpa only [move,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using k

private theorem xor_cross (a b t : Nat) : (a^^^t)^^^(b^^^t)=a^^^b := by
  rw [Nat.xor_assoc, Nat.xor_comm b t, ← Nat.xor_assoc t t b, Nat.xor_self, Nat.zero_xor]

theorem move_link (p : List Nat) (ok : p∈axisPerms) (t x y : Nat) (xb : x<16)
    (near : link x y=true) : link (move p t x) (move p t y)=true := by
  have adjusted := (certified_perm p ok).2.2 x y xb near
  unfold link at adjusted ⊢
  unfold move
  rwa [xor_cross]

private theorem shift_one (u j : Nat) : (1 <<< u).testBit j = decide (u=j) := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

private theorem fold_mask (L : List Nat) (m z : Nat) (f : Nat→Nat) (j : Nat) :
    ((L.foldl (fun a x => if m.testBit x then a ||| (1 <<< f x) else a) z).testBit j=true) ↔
      z.testBit j=true ∨ ∃ x∈L, m.testBit x=true ∧ f x=j := by
  induction L generalizing z with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    cases e : m.testBit a
    · simp [e]
    · simp only [e,ite_true,Nat.testBit_or,shift_one]
      simp [e,or_assoc]

theorem bit_at_move (m : Nat) (p : List Nat) (ok : p∈axisPerms) (t x : Nat) (xb : x<16) :
    (placedMask m p t).testBit (move p t x)=m.testBit x := by
  have holds : (placedMask m p t).testBit (move p t x)=true ↔ m.testBit x=true := by
    unfold placedMask
    rw [fold_mask]
    constructor
    · rintro (zero | ⟨y,hy,bits,eq⟩)
      · simp at zero
      · have yb := List.mem_range.mp hy
        have same := move_injective p ok t y x yb xb eq
        exact same ▸ bits
    · intro hx
      exact Or.inr ⟨x,List.mem_range.mpr xb,hx,rfl⟩
  cases b₀ : (placedMask m p t).testBit (move p t x) <;> cases b₁ : m.testBit x <;>
    simp [b₀,b₁] at holds ⊢

end PEqualNP.Outside.L_meta_57339_aux.PermCube

namespace PEqualNP.Outside.L_meta_57339_aux.Base400

def packed (p : Nat→Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if p n then packed p n ||| 2^n else packed p n

theorem packed_bound (p : Nat→Bool) (n : Nat) : packed p n < 2^n := by
  induction n with
  | zero => change (0:Nat)<1; decide
  | succ n ih =>
    unfold packed
    rw [Nat.pow_succ]
    split
    · rw [Nat.or_two_pow_eq_add_of_lt ih]
      omega
    · omega

theorem packed_bits (p : Nat→Bool) (n j : Nat) (h : j<n) :
    (packed p n).testBit j=p j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : j=n
    · subst j
      have old := Nat.testBit_lt_two_pow (packed_bound p n)
      cases bn : p n <;> simp [packed,bn,old,Nat.testBit_two_pow_self]
    · have less : j<n := by omega
      have off : (2^n).testBit j=false := Nat.testBit_two_pow_of_ne (fun e => last e.symm)
      cases bn : p n <;> simp [packed,bn,ih less,off]

private theorem pick_left (n k m : Nat) (hm : m∈pick n k) : m∈pick (n+1) k := by
  cases k with
  | zero => cases n <;> simpa [pick] using hm
  | succ k =>
    change m∈pick n (k+1) ++ (pick n k).map (fun z => z+2^n)
    exact List.mem_append.mpr (Or.inl hm)

theorem packed_pick (p : Nat→Bool) (n : Nat) :
    packed p n∈pick n ((List.range n).countP p) := by
  induction n with
  | zero => simp [packed,pick]
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton]
    by_cases good : p n=true
    · rw [if_pos good,packed,if_pos good,Nat.or_two_pow_eq_add_of_lt (packed_bound p n)]
      change (packed p n+2^n)∈pick n ((List.range n).countP p+1) ++
        (pick n ((List.range n).countP p)).map (fun z => z+2^n)
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨packed p n,ih,rfl⟩))
    · rw [if_neg good,Nat.add_zero,packed,if_neg good]
      exact pick_left _ _ _ ih

end PEqualNP.Outside.L_meta_57339_aux.Base400

namespace PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Base400 (packed packed_bound packed_bits packed_pick pick spans directions)
open PEqualNP.Outside.L_meta_57339_aux.NibbleCode (W4 encode coding add_direction index_bit)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

def hasCode (B : Finset (Fin 16)) (v : Nat) : Bool :=
  if h : v<16 then decide ((⟨v,h⟩ : Fin 16)∈B) else false

lemma hasCode_fin (B : Finset (Fin 16)) (v : Fin 16) :
    hasCode B v.val=decide (v∈B) := by simp [hasCode,v.isLt]

def dataMask (B : Finset (Fin 16)) : Nat := packed (hasCode B) 16

lemma mask_bit (B : Finset (Fin 16)) (v : Fin 16) :
    (dataMask B).testBit v.val=decide (v∈B) :=
  (packed_bits (hasCode B) 16 v.val v.isLt).trans (hasCode_fin B v)

lemma mask_range (B : Finset (Fin 16)) : dataMask B<65536 :=
  packed_bound (hasCode B) 16

theorem mask_count (B : Finset (Fin 16)) : dataMask B∈pick 16 B.card := by
  have listE : List.range 16=(List.finRange 16).map (fun v : Fin 16 => v.val) := by decide
  have count : (List.range 16).countP (hasCode B)=B.card := by
    rw [listE,List.countP_map,List.countP_eq_length_filter]
    let F := (List.finRange 16).filter (fun v : Fin 16 => hasCode B v.val)
    have distinct : F.Nodup := (List.nodup_finRange 16).filter _
    have same : F.toFinset=B := by
      ext v
      simp [F,List.mem_finRange,hasCode_fin]
    change F.length=B.card
    rw [← List.toFinset_card_of_nodup distinct,same]
  rw [← count]
  exact packed_pick (hasCode B) 16

def holeCode (B : Finset W4) : Nat := dataMask (B.image encode)

lemma holeCode_bits (B : Finset W4) (x : W4) :
    (holeCode B).testBit (encode x).val = decide (x∈B) := by
  unfold holeCode
  rw [mask_bit]
  have same : encode x∈B.image encode ↔ x∈B := by
    constructor
    · intro hx
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hx
      have e : a=x := coding.injective eq
      exact e ▸ ha
    · exact Finset.mem_image_of_mem _
  simp only [same]

def lane (i : Fin 4) : Nat × Nat :=
  (2^i.val,([21845,13107,3855,255] : List Nat)[i.val]?.getD 0)

private theorem listDirection : directions=(List.finRange 4).map lane := by decide

set_option maxRecDepth 8000 in
private theorem window_bit_bank :
    (List.finRange 4).all (fun i => (List.finRange 16).all (fun c =>
      decide ((lane i).2.testBit c.val = !(c.val.testBit i.val)))) = true := by
  decide +kernel

private theorem window_bit (i : Fin 4) (c : Fin 16) :
    (lane i).2.testBit c.val = !(c.val.testBit i.val) := by
  have hit := List.all_eq_true.mp window_bit_bank i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp hit c (List.mem_finRange c))

theorem hole_directions (B : Finset W4) (hit : ∀ i : Fin 4, (pairLows B i).Nonempty) :
    spans (holeCode B)=true := by
  unfold spans
  rw [listDirection]
  apply List.all_eq_true.mpr
  intro e eL
  obtain ⟨i,im,rfl⟩ := List.mem_map.mp eL
  obtain ⟨x,hx⟩ := hit i
  obtain ⟨a,lo,b⟩ := Finset.mem_filter.mp hx
  have step : (encode (insert i x)).val=(lane i).1+(encode x).val := by
    simpa [lane,Nat.add_comm] using add_direction x i lo
  have lowMask : (lane i).2.testBit (encode x).val=true := by
    rw [window_bit,index_bit]
    simp [PEqualNP.Outside.L_meta_57339_aux.NibbleCode.bits,lo]
  have nonzero :
      ((holeCode B &&& (holeCode B >>> (lane i).1)) &&& (lane i).2).testBit (encode x).val=true := by
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,← step,
      holeCode_bits,holeCode_bits,lowMask]
    simp [a,b]
  have neq : ((holeCode B &&& (holeCode B >>> (lane i).1)) &&& (lane i).2)≠0 := by
    intro zero
    rw [zero] at nonzero
    simp at nonzero
  simpa using neq

theorem hole_mask_valid (B : Finset W4) (five : B.card=5)
    (hit : ∀ i : Fin 4, (pairLows B i).Nonempty) :
    holeCode B∈(pick 16 5).filter spans := by
  have injective : Function.Injective encode := coding.injective
  have card : (B.image encode).card=5 := by rw [Finset.card_image_of_injective _ injective,five]
  have at5 := mask_count (B.image encode)
  rw [card] at at5
  exact List.mem_filter.mpr ⟨at5,hole_directions B hit⟩

end
end PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

namespace PEqualNP.Outside.L_meta_57339_aux.BaseFour

open Classical
open scoped BigOperators
open PEqualNP.Outside.L_meta_57339_aux.VertexGluing (resilient cutEdge edge agree)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
open PEqualNP.Outside.L_meta_57339_aux.Base400 (pick spans seeds axisPerms placedMask)
open PEqualNP.Outside.L_meta_57339_aux.SeedPaths (alive link Trail)
open PEqualNP.Outside.L_meta_57339_aux.PermCube (move)
open PEqualNP.Outside.L_meta_57339_aux.NibbleCode (W4 encode decode coding decode_encode encode_decode)
open PEqualNP.Outside.L_meta_57339_aux.BaseSetMask (holeCode holeCode_bits hole_mask_valid)
open PEqualNP.Outside.L_meta_57339_aux.Compression (layer low margin supportWeight base_criterion)
noncomputable section

structure NumericReceipts where
  origin : ∀ m : Nat, m∈(pick 16 5).filter spans →
    ∃ r∈seeds, ∃ p∈axisPerms, ∃ t∈List.range 16, placedMask r p t=m
  template : ∀ m a : Nat, m∈seeds → a<16 → m.testBit a=false →
    (∃ y, alive m a y=true ∧ link a y=true) ∧
      ∃ hub, ∀ x, alive m a x=true → Trail m a x hub
  bounded : ∀ p : List Nat, p∈axisPerms → ∀ t x : Nat, t<16 → x<16 → move p t x<16
  inject : ∀ p : List Nat, p∈axisPerms → ∀ t x y : Nat, x<16 → y<16 →
      move p t x=move p t y → x=y
  adjacent : ∀ p : List Nat, p∈axisPerms → ∀ t x y : Nat, x<16 →
      link x y=true → link (move p t x) (move p t y)=true
  bits : ∀ m : Nat, ∀ p : List Nat, p∈axisPerms → ∀ t x : Nat, x<16 →
      (placedMask m p t).testBit (move p t x)=m.testBit x

private lemma clip_reverse (A : Finset W4) (a : W4) {x y : W4}
    (path : Relation.ReflTransGen (cutEdge A a) x y) :
    Relation.ReflTransGen (cutEdge A a) y x := by
  have step {u v} (h : cutEdge A a u v) : cutEdge A a v u := by
    obtain ⟨ua,va,un,vn,j,no,others⟩ := h
    exact ⟨va,ua,vn,un,j,fun h => no h.symm,fun k off => (others k off).symm⟩
  induction path with
  | refl => exact .refl
  | tail _ s ih => exact (Relation.ReflTransGen.single (step s)).trans ih

private lemma read_decode (x : Fin 16) (i : Fin 4) :
    i∈decode x ↔ x.val.testBit i.val=true := by simp [decode]

private lemma bit_edge (x y : Fin 16) (p : link x.val y.val=true) : edge (decode x) (decode y) := by
  have onList : (x.val^^^y.val)∈([1,2,4,8] : List Nat) := by simpa [link] using p
  have ex : ∃ i : Fin 4, x.val^^^y.val=2^i.val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at onList
    rcases onList with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  obtain ⟨i,e⟩ := ex
  have facts (j : Fin 4) :
      ((x.val^^^y.val).testBit j.val)=decide (i.val=j.val) := by rw [e,Nat.testBit_two_pow]
  refine ⟨i,?_,?_⟩
  · simp only [read_decode]
    have base := facts i
    rw [Nat.testBit_xor] at base
    cases bx : x.val.testBit i.val <;> cases by' : y.val.testBit i.val <;> simp [bx,by'] at base ⊢
  · intro j off
    simp only [read_decode]
    have ne : i.val≠j.val := fun e => off (Finset.mem_singleton.mpr ((Fin.ext e).symm))
    have base := facts j
    rw [Nat.testBit_xor] at base
    cases bx : x.val.testBit j.val <;> cases by' : y.val.testBit j.val <;> simp [bx,by',ne] at base ⊢

private lemma support_matches (A : Finset W4) (i : Fin 4) :
    margin i (supportWeight A)=(pairLows A i).card := by
  have exactLayer : (layer i).filter (fun x => x∈A ∧ insert i x∈A) = pairLows A i := by
    ext x
    simp only [layer,low,pairLows,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  unfold margin
  calc
    _ = (layer i).sum (fun x => if x∈A ∧ insert i x∈A then (1:Nat) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases lo : x∈A <;> by_cases hi : insert i x∈A <;> simp [supportWeight,lo,hi]
    _ = _ := by
      rw [← Finset.sum_filter,exactLayer]
      simp

private theorem trail_first {m a x z : Nat} (T : Trail m a x z) : alive m a x=true := by
  cases T with
  | nil _ h => exact h
  | cons _ _ _ h _ _ => exact h

theorem base_four_resilience (audit : NumericReceipts) (A : Finset W4)
    (size : A.card=11) (directions : ∀ i : Fin 4,(pairLows A i).card=4) : resilient A := by
  let B : Finset W4 := Finset.univ\A
  have five : B.card=5 := by
    have e := Finset.card_sdiff_of_subset (Finset.subset_univ A)
    simpa [B,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,size] using e
  have enough (i : Fin 4) : 4≤margin i (supportWeight A) := by
    rw [support_matches,directions]
  have other := (base_criterion A size).mp ⟨five,enough⟩
  have hit (i : Fin 4) : (pairLows B i).Nonempty := by
    have positive := other i
    change 1≤margin i (supportWeight B) at positive
    rw [support_matches] at positive
    exact Finset.card_pos.mp (by omega : 0<(pairLows B i).card)
  obtain ⟨m,mS,p,pS,t,tr,equals⟩ := audit.origin (holeCode B) (hole_mask_valid B five hit)
  let e : Fin 16 → Fin 16 := fun c => ⟨move p t c.val,
    audit.bounded p pS t c.val (List.mem_range.mp tr) c.isLt⟩
  let point : Fin 16→W4 := fun c => decode (e c)
  have eInj : Function.Injective e := by
    intro x y eq
    apply Fin.ext
    exact audit.inject p pS t x.val y.val x.isLt y.isLt (congrArg Fin.val eq)
  have pInj : Function.Injective point := coding.symm.injective.comp eInj
  have pOnto : Function.Surjective point := by
    intro x
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective eInj (encode x)
    exact ⟨y,by simpa only [point,hy,decode_encode]⟩
  have eqCode (c : Fin 16) : (encode (point c)).val=move p t c.val := by
    simp only [point,encode_decode,e]
  have maps (c : Fin 16) : point c∈A ↔ m.testBit c.val=false := by
    have b := audit.bits m p pS t c.val c.isLt
    rw [equals,← eqCode c,holeCode_bits] at b
    have q := Iff.of_eq (congrArg (fun d : Bool => d=false) b)
    simpa [B] using q
  have localEdge (x y : Fin 16) (xy : link x.val y.val=true) : edge (point x) (point y) :=
    bit_edge (e x) (e y) (audit.adjacent p pS t x.val y.val x.isLt xy)
  intro a aA
  obtain ⟨root,rootEq⟩ := pOnto a
  have good : m.testBit root.val=false := (maps root).mp (rootEq.symm ▸ aA)
  obtain ⟨⟨v,vGood,vEdge⟩,hub,paths⟩ := audit.template m root.val mS root.isLt good
  let sub (z : Nat) : Fin 16 := ⟨z%16,Nat.mod_lt _ (by decide)⟩
  let phys (z : Nat) : W4 := point (sub z)
  have modVal (z : Nat) (zb : z<16) : (sub z).val=z := Nat.mod_eq_of_lt zb
  have subFin (c : Fin 16) : sub c.val=c := Fin.ext (modVal c.val c.isLt)
  have aliveFacts (x : Nat) (h : alive m root.val x=true) :
      x<16 ∧ x≠root.val ∧ m.testBit x=false := by
    simpa [alive,Bool.and_eq_true_iff,and_assoc] using h
  have present (x : Nat) (h : alive m root.val x=true) : phys x∈A ∧ phys x≠a := by
    obtain ⟨xb,neq,bits⟩ := aliveFacts x h
    refine ⟨(maps (sub x)).mpr ?_,?_⟩
    · simpa [modVal x xb] using bits
    · intro eq
      have hi : sub x=root := pInj (eq.trans rootEq.symm)
      exact neq ((modVal x xb).symm.trans (congrArg Fin.val hi))
  constructor
  · have b := (aliveFacts v vGood).1
    have incident : edge (point root) (point (sub v)) := localEdge _ _ (by simpa [modVal v b] using vEdge)
    exact ⟨phys v,(present _ vGood).1,(present _ vGood).2,rootEq ▸ incident⟩
  · intro x xA y yA xa ya
    obtain ⟨s,hs⟩ := pOnto x
    obtain ⟨t',ht⟩ := pOnto y
    have seed (z : Fin 16) (h : point z∈A) (no : point z≠a) : alive m root.val z.val=true := by
      have eq : z.val≠root.val := fun ve => no ((congrArg point (Fin.ext ve)).trans rootEq)
      have live := (maps z).mp h
      simp [alive,eq,z.isLt,live]
    have sLive := seed s (hs.symm ▸ xA) (hs.symm ▸ xa)
    have tLive := seed t' (ht.symm ▸ yA) (ht.symm ▸ ya)
    have transport (l k : Nat) (go : Trail m root.val l k) : 
        Relation.ReflTransGen (cutEdge A a) (phys l) (phys k) := by
      induction go with
      | nil => exact .refl
      | cons u v w hu huv tail ih =>
        have hv := trail_first tail
        have step : edge (phys u) (phys v) := localEdge _ _ (by
          simpa [modVal u (aliveFacts u hu).1,modVal v (aliveFacts v hv).1] using huv)
        have one : cutEdge A a (phys u) (phys v) :=
          ⟨(present u hu).1,(present v hv).1,(present u hu).2,(present v hv).2,step⟩
        exact (Relation.ReflTransGen.single one).trans ih
    have left := transport _ _ (paths _ sLive)
    have right := transport _ _ (paths _ tLive)
    have total := left.trans (clip_reverse A a right)
    change Relation.ReflTransGen (cutEdge A a) (point (sub s.val)) (point (sub t'.val)) at total
    simpa only [subFin,hs,ht] using total

end
end PEqualNP.Outside.L_meta_57339_aux.BaseFour

namespace PEqualNP.Outside.L_meta_57339_aux.BaseFour

noncomputable section

def actual_receipts : NumericReceipts :=
  ⟨PEqualNP.Outside.L_meta_57339_aux.Base400.mask_origin,
    PEqualNP.Outside.L_meta_57339_aux.SeedPaths.numerical_template_paths,
    PEqualNP.Outside.L_meta_57339_aux.PermCube.move_bound,
    PEqualNP.Outside.L_meta_57339_aux.PermCube.move_injective,
    PEqualNP.Outside.L_meta_57339_aux.PermCube.move_link,
    PEqualNP.Outside.L_meta_57339_aux.PermCube.bit_at_move⟩

theorem actual_base_four (A : Finset PEqualNP.Outside.L_meta_57339_aux.NibbleCode.W4)
    (size : A.card=11)
    (counts : ∀ j : Fin 4,(PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic.pairLows A j).card=4) :
    PEqualNP.Outside.L_meta_57339_aux.VertexGluing.resilient A :=
  base_four_resilience actual_receipts A size counts

theorem actual_base_law (n : Nat) : PEqualNP.Outside.L_meta_57339_aux.VertexGluing.BaseResilience n :=
  PEqualNP.Outside.L_meta_57339_aux.VertexGluing.base_4d_transfer n actual_base_four

end
end PEqualNP.Outside.L_meta_57339_aux.BaseFour

namespace PEqualNP.Outside.L_meta_57339_aux.MinimumAssembly

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Compression (W margin compress pullback_unchanged)
open PEqualNP.Outside.L_meta_57339_aux.VertexGluing (Rows Assembly BaseResilience sorted_family_assembly)
open PEqualNP.Outside.L_meta_57339_aux.NormalizeSet (indic unit_indic exact_minimum_reach indic_sorted sorted_margin_indic)
open PEqualNP.Outside.L_meta_57339_aux.AssemblyInverse (positiveRows capOne compress_cap assembly_step_inverse)
noncomputable section

private lemma positive_indic (A : Rows n) : positiveRows (indic A)=A := by
  apply Finset.ext
  intro x
  change (x∈Finset.univ.filter (fun y : W n => 0 < indic A y)) ↔ x∈A
  rw [Finset.mem_filter]
  by_cases h : x∈A <;> simp [indic,h]

theorem every_minimum_assembly (q : Nat) (A : Rows (4+3*q))
    (size : A.card=11+7*q) (valid : ∀ i, 4≤margin i (indic A))
    (baseLaw : BaseResilience (4+3*q)) : Assembly q A := by
  obtain ⟨B,path,closed,Bsize,edges⟩ := exact_minimum_reach q A size valid
  have undeformed (i : Fin (4+3*q)) : 4≤(PEqualNP.Outside.L_meta_57339_aux.LowTriangles.through B i).card := by
    rw [← sorted_margin_indic B (indic_sorted B closed), (edges i).2]
  have glued : Assembly q B := sorted_family_assembly q B closed undeformed Bsize
  let property (w : W (4+3*q)→Nat) := capOne w → Assembly q (positiveRows w)
  have pass (a : W (4+3*q)→Nat) (j : Fin (4+3*q))
      (noRise : ∀ i, margin i (compress j a)=margin i a) (later : property (compress j a)) :
      property a := by
    intro small
    exact assembly_step_inverse q j a small baseLaw noRise (later (compress_cap a small j))
  have start : property (indic B) := by
    intro _
    simpa only [positive_indic] using glued
  have equal (i : Fin (4+3*q)) : margin i (indic A)=margin i (indic B) :=
    (edges i).1.trans (edges i).2.symm
  have initial := pullback_unchanged path property pass equal start
  simpa only [positive_indic] using initial (unit_indic A)

end
end PEqualNP.Outside.L_meta_57339_aux.MinimumAssembly


namespace PEqualNP.Outside.L_meta_57339_aux.MinimumAssembly

theorem actual_every_minimum_assembly (q : Nat) (A : PEqualNP.Outside.L_meta_57339_aux.VertexGluing.Rows (4+3*q))
    (size : A.card=11+7*q)
    (valid : ∀ i, 4≤PEqualNP.Outside.L_meta_57339_aux.Compression.margin i (PEqualNP.Outside.L_meta_57339_aux.NormalizeSet.indic A)) :
    PEqualNP.Outside.L_meta_57339_aux.VertexGluing.Assembly q A :=
  every_minimum_assembly q A size valid (PEqualNP.Outside.L_meta_57339_aux.BaseFour.actual_base_law _)

end PEqualNP.Outside.L_meta_57339_aux.MinimumAssembly

namespace PEqualNP.Outside.L_meta_57339_aux.Base400

theorem pick_bound (n k m : Nat) (h : m∈pick n k) : m<2^n := by
  induction n generalizing k m with
  | zero =>
    cases k with
    | zero =>
      have e : m=0 := by simpa [pick] using h
      subst m
      decide
    | succ k => simp [pick] at h
  | succ n ih =>
    cases k with
    | zero =>
      have e : m=0 := by simpa [pick] using h
      subst m
      exact Nat.two_pow_pos _
    | succ k =>
      change m∈pick n (k+1) ++ (pick n k).map (fun v => v+2^n) at h
      rw [Nat.pow_succ]
      rcases List.mem_append.mp h with old|new
      · have a := ih _ _ old
        omega
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp new
        have a := ih _ _ hu
        omega

theorem pick_nodup (n k : Nat) : (pick n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [pick]
  | succ n ih =>
    cases k with
    | zero => simp [pick]
    | succ k =>
      change (pick n (k+1) ++ (pick n k).map (fun v => v+2^n)).Nodup
      apply List.nodup_append.mpr
      refine ⟨ih _,?_,?_⟩
      · change List.Pairwise (fun (x y : Nat) => x≠y) ((pick n k).map (fun v => v+2^n))
        rw [List.pairwise_map]
        exact (ih k).imp (fun h e => h (Nat.add_right_cancel e))
      · intro a ma b mb eq
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mb
        have low := pick_bound n (k+1) a ma
        omega

theorem pick_bit_count (n k m : Nat) (hit : m∈pick n k) :
    (List.range n).countP m.testBit=k := by
  induction n generalizing k m with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [pick] at hit
  | succ n ih =>
    cases k with
    | zero =>
      have e : m=0 := by simpa [pick] using hit
      subst m
      exact List.countP_eq_zero.mpr (by simp)
    | succ k =>
      change m∈pick n (k+1) ++ (pick n k).map (fun v => v+2^n) at hit
      rcases List.mem_append.mp hit with before|after
      · have below := pick_bound n (k+1) m before
        have same := ih _ _ before
        rw [List.range_succ,List.countP_append,List.countP_singleton,Nat.testBit_lt_two_pow below]
        simpa using same
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp after
        have below := pick_bound n k v hv
        have high : (v+2^n).testBit n=true := by
          rw [Nat.add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow below] <;> rfl
        have tail : (List.range n).countP (v+2^n).testBit=(List.range n).countP v.testBit := by
          apply List.countP_congr
          intro i hi
          rw [Nat.add_comm,Nat.testBit_two_pow_add_gt (List.mem_range.mp hi)]
        rw [List.range_succ,List.countP_append,List.countP_singleton,high,tail,ih _ _ hv] <;> rfl

end PEqualNP.Outside.L_meta_57339_aux.Base400

namespace PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Base400 (pick spans directions pick_bound pick_nodup pick_bit_count)
open PEqualNP.Outside.L_meta_57339_aux.NibbleCode (W4 encode decode coding encode_decode index_bit add_direction)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

def decodedHoles (m : Nat) : Finset W4 :=
  Finset.univ.filter (fun x => m.testBit (encode x).val=true)

theorem hole_decoded_member (m : Nat) (x : W4) :
    x∈decodedHoles m ↔ m.testBit (encode x).val=true := by simp [decodedHoles]

theorem decoded_hole_mass (m : Nat) :
    (decodedHoles m).card=(List.range 16).countP m.testBit := by
  let U : Finset (Fin 16) := Finset.univ.filter (fun z => m.testBit z.val=true)
  have indexed : (decodedHoles m).image encode=U := by
    apply Finset.ext
    intro i
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
      have v := (hole_decoded_member m x).mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ v⟩
    · intro h
      have iOn : m.testBit i.val=true := (Finset.mem_filter.mp h).2
      have same := encode_decode i
      refine Finset.mem_image.mpr ⟨decode i,(hole_decoded_member _ _).mpr ?_,same⟩
      rwa [same]
  have half := Finset.card_image_of_injective (decodedHoles m) coding.injective
  change ((decodedHoles m).image encode).card=(decodedHoles m).card at half
  rw [indexed] at half
  rw [← half]
  have rangeMap : List.range 16=(List.finRange 16).map (fun v : Fin 16 => v.val) := by decide
  rw [rangeMap,List.countP_map,List.countP_eq_length_filter]
  let F := (List.finRange 16).filter (fun v : Fin 16 => m.testBit v.val)
  have dis : F.Nodup := (List.nodup_finRange 16).filter _
  have form : F.toFinset=U := by
    apply Finset.ext
    intro v
    simp [F,U]
  change U.card=F.length
  rw [← form,List.toFinset_card_of_nodup dis]

theorem low_bit_index (m : Nat) (i : Nat) (hm : m<65536) (h : m.testBit i=true) :
    i<16 := by
  by_contra! outside
  have bound : m<2^i := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two outside)
  rw [Nat.testBit_lt_two_pow bound] at h
  contradiction

theorem decoded_hole_spans (m : Nat) (hm : m<65536) (good : spans m=true) (i : Fin 4) :
    (pairLows (decodedHoles m) i).Nonempty := by
  unfold spans at good
  rw [listDirection] at good
  have member : lane i∈(List.finRange 4).map lane := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have hit := List.all_eq_true.mp good (lane i) member
  have nonzero : ((m &&& (m >>> (lane i).1)) &&& (lane i).2)≠0 := by
    simpa using hit
  obtain ⟨j,hw⟩ := Nat.exists_testBit_of_ne_zero nonzero
  change ((m &&& (m >>> (lane i).1)) &&& (lane i).2).testBit j=true at hw
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true_iff] at hw
  obtain ⟨⟨jLo,jHi⟩,window⟩ := hw
  let c : Fin 16 := ⟨j,low_bit_index m j hm jLo⟩
  let x := decode c
  have code : encode x=c := encode_decode c
  have isLow : i∉x := by
    have w := window_bit i c
    change (lane i).2.testBit j = !(c.val.testBit i.val) at w
    rw [window,← code,index_bit] at w
    intro inside
    simp [PEqualNP.Outside.L_meta_57339_aux.NibbleCode.bits,inside] at w
  have delta : (encode (insert i x)).val=(lane i).1+j := by
    rw [add_direction x i isLow,code]
    simp [lane,c,Nat.add_comm]
  refine ⟨x,Finset.mem_filter.mpr ⟨(hole_decoded_member m x).mpr ?_,isLow,
    (hole_decoded_member m (insert i x)).mpr ?_⟩⟩
  · simpa only [code] using jLo
  · rw [delta]
    simpa only [Nat.add_comm] using jHi

theorem decoded_code_inv (m : Nat) (hm : m<65536) :
    holeCode (decodedHoles m)=m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases below : i<16
  · let c : Fin 16 := ⟨i,below⟩
    let x := decode c
    have e : encode x=c := encode_decode c
    have h := holeCode_bits (decodedHoles m) x
    have dec : decide (x∈decodedHoles m)=m.testBit i := by
      cases k : m.testBit i with
      | false =>
        have off : x∉decodedHoles m := by
          intro hit
          have hx := (hole_decoded_member m x).mp hit
          rw [e] at hx
          exact Bool.false_ne_true (k.symm.trans hx)
        simp [off,k]
      | true =>
        have on : x∈decodedHoles m := (hole_decoded_member m x).mpr (by simpa only [e] using k)
        simp [on,k]
    rw [e,dec] at h
    exact h
  · have bound : 2^16≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have ownBound : holeCode (decodedHoles m)<65536 := mask_range _
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ownBound bound)]

theorem hole_code_injective : Function.Injective holeCode := by
  intro B C eq
  apply Finset.ext
  intro x
  have h := congrArg (fun m : Nat => m.testBit (encode x).val) eq
  rw [holeCode_bits,holeCode_bits] at h
  constructor <;> intro hit
  · have truth : decide (x∈B)=true := decide_eq_true hit
    exact of_decide_eq_true (h.symm.trans truth)
  · have truth : decide (x∈C)=true := decide_eq_true hit
    exact of_decide_eq_true (h.trans truth)

end
end PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

namespace PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

open Classical
open PEqualNP.Outside.L_meta_57339_aux.Base400 (pick spans pick_bound pick_nodup pick_bit_count exact_base_mask_count)
open PEqualNP.Outside.L_meta_57339_aux.NibbleCode (W4)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
noncomputable section

def holeBases : Finset (Finset W4) :=
  Finset.univ.filter (fun B => B.card=5 ∧ ∀ i : Fin 4, (pairLows B i).Nonempty)

theorem counted_mask_image :
    holeBases.image holeCode=((pick 16 5).filter spans).toFinset := by
  apply Finset.ext
  intro m
  constructor
  · intro h
    obtain ⟨B,hB,eq⟩ := Finset.mem_image.mp h
    have hx : B.card=5 ∧ ∀ i : Fin 4,(pairLows B i).Nonempty :=
      (Finset.mem_filter.mp hB).2
    exact List.mem_toFinset.mpr (eq ▸ hole_mask_valid B hx.1 hx.2)
  · intro h
    have good := List.mem_filter.mp (List.mem_toFinset.mp h)
    have size : (decodedHoles m).card=5 :=
      (decoded_hole_mass m).trans (pick_bit_count 16 5 m good.1)
    have range : m<65536 := pick_bound 16 5 m good.1
    have hit : decodedHoles m∈holeBases := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,size,decoded_hole_spans m range good.2⟩
    exact Finset.mem_image.mpr ⟨decodedHoles m,hit,decoded_code_inv m range⟩

theorem hole_bases_card : holeBases.card=400 := by
  have uniq : ((pick 16 5).filter spans).Nodup := (pick_nodup 16 5).filter spans
  calc
    holeBases.card = (holeBases.image holeCode).card :=
      (Finset.card_image_of_injective _ hole_code_injective).symm
    _ = 400 := by rw [counted_mask_image,List.toFinset_card_of_nodup uniq,exact_base_mask_count]

end
end PEqualNP.Outside.L_meta_57339_aux.BaseSetMask

namespace PEqualNP.Outside.L_meta_57339_aux.BaseFour

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseSetMask (holeBases hole_bases_card)
open PEqualNP.Outside.L_meta_57339_aux.NibbleCode (W4)
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
open PEqualNP.Outside.L_meta_57339_aux.Compression (margin supportWeight base_criterion)
noncomputable section

def complement4 (A : Finset W4) : Finset W4 := Finset.univ\A

theorem complement4_involutive : Function.Involutive complement4 := by
  intro A
  apply Finset.ext
  intro x
  simp [complement4]

def scoreBases : Finset (Finset W4) :=
  Finset.univ.filter (fun A => A.card=11 ∧ ∀ i : Fin 4,4≤(pairLows A i).card)

theorem base_support_holes_iff (A : Finset W4) :
    A∈scoreBases ↔ complement4 A∈holeBases := by
  simp only [scoreBases,holeBases,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨eleven,edges⟩
    have size : (complement4 A).card=5 := by
      have h := Finset.card_sdiff_of_subset (Finset.subset_univ A)
      simpa [complement4,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,eleven] using h
    have good := (base_criterion A eleven).mp ⟨size,fun i => by simpa only [support_matches] using edges i⟩
    refine ⟨size,?_⟩
    intro i
    have pos := good i
    change 1≤margin i (supportWeight (complement4 A)) at pos
    rw [support_matches] at pos
    exact Finset.card_pos.mp (by omega)
  · rintro ⟨five,edges⟩
    have eleven : A.card=11 := by
      have h := Finset.card_sdiff_of_subset (Finset.subset_univ (complement4 A))
      change (complement4 (complement4 A)).card=(Finset.univ : Finset W4).card-(complement4 A).card at h
      rw [complement4_involutive A] at h
      simpa [Finset.card_univ,Fintype.card_finset,Fintype.card_fin,five] using h
    have good : ∀ i,1≤margin i (supportWeight (complement4 A)) := by
      intro i
      rw [support_matches]
      exact Finset.card_pos.mpr (edges i)
    refine ⟨eleven,?_⟩
    have result := ((base_criterion A eleven).mpr good).2
    intro i
    simpa only [support_matches] using result i

theorem score_bases_card : scoreBases.card=400 := by
  have quotient : scoreBases.image complement4=holeBases := by
    apply Finset.ext
    intro B
    constructor
    · intro h
      obtain ⟨A,ok,e⟩ := Finset.mem_image.mp h
      exact e ▸ (base_support_holes_iff A).mp ok
    · intro h
      refine Finset.mem_image.mpr ⟨complement4 B,?_,complement4_involutive B⟩
      apply (base_support_holes_iff (complement4 B)).mpr
      simpa only [complement4_involutive B] using h
  calc
    scoreBases.card=(scoreBases.image complement4).card :=
      (Finset.card_image_of_injective _ complement4_involutive.injective).symm
    _=400 := by rw [quotient,hole_bases_card]

end
end PEqualNP.Outside.L_meta_57339_aux.BaseFour

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.BaseIntrinsic (pairLows)
open PEqualNP.Outside.L_meta_57339_aux.Compression (margin marking marking_margin)
open PEqualNP.Outside.L_meta_57339_aux.NormalizeSet (indic exact_minimum_reach)
open PEqualNP.Outside.L_meta_57339_aux.BaseFour (scoreBases score_bases_card)
noncomputable section


theorem indic_pair_margin (A : Rows n) (i : Fin n) :
    margin i (indic A)=(pairLows A i).card := by
  have e : indic A=marking A := by
    funext r
    simp [indic,marking]
  rw [e,marking_margin]

theorem score4_exact (A : Rows 4) (size : A.card=11)
    (marginFloor : ∀ i : Fin 4,4≤(pairLows A i).card) : ∀ i : Fin 4,(pairLows A i).card=4 := by
  have valid (i : Fin 4) : 4≤margin i (indic A) := by
    rw [indic_pair_margin]
    exact marginFloor i
  obtain ⟨_,_,_,_,every⟩ := exact_minimum_reach 0 A size valid
  intro i
  have h := (every i).1
  rw [indic_pair_margin] at h
  exact h

theorem patterns_card_checked : Fintype.card ExactPattern=400 := by
  classical
  let E : ExactPattern≃↥scoreBases :=
    ⟨fun A => ⟨A.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.property.1,
        fun j => le_of_eq (A.property.2 j).symm⟩⟩,
      fun B => ⟨B.val,(Finset.mem_filter.mp B.property).2.1,
        score4_exact B.val (Finset.mem_filter.mp B.property).2.1 (Finset.mem_filter.mp B.property).2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr E,Fintype.card_coe,score_bases_card]

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

namespace PEqualNP.Outside.L_meta_57339_aux.VertexGluing

open Classical
open PEqualNP.Outside.L_meta_57339_aux.OptimalSupport (optimum supports_iff chi)
open PEqualNP.Outside.L_meta_57339_aux.Compression (margin marking marking_margin)
open PEqualNP.Outside.L_meta_57339_aux.NormalizeSet (indic)
noncomputable section

theorem literal_optimum_assembly (q : Nat) (A : Rows (4+3*q)) :
    optimum A ↔ Assembly q A := by
  have weights : chi A=indic A := by
    funext x
    by_cases h : x∈A <;> simp [chi,indic,h]
  constructor
  · intro optimumA
    obtain ⟨size,score⟩ := (supports_iff q A).mp optimumA
    rw [weights] at score
    exact PEqualNP.Outside.L_meta_57339_aux.MinimumAssembly.actual_every_minimum_assembly q A size score
  · intro assembled
    have hc := assembly_exact_counts q A assembled
    apply (supports_iff q A).mpr
    refine ⟨hc.1,?_⟩
    intro i
    rw [weights,indic_pair_margin,hc.2 i] <;> decide

theorem exact_count_from_parts (q : Nat) :
    (Finset.univ.filter (optimum (n:=4+3*q))).card*(6^q*Nat.factorial q)=
      400*Nat.choose (4+3*q) 4*Nat.factorial (3*q)*2^(3*q)*parentFactor q := by
  classical
  have same : Finset.univ.filter (optimum (n:=4+3*q))=allAssemblies q := by
    apply Finset.ext
    intro A
    simp only [allAssemblies,Finset.mem_filter,Finset.mem_univ,true_and]
    exact literal_optimum_assembly q A
  rw [same]
  exact assembly_card_formula q patterns_card_checked (PEqualNP.Outside.L_meta_57339_aux.BaseFour.actual_base_law _)

end
end PEqualNP.Outside.L_meta_57339_aux.VertexGluing

theorem PEqualNP.Outside.L_meta_57339 :
∀ n q : Nat, n = 4+3*q →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 4 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let optimum := fun A : Finset W => ∃ (m : Nat) (row : Fin m → W),
    Finset.univ.image row = A ∧ keeps m row ∧
    ∀ (k : Nat) (other : Fin k → W), keeps k other → m ≤ k
  (Finset.univ.filter optimum).card * (6^q * Nat.factorial q) =
    400 * Nat.choose n 4 * Nat.factorial (3*q) * 2^(3*q) *
      (if q = 0 then 1 else 11*(11+7*q)^(q-1)) := by
  intro n q dimension
  subst n
  intro W keeps opt
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have keepEq (m : Nat) (row : Fin m→W) :
      keeps m row ↔ PEqualNP.Outside.L_meta_57339_aux.DirectIndex.postedKeeps m row := by
    rfl
  have same (A : Finset W) : opt A ↔ PEqualNP.Outside.L_meta_57339_aux.OptimalSupport.optimum A := by
    unfold PEqualNP.Outside.L_meta_57339_aux.OptimalSupport.optimum
    constructor
    · rintro ⟨m,row,rows,valid,minimal⟩
      refine ⟨m,row,?_,(keepEq m row).mp valid,?_⟩
      · apply Finset.ext
        intro x
        rw [← rows]
        simp only [PEqualNP.Outside.L_meta_57339_aux.IndexLoss.support,Finset.mem_image]
      · intro k other feasible
        exact minimal k other ((keepEq k other).mpr feasible)
    · rintro ⟨m,row,rows,valid,minimal⟩
      refine ⟨m,row,?_,(keepEq m row).mpr valid,?_⟩
      · apply Finset.ext
        intro x
        rw [← rows]
        simp only [PEqualNP.Outside.L_meta_57339_aux.IndexLoss.support,Finset.mem_image]
      · intro k other feasible
        exact minimal k other ((keepEq k other).mp feasible)
  have families : Finset.univ.filter opt=
      Finset.univ.filter (PEqualNP.Outside.L_meta_57339_aux.OptimalSupport.optimum (n:=4+3*q)) := by
    apply Finset.ext
    intro A
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact same A
  rw [families]
  have eq := PEqualNP.Outside.L_meta_57339_aux.VertexGluing.exact_count_from_parts q
  by_cases zero : q=0 <;> simpa [PEqualNP.Outside.L_meta_57339_aux.VertexGluing.parentFactor,zero] using eq
