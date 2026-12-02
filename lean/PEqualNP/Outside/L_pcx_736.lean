import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_736

open Classical

private def Host (m s k n : Nat) (levels : Finset Nat) : Prop :=
    ∃ (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
      (P Q : Fin m → Fin n × Fin n),
      let S := Finset.univ \ (C ∪ J)
      let L := A.product (C ∪ S)
      let R := (Finset.univ \ A).product (J ∪ S)
      let word := fun (X Y : Finset (Fin m)) => F ∪ (X.image P ∪ Y.image Q)
      let uses := fun (W : Finset (Fin n × Fin n)) (a : Equiv.Perm (Fin n)) =>
        ∀ i, (i,a i) ∈ W
      let count := fun W => (Finset.univ.filter (uses W)).card
      Disjoint C J ∧ S.card = s ∧ A.card = C.card+k ∧
      Function.Injective P ∧ Function.Injective Q ∧
      Finset.univ.image P ⊆ L ∧ Finset.univ.image Q ⊆ R ∧
      F ⊆ L ∪ R ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
      (∀ j ∈ S, (∃ i ∈ A, (i,j) ∈ F) ∧ (∃ i ∉ A, (i,j) ∈ F)) ∧
      (∃ (neg : Fin n × Fin n → Bool) (z : Int), ∀ a, uses (word Finset.univ Finset.univ) a →
        (Equiv.Perm.sign a : Int) *
          (∏ i, if neg (i,a i) then (-1 : Int) else 1) = z) ∧
      (∀ X Y, 0 < count (word X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) ∧
      ∀ i j : Fin m, i ≠ j → count (word {i} {j}) ∈ levels

private def weight {ι : Type*} (neg : ι × ι → Bool) (p : ι × ι) : ℚ :=
  if neg p then -1 else 1

private def signed {ι : Type*} [DecidableEq ι] (neg : ι × ι → Bool)
    (W : Finset (ι × ι)) : Matrix ι ι ℚ :=
  fun i j => if (i,j) ∈ W then weight neg (i,j) else 0

private def matchCount {ι : Type*} [DecidableEq ι] [Fintype ι]
    (W : Finset (ι × ι)) : Nat :=
  (Finset.univ.filter (fun a : Equiv.Perm ι => ∀ i, (i,a i) ∈ W)).card

private lemma det_signed {ι : Type*} [DecidableEq ι] [Fintype ι]
    (neg : ι × ι → Bool) (W W' : Finset (ι × ι)) (hW : W ⊆ W') (z : Int)
    (hz : ∀ a : Equiv.Perm ι, (∀ i, (i,a i) ∈ W') →
       (Equiv.Perm.sign a : Int) * (∏ i, if neg (i,a i) then (-1 : Int) else 1) = z) :
    (signed neg W).det = (z : ℚ) * (matchCount W : ℚ) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  calc
    _ = ∑ a : Equiv.Perm ι, if ∀ i, (i,a i) ∈ W then (z : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ∀ i, (i,a i) ∈ W
      · have eq := congrArg (fun t : Int => (t : ℚ)) (hz a (fun i => hW (h i)))
        simp only [Int.cast_mul, Int.cast_prod] at eq
        simpa [signed, weight, h, Matrix.transpose_apply, apply_ite] using eq
      · obtain ⟨i, hi⟩ := not_forall.mp h
        have hprod : (∏ j, (signed neg W).transpose (a j) j) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [signed, Matrix.transpose_apply, hi]
        rw [hprod, mul_zero, ite_eq_right h]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [matchCount, nsmul_eq_mul, mul_comm]

private lemma signed_add_one {ι : Type*} [DecidableEq ι] (neg : ι × ι → Bool)
    (W : Finset (ι × ι)) (p : ι × ι) (hp : p ∉ W) :
    signed neg (insert p W) = signed neg W + Matrix.single p.1 p.2 (weight neg p) := by
  ext i j
  classical
  by_cases h : p = (i,j)
  · subst p
    simp [signed, hp]
  · have h' : ¬(p.1 = i ∧ p.2 = j) := by simpa [Prod.ext_iff] using h
    simp [signed, h', Ne.symm h]

-- Matching gadget adapted from lean/PEqualNP/Outside/L_pcx_571.lean at 9b7333f39c2301e91d9a04ab7878b8c2309b2ae8.
-- Here the vertices use sums and the full-word permutations have a common sign.

private abbrev Node (p q r a b : Nat) :=
  Unit ⊕ (Fin p ⊕ (Fin q ⊕ (Fin r ⊕ (Fin a ⊕ (Fin b ⊕ (Unit ⊕ Unit))))))

variable {p q r a b : Nat}

@[local simp] private def Node.root : Node p q r a b := .inl ()
@[local simp] private def Node.x (i : Fin p) : Node p q r a b := .inr (.inl i)
@[local simp] private def Node.y (i : Fin q) : Node p q r a b := .inr (.inr (.inl i))
@[local simp] private def Node.rect (i : Fin r) : Node p q r a b := .inr (.inr (.inr (.inl i)))
@[local simp] private def Node.padA (i : Fin a) : Node p q r a b := .inr (.inr (.inr (.inr (.inl i))))
@[local simp] private def Node.padB (i : Fin b) : Node p q r a b := .inr (.inr (.inr (.inr (.inr (.inl i)))))
@[local simp] private def Node.guardA : Node p q r a b := .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
@[local simp] private def Node.guardB : Node p q r a b := .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))

open Node Classical

private lemma x_inj : Function.Injective (Node.x (p := p) (q := q) (r := r) (a := a) (b := b)) := by
  intro i j h; simpa using h

private lemma y_inj : Function.Injective (Node.y (p := p) (q := q) (r := r) (a := a) (b := b)) := by
  intro i j h; simpa using h

private lemma rect_inj : Function.Injective (Node.rect (p := p) (q := q) (r := r) (a := a) (b := b)) := by
  intro i j h; simpa using h

private def fixed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (i j : Node p q r a b) : Prop :=
  match i with
  | .inl () => False
  | .inr (.inl u) => j = x u ∨ ∃ h, u ∈ U h ∧ j = rect h
  | .inr (.inr (.inl v)) => j = y v
  | .inr (.inr (.inr (.inl h))) => j = rect h ∨ ∃ v ∈ V h, j = y v
  | .inr (.inr (.inr (.inr (.inl t)))) => j = padA t
  | .inr (.inr (.inr (.inr (.inr (.inl t))))) => j = padB t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => j = guardA ∨ (∃ h, j = rect h) ∨ ∃ t, j = padB t
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => j = guardB ∨ ∃ t, j = padA t

private def allowed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (X : Finset (Fin p)) (Y : Finset (Fin q)) (i j : Node p q r a b) : Prop :=
  fixed U V i j ∨ (i = root ∧ ∃ u ∈ X, j = x u) ∨ (j = root ∧ ∃ v ∈ Y, i = y v)

private def cycle (u : Fin p) (h : Fin r) (v : Fin q) : Equiv.Perm (Node p q r a b) :=
  Equiv.swap root (x u) * Equiv.swap (x u) (rect h) * Equiv.swap (rect h) (y v)

private lemma cycle_root (u : Fin p) (h : Fin r) (v : Fin q) :
    cycle (a := a) (b := b) u h v root = x u := by
  simp [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private lemma cycle_x (u i : Fin p) (h : Fin r) (v : Fin q) :
    cycle (a := a) (b := b) u h v (x i) = (if i = u then rect h else x i) := by
  by_cases hi : i = u <;> simp [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hi]

private lemma cycle_h (u : Fin p) (h i : Fin r) (v : Fin q) :
    cycle (a := a) (b := b) u h v (rect i) = (if i = h then y v else rect i) := by
  by_cases hi : i = h <;> simp [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hi]

private lemma cycle_y (u : Fin p) (h : Fin r) (v i : Fin q) :
    cycle (a := a) (b := b) u h v (y i) = (if i = v then root else y i) := by
  by_cases hi : i = v <;> simp [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hi]

private lemma cycle_allowed {U : Fin r → Finset (Fin p)} {V : Fin r → Finset (Fin q)}
    {X : Finset (Fin p)} {Y : Finset (Fin q)} {h : Fin r} {u : Fin p} {v : Fin q}
    (hu : u ∈ X ∩ U h) (hv : v ∈ Y ∩ V h) (i : Node p q r a b) :
    allowed U V X Y i (cycle u h v i) := by
  obtain ⟨huX, huU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvY, hvV⟩ := Finset.mem_inter.mp hv
  rcases i with ⟨⟩ | tx | ty | th | ta | tb | ⟨⟩ | ⟨⟩
  · change allowed U V X Y root (cycle (a := a) (b := b) u h v root)
    rw [cycle_root]
    simp [allowed, fixed, huX]
  · change allowed U V X Y (x tx) (cycle u h v (x tx))
    rw [cycle_x]
    by_cases ht : tx = u <;> simp [allowed, fixed, ht, huU]
  · change allowed U V X Y (y ty) (cycle u h v (y ty))
    rw [cycle_y]
    by_cases ht : ty = v <;> simp [allowed, fixed, ht, hvY]
  · change allowed U V X Y (rect th) (cycle u h v (rect th))
    rw [cycle_h]
    by_cases ht : th = h <;> simp [allowed, fixed, ht, hvV]
  all_goals simp [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private lemma decompose {U : Fin r → Finset (Fin p)} {V : Fin r → Finset (Fin q)}
    {X : Finset (Fin p)} {Y : Finset (Fin q)} (π : Equiv.Perm (Node p q r a b))
    (useEdge : ∀ i, allowed U V X Y i (π i)) :
    ∃ (h : Fin r) (u : Fin p) (v : Fin q), u ∈ X ∩ U h ∧ v ∈ Y ∩ V h ∧ π = cycle u h v := by
  have rootStep : ∃ u ∈ X, π root = x u := by simpa [allowed, fixed] using useEdge root
  obtain ⟨u, huX, hroot⟩ := rootStep
  have fromX (t : Fin p) : π (x t) = x t ∨ ∃ h, t ∈ U h ∧ π (x t) = rect h := by
    simpa [allowed, fixed] using useEdge (x t)
  have fromH (i : Fin r) : π (rect i) = rect i ∨ ∃ t ∈ V i, π (rect i) = y t := by
    simpa [allowed, fixed] using useEdge (rect i)
  have fromY (t : Fin q) : π (y t) = y t ∨ π (y t) = root ∧ t ∈ Y := by
    simpa [allowed, fixed, and_comm] using useEdge (y t)
  obtain ⟨h, huU, hxu⟩ := (fromX u).resolve_left (fun he => by cases π.injective (he.trans hroot.symm))
  obtain ⟨v, hvV, hhv⟩ := (fromH h).resolve_left (fun he => by cases π.injective (he.trans hxu.symm))
  obtain ⟨hyv, hvY⟩ := (fromY v).resolve_left (fun he => by cases π.injective (he.trans hhv.symm))
  have fixY (t : Fin q) (hne : t ≠ v) : π (y t) = y t := by
    apply (fromY t).resolve_right
    intro he
    exact hne (y_inj (π.injective (he.1.trans hyv.symm)))
  have fixH (i : Fin r) (hne : i ≠ h) : π (rect i) = rect i := by
    apply (fromH i).resolve_right
    rintro ⟨t, _, he⟩
    by_cases ht : t = v
    · subst t; exact hne (rect_inj (π.injective (he.trans hhv.symm)))
    · cases π.injective (he.trans (fixY t ht).symm)
  have fixX (t : Fin p) (hne : t ≠ u) : π (x t) = x t := by
    apply (fromX t).resolve_right
    rintro ⟨i, _, he⟩
    by_cases hi : i = h
    · subst i; exact hne (x_inj (π.injective (he.trans hxu.symm)))
    · cases π.injective (he.trans (fixH i hi).symm)
  have guardFix (g : Node p q r a b) (hg : g = guardA ∨ g = guardB) : π g = g := by
    obtain ⟨i, hi⟩ := π.surjective g
    have ha := useEdge i
    rw [hi] at ha
    rcases hg with rfl | rfl <;> (rcases i with ⟨⟩ | u | v | c | pa | pb | ⟨⟩ | ⟨⟩) <;> simp_all [allowed, fixed]
  refine ⟨h, u, v, Finset.mem_inter.mpr ⟨huX, huU⟩, Finset.mem_inter.mpr ⟨hvY, hvV⟩, ?_⟩
  ext i
  rcases i with ⟨⟩ | tx | ty | th | ta | tb | ⟨⟩ | ⟨⟩
  · change π root = cycle u h v root
    rw [cycle_root, hroot]
  · change π (x tx) = cycle u h v (x tx)
    rw [cycle_x]; split_ifs with ht
    · simpa [ht] using hxu
    · exact fixX _ ht
  · change π (y ty) = cycle u h v (y ty)
    rw [cycle_y]; split_ifs with ht
    · simpa [ht] using hyv
    · exact fixY _ ht
  · change π (rect th) = cycle u h v (rect th)
    rw [cycle_h]; split_ifs with ht
    · simpa [ht] using hhv
    · exact fixH _ ht
  · simpa [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using useEdge (padA ta)
  · simpa [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using useEdge (padB tb)
  · simpa [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using guardFix guardA (Or.inl rfl)
  · simpa [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using guardFix guardB (Or.inr rfl)

private lemma count_allowed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (X : Finset (Fin p)) (Y : Finset (Fin q)) :
    ((@Finset.univ _ fintypePerm).filter (fun π : Equiv.Perm (Node p q r a b) => ∀ i, allowed U V X Y i (π i))).card =
      ∑ h, (X ∩ U h).card * (Y ∩ V h).card := by
  classical
  let W := (Finset.univ : Finset (Fin r)).sigma (fun h => (X ∩ U h).product (Y ∩ V h))
  let f : (Σ _ : Fin r, Fin p × Fin q) → Equiv.Perm (Node p q r a b) := fun ⟨h,u,v⟩ => cycle u h v
  have hf : Function.Injective f := by
    rintro ⟨h,u,v⟩ ⟨h',u',v'⟩ he
    change cycle u h v = cycle (a := a) (b := b) u' h' v' at he
    have ex := DFunLike.congr_fun he root
    rw [cycle_root, cycle_root] at ex
    have eu := x_inj ex
    subst u'
    have eh := DFunLike.congr_fun he (x u)
    rw [cycle_x, cycle_x, ite_eq_left rfl, ite_eq_left rfl] at eh
    have ec := rect_inj eh
    subst h'
    have ey := DFunLike.congr_fun he (rect h)
    rw [cycle_h, cycle_h, ite_eq_left rfl, ite_eq_left rfl] at ey
    have ev := y_inj ey
    subst v'; rfl
  have image_eq : ((@Finset.univ _ fintypePerm).filter (fun π : Equiv.Perm (Node p q r a b) => ∀ i, allowed U V X Y i (π i))) = W.image f := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨h,u,v,hu,hv,he⟩ := decompose π hp
      exact ⟨⟨h,u,v⟩, by simpa [W] using And.intro hu hv, he.symm⟩
    · rintro ⟨⟨h,u,v⟩, hw, rfl⟩
      obtain ⟨hu,hv⟩ : u ∈ X ∩ U h ∧ v ∈ Y ∩ V h := by simpa [W] using hw
      exact cycle_allowed hu hv
  rw [image_eq, Finset.card_image_of_injective _ hf]
  simp [W, Finset.card_sigma]

private lemma sum_nodes (f : Node p q r a b → Nat) :
    (∑ i, f i) = f root + (∑ t, f (x t)) + (∑ t, f (y t)) + (∑ t, f (rect t)) +
      (∑ t, f (padA t)) + (∑ t, f (padB t)) + f guardA + f guardB := by
  simp only [Node, Fintype.sum_sum_type, Fintype.sum_unique, Node.root, Node.x, Node.y, Node.rect, Node.padA, Node.padB, Node.guardA, Node.guardB]
  ac_rfl

private def firstRow : Node p q r a b → Prop
  | .inl () | .inr (.inl _) | .inr (.inr (.inr (.inr (.inl _)))) | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => True
  | _ => False

private def privateA : Node p q r a b → Prop
  | .inr (.inl _) | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => True
  | _ => False

private def privateB : Node p q r a b → Prop
  | .inl () | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => True
  | _ => False

private lemma shared_neighbors (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (j : Node p q r a b) (hc : ¬privateA j) (hj : ¬privateB j) :
    (∃ i, firstRow i ∧ fixed U V i j) ∧ (∃ i, ¬firstRow i ∧ fixed U V i j) := by
  rcases j with ⟨⟩ | u | v | h | ta | tb | ⟨⟩ | ⟨⟩ <;> try solve | simp_all [privateA, privateB]
  · exact ⟨⟨guardA, trivial, Or.inr (Or.inl ⟨h,rfl⟩)⟩, ⟨rect h, by simp [firstRow], Or.inl rfl⟩⟩
  · exact ⟨⟨padA ta, trivial, rfl⟩, ⟨guardB, by simp [firstRow], Or.inr ⟨ta,rfl⟩⟩⟩
  · exact ⟨⟨guardA, trivial, Or.inr (Or.inr ⟨tb,rfl⟩)⟩, ⟨padB tb, by simp [firstRow], rfl⟩⟩

private def Board (n s k : Nat) (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)) : Prop :=
  ∃ (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
    (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
    let S := Finset.univ \ (C ∪ J)
    let left := A.product (C ∪ S)
    let right := (Finset.univ \ A).product (J ∪ S)
    Disjoint C J ∧ S.card = s ∧ A.card = C.card + k ∧
    Function.Injective P ∧ Function.Injective Q ∧
    Finset.univ.image P ⊆ left ∧ Finset.univ.image Q ⊆ right ∧
    F ⊆ left ∪ right ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
    (∀ j ∈ S, (∃ i ∈ A, (i,j) ∈ F) ∧ (∃ i ∉ A, (i,j) ∈ F)) ∧
    (∀ a : Equiv.Perm (Fin n), (∀ i, (i,a i) ∈ F ∪ (Finset.univ.image P ∪ Finset.univ.image Q)) →
      (Equiv.Perm.sign a : Int) = -1) ∧
    ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
      (Finset.univ.filter (fun a : Equiv.Perm (Fin n) =>
        ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q))).card =
          ∑ h, (X ∩ U h).card * (Y ∩ V h).card

private noncomputable def pick {T Z : Type} [Fintype T] (e : T ≃ Z) (test : Z → Prop) : Finset T :=
  Finset.univ.filter (fun t => test (e t))

private lemma card_pick {T Z : Type} [Fintype T] [Fintype Z] (e : T ≃ Z) (test : Z → Prop) :
    (pick e test).card = ∑ z, if test z then 1 else 0 := by
  classical
  calc
    _ = ∑ t, if test (e t) then 1 else 0 := by simp [pick]
    _ = _ := e.sum_comp (fun z => if test z then 1 else 0)

private lemma fixed_fits {U : Fin r → Finset (Fin p)} {V : Fin r → Finset (Fin q)}
    {i j : Node p q r a b} (he : fixed U V i j) :
    (firstRow i ∧ (privateA j ∨ (¬privateA j ∧ ¬privateB j))) ∨
    (¬firstRow i ∧ (privateB j ∨ (¬privateA j ∧ ¬privateB j))) := by
  (rcases i with ⟨⟩ | u | v | h | a₁ | b₁ | ⟨⟩ | ⟨⟩) <;> (rcases j with ⟨⟩ | u₂ | v₂ | h₂ | a₂ | b₂ | ⟨⟩ | ⟨⟩) <;> simp_all [firstRow, privateA, privateB, fixed]

private lemma exclusive (z : Node p q r a b) : ¬(privateA z ∧ privateB z) := by
  (rcases z with ⟨⟩ | u | v | h | a₁ | b₁ | ⟨⟩ | ⟨⟩) <;> simp [privateA, privateB]

set_option maxHeartbeats 1200000 in
private lemma forward (hk : 0 < k) (hks : k < s) (hr : r ≤ s-k+1)
    (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)) : Board (p+q+s+3) s k U V := by
  classical
  let a := k-1
  let b := s-k+1-r
  have hs : r+a+b = s := by dsimp [a,b]; omega
  have hk' : a+1 = k := by dsimp [a]; omega
  let n := p+q+s+3
  let N := Node p q r a b
  have nodes := sum_nodes (fun _ : N => 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at nodes
  let e : Fin n ≃ N := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; change p+q+s+3 = Fintype.card (Node p q r a b); omega)
  let A := pick e firstRow
  let C := pick e privateA
  let J := pick e privateB
  let S := Finset.univ \ (C ∪ J)
  let F := pick (e.prodCongr e) (fun ij => fixed U V ij.1 ij.2)
  let P (u : Fin p) := (e.symm root, e.symm (x u))
  let Q (v : Fin q) := (e.symm (y v), e.symm root)
  have memA (i : Fin n) : i ∈ A ↔ firstRow (e i) := by simp [A,pick]
  have memC (j : Fin n) : j ∈ C ↔ privateA (e j) := by simp [C,pick]
  have memJ (j : Fin n) : j ∈ J ↔ privateB (e j) := by simp [J,pick]
  have memS (j : Fin n) : j ∈ S ↔ ¬privateA (e j) ∧ ¬privateB (e j) := by simp [S,memC,memJ]
  have memF (i j : Fin n) : (i,j) ∈ F ↔ fixed U V (e i) (e j) := by simp [F,pick]
  refine ⟨A, C, J, F, P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro j hC hJ
    exact exclusive (e j) ⟨(memC j).mp hC, (memJ j).mp hJ⟩
  · change S.card = s
    have eqS : S = pick e (fun z => ¬privateA z ∧ ¬privateB z) := by
      ext j; simpa [pick] using memS j
    rw [eqS, card_pick, sum_nodes]
    simpa [privateA,privateB] using hs
  · change (pick e firstRow).card = (pick e privateA).card + k
    rw [card_pick, card_pick, sum_nodes, sum_nodes]
    simp [firstRow,privateA]; omega
  · intro i j he; exact x_inj (e.symm.injective (congrArg Prod.snd he))
  · intro i j he; exact y_inj (e.symm.injective (congrArg Prod.fst he))
  · rintro _ hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨(memA _).mpr (by simp [P,firstRow]),
      Finset.mem_union_left _ ((memC _).mpr (by simp [P,privateA]))⟩
  · rintro _ hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by simpa [Q,firstRow] using (memA _).mp h⟩,
      Finset.mem_union_left _ ((memJ _).mpr (by simp [Q,privateB]))⟩
  · rintro ⟨i,j⟩ he
    change (i,j) ∈ A.product (C ∪ S) ∪ (Finset.univ \ A).product (J ∪ S)
    rcases fixed_fits ((memF i j).mp he) with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · apply Finset.mem_union_left; apply Finset.mem_product.mpr
      refine ⟨(memA i).mpr hi, ?_⟩
      simpa only [Finset.mem_union, memC, memS] using hj
    · apply Finset.mem_union_right; apply Finset.mem_product.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hi ((memA i).mp h)⟩, ?_⟩
      simpa only [Finset.mem_union, memJ, memS] using hj
  · apply Finset.disjoint_left.mpr
    intro ij hf hmarks
    rcases Finset.mem_union.mp hmarks with hp | hq
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      simpa [P, fixed] using (memF _ _).mp hf
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
      simpa [Q, fixed] using (memF _ _).mp hf
  · intro j hj
    obtain ⟨hc,hj'⟩ := (memS j).mp hj
    obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := shared_neighbors U V (e j) hc hj'
    refine ⟨⟨e.symm u, (memA _).mpr (by simpa using hu), (memF _ _).mpr (by simpa using eu)⟩,
      ⟨e.symm v, fun h => hv (by simpa using (memA _).mp h), (memF _ _).mpr (by simpa using ev)⟩⟩
  all_goals
    have edges (X : Finset (Fin p)) (Y : Finset (Fin q)) (i j : Fin n) :
        (i,j) ∈ F ∪ (X.image P ∪ Y.image Q) ↔ allowed U V X Y (e i) (e j) := by
      simp only [Finset.mem_union, memF, Finset.mem_image, P, Q, Prod.mk.injEq, Equiv.symm_apply_eq, allowed]
      grind
  · intro π hπ
    have h : ∀ j, allowed U V Finset.univ Finset.univ j ((e.permCongr π) j) := by
      intro j
      simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using
        (edges _ _ _ _).mp (hπ (e.symm j))
    obtain ⟨c,u,v,_,_,he⟩ := decompose (e.permCongr π) h
    rw [← Equiv.Perm.sign_permCongr e π, he]
    have hx : (root : N) ≠ x u := by intro H; cases H
    have hc : (x u : N) ≠ rect c := by intro H; cases H
    have hv : (rect c : N) ≠ y v := by intro H; cases H
    rw [cycle, map_mul, map_mul, Equiv.Perm.sign_swap hx, Equiv.Perm.sign_swap hc, Equiv.Perm.sign_swap hv]
    simp
  · intro X Y
    calc
      _ = ((@Finset.univ _ fintypePerm).filter (fun π : Equiv.Perm N => ∀ i, allowed U V X Y i (π i))).card := by
        apply Finset.card_equiv e.permCongr
        intro π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges X Y, Equiv.permCongr_apply]
        constructor
        · intro h j; simpa using h (e.symm j)
        · intro h i; simpa using h (e i)
      _ = _ := count_allowed U V X Y

private lemma reversePanels {n s k : Nat} (hk : k ≤ s)
    (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (H : Board n s (s-k) V U) : Board n s k U V := by
  classical
  obtain ⟨A,C,J,F,P,Q, hd, hc, ha, hp, hq, hpl, hqr, hf, hm, hj, hsign, hcount⟩ := H
  have swapped : Finset.univ \ (J ∪ C) = Finset.univ \ (C ∪ J) := by rw [Finset.union_comm J C]
  have compl : Finset.univ \ (Finset.univ \ A) = A := by ext i; simp
  have ha' : (Finset.univ \ A).card = J.card + k := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C ∪ J))
    rw [Finset.card_union_of_disjoint hd] at h2
    omega
  refine ⟨Finset.univ \ A, J, C, F, Q, P, hd.symm, ?_, ha', hq, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [swapped] using hc
  · simpa only [swapped] using hqr
  · simpa only [swapped, compl] using hpl
  · rw [swapped, compl, Finset.union_comm (_ : Finset (_ × _))]; exact hf
  · rw [Finset.union_comm (Finset.univ.image Q)]; exact hm
  · intro j hj'
    obtain ⟨⟨u,hu,eu⟩, ⟨v,hv,ev⟩⟩ := hj j (swapped ▸ hj')
    exact ⟨⟨v, by simp [hv], ev⟩, ⟨u, by simp [hu], eu⟩⟩
  · intro π hπ
    exact hsign π (by simpa only [Finset.union_comm (Finset.univ.image Q)] using hπ)
  · intro X Y
    simpa only [Finset.union_comm (X.image Q) (Y.image P), Nat.mul_comm] using hcount Y X

open Classical

private lemma converse {m s k h : Nat} (hk : 0 < k) (hks : k < s)
    (hm : m ≤ (max k (s-k) + 1).choose h) : Host m s k (2*m+s+3) (Finset.Icc 1 h) := by
  classical
  let r := max k (s-k) + 1
  let T := (Finset.univ : Finset (Fin r)).powersetCard h
  have hT : Fintype.card T = r.choose h := by
    simp [T]
  let e : T ≃ Fin (r.choose h) := Fintype.equivFinOfCardEq hT
  let E (i : Fin m) : T := e.symm (Fin.castLE hm i)
  let D (i : Fin m) : Finset (Fin r) := E i
  have hD (i : Fin m) : (D i).card = h :=
    (Finset.mem_powersetCard.mp (E i).property).2
  have hiD : Function.Injective D := by
    intro i j hij
    exact Fin.castLE_injective hm (e.symm.injective (Subtype.ext hij))
  have hsep {i j : Fin m} (hij : i ≠ j) : ∃ c ∈ D i, c ∉ D j := by
    by_contra! he
    exact hij (hiD (Finset.eq_of_subset_of_card_le he (by rw [hD, hD])))
  let U (c : Fin r) := Finset.univ.filter (fun i => c ∈ D i)
  let V (c : Fin r) := Finset.univ.filter (fun j => c ∉ D j)
  have board : Board (m+m+s+3) s k U V := by
    by_cases hr : r ≤ s-k+1
    · exact forward hk hks hr U V
    · apply reversePanels (Nat.le_of_lt hks) U V
      have hr' : r ≤ s-(s-k)+1 := by dsimp [r]; omega
      exact forward (k := s-k) (s := s) (by omega) (by omega) hr' V U
  rw [two_mul]
  obtain ⟨A,C,J,F,P,Q,hd,hS,hA,hP,hQ,hPL,hQR,hF,hDis,hBoth,hSign,hCount⟩ := board
  refine ⟨A,C,J,F,P,Q,hd,hS,hA,hP,hQ,hPL,hQR,hF,hDis,hBoth,?_,?_,?_⟩
  · exact ⟨fun _ => false, -1, by simpa using hSign⟩
  · intro X Y
    dsimp only
    rw [hCount X Y, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    have mulPos (a c : Nat) : 0 < a*c ↔ 0 < a ∧ 0 < c := by
      simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff]
    simp only [Finset.mem_univ, true_and, mulPos, Finset.card_pos]
    constructor
    · rintro ⟨c, ⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [Finset.mem_inter, U, V, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact ⟨i, hi.1, j, hj.1, fun e => hj.2 (e ▸ hi.2)⟩
    · rintro ⟨i, hi, j, hj, hij⟩
      obtain ⟨c, hc, hc'⟩ := hsep hij
      refine ⟨c, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
      · simp [U, hi, hc]
      · simp [V, hj, hc']
  · intro i j hij
    dsimp only
    rw [hCount {i} {j}]
    have heq : (∑ c : Fin r, ({i} ∩ U c).card * ({j} ∩ V c).card) = (D i \ D j).card := by
      calc
        _ = ∑ c : Fin r, if c ∈ D i \ D j then 1 else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have part (l : Fin m) (W : Finset (Fin m)) :
              ({l} ∩ W).card = if l ∈ W then 1 else 0 := by
            by_cases hw : l ∈ W
            · simp [hw]
            · have e' : {l} ∩ W = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hw)
              simp [e', hw]
          rw [part, part]
          by_cases hc : c ∈ D i <;> by_cases hc' : c ∈ D j <;> simp [U,V,hc,hc']
        _ = _ := by
          have he : (Finset.univ.filter fun c : Fin r => c ∈ D i \ D j) = D i \ D j := by ext c; simp
          rw [Finset.sum_boole, he]
          rfl
    rw [heq, Finset.mem_Icc]
    have hpos : 0 < (D i \ D j).card := by
      obtain ⟨c, hc, hc'⟩ := hsep hij
      exact Finset.card_pos.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc,hc'⟩⟩
    have hle := Finset.card_le_card (Finset.sdiff_subset (s := D i) (t := D j))
    exact ⟨hpos, hle.trans_eq (hD i)⟩

open scoped BigOperators Matrix

/-- Restrict the rows and columns to finite sets, keeping their subtype indices. -/
def cutMatrix {M N : Type*} (A : Matrix M N ℚ) (I : Finset M) (J : Finset N) :
    Matrix I J ℚ := A.submatrix Subtype.val Subtype.val

private def cutRestrict {N : Type*} (I : Finset N) : (N → ℚ) →ₗ[ℚ] (I → ℚ) :=
  LinearMap.funLeft ℚ ℚ Subtype.val

private def cutExtend {N : Type*} [DecidableEq N] (I : Finset N) : (I → ℚ) →ₗ[ℚ] (N → ℚ) where
  toFun x i := if hi : i ∈ I then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  map_smul' r x := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]

private theorem cut_restrict_extend {N : Type*} [DecidableEq N] (I : Finset N) (x : I → ℚ) :
    cutRestrict I (cutExtend I x) = x := by
  funext i
  simp [cutRestrict, cutExtend, i.property]

private theorem cut_restrict_compl_extend {N : Type*} [Fintype N] [DecidableEq N]
    (I : Finset N) (x : (Iᶜ : Finset N) → ℚ) : cutRestrict I (cutExtend Iᶜ x) = 0 := by
  funext i
  simp [cutRestrict, cutExtend, i.property]

private theorem cut_extend_restrict {N : Type*} [Fintype N] [DecidableEq N]
    (I : Finset N) (x : N → ℚ) (hx : cutRestrict Iᶜ x = 0) :
    cutExtend I (cutRestrict I x) = x := by
  funext i
  by_cases hi : i ∈ I
  · simp [cutExtend, cutRestrict, hi]
  · have hz := congrFun hx ⟨i, Finset.mem_compl.mpr hi⟩
    simpa [cutExtend, cutRestrict, hi] using hz.symm

private theorem cut_mulVecLin {M N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix M N ℚ) (I : Finset M) (J : Finset N) (x : J → ℚ) :
    (cutMatrix A I J).mulVecLin x = cutRestrict I (A.mulVecLin (cutExtend J x)) := by
  funext i
  change (∑ j : J, A i j * x j) = ∑ j : N, A i j * cutExtend J x j
  calc
    _ = ∑ j : J, A i j * cutExtend J x j := by
      apply Finset.sum_congr rfl
      intro j _
      simp [cutExtend, j.property]
    _ = ∑ j ∈ J, A i j * cutExtend J x j :=
      (J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl) (fun j => A i j * cutExtend J x j)).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro j _ hj
      simp [cutExtend, hj])

private theorem cut_nullity_le {N : Type*} [Fintype N] [DecidableEq N]
    (T H : Matrix N N ℚ) (I J : Finset N) (hHT : H * T = 1) :
    Module.finrank ℚ (cutMatrix T Jᶜ Iᶜ).mulVecLin.ker ≤
      Module.finrank ℚ (cutMatrix H I J).mulVecLin.ker := by
  have hinv (x : N → ℚ) : H.mulVecLin (T.mulVecLin x) = x := by
    change (H.mulVecLin.comp T.mulVecLin) x = x
    rw [← Matrix.mulVecLin_mul, hHT, Matrix.mulVecLin_one, LinearMap.id_apply]
  let f := (cutRestrict J).comp (T.mulVecLin.comp
    ((cutExtend Iᶜ).comp (cutMatrix T Jᶜ Iᶜ).mulVecLin.ker.subtype))
  have hrecover (x : (cutMatrix T Jᶜ Iᶜ).mulVecLin.ker) :
      H.mulVecLin (cutExtend J (f x)) = cutExtend Iᶜ x.1 := by
    have hx : (cutMatrix T Jᶜ Iᶜ).mulVecLin x.1 = 0 := LinearMap.mem_ker.mp x.2
    rw [cut_mulVecLin] at hx
    change H.mulVecLin (cutExtend J (cutRestrict J (T.mulVecLin (cutExtend Iᶜ x.1)))) = _
    rw [cut_extend_restrict J _ hx, hinv]
  have hmem (x : (cutMatrix T Jᶜ Iᶜ).mulVecLin.ker) :
      f x ∈ (cutMatrix H I J).mulVecLin.ker := by
    rw [LinearMap.mem_ker, cut_mulVecLin, hrecover, cut_restrict_compl_extend]
  apply LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hmem)
  intro x y hxy
  apply Subtype.ext
  have h : f x = f y := congrArg Subtype.val hxy
  have he : cutExtend Iᶜ x.1 = cutExtend Iᶜ y.1 := by
    rw [← hrecover x, ← hrecover y, h]
  simpa only [cut_restrict_extend] using congrArg (cutRestrict Iᶜ) he

/-- The two complementary submatrices of an invertible matrix and its inverse
have the same nullity. -/
theorem inverse_cut_nullity {N : Type*} [Fintype N] [DecidableEq N]
    (T H : Matrix N N ℚ) (I J : Finset N) (hTH : T * H = 1) (hHT : H * T = 1) :
    Module.finrank ℚ (cutMatrix H I J).mulVecLin.ker =
      Module.finrank ℚ (cutMatrix T Jᶜ Iᶜ).mulVecLin.ker := by
  apply le_antisymm _ (cut_nullity_le T H I J hHT)
  calc
    _ = Module.finrank ℚ (cutMatrix H Iᶜᶜ Jᶜᶜ).mulVecLin.ker :=
      congrArg₂ (fun R S : Finset N => Module.finrank ℚ (cutMatrix H R S).mulVecLin.ker)
        (compl_compl I).symm (compl_compl J).symm
    _ ≤ _ := cut_nullity_le H T Jᶜ Iᶜ hTH

/-- A finite matrix of rank at most `b` factors through a `b`-element index type. -/
theorem matrix_factor_of_rank_le {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℚ) {b : ℕ} (h : A.rank ≤ b) :
    ∃ (L : Matrix M (Fin b) ℚ) (R : Matrix (Fin b) N ℚ), A = L * R := by
  classical
  let e : LinearMap.range A.mulVecLin ≃ₗ[ℚ] (Fin A.rank → ℚ) :=
    (Module.finBasis ℚ (LinearMap.range A.mulVecLin)).equivFun
  let p : (Fin b → ℚ) →ₗ[ℚ] (Fin A.rank → ℚ) :=
    LinearMap.funLeft ℚ ℚ (Fin.castLE h)
  have hp : Function.Surjective p :=
    LinearMap.funLeft_surjective_of_injective ℚ ℚ _ (Fin.castLE_injective h)
  obtain ⟨q, hq⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let l := (LinearMap.range A.mulVecLin).subtype.comp (e.symm.toLinearMap.comp p)
  let r := q.comp (e.toLinearMap.comp A.mulVecLin.rangeRestrict)
  have hlr : l.comp r = A.mulVecLin := by
    have hs (x : Fin A.rank → ℚ) : p (q x) = x := LinearMap.congr_fun hq x
    apply LinearMap.ext
    intro x
    change (e.symm (p (q (e (A.mulVecLin.rangeRestrict x)))) : M → ℚ) = A.mulVecLin x
    rw [hs, e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, ?_⟩
  rw [← LinearMap.toMatrix'_comp, hlr]
  exact (LinearMap.toMatrix'_toLin' A).symm

/-- The rank increase from the complementary block to the inverse block is the
number of columns of the latter minus the number of columns of the former. -/
theorem inverse_cut_rank_add {N : Type*} [Fintype N] [DecidableEq N]
    (T H : Matrix N N ℚ) (I J : Finset N) (hTH : T * H = 1) (hHT : H * T = 1) :
    (cutMatrix H I J).rank + Fintype.card N = (cutMatrix T Jᶜ Iᶜ).rank + I.card + J.card := by
  have hT := (cutMatrix T Jᶜ Iᶜ).mulVecLin.finrank_range_add_finrank_ker
  have hH := (cutMatrix H I J).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_coe] at hT hH
  rw [inverse_cut_nullity T H I J hTH hHT] at hH
  have hi := I.card_add_card_compl
  omega

/-- Rank at most two on the complementary original block bounds the factor width
of the selected inverse block. -/
theorem inverse_cut_factor {N : Type*} [Fintype N] [DecidableEq N]
    (T H : Matrix N N ℚ) (I J : Finset N) (hTH : T * H = 1) (hHT : H * T = 1)
    {b : ℕ} (hRank : (cutMatrix T Jᶜ Iᶜ).rank ≤ 2)
    (hSize : I.card + J.card + 2 ≤ Fintype.card N + b) :
    ∃ (L : Matrix I (Fin b) ℚ) (R : Matrix (Fin b) J ℚ), cutMatrix H I J = L * R := by
  apply matrix_factor_of_rank_le
  have he := inverse_cut_rank_add T H I J hTH hHT
  omega

/-- A matrix supported on specified row and column strips has rank at most the
sum of the strip counts, including when one or both of the strip sets are empty. -/
theorem matrix_rank_le_of_strips {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℚ) (rows : Finset M) (cols : Finset N)
    (hA : ∀ i j, i ∉ rows → j ∉ cols → A i j = 0) : A.rank ≤ rows.card + cols.card := by
  classical
  let L : Matrix M (rows ⊕ cols) ℚ := Matrix.of fun i k =>
    match k with
    | .inl r => if r.1 = i then 1 else 0
    | .inr c => if i ∈ rows then 0 else A i c
  let R : Matrix (rows ⊕ cols) N ℚ := Matrix.of fun k j =>
    match k with
    | .inl r => A r j
    | .inr c => if c.1 = j then 1 else 0
  have hLR : L * R = A := by
    ext i j
    simp only [L, R, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply]
    by_cases hi : i ∈ rows
    · rw [Fintype.sum_eq_single (⟨i, hi⟩ : rows)]
      · simp [hi]
      · intro r hr
        rw [ite_eq_right (fun he => hr (Subtype.ext he)), zero_mul]
    · have h0 : (∑ r : rows, (if r.1 = i then (1 : ℚ) else 0) * A r j) = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        have hne : r.1 ≠ i := fun he => hi (he ▸ r.property)
        rw [ite_eq_right hne, zero_mul]
      simp only [hi, ite_false, h0, zero_add]
      by_cases hj : j ∈ cols
      · rw [Fintype.sum_eq_single (⟨j, hj⟩ : cols)]
        · simp
        · intro c hc
          rw [ite_eq_right (fun he => hc (Subtype.ext he)), mul_zero]
      · rw [hA i j hi hj]
        apply Finset.sum_eq_zero
        intro c _
        have hne : c.1 ≠ j := fun he => hj (he ▸ c.property)
        rw [ite_eq_right hne, mul_zero]
  rw [← hLR]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans_eq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]))

/-- The border row and column need not themselves belong to the complementary
block: any entries outside those two strips must vanish. -/
theorem inverse_cut_factor_of_border {N : Type*} [Fintype N] [DecidableEq N]
    (T H : Matrix N N ℚ) (I J : Finset N) (hTH : T * H = 1) (hHT : H * T = 1)
    (row col : N) (hZero : ∀ i j, i ∉ J → j ∉ I → i ≠ row → j ≠ col → T i j = 0)
    {b : ℕ} (hSize : I.card + J.card + 2 ≤ Fintype.card N + b) :
    ∃ (L : Matrix I (Fin b) ℚ) (R : Matrix (Fin b) J ℚ), cutMatrix H I J = L * R := by
  let rows := Finset.univ.filter fun i : ↥(Jᶜ : Finset N) => i.1 = row
  let cols := Finset.univ.filter fun j : ↥(Iᶜ : Finset N) => j.1 = col
  have hcard (s : Finset N) (a : N) :
      (Finset.univ.filter fun i : s => i.1 = a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    apply Subtype.ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.trans hj.symm
  apply inverse_cut_factor T H I J hTH hHT _ hSize
  refine (matrix_rank_le_of_strips (cutMatrix T Jᶜ Iᶜ) rows cols ?_).trans
    (Nat.add_le_add (hcard Jᶜ row) (hcard Iᶜ col))
  intro i j hi hj
  exact hZero i j (Finset.mem_compl.mp i.property) (Finset.mem_compl.mp j.property)
    (by simpa [rows] using hi) (by simpa [cols] using hj)

open scoped BigOperators

private theorem interpRankConstantOffDiag {m : Nat} (hm : 2 ≤ m)
    (D : Matrix (Fin m) (Fin m) ℚ) (t : ℚ) (ht : t ≠ 0)
    (hdiag : ∀ i, D i i = 0) (hoff : ∀ i j, i ≠ j → D i j = t) :
    D.rank = m := by
  classical
  suffices h : Function.Surjective D.mulVec by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp h
  intro y
  let s : ℚ := ∑ j : Fin m, y j / t
  let c : ℚ := s / ((m : ℚ) - 1)
  let w : Fin m → ℚ := fun j => c - y j / t
  have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have hc : c * ((m : ℚ) - 1) = s := (eq_div_iff (sub_ne_zero.mpr hm'.ne')).mp rfl
  have hw : (∑ j : Fin m, w j) = c := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change (m : ℚ) * c - s = c
    linear_combination hc
  refine ⟨w, funext fun i => ?_⟩
  change ∑ j : Fin m, D i j * w j = y i
  have hterm (j : Fin m) : D i j * w j = t * w j - if i = j then t * w j else 0 := by
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · simp [h, hoff i j h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  simp [w]
  field_simp
  ring

open MvPolynomial in
/-- A zero-diagonal count matrix with positive off-diagonal entries in `levels`
can be interpolated to an invertible diagonal matrix using homogeneous polynomials.
The auxiliary variable is evaluated at `1`, so all exponents have the same total degree. -/
theorem interpolationUpperBound {m b : Nat} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin b) ℚ) (B : Matrix (Fin b) (Fin m) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ) (count : Fin m → Fin m → Nat)
    (levels : Finset Nat)
    (hfactor : ∀ i j, D i j = ∑ a : Fin b, A i a * B a j)
    (hcount : ∀ i j, D i j = (count i j : ℚ))
    (hdiag : ∀ i, count i i = 0)
    (hoff : ∀ i j, i ≠ j → 0 < count i j ∧ count i j ∈ levels) :
    m ≤ (b + levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b) := by
  classical
  let L (i : Fin m) : MvPolynomial (Fin (b + 1)) ℚ :=
    ∑ a : Fin b, C (A i a) * X a.succ
  let G (i : Fin m) (l : Nat) : MvPolynomial (Fin (b + 1)) ℚ :=
    if l = 0 then X 0 else C (l : ℚ) * X 0 - L i
  let P (i : Fin m) := ∏ l ∈ levels, G i l
  let value (j : Fin m) : Fin (b + 1) → ℚ := Fin.cons 1 (fun a => B a j)
  have hLhom (i : Fin m) : (L i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun a _ => isHomogeneous_C_mul_X (A i a) a.succ)
  have hGhom (i : Fin m) (l : Nat) : (G i l).IsHomogeneous 1 := by
    by_cases hl : l = 0
    · simpa [G, hl] using (isHomogeneous_X ℚ (0 : Fin (b + 1)))
    · simpa [G, hl] using (isHomogeneous_C_mul_X (l : ℚ) (0 : Fin (b + 1))).sub (hLhom i)
  have hPhom (i : Fin m) : (P i).IsHomogeneous levels.card := by
    simpa [P] using IsHomogeneous.prod levels (G i) (fun _ => 1) (fun l _ => hGhom i l)
  have hLval (i j : Fin m) : eval (value j) (L i) = (count i j : ℚ) := by
    simp only [L, map_sum, map_mul, eval_C, eval_X, value, Fin.cons_succ]
    rw [← hfactor i j, hcount i j]
  have hGval (i j : Fin m) (l : Nat) :
      eval (value j) (G i l) = if l = 0 then 1 else (l : ℚ) - (count i j : ℚ) := by
    by_cases hl : l = 0 <;> simp [G, hl, hLval, value]
  let δ (l : Nat) : ℚ := if l = 0 then 1 else l
  let z : ℚ := ∏ l ∈ levels, δ l
  have hz : z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    by_cases hl : l = 0 <;> simp [δ, hl]
  let E : Matrix (Fin m) (Fin m) ℚ := fun i j => eval (value j) (P i)
  have hE : E = Matrix.diagonal (fun _ => z) := by
    ext i j
    change eval (value j) (P i) = Matrix.diagonal (fun _ => z) i j
    simp only [P, map_prod, hGval, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [hdiag, z, δ]
    · rw [ite_eq_right hij]
      obtain ⟨hpos, hmem⟩ := hoff i j hij
      apply Finset.prod_eq_zero hmem
      simp [Nat.ne_of_gt hpos]
  let T := (Finset.univ : Finset (Fin (b + 1))).finsuppAntidiag levels.card
  let U : Matrix (Fin m) ↥T ℚ := fun i e => (P i).coeff e.val
  let V : Matrix ↥T (Fin m) ℚ := fun e j => ∏ a : Fin (b + 1), value j a ^ e.val a
  have hUV : U * V = E := by
    ext i j
    change (∑ e : ↥T, (P i).coeff e.val * ∏ a : Fin (b + 1), value j a ^ e.val a) =
      eval (value j) (P i)
    rw [Finset.sum_coe_sort T (fun e => (P i).coeff e *
      ∏ a : Fin (b + 1), value j a ^ e a), eval_eq']
    symm
    apply Finset.sum_subset
    · intro e he
      refine Finset.mem_finsuppAntidiag'.mpr ⟨?_, Finset.subset_univ _⟩
      exact (hPhom i).degree_eq_sum_deg_support he |>.symm
    · intro e _ he
      rw [notMem_support_iff.mp he, zero_mul]
  have hcard : T.card = (b + levels.card).choose levels.card := by
    dsimp only [T]
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  constructor
  · have hrankE : E.rank = m := by
      rw [hE, Matrix.rank_diagonal]
      simp [hz]
    calc
      m = (U * V).rank := by rw [hUV, hrankE]
      _ ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ Fintype.card ↥T := Matrix.rank_le_card_width U
      _ = _ := by rw [Fintype.card_coe, hcard]
  · intro hsingle
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hsingle
    have hoff' (i j : Fin m) (hij : i ≠ j) : count i j = l := by
      simpa [hl] using (hoff i j hij).2
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
    have hlpos : 0 < l := by rw [← hoff' i j hij]; exact (hoff i j hij).1
    have hDrank : D.rank = m := by
      apply interpRankConstantOffDiag hm D (l : ℚ) (by exact_mod_cast hlpos.ne')
      · intro a
        simp [hcount, hdiag]
      · intro a c hac
        rw [hcount, hoff' a c hac]
    have hAB : A * B = D := by
      ext i j
      exact (hfactor i j).symm
    rw [← hDrank, ← hAB]
    exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

open scoped BigOperators

private lemma orient_from {m : Nat} (hm : 3 ≤ m)
    (p₁ p₂ q₁ q₂ : Fin m → ℚ) (a c : Fin m → Fin m → ℚ)
    (hp : ∀ i, p₁ i * p₂ i = 0) (hq : ∀ j, q₁ j * q₂ j = 0)
    (hn : ∀ i j, i ≠ j → p₁ i * q₂ j * a i j + p₂ i * q₁ j * c i j ≠ 0)
    (i₀ : Fin m) (hi₀ : p₂ i₀ = 0) : (∀ i, p₂ i = 0) ∧ (∀ j, q₁ j = 0) := by
  have qaway (j : Fin m) (hj : j ≠ i₀) : q₁ j = 0 := by
    have h : q₂ j ≠ 0 := fun hz => hn i₀ j hj.symm (by simp [hz, hi₀])
    exact (mul_eq_zero.mp (hq j)).resolve_right h
  have hp₂ (i : Fin m) : p₂ i = 0 := by
    obtain ⟨j, hj, hj'⟩ := Fin.exists_ne_and_ne_of_two_lt i i₀ (by omega)
    have h : p₁ i ≠ 0 := fun hz => hn i j hj.symm (by simp [hz, qaway j hj'])
    exact (mul_eq_zero.mp (hp i)).resolve_left h
  refine ⟨hp₂, fun j => ?_⟩
  obtain ⟨i, hi, _⟩ := Fin.exists_ne_and_ne_of_two_lt j j (by omega)
  have h : q₂ j ≠ 0 := fun hz => hn i j hi (by simp [hz, hp₂ i])
  exact (mul_eq_zero.mp (hq j)).resolve_right h

private lemma orientations {m : Nat} (hm : 3 ≤ m)
    (p₁ p₂ q₁ q₂ : Fin m → ℚ) (a c : Fin m → Fin m → ℚ)
    (hp : ∀ i, p₁ i * p₂ i = 0) (hq : ∀ j, q₁ j * q₂ j = 0)
    (hn : ∀ i j, i ≠ j → p₁ i * q₂ j * a i j + p₂ i * q₁ j * c i j ≠ 0) :
    ((∀ i, p₂ i = 0) ∧ (∀ j, q₁ j = 0)) ∨ ((∀ i, p₁ i = 0) ∧ (∀ j, q₂ j = 0)) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  rcases mul_eq_zero.mp (hp i₀) with h | h
  · right
    apply orient_from hm p₂ p₁ q₂ q₁ c a (fun i => by simpa [mul_comm] using hp i)
      (fun j => by simpa [mul_comm] using hq j) _ i₀ h
    intro i j hij
    simpa only [add_comm] using hn i j hij
  · exact Or.inl (orient_from hm p₁ p₂ q₁ q₂ a c hp hq hn i₀ h)

private lemma bordered_transfer {n b : Nat} (F : Matrix (Fin n) (Fin n) ℚ)
    (T H : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℚ)
    (hTH : T * H = 1) (hHT : H * T = 1)
    (hT : ∀ i j, T (Sum.inl i) (Sum.inl j) = F i j)
    (cols rows : Finset (Fin n)) (hzero : ∀ i j, i ∉ rows → j ∉ cols → F i j = 0)
    (hsize : cols.card + rows.card + 2 ≤ (n+1)+b) :
    ∃ (L : Matrix cols (Fin b) ℚ) (R : Matrix (Fin b) rows ℚ),
      ∀ i : cols, ∀ j : rows, H (.inl i.1) (.inl j.1) = ∑ a : Fin b, L i a * R a j := by
  classical
  let e : Fin n ↪ Fin n ⊕ Fin 1 := Function.Embedding.inl
  let I := cols.map e
  let J := rows.map e
  have hmem (X : Finset (Fin n)) (i : Fin n) : Sum.inl i ∈ X.map e ↔ i ∈ X := by
    change e i ∈ X.map e ↔ i ∈ X
    simp
  have hz (i j : Fin n ⊕ Fin 1) (hi : i ∉ J) (hj : j ∉ I)
      (hi' : i ≠ .inr 0) (hj' : j ≠ .inr 0) : T i j = 0 := by
    rcases i with i | i
    · rcases j with j | j
      · rw [hT]
        exact hzero i j (fun h => hi ((hmem rows i).mpr h)) (fun h => hj ((hmem cols j).mpr h))
      · exact False.elim (hj' (congrArg Sum.inr (Subsingleton.elim j 0)))
    · exact False.elim (hi' (congrArg Sum.inr (Subsingleton.elim i 0)))
  obtain ⟨L,R,hLR⟩ := inverse_cut_factor_of_border T H I J hTH hHT (.inr 0) (.inr 0)
    hz (b := b) (by simpa [I,J] using hsize)
  let ei (i : cols) : I := ⟨.inl i.1, (hmem cols i.1).mpr i.property⟩
  let ej (j : rows) : J := ⟨.inl j.1, (hmem rows j.1).mpr j.property⟩
  refine ⟨fun i k => L (ei i) k, fun k j => R k (ej j), fun i j => ?_⟩
  exact congrArg (fun M : Matrix I J ℚ => M (ei i) (ej j)) hLR

open Classical

private def mark {n : Nat} (p : Fin n × Fin n) (a : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.single p.1 p.2 a

private def detPairMatrix {m n : Nat} (M : Matrix (Fin n) (Fin n) ℚ)
    (P Q : Fin m → Fin n × Fin n) (a c : Fin m → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => (M + mark (P i) (a i) + mark (Q j) (c j)).det

private def RankBridge : Prop :=
  ∀ {m n b : Nat}, 3 ≤ m → 4 ≤ b →
    ∀ (M : Matrix (Fin n) (Fin n) ℚ) (P Q : Fin m → Fin n × Fin n) (a c : Fin m → ℚ)
      (A Cp Cq : Finset (Fin n)),
    (∀ i, (P i).1 ∈ A ∧ (P i).2 ∈ Cp) →
    (∀ j, (Q j).1 ∉ A ∧ (Q j).2 ∈ Cq) →
    (∀ i j, i ∈ A → j ∉ Cp → M i j = 0) →
    (∀ i j, i ∉ A → j ∉ Cq → M i j = 0) →
    Cp.card + (Finset.univ \ A).card + 2 ≤ (n+1)+b →
    Cq.card + A.card + 2 ≤ (n+1)+b →
    M.det = 0 → (∀ i, (M + mark (P i) (a i)).det = 0) →
    (∀ j, (M + mark (Q j) (c j)).det = 0) →
    (∀ i j, i ≠ j → detPairMatrix M P Q a c i j ≠ 0) →
    (detPairMatrix M P Q a c).rank ≤ b

private lemma host_upper (rankBridge : RankBridge) {m s k n : Nat} (hm : 3 ≤ m) (hks : k ≤ s)
    (levels : Finset Nat) (hh : Host m s k n levels) :
    let b := max 4 (max k (s-k) + 1)
    m ≤ (b+levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b) := by
  classical
  let b := max 4 (max k (s-k) + 1)
  obtain ⟨A,C,J,F,P,Q,hCJ,hS,hA,_,_,hPL,hQR,hF,hDis,_,⟨neg,z,hz⟩,hValid,hLevels⟩ := hh
  let S := Finset.univ \ (C ∪ J)
  let Ap := Finset.univ \ A
  let Cp := C ∪ S
  let Cq := J ∪ S
  let word (X Y : Finset (Fin m)) := F ∪ (X.image P ∪ Y.image Q)
  let W := word Finset.univ Finset.univ
  let M := signed neg F
  let a (i : Fin m) := weight neg (P i)
  let c (j : Fin m) := weight neg (Q j)
  let D := detPairMatrix M P Q a c
  let count (i j : Fin m) := matchCount (word {i} {j})
  dsimp only at hValid hLevels
  have hV : ∀ X Y, 0 < matchCount (word X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j := by
    intro X Y
    convert hValid X Y using 5
    unfold matchCount word
    apply congrArg Finset.card
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : ∀ i j, i ≠ j → count i j ∈ levels := by
    intro i j hij
    convert hLevels i j hij using 4
    unfold count matchCount word
    apply congrArg Finset.card
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  clear hValid hLevels
  have hValid := hV
  have hLevels := hL
  have hd (i : Fin m) : count i i = 0 := by
    apply Nat.eq_zero_of_not_pos
    simpa [count] using (hValid {i} {i}).not
  have hp (i j : Fin m) (hij : i ≠ j) : 0 < count i j :=
    (hValid {i} {j}).2 ⟨i, by simp, j, by simp, hij⟩
  have hPL' (i : Fin m) : (P i).1 ∈ A ∧ (P i).2 ∈ Cp :=
    Finset.mem_product.mp (hPL (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hQR' (j : Fin m) : (Q j).1 ∉ A ∧ (Q j).2 ∈ Cq := by
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp (hQR (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    exact ⟨(Finset.mem_sdiff.mp hr).2, hc⟩
  have hPN (i : Fin m) : P i ∉ F := fun hi => Finset.disjoint_left.mp hDis hi
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hQN (j : Fin m) : Q j ∉ F := fun hj => Finset.disjoint_left.mp hDis hj
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hPQ (i j : Fin m) : P i ≠ Q j := fun h => (hQR' j).1 (h ▸ (hPL' i).1)
  have hopP (i j : Fin n) (hi : i ∈ A) (hj : j ∉ Cp) : M i j = 0 := by
    have hn : (i,j) ∉ F := by
      intro he
      rcases Finset.mem_union.mp (hF he) with h | h
      · exact hj (Finset.mem_product.mp h).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2 hi
    simp [M, signed, hn]
  have hopQ (i j : Fin n) (hi : i ∉ A) (hj : j ∉ Cq) : M i j = 0 := by
    have hn : (i,j) ∉ F := by
      intro he
      rcases Finset.mem_union.mp (hF he) with h | h
      · exact hi (Finset.mem_product.mp h).1
      · exact hj (Finset.mem_product.mp h).2
    simp [M, signed, hn]
  have dcs : Disjoint C S := Finset.disjoint_left.mpr fun x hx hs =>
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hx)
  have djs : Disjoint J S := Finset.disjoint_left.mpr fun x hx hs =>
    (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ hx)
  have allColumns := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C ∪ J))
  rw [Finset.card_union_of_disjoint hCJ, Finset.card_univ, Fintype.card_fin] at allColumns
  have allRows := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  rw [Finset.card_univ, Fintype.card_fin] at allRows
  have bbk : k+1 ≤ b := (Nat.succ_le_succ (le_max_left k (s-k))).trans (le_max_right 4 _)
  have bbs : s-k+1 ≤ b := (Nat.succ_le_succ (le_max_right k (s-k))).trans (le_max_right 4 _)
  have sizeP : Cp.card + Ap.card + 2 ≤ (n+1)+b := by
    rw [show Cp.card = C.card + S.card from Finset.card_union_of_disjoint dcs]
    change C.card + S.card + (Finset.univ \ A).card + 2 ≤ n + 1 + b
    change (Finset.univ \ (C ∪ J)).card + (C.card + J.card) = n at allColumns
    change S.card = s at hS
    change S.card + (C.card + J.card) = n at allColumns
    omega
  have sizeQ : Cq.card + A.card + 2 ≤ (n+1)+b := by
    rw [show Cq.card = J.card + S.card from Finset.card_union_of_disjoint djs]
    change S.card + (C.card + J.card) = n at allColumns
    change S.card = s at hS
    omega
  have detWord (X Y : Finset (Fin m)) :
      (signed neg (word X Y)).det = (z : ℚ) * (matchCount (word X Y) : ℚ) := by
    apply det_signed neg _ W _ z hz
    exact Finset.union_subset_union (Finset.Subset.refl F) (Finset.union_subset_union
      (Finset.image_subset_image (Finset.subset_univ _)) (Finset.image_subset_image (Finset.subset_univ _)))
  have zerol (X : Finset (Fin m)) : matchCount (word X ∅) = 0 := by
    apply Nat.eq_zero_of_not_pos
    simpa using (hValid X ∅).not
  have zeror (Y : Finset (Fin m)) : matchCount (word ∅ Y) = 0 := by
    apply Nat.eq_zero_of_not_pos
    simpa using (hValid ∅ Y).not
  have detBase : M.det = 0 := by
    have h := detWord ∅ ∅
    rw [zeror] at h
    simpa [M, word] using h
  have detP (i : Fin m) : (M + mark (P i) (a i)).det = 0 := by
    have h := detWord {i} ∅
    rw [zerol] at h
    simpa [M, mark, a, word, Finset.union_comm F, signed_add_one neg F (P i) (hPN i)] using h
  have detQ (j : Fin m) : (M + mark (Q j) (c j)).det = 0 := by
    have h := detWord ∅ {j}
    rw [zeror] at h
    simpa [M, mark, c, word, Finset.union_comm F, signed_add_one neg F (Q j) (hQN j)] using h
  have detD (i j : Fin m) : D i j = (z : ℚ) * (count i j : ℚ) := by
    have hW : word {i} {j} = insert (Q j) (insert (P i) F) := by
      ext x
      simp [word, or_left_comm]
    have hQ' : Q j ∉ insert (P i) F := by simp [hQN j, (hPQ i j).symm]
    have h := detWord {i} {j}
    conv at h => lhs; rw [hW, signed_add_one neg _ _ hQ', signed_add_one neg _ _ (hPN i)]
    exact h
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by intro h; have eq := congrArg Fin.val h; contradiction
  have hWpos : 0 < matchCount (word {i₀} {j₀}) := hp i₀ j₀ hij₀
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hWpos
  have hWπ : ∀ i, (i,π i) ∈ W := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    intro i
    exact Finset.union_subset_union (Finset.Subset.refl F) (Finset.union_subset_union
      (Finset.image_subset_image (Finset.subset_univ _)) (Finset.image_subset_image (Finset.subset_univ _))) (hπ i)
  have zne : (z : ℚ) ≠ 0 := by
    have hz' : z ≠ 0 := by
      rw [← hz π hWπ]
      refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr ?_)
      intro i _
      split <;> norm_num
    exact_mod_cast hz'
  have detNe (i j : Fin m) (hij : i ≠ j) : D i j ≠ 0 := by
    rw [detD]
    exact mul_ne_zero zne (by exact_mod_cast (hp i j hij).ne')
  have hr : D.rank ≤ b := rankBridge hm (le_max_left 4 _) M P Q a c A Cp Cq
    hPL' hQR' hopP hopQ sizeP sizeQ detBase detP detQ detNe
  obtain ⟨L,R,hLR⟩ := matrix_factor_of_rank_le D hr
  let D' : Matrix (Fin m) (Fin m) ℚ := fun i j => count i j
  apply interpolationUpperBound (by omega) (fun i t => L i t / (z : ℚ)) R D' count levels
    _ (fun _ _ => rfl) hd (fun i j hij => ⟨hp i j hij, hLevels i j hij⟩)
  intro i j
  change (count i j : ℚ) = ∑ t : Fin b, (L i t / (z : ℚ)) * R t j
  calc
    _ = D i j / (z : ℚ) := by rw [detD, mul_comm, mul_div_cancel_right₀ _ zne]
    _ = _ := by rw [hLR, Matrix.mul_apply]; simp only [div_mul_eq_mul_div, Finset.sum_div]

open Matrix
noncomputable section DetUpdates

variable {n a q : Type*} [Fintype n] [Fintype a] [Fintype q]
  [DecidableEq n] [DecidableEq a] [DecidableEq q]

private theorem du_aux_unit_det (D : Matrix a a ℚ) :
    (fromBlocks D (1 : Matrix a a ℚ) (-1 : Matrix a a ℚ) 0).det = 1 := by
  have h : fromBlocks D (1 : Matrix a a ℚ) (-1 : Matrix a a ℚ) 0 =
      fromBlocks (1 : Matrix a a ℚ) (1 - D) 0 1 *
        fromBlocks (1 : Matrix a a ℚ) 0 (-1) 1 *
        fromBlocks (1 : Matrix a a ℚ) 1 0 1 := by
    simp only [fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
    congr 1 <;> abel
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁]
  simp

/-- Appending a second copy of the border, coupled by opposite identities, recovers the
leading principal determinant. -/
theorem du_det_extract (T : Matrix (n ⊕ a) (n ⊕ a) ℚ) :
    (fromBlocks T (fromRows 0 (1 : Matrix a a ℚ))
      (fromCols 0 (-1 : Matrix a a ℚ)) 0).det = T.toBlocks₁₁.det := by
  let D := T.toBlocks₂₂
  let J : Matrix (a ⊕ a) (a ⊕ a) ℚ := fromBlocks D 1 (-1) 0
  let Ji : Matrix (a ⊕ a) (a ⊕ a) ℚ := fromBlocks 0 (-1) 1 D
  let K : Matrix n (a ⊕ a) ℚ := fromCols T.toBlocks₁₂ 0
  let L : Matrix (a ⊕ a) n ℚ := fromRows T.toBlocks₂₁ 0
  have hJ : J.det = 1 := du_aux_unit_det D
  have hJi : Ji * J = 1 := by
    simp [Ji, J, fromBlocks_multiply, fromBlocks_one]
  have : Invertible J := Matrix.invertibleOfIsUnitDet J (hJ ▸ isUnit_one)
  have hK : K * Ji * L = 0 := by
    simp [K, Ji, L, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  have hB : fromBlocks T (fromRows 0 (1 : Matrix a a ℚ))
      (fromCols 0 (-1 : Matrix a a ℚ)) 0 =
      (fromBlocks T.toBlocks₁₁ K L J).submatrix (Equiv.sumAssoc n a a) (Equiv.sumAssoc n a a) := by
    ext ((i | i) | i) ((j | j) | j) <;> rfl
  rw [hB, det_submatrix_equiv_self, det_fromBlocks₂₂, invOf_eq_left_inv hJi, hJ, one_mul,
    hK, sub_zero]

/-- Schur restriction for a finite-rank update of the leading principal block of an
invertible border. The determinant on the right uses only the update coordinates and
one copy of the border coordinates. -/
theorem du_bordered_det_update (T : Matrix (n ⊕ a) (n ⊕ a) ℚ) (hT : T.det ≠ 0)
    (X : Matrix n q ℚ) (Y : Matrix q n ℚ) :
    (T.toBlocks₁₁ + X * Y).det = T.det *
      (fromBlocks (1 + Y * (T⁻¹).toBlocks₁₁ * X) (Y * (T⁻¹).toBlocks₁₂)
        ((T⁻¹).toBlocks₂₁ * X) (T⁻¹).toBlocks₂₂).det := by
  let E : Matrix (n ⊕ a) a ℚ := fromRows 0 1
  let R : Matrix a (n ⊕ a) ℚ := fromCols 0 (-1)
  let U : Matrix (n ⊕ a) q ℚ := fromRows X 0
  let V : Matrix q (n ⊕ a) ℚ := fromCols (-Y) 0
  let W : Matrix ((n ⊕ a) ⊕ (q ⊕ a)) ((n ⊕ a) ⊕ (q ⊕ a)) ℚ :=
    fromBlocks T (fromCols U E) (fromRows V R) (fromBlocks 1 0 0 0)
  let e : ((n ⊕ a) ⊕ a) ⊕ q ≃ (n ⊕ a) ⊕ (q ⊕ a) :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))
  have : Invertible T := Matrix.invertibleOfIsUnitDet T (isUnit_iff_ne_zero.mpr hT)
  have hW : W.submatrix e e =
      fromBlocks (fromBlocks T E R 0) (fromRows U 0) (fromCols V 0) 1 := by
    ext ((i | i) | i) ((j | j) | j) <;> rfl
  have hUV : U * V = fromBlocks (-(X * Y)) 0 0 0 := by
    simp only [U, V, fromRows_mul_fromCols]
    simp
  have hW' : W.det = (T.toBlocks₁₁ + X * Y).det := by
    rw [← det_submatrix_equiv_self e W, hW, det_fromBlocks_one₂₂, fromRows_mul_fromCols, hUV]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    have hsub : fromBlocks T E R 0 - fromBlocks (fromBlocks (-(X * Y)) 0 0 0) 0 0 0 =
        fromBlocks
          (fromBlocks (T.toBlocks₁₁ + X * Y) T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂)
          E R 0 := by
      ext ((i | i) | i) ((j | j) | j) <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    rw [hsub]
    exact du_det_extract _
  rw [← hW']
  change (fromBlocks T (fromCols U E) (fromRows V R) (fromBlocks 1 0 0 0)).det = _
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  congr 1
  conv_lhs => rw [← fromBlocks_toBlocks (T⁻¹)]
  simp only [E, R, U, V, fromRows_fromCols_eq_fromBlocks, fromCols_fromRows_eq_fromBlocks,
    fromBlocks_multiply, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  ext (i | i) (j | j) <;> simp

omit [DecidableEq n] in
private theorem du_diag_sandwich (L R : Matrix n n ℚ) (T : Matrix (n ⊕ a) (n ⊕ a) ℚ) :
    fromBlocks L 0 0 (1 : Matrix a a ℚ) * T * fromBlocks R 0 0 (1 : Matrix a a ℚ) =
      fromBlocks (L * T.toBlocks₁₁ * R) (L * T.toBlocks₁₂) (T.toBlocks₂₁ * R) T.toBlocks₂₂ := by
  nth_rewrite 1 [← fromBlocks_toBlocks T]
  simp [fromBlocks_multiply]

/-- A square matrix of corank `t` admits an invertible border with `t` added indices.
The matching bottom-right block of the inverse is zero. -/
theorem du_exists_border (F : Matrix n n ℚ) (t : ℕ) (ht : Fintype.card n - F.rank = t) :
    ∃ T : Matrix (n ⊕ Fin t) (n ⊕ Fin t) ℚ,
      T.toBlocks₁₁ = F ∧ T.det ≠ 0 ∧ (T⁻¹).toBlocks₂₂ = 0 := by
  classical
  subst t
  let a := Fin (Fintype.card n - F.rank)
  let p := Fin F.rank
  obtain ⟨V, U, e, hV, hU, hF⟩ := Matrix.exists_rank_normal_form F
  let A : Matrix (p ⊕ a) (p ⊕ a) ℚ := fromBlocks 1 0 0 0
  let N : Matrix ((p ⊕ a) ⊕ a) ((p ⊕ a) ⊕ a) ℚ :=
    fromBlocks A (fromRows 0 1) (fromCols 0 (-1)) 0
  let Ni : Matrix ((p ⊕ a) ⊕ a) ((p ⊕ a) ⊕ a) ℚ :=
    fromBlocks A (fromRows 0 (-1)) (fromCols 0 1) 0
  let f : n ⊕ a ≃ (p ⊕ a) ⊕ a := e.sumCongr (Equiv.refl _)
  let H := N.submatrix f f
  let Hi := Ni.submatrix f f
  have hN : Ni * N = 1 := by
    simp only [Ni, N, A, fromBlocks_multiply, fromRows_mul_fromCols, fromCols_mul_fromRows,
      fromBlocks_mul_fromRows, fromCols_mul_fromBlocks]
    simp [fromBlocks_add, fromBlocks_one]
  have hH : Hi * H = 1 := by
    simp [Hi, H, hN, submatrix_one_equiv]
  have hH₁ : H.toBlocks₁₁ = V * F * U := by
    rw [hF]
    rfl
  have hHi₂ : Hi.toBlocks₂₂ = 0 := rfl
  have hVd := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUd := (Matrix.isUnit_iff_isUnit_det U).mp hU
  let L : Matrix (n ⊕ a) (n ⊕ a) ℚ := fromBlocks V⁻¹ 0 0 1
  let Li : Matrix (n ⊕ a) (n ⊕ a) ℚ := fromBlocks V 0 0 1
  let R : Matrix (n ⊕ a) (n ⊕ a) ℚ := fromBlocks U⁻¹ 0 0 1
  let Ri : Matrix (n ⊕ a) (n ⊕ a) ℚ := fromBlocks U 0 0 1
  have hl : Li * L = 1 := by simp [Li, L, fromBlocks_multiply, fromBlocks_one, mul_nonsing_inv _ hVd]
  have hr : Ri * R = 1 := by simp [Ri, R, fromBlocks_multiply, fromBlocks_one, mul_nonsing_inv _ hUd]
  let T := L * H * R
  let Ti := Ri * Hi * Li
  have hTi : Ti * T = 1 := calc
    Ti * T = Ri * (Hi * ((Li * L) * H)) * R := by simp only [Ti, T, mul_assoc]
    _ = 1 := by rw [hl, one_mul, hH, mul_one, hr]
  refine ⟨T, ?_, Matrix.det_ne_zero_of_left_inverse hTi, ?_⟩
  · change (fromBlocks V⁻¹ 0 0 1 * H * fromBlocks U⁻¹ 0 0 1).toBlocks₁₁ = F
    rw [du_diag_sandwich, toBlocks_fromBlocks₁₁, hH₁, ← mul_assoc V⁻¹ (V * F) U,
      ← mul_assoc V⁻¹ V F, nonsing_inv_mul _ hVd, one_mul, mul_nonsing_inv_cancel_right _ _ hUd]
  · rw [Matrix.inv_eq_left_inv hTi]
    change (fromBlocks U 0 0 1 * Hi * fromBlocks V 0 0 1).toBlocks₂₂ = 0
    rw [du_diag_sandwich, toBlocks_fromBlocks₂₂, hHi₂]

private theorem du_det_one_one (A B C : Matrix (Fin 1) (Fin 1) ℚ) :
    (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).det = -(B 0 0 * C 0 0) := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  have h₀ : e 0 = Sum.inl 0 := by decide
  have h₁ : e 1 = Sum.inr 0 := by decide
  rw [← det_submatrix_equiv_self e (fromBlocks A B C 0), det_fin_two]
  simp [h₀, h₁]

private theorem du_det_two_one (A : Matrix (Fin 2) (Fin 2) ℚ)
    (B : Matrix (Fin 2) (Fin 1) ℚ) (C : Matrix (Fin 1) (Fin 2) ℚ) :
    (fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℚ)).det =
      A 0 1 * B 1 0 * C 0 0 + A 1 0 * B 0 0 * C 0 1 -
        A 0 0 * (B 1 0 * C 0 1) - A 1 1 * (B 0 0 * C 0 0) := by
  let e : Fin 3 ≃ Fin 2 ⊕ Fin 1 := (finSumFinEquiv (m := 2) (n := 1)).symm
  have h₀ : e 0 = Sum.inl 0 := by decide
  have h₁ : e 1 = Sum.inl 1 := by decide
  have h₂ : e 2 = Sum.inr 0 := by decide
  rw [← det_submatrix_equiv_self e (fromBlocks A B C 0), det_fin_three]
  simp [h₀, h₁, h₂]
  ring

/-- For a one-coordinate border with vanishing inverse corner, a single update
has determinant equal to the product of its two border factors. -/
theorem du_corank_one_single (T : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℚ)
    (hT : T.det ≠ 0) (hI : (T⁻¹).toBlocks₂₂ = 0) (u v : n → ℚ) :
    (T.toBlocks₁₁ + vecMulVec u v).det =
      -(T.det * (v ᵥ* (T⁻¹).toBlocks₁₂) 0 * ((T⁻¹).toBlocks₂₁ *ᵥ u) 0) := by
  have huv : vecMulVec u v = replicateCol (Fin 1) u * replicateRow (Fin 1) v := by
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply]
  rw [huv, du_bordered_det_update T hT, hI, du_det_one_one]
  change T.det * (-((v ᵥ* (T⁻¹).toBlocks₁₂) 0 * ((T⁻¹).toBlocks₂₁ *ᵥ u) 0)) = _
  ring

theorem du_corank_one_single_eq_zero_iff (T : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℚ)
    (hT : T.det ≠ 0) (hI : (T⁻¹).toBlocks₂₂ = 0) (u v : n → ℚ) :
    (T.toBlocks₁₁ + vecMulVec u v).det = 0 ↔
      (v ᵥ* (T⁻¹).toBlocks₁₂) 0 = 0 ∨ ((T⁻¹).toBlocks₂₁ *ᵥ u) 0 = 0 := by
  rw [du_corank_one_single T hT hI]
  simp [mul_eq_zero, hT]

/-- If both individual updates have zero determinant, only the opposite transfer
entries of the leading block of the inverse contribute to the double update. -/
theorem du_corank_one_double (T : Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℚ)
    (hT : T.det ≠ 0) (hI : (T⁻¹).toBlocks₂₂ = 0)
    (X : Matrix n (Fin 2) ℚ) (Y : Matrix (Fin 2) n ℚ)
    (hs : ∀ i, (T.toBlocks₁₁ + vecMulVec (X.col i) (Y.row i)).det = 0) :
    let G := Y * (T⁻¹).toBlocks₁₁ * X
    let B := Y * (T⁻¹).toBlocks₁₂
    let C := (T⁻¹).toBlocks₂₁ * X
    (T.toBlocks₁₁ + X * Y).det =
      T.det * (G 0 1 * B 1 0 * C 0 0 + G 1 0 * B 0 0 * C 0 1) := by
  dsimp
  have h (i : Fin 2) : (Y * (T⁻¹).toBlocks₁₂) i 0 * ((T⁻¹).toBlocks₂₁ * X) 0 i = 0 := by
    exact mul_eq_zero.mpr ((du_corank_one_single_eq_zero_iff T hT hI _ _).mp (hs i))
  rw [du_bordered_det_update T hT, hI, du_det_two_one]
  simp [h 0, h 1]

/-- In corank two, the double update is a product of two two-by-two determinants
of the inverse cross blocks, with no dependence on its leading block. -/
theorem du_corank_two_double (T : Matrix (n ⊕ Fin 2) (n ⊕ Fin 2) ℚ)
    (hT : T.det ≠ 0) (hI : (T⁻¹).toBlocks₂₂ = 0)
    (X : Matrix n (Fin 2) ℚ) (Y : Matrix (Fin 2) n ℚ) :
    (T.toBlocks₁₁ + X * Y).det =
      T.det * (Y * (T⁻¹).toBlocks₁₂).det * ((T⁻¹).toBlocks₂₁ * X).det := by
  rw [du_bordered_det_update T hT, hI]
  let A := 1 + Y * (T⁻¹).toBlocks₁₁ * X
  let B := Y * (T⁻¹).toBlocks₁₂
  let C := (T⁻¹).toBlocks₂₁ * X
  let J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := fromBlocks 0 1 (-1) 0
  have hj : J.det = 1 := du_aux_unit_det _
  have hm : J * fromBlocks A B C 0 = fromBlocks C 0 (-A) (-B) := by
    simp [J, fromBlocks_multiply]
  have hd := congrArg Matrix.det hm
  rw [det_mul, hj, one_mul, det_fromBlocks_zero₁₂, det_neg] at hd
  change T.det * (fromBlocks A B C 0).det = T.det * B.det * C.det
  rw [hd]
  norm_num [Fintype.card_fin]
  ring

omit [DecidableEq q] in
/-- A singular base made invertible by a width-`q` update has corank in
`1, ..., Fintype.card q`. -/
theorem du_corank_bounds (F : Matrix n n ℚ) (X : Matrix n q ℚ) (Y : Matrix q n ℚ)
    (hF : F.det = 0) (hXY : (F + X * Y).det ≠ 0) :
    0 < Fintype.card n - F.rank ∧ Fintype.card n - F.rank ≤ Fintype.card q := by
  have hfull : (F + X * Y).rank = Fintype.card n := Matrix.rank_of_det_ne_zero hXY
  have hle : (F + X * Y).rank ≤ F.rank + (X * Y).rank := by
    rw [Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hXYle : (X * Y).rank ≤ Fintype.card q :=
    (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  have hproper : F.rank < Fintype.card n := by
    have hn := Matrix.rank_le_card_width F
    by_contra! h
    have he : F.rank = Fintype.card n := le_antisymm hn h
    have hunit := Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he)
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det F).mp hunit)) hF
  omega

omit [Fintype n] in
/-- Split an entry update into a column vector and a row vector. -/
theorem du_single_vecMulVec (i j : n) (c : ℚ) :
    Matrix.single i j c = vecMulVec (Pi.single i c) (Pi.single j 1) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [vecMulVec_apply, ha, hb, eq_comm]

/-- Assemble the two columns of a double update. -/
def du_pair_columns (u v : n → ℚ) : Matrix n (Fin 2) ℚ := .of fun i j => ![u i, v i] j

/-- Assemble the two rows of a double update. -/
def du_pair_rows (u v : n → ℚ) : Matrix (Fin 2) n ℚ := .of fun i j => ![u j, v j] i

omit [Fintype n] [DecidableEq n] in
theorem du_pair_mul (u₀ u₁ v₀ v₁ : n → ℚ) :
    du_pair_columns u₀ u₁ * du_pair_rows v₀ v₁ = vecMulVec u₀ v₀ + vecMulVec u₁ v₁ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, du_pair_columns, du_pair_rows, vecMulVec_apply]

end DetUpdates

open scoped BigOperators Matrix

private lemma two_update_rank : RankBridge := by
  classical
  intro m n b hm hb M P Q a c A Cp Cq hP hQ hzP hzQ hsizeP hsizeQ hbase hsP hsQ hne
  let D := detPairMatrix M P Q a c
  let u (i : Fin m) : Fin n → ℚ := Pi.single (P i).1 (a i)
  let v (i : Fin m) : Fin n → ℚ := Pi.single (P i).2 1
  let x (j : Fin m) : Fin n → ℚ := Pi.single (Q j).1 (c j)
  let y (j : Fin m) : Fin n → ℚ := Pi.single (Q j).2 1
  let X (i j : Fin m) := du_pair_columns (u i) (x j)
  let Y (i j : Fin m) := du_pair_rows (v i) (y j)
  have X0 (i j : Fin m) : (X i j).col 0 = u i := rfl
  have X1 (i j : Fin m) : (X i j).col 1 = x j := rfl
  have Y0 (i j : Fin m) : (Y i j).row 0 = v i := rfl
  have Y1 (i j : Fin m) : (Y i j).row 1 = y j := rfl
  have hdup (i j : Fin m) : (M + X i j * Y i j).det = D i j := by
    dsimp only [X, Y, D, detPairMatrix, mark]
    rw [du_pair_mul, ← du_single_vecMulVec, ← du_single_vecMulVec, add_assoc]
  have hs₁ (i : Fin m) : (M + Matrix.vecMulVec (u i) (v i)).det = 0 := by
    simpa only [mark, du_single_vecMulVec] using hsP i
  have hs₂ (j : Fin m) : (M + Matrix.vecMulVec (x j) (y j)).det = 0 := by
    simpa only [mark, du_single_vecMulVec] using hsQ j
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin m := ⟨1, by omega⟩
  have h₀ : i₀ ≠ j₀ := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have hc := du_corank_bounds M (X i₀ j₀) (Y i₀ j₀) hbase (by rw [hdup]; exact hne i₀ j₀ h₀)
  simp only [Fintype.card_fin] at hc
  have row0 {t : Type} [Fintype t] (K : Matrix (Fin n) t ℚ) (i j : Fin m) (l : t) :
      (Y i j * K) 0 l = K (P i).2 l := by
    change ((Y i j).row 0 ᵥ* K) l = _
    rw [Y0, Matrix.single_one_vecMul]
    rfl
  have row1 {t : Type} [Fintype t] (K : Matrix (Fin n) t ℚ) (i j : Fin m) (l : t) :
      (Y i j * K) 1 l = K (Q j).2 l := by
    change ((Y i j).row 1 ᵥ* K) l = _
    rw [Y1, Matrix.single_one_vecMul]
    rfl
  have col0 {t : Type} [Fintype t] (K : Matrix t (Fin n) ℚ) (i j : Fin m) (l : t) :
      (K * X i j) l 0 = K l (P i).1 * a i := by
    change (K *ᵥ (X i j).col 0) l = _
    rw [X0, Matrix.mulVec_single]
    rfl
  have col1 {t : Type} [Fintype t] (K : Matrix t (Fin n) ℚ) (i j : Fin m) (l : t) :
      (K * X i j) l 1 = K l (Q j).1 * c j := by
    change (K *ᵥ (X i j).col 1) l = _
    rw [X1, Matrix.mulVec_single]
    rfl
  rcases (show n-M.rank = 1 ∨ n-M.rank = 2 from by omega) with h | h
  · obtain ⟨T,hT,hdet,hI⟩ := du_exists_border M 1 (by simpa using h)
    let H := T⁻¹
    let p₁ (i : Fin m) := H (Sum.inr 0) (Sum.inl (P i).1) * a i
    let p₂ (i : Fin m) := H (Sum.inl (P i).2) (Sum.inr 0)
    let q₁ (j : Fin m) := H (Sum.inr 0) (Sum.inl (Q j).1) * c j
    let q₂ (j : Fin m) := H (Sum.inl (Q j).2) (Sum.inr 0)
    let f (i j : Fin m) := H (Sum.inl (P i).2) (Sum.inl (Q j).1) * c j
    let g (i j : Fin m) := H (Sum.inl (Q j).2) (Sum.inl (P i).1) * a i
    have ep (i : Fin m) : p₁ i * p₂ i = 0 := by
      have hp := (du_corank_one_single_eq_zero_iff T hdet hI (u i) (v i)).mp (by rw [hT]; exact hs₁ i)
      change (v i ᵥ* H.toBlocks₁₂) 0 = 0 ∨ (H.toBlocks₂₁ *ᵥ u i) 0 = 0 at hp
      simpa [p₁,p₂,v,u, Matrix.row_apply, Matrix.col_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, mul_eq_zero, or_comm] using hp
    have eq (j : Fin m) : q₁ j * q₂ j = 0 := by
      have hq := (du_corank_one_single_eq_zero_iff T hdet hI (x j) (y j)).mp (by rw [hT]; exact hs₂ j)
      change (y j ᵥ* H.toBlocks₁₂) 0 = 0 ∨ (H.toBlocks₂₁ *ᵥ x j) 0 = 0 at hq
      simpa [q₁,q₂,y,x, Matrix.row_apply, Matrix.col_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, mul_eq_zero, or_comm] using hq
    have eD (i j : Fin m) : D i j = T.det * (p₁ i * q₂ j * f i j + p₂ i * q₁ j * g i j) := by
      have hs (l : Fin 2) : (T.toBlocks₁₁ + Matrix.vecMulVec ((X i j).col l) ((Y i j).row l)).det = 0 := by
        rcases (show l = 0 ∨ l = 1 by fin_cases l <;> decide) with rfl | rfl
        · rw [hT, X0, Y0]; exact hs₁ i
        · rw [hT, X1, Y1]; exact hs₂ j
      have he := du_corank_one_double T hdet hI (X i j) (Y i j) hs
      change (T.toBlocks₁₁ + X i j * Y i j).det = T.det * _ at he
      rw [hT, hdup] at he
      rw [he]
      change T.det * (((Y i j * H.toBlocks₁₁) * X i j) 0 1 * (Y i j * H.toBlocks₁₂) 1 0 *
        (H.toBlocks₂₁ * X i j) 0 0 + ((Y i j * H.toBlocks₁₁) * X i j) 1 0 *
        (Y i j * H.toBlocks₁₂) 0 0 * (H.toBlocks₂₁ * X i j) 0 1) = _
      rw [col1,row0,row1,col0,col0,row1,row0,col1]
      simp only [p₁,p₂,q₁,q₂,f,g,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.of_apply]
      ring
    have hn (i j : Fin m) (hij : i ≠ j) : p₁ i * q₂ j * f i j + p₂ i * q₁ j * g i j ≠ 0 := by
      intro he
      apply hne i j hij
      change D i j = 0
      rw [eD, he, mul_zero]
    have hT₀ (i j : Fin n) : T (Sum.inl i) (Sum.inl j) = M i j :=
      congrFun (congrFun hT i) j
    have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr hdet
    have hTH : T * H = 1 := Matrix.mul_nonsing_inv T hu
    have hHT : H * T = 1 := Matrix.nonsing_inv_mul T hu
    have bound (L : Matrix (Fin m) (Fin b) ℚ) (R : Matrix (Fin b) (Fin m) ℚ)
        (he : ∀ i j, D i j = ∑ t : Fin b, L i t * R t j) : D.rank ≤ b := by
      have hLR : D = L * R := Matrix.ext he
      rw [hLR]
      exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width
    rcases orientations hm p₁ p₂ q₁ q₂ f g ep eq hn with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · let rows := Finset.univ \ A
      obtain ⟨L,R,he⟩ := bordered_transfer M T H hTH hHT hT₀ Cp rows
        (fun i j hi hj => hzP i j (by simpa [rows] using hi) hj) hsizeP
      let K (i : Fin m) : Cp := ⟨(P i).2, (hP i).2⟩
      let J (j : Fin m) : rows := ⟨(Q j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hQ j).1⟩⟩
      apply bound (fun i t => (T.det * p₁ i) * L (K i) t) (fun t j => (q₂ j * c j) * R t (J j))
      intro i j
      have hh := he (K i) (J j)
      change H (Sum.inl (P i).2) (Sum.inl (Q j).1) = _ at hh
      simp only [eD, hp i, hq j, zero_mul, add_zero, f, hh]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    · obtain ⟨L,R,he⟩ := bordered_transfer M T H hTH hHT hT₀ Cq A hzQ hsizeQ
      let K (j : Fin m) : Cq := ⟨(Q j).2, (hQ j).2⟩
      let J (i : Fin m) : A := ⟨(P i).1, (hP i).1⟩
      apply bound (fun i t => (T.det * p₂ i * a i) * R t (J i)) (fun t j => q₁ j * L (K j) t)
      intro i j
      have hh := he (K j) (J i)
      change H (Sum.inl (Q j).2) (Sum.inl (P i).1) = _ at hh
      simp only [eD, hp i, hq j, zero_mul, zero_add, g, hh]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
  · obtain ⟨T,hT,hdet,hI⟩ := du_exists_border M 2 (by simpa using h)
    let H := T⁻¹
    let p (i : Fin m) (s : Fin 2) := H.toBlocks₁₂ (P i).2 s
    let q (j : Fin m) (s : Fin 2) := H.toBlocks₁₂ (Q j).2 s
    let u' (i : Fin m) (s : Fin 2) := H.toBlocks₂₁ s (P i).1 * a i
    let v' (j : Fin m) (s : Fin 2) := H.toBlocks₂₁ s (Q j).1 * c j
    have eD (i j : Fin m) : D i j = T.det * (p i 0 * q j 1 - p i 1 * q j 0) *
        (u' i 0 * v' j 1 - v' j 0 * u' i 1) := by
      have he := du_corank_two_double T hdet hI (X i j) (Y i j)
      rw [hT, hdup, Matrix.det_fin_two, Matrix.det_fin_two] at he
      simpa only [H,p,q,u',v',row0,row1,col0,col1] using he
    let L : Matrix (Fin m) (Fin 4) ℚ := fun i t => ![T.det * p i 0 * u' i 0,
      -(T.det * p i 0 * u' i 1), -(T.det * p i 1 * u' i 0), T.det * p i 1 * u' i 1] t
    let R : Matrix (Fin 4) (Fin m) ℚ := fun t j =>
      ![q j 1 * v' j 1, q j 1 * v' j 0, q j 0 * v' j 1, q j 0 * v' j 0] t
    have hLR : D = L * R := by
      ext i j
      rw [Matrix.mul_apply, eD]
      simp [Fin.sum_univ_succ, L,R]
      ring
    have hr : D.rank ≤ 4 := by
      rw [hLR]
      exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width
    exact hr.trans hb

end PEqualNP.Outside.L_pcx_736

set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_pcx_736 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (m s k : Nat), 3 ≤ m → 0 < k → k < s →
  let r := max k (s-k) + 1
  let b := max 4 r
  let host := fun (n : Nat) (levels : Finset Nat) =>
    ∃ (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
      (P Q : Fin m → Fin n × Fin n),
      let S := Finset.univ \ (C ∪ J)
      let L := A.product (C ∪ S)
      let R := (Finset.univ \ A).product (J ∪ S)
      let word := fun (X Y : Finset (Fin m)) => F ∪ (X.image P ∪ Y.image Q)
      let uses := fun (W : Finset (Fin n × Fin n)) (a : Equiv.Perm (Fin n)) =>
        ∀ i, (i,a i) ∈ W
      let count := fun W => (Finset.univ.filter (uses W)).card
      Disjoint C J ∧ S.card = s ∧ A.card = C.card+k ∧
      Function.Injective P ∧ Function.Injective Q ∧
      Finset.univ.image P ⊆ L ∧ Finset.univ.image Q ⊆ R ∧
      F ⊆ L ∪ R ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
      (∀ j ∈ S, (∃ i ∈ A, (i,j) ∈ F) ∧ (∃ i ∉ A, (i,j) ∈ F)) ∧
      (∃ (neg : Fin n × Fin n → Bool) (z : Int), ∀ a, uses (word Finset.univ Finset.univ) a →
        (Equiv.Perm.sign a : Int) *
          (∏ i, if neg (i,a i) then (-1 : Int) else 1) = z) ∧
      (∀ X Y, 0 < count (word X Y) ↔ ∃ i ∈ X, ∃ j ∈ Y, i ≠ j) ∧
      ∀ i j : Fin m, i ≠ j → count (word {i} {j}) ∈ levels
  (∀ n levels, host n levels →
    m ≤ (b+levels.card).choose levels.card ∧ (levels.card = 1 → m ≤ b)) ∧
  ∀ h, m ≤ r.choose h → host (2*m+s+3) (Finset.Icc 1 h)) := by
  intro m s k hm hk hks
  dsimp only
  constructor
  · intro n levels h
    apply PEqualNP.Outside.L_pcx_736.host_upper PEqualNP.Outside.L_pcx_736.two_update_rank hm hks.le levels
    unfold PEqualNP.Outside.L_pcx_736.Host
    convert! h using 40
  · intro h hh
    have hC := PEqualNP.Outside.L_pcx_736.converse hk hks hh
    unfold PEqualNP.Outside.L_pcx_736.Host at hC
    convert! hC using 40
