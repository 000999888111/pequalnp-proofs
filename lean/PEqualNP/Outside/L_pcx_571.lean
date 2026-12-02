import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_571

inductive Node (p q r a b : Nat)
  | root
  | x (i : Fin p)
  | y (j : Fin q)
  | rect (h : Fin r)
  | padA (i : Fin a)
  | padB (j : Fin b)
  | guardA
  | guardB
  deriving DecidableEq, Fintype

open Node Classical
variable {p q r a b : Nat}

private def fixed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (i j : Node p q r a b) : Prop :=
  match i with
  | root => False
  | x u => j = x u ∨ ∃ h, u ∈ U h ∧ j = rect h
  | y v => j = y v
  | rect h => j = rect h ∨ ∃ v ∈ V h, j = y v
  | padA t => j = padA t
  | padB t => j = padB t
  | guardA => j = guardA ∨ (∃ h, j = rect h) ∨ ∃ t, j = padB t
  | guardB => j = guardB ∨ ∃ t, j = padA t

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
  cases i with
  | root => simp [allowed, fixed, cycle_root, huX]
  | x t => by_cases ht : t = u <;> simp [allowed, fixed, cycle_x, ht, huU]
  | rect t => by_cases ht : t = h <;> simp [allowed, fixed, cycle_h, ht, hvV]
  | y t => by_cases ht : t = v <;> simp [allowed, fixed, cycle_y, ht, hvY]
  | _ => simp [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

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
    exact hne (Node.y.inj (π.injective (he.1.trans hyv.symm)))
  have fixH (i : Fin r) (hne : i ≠ h) : π (rect i) = rect i := by
    apply (fromH i).resolve_right
    rintro ⟨t, _, he⟩
    by_cases ht : t = v
    · subst t; exact hne (Node.rect.inj (π.injective (he.trans hhv.symm)))
    · cases π.injective (he.trans (fixY t ht).symm)
  have fixX (t : Fin p) (hne : t ≠ u) : π (x t) = x t := by
    apply (fromX t).resolve_right
    rintro ⟨i, _, he⟩
    by_cases hi : i = h
    · subst i; exact hne (Node.x.inj (π.injective (he.trans hxu.symm)))
    · cases π.injective (he.trans (fixH i hi).symm)
  have guardFix (g : Node p q r a b) (hg : g = guardA ∨ g = guardB) : π g = g := by
    obtain ⟨i, hi⟩ := π.surjective g
    have ha := useEdge i
    rw [hi] at ha
    rcases hg with rfl | rfl <;> cases i <;> simp_all [allowed, fixed]
  refine ⟨h, u, v, Finset.mem_inter.mpr ⟨huX, huU⟩, Finset.mem_inter.mpr ⟨hvY, hvV⟩, ?_⟩
  ext i
  cases i with
  | root => simp [cycle_root, hroot]
  | x t => by_cases ht : t = u <;> simp [cycle_x, *]
  | rect i => by_cases hi : i = h <;> simp [cycle_h, *]
  | y t => by_cases ht : t = v <;> simp [cycle_y, *]
  | padA t => simpa [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using useEdge (padA t)
  | padB t => simpa [allowed, fixed, cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using useEdge (padB t)
  | guardA => simpa [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using guardFix guardA (Or.inl rfl)
  | guardB => simpa [cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using guardFix guardB (Or.inr rfl)

private lemma count_allowed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (X : Finset (Fin p)) (Y : Finset (Fin q)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Node p q r a b) => ∀ i, allowed U V X Y i (π i))).card =
      ∑ h, (X ∩ U h).card * (Y ∩ V h).card := by
  classical
  let W := (Finset.univ : Finset (Fin r)).sigma (fun h => (X ∩ U h).product (Y ∩ V h))
  let f : (Σ _ : Fin r, Fin p × Fin q) → Equiv.Perm (Node p q r a b) := fun ⟨h,u,v⟩ => cycle u h v
  have hf : Function.Injective f := by
    rintro ⟨h,u,v⟩ ⟨h',u',v'⟩ he
    change cycle u h v = cycle (a := a) (b := b) u' h' v' at he
    have ex := DFunLike.congr_fun he root
    simp only [cycle_root, Node.x.injEq] at ex
    subst u'
    have eh := DFunLike.congr_fun he (x u)
    simp [cycle_x] at eh
    subst h'
    have ey := DFunLike.congr_fun he (rect h)
    simp [cycle_h] at ey
    subst v'; rfl
  have image_eq : (Finset.univ.filter (fun π : Equiv.Perm (Node p q r a b) => ∀ i, allowed U V X Y i (π i))) = W.image f := by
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
  rw [← (Node.proxyTypeEquiv p q r a b).sum_comp f]
  simp [Fintype.sum_sum_type, add_assoc]
  rfl

private def firstRow : Node p q r a b → Prop
  | root | x _ | padA _ | guardA => True
  | _ => False

private def privateA : Node p q r a b → Prop
  | x _ | guardA => True
  | _ => False

private def privateB : Node p q r a b → Prop
  | root | y _ | guardB => True
  | _ => False

private lemma shared_neighbors (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (j : Node p q r a b) (hc : ¬privateA j) (hj : ¬privateB j) :
    (∃ i, firstRow i ∧ fixed U V i j) ∧ (∃ i, ¬firstRow i ∧ fixed U V i j) := by
  cases j with
  | rect h => exact ⟨⟨guardA, trivial, Or.inr (Or.inl ⟨h,rfl⟩)⟩, ⟨rect h, by simp [firstRow], Or.inl rfl⟩⟩
  | padA t => exact ⟨⟨padA t, trivial, rfl⟩, ⟨guardB, by simp [firstRow], Or.inr ⟨t,rfl⟩⟩⟩
  | padB t => exact ⟨⟨guardA, trivial, Or.inr (Or.inr ⟨t,rfl⟩)⟩, ⟨padB t, by simp [firstRow], rfl⟩⟩
  | _ => simp [privateA, privateB] at *

private lemma count_fixed (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)) :
    (∑ i : Node p q r a b, ∑ j : Node p q r a b, if fixed U V i j then 1 else 0) =
      p + q + 2*(r+a+b) + 2 + ∑ h, ((U h).card + (V h).card) := by
  classical
  have incidence : (∑ t : Fin p, (Finset.univ.filter (fun h : Fin r => t ∈ U h)).card) = ∑ h, (U h).card := by
    calc
      _ = ∑ t : Fin p, ∑ h : Fin r, if t ∈ U h then 1 else 0 := by simp
      _ = ∑ h : Fin r, ∑ t : Fin p, if t ∈ U h then 1 else 0 := Finset.sum_comm
      _ = _ := by simp
  rw [sum_nodes]
  simp_rw [sum_nodes (fun j : Node p q r a b => if fixed U V _ j then 1 else 0)]
  simp [fixed, Finset.sum_add_distrib, incidence]
  omega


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
    F.card = p + q + 2*s + 2 + (∑ h, ((U h).card + (V h).card)) ∧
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
  cases i <;> cases j <;> simp_all [firstRow, privateA, privateB, fixed]

private lemma exclusive (z : Node p q r a b) : ¬(privateA z ∧ privateB z) := by
  cases z <;> simp [privateA, privateB]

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
  · intro i j he; exact Node.x.inj (e.symm.injective (congrArg Prod.snd he))
  · intro i j he; exact Node.y.inj (e.symm.injective (congrArg Prod.fst he))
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
  · change (pick (e.prodCongr e) _).card = _
    rw [card_pick, Fintype.sum_prod_type]
    simpa only [hs] using count_fixed (a := a) (b := b) U V
  · intro X Y
    have edges (i j : Fin n) : (i,j) ∈ F ∪ (X.image P ∪ Y.image Q) ↔ allowed U V X Y (e i) (e j) := by
      simp only [Finset.mem_union, memF, Finset.mem_image, P, Q, Prod.mk.injEq, Equiv.symm_apply_eq, allowed]
      grind
    calc
      _ = (Finset.univ.filter (fun π : Equiv.Perm N => ∀ i, allowed U V X Y i (π i))).card := by
        apply Finset.card_equiv e.permCongr
        intro π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, edges, Equiv.permCongr_apply]
        constructor
        · intro h j; simpa using h (e.symm j)
        · intro h i; simpa using h (e i)
      _ = _ := count_allowed U V X Y

private lemma reversePanels {n s k : Nat} (hk : k ≤ s)
    (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q))
    (H : Board n s (s-k) V U) : Board n s k U V := by
  classical
  obtain ⟨A,C,J,F,P,Q, hd, hc, ha, hp, hq, hpl, hqr, hf, hm, hj, hcard, hcount⟩ := H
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
  · simpa only [Nat.add_comm q p, Nat.add_comm ((V _).card) ((U _).card)] using hcard
  · intro X Y
    simpa only [Finset.union_comm (X.image Q) (Y.image P), Nat.mul_comm] using hcount Y X

end PEqualNP.Outside.L_pcx_571

theorem PEqualNP.Outside.L_pcx_571 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p q s k r : Nat), 0 < k → k < s → r ≤ max k (s-k) + 1 →
  ∀ (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)),
  let n := p + q + s + 3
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
    F.card = p + q + 2*s + 2 + (∑ h, ((U h).card + (V h).card)) ∧
    ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
      (Finset.univ.filter (fun a : Equiv.Perm (Fin n) =>
        ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q))).card =
          ∑ h, (X ∩ U h).card * (Y ∩ V h).card) := by
  intro p q s k r hk hks hr U V
  have board : PEqualNP.Outside.L_pcx_571.Board (p+q+s+3) s k U V := by
    by_cases h : r ≤ s-k+1
    · exact PEqualNP.Outside.L_pcx_571.forward hk hks h U V
    · apply PEqualNP.Outside.L_pcx_571.reversePanels (Nat.le_of_lt hks) U V
      have hr' : r ≤ s-(s-k)+1 := by omega
      have mid := PEqualNP.Outside.L_pcx_571.forward (k := s-k) (s := s) (by omega) (by omega) hr' V U
      simpa only [Nat.add_comm q p] using mid
  unfold PEqualNP.Outside.L_pcx_571.Board at board
  dsimp only
  convert! board using 40
