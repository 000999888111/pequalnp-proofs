import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2497_aux

open Relation
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def flip (A B : Finset V) : Finset V := (A \ B) ∪ (B \ A)

lemma mem_flip {a : V} {A B : Finset V} : a ∈ flip A B ↔ (a ∈ A ↔ a ∉ B) := by
  classical
  simp only [flip,Finset.mem_union,Finset.mem_sdiff]
  tauto

lemma flip_self_cancel (A D : Finset V) : flip (flip A D) A = D := by
  ext a
  simp only [mem_flip]
  tauto

lemma flip_twice (A D : Finset V) : flip A (flip A D) = D := by
  ext a
  simp only [mem_flip]
  tauto

lemma flip_empty (A : Finset V) : flip A ∅ = A := by
  ext x
  simp [mem_flip]

def EdgeAgree (E : Finset (V × V)) (D : Finset V) : Prop :=
  ∀ (a b : V), (a,b) ∈ E → (a ∈ D ↔ b ∈ D)

def Wires (P : Finset V) (E : Finset (V × V)) (A : Finset V) : Prop :=
  P ⊆ A ∧ ∀ (a b : V), (a,b) ∈ E → (a ∈ A ↔ b ∉ A)

lemma wires_flip_iff {P : Finset V} {E : Finset (V × V)} {A D : Finset V}
    (base : Wires P E A) : Wires P E (flip A D) ↔ Disjoint P D ∧ EdgeAgree E D := by
  classical
  constructor
  · rintro ⟨pins,edge⟩
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro x hx xd
      exact ((mem_flip.mp (pins hx)).mp (base.1 hx)) xd
    · intro a b e
      have old := base.2 a b e
      have new := edge a b e
      simp only [mem_flip] at new
      tauto
  · rintro ⟨pins,edge⟩
    refine ⟨?_,?_⟩
    · intro x hx
      apply mem_flip.mpr
      exact ⟨fun _ xd => Finset.disjoint_left.mp pins hx xd, fun _ => base.1 hx⟩
    · intro a b e
      have old := base.2 a b e
      have eq := edge a b e
      simp only [mem_flip]
      tauto

def Linked (E : Finset (V × V)) (a b : V) := ReflTransGen (fun x y => (x,y) ∈ E ∨ (y,x) ∈ E) a b

lemma linked_symm {E : Finset (V × V)} {a b : V} (h : Linked E a b) : Linked E b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h e ih => exact ReflTransGen.head e.symm ih

lemma agree_linked {E : Finset (V × V)} {D : Finset V} (uniform : EdgeAgree E D)
    {a b : V} (path : Linked E a b) : a ∈ D ↔ b ∈ D := by
  induction path with
  | refl => rfl
  | tail h e ih => exact ih.trans (e.elim (fun h => uniform _ _ h) (fun h => (uniform _ _ h).symm))

def block (E : Finset (V × V)) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (Linked E a)

lemma block_mem {E : Finset (V × V)} {a b : V} : b ∈ block E a ↔ Linked E a b := by simp [block]

lemma block_self (E : Finset (V × V)) (a : V) : a ∈ block E a := block_mem.mpr ReflTransGen.refl

lemma block_eq {E : Finset (V × V)} {a b : V} : block E a = block E b ↔ Linked E a b := by
  constructor
  · intro same
    exact block_mem.mp (same.symm ▸ block_self E b)
  · intro path
    ext x
    simp only [block_mem]
    exact ⟨(linked_symm path).trans, path.trans⟩

def components (E : Finset (V × V)) : Finset (Finset V) := Finset.univ.image (block E)

def freeBlocks (P : Finset V) (E : Finset (V × V)) : Finset (Finset V) := by
  classical
  exact (components E).filter (Disjoint P)

lemma components_nonempty {E : Finset (V × V)} {K : Finset V} (h : K ∈ components E) : K.Nonempty := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨a,block_self E a⟩

lemma components_disjoint {E : Finset (V × V)} {K L : Finset V}
    (hK : K ∈ components E) (hL : L ∈ components E) (h : K ≠ L) : Disjoint K L := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hL
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact h (block_eq.mpr ((block_mem.mp ha).trans (linked_symm (block_mem.mp hb))))

lemma blocks_union_unique {F J K : Finset (Finset V)}
    (nonempty : ∀ D ∈ F, (D : Finset V).Nonempty)
    (disjoint : ∀ D ∈ F, ∀ L ∈ F, D ≠ L → Disjoint D L)
    (jF : J ⊆ F) (kF : K ⊆ F) (same : J.biUnion id = K.biUnion id) : J=K := by
  classical
  have half (J K : Finset (Finset V)) (jF : J ⊆ F) (kF : K ⊆ F)
      (same : J.biUnion id = K.biUnion id) : J ⊆ K := by
    intro D hD
    obtain ⟨x,xd⟩ := nonempty D (jF hD)
    have xj : x ∈ J.biUnion id := Finset.mem_biUnion.mpr ⟨D,hD,xd⟩
    rw [same] at xj
    obtain ⟨L,lK,xl⟩ := Finset.mem_biUnion.mp xj
    by_cases eq : D=L
    · rwa [eq]
    · exact (Finset.disjoint_left.mp (disjoint D (jF hD) L (kF lK) eq) xd xl).elim
  exact Finset.Subset.antisymm (half J K jF kF same) (half K J kF jF same.symm)

lemma agreement_iff_union {P : Finset V} {E : Finset (V × V)} {D : Finset V} :
    Disjoint P D ∧ EdgeAgree E D ↔ ∃ J : Finset (Finset V), J ⊆ freeBlocks P E ∧ D = J.biUnion id := by
  classical
  constructor
  · rintro ⟨pinned,agree⟩
    let J := D.image (block E)
    have sub : J ⊆ freeBlocks P E := by
      intro K hK
      obtain ⟨a,ad,rfl⟩ := Finset.mem_image.mp hK
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
      apply Finset.disjoint_left.mpr
      intro x xp xa
      have xd := (agree_linked agree (block_mem.mp xa)).mp ad
      exact Finset.disjoint_left.mp pinned xp xd
    refine ⟨J,sub,?_⟩
    ext x
    constructor
    · intro xd
      exact Finset.mem_biUnion.mpr ⟨block E x,Finset.mem_image.mpr ⟨x,xd,rfl⟩,block_self E x⟩
    · intro h
      obtain ⟨K,hK,xK⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a,ad,rfl⟩ := Finset.mem_image.mp hK
      exact (agree_linked agree (block_mem.mp xK)).mp ad
  · rintro ⟨J,hJ,rfl⟩
    constructor
    · apply Finset.disjoint_left.mpr
      intro x xp xJ
      obtain ⟨K,hK,xK⟩ := Finset.mem_biUnion.mp xJ
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hJ hK)).2 xp xK
    · intro a b edge
      have ab : Linked E a b := ReflTransGen.single (Or.inl edge)
      have half (a b : V) (ab : Linked E a b) (ha : a ∈ J.biUnion id) : b ∈ J.biUnion id := by
        obtain ⟨K,hK,aK⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hJ hK)).1
        exact Finset.mem_biUnion.mpr ⟨block E x,hK,block_mem.mpr ((block_mem.mp aK).trans ab)⟩
      exact ⟨half a b ab,half b a (linked_symm ab)⟩

lemma valid_subsets {P : Finset V} {E : Finset (V × V)} {A D : Finset V} (valid : Wires P E A) :
    Wires P E D ↔ ∃ J : Finset (Finset V), J ⊆ freeBlocks P E ∧ D = flip A (J.biUnion id) := by
  have change := wires_flip_iff (D:=flip A D) valid
  rw [flip_twice] at change
  rw [change,agreement_iff_union]
  constructor <;> rintro ⟨J,sub,eq⟩
  · exact ⟨J,sub,by rw [← eq,flip_twice]⟩
  · exact ⟨J,sub,by rw [eq,flip_twice]⟩

variable {L : Type*} [Fintype L] [DecidableEq L]

def readPorts (owner : L → Option V) (A : Finset V) : Finset L := by
  classical
  exact Finset.univ.filter (fun label => ∃ x ∈ A, owner label = some x)

lemma readPorts_spec {owner : L → Option V} {A : Finset V} {label : L} :
    label ∈ readPorts owner A ↔ ∃ x ∈ A, owner label = some x := by simp [readPorts]

lemma readPorts_some {owner : L → Option V} {A : Finset V} {label : L} {x : V} (h : owner label=some x) :
    label ∈ readPorts owner A ↔ x ∈ A := by
  rw [readPorts_spec]
  simp [h]

lemma readPorts_flip (owner : L → Option V) (A D : Finset V) :
    readPorts owner (flip A D) = flip (readPorts owner A) (readPorts owner D) := by
  classical
  ext p
  cases h : owner p with
  | none => simp [readPorts_spec, mem_flip, h]
  | some v => simp only [readPorts_some h, mem_flip]

lemma readPorts_disjoint (owner : L → Option V) {A D : Finset V} (sep : Disjoint A D) :
    Disjoint (readPorts owner A) (readPorts owner D) := by
  apply Finset.disjoint_left.mpr
  intro p ha hd
  obtain ⟨a,ha,pa⟩ := readPorts_spec.mp ha
  obtain ⟨b,hb,pb⟩ := readPorts_spec.mp hd
  have eq := Option.some.inj (pa.symm.trans pb)
  subst b
  exact Finset.disjoint_left.mp sep ha hb

lemma readPorts_union (owner : L → Option V) (J : Finset (Finset V)) :
    readPorts owner (J.biUnion id) = (J.image (readPorts owner)).biUnion id := by
  classical
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,hp⟩ := readPorts_spec.mp h
    obtain ⟨A,hA,xA⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨readPorts owner A,Finset.mem_image.mpr ⟨A,hA,rfl⟩,
      readPorts_spec.mpr ⟨x,xA,hp⟩⟩
  · intro h
    obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨x,hx,hp⟩ := readPorts_spec.mp hp
    exact readPorts_spec.mpr ⟨x,Finset.mem_biUnion.mpr ⟨B,hB,hx⟩,hp⟩

lemma atoms_of_disjoint_unions {F G : Finset (Finset L)}
    (fNonempty : ∀ D ∈ F, (D : Finset L).Nonempty)
    (gNonempty : ∀ D ∈ G, (D : Finset L).Nonempty)
    (df : ∀ D ∈ F, ∀ C ∈ F, D ≠ C → Disjoint D C)
    (dg : ∀ D ∈ G, ∀ C ∈ G, D ≠ C → Disjoint D C)
    (same : ∀ X : Finset L,
      (∃ J : Finset (Finset L), J ⊆ F ∧ X=J.biUnion id) ↔
      (∃ J : Finset (Finset L), J ⊆ G ∧ X=J.biUnion id)) : F=G := by
  classical
  have half (F G : Finset (Finset L))
      (nf : ∀ A ∈ F, (A : Finset L).Nonempty)
      (d : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
      (same : ∀ X : Finset L,
        (∃ J : Finset (Finset L), J ⊆ F ∧ X=J.biUnion id) ↔
        (∃ J : Finset (Finset L), J ⊆ G ∧ X=J.biUnion id)) : F⊆G := by
    intro A aF
    obtain ⟨J,jG,union⟩ := (same A).mp ⟨{A},Finset.singleton_subset_iff.mpr aF,by simp⟩
    obtain ⟨x,xa⟩ := nf A aF
    rw [union] at xa
    obtain ⟨B,bJ,xb⟩ := Finset.mem_biUnion.mp xa
    have bSub : B⊆A := by
      intro y hy
      rw [union]
      exact Finset.mem_biUnion.mpr ⟨B,bJ,hy⟩
    obtain ⟨K,kF,kunion⟩ := (same B).mpr ⟨{B},Finset.singleton_subset_iff.mpr (jG bJ),by simp⟩
    have kOne : ∀ C ∈ K, C=A := by
      intro C cK
      obtain ⟨y,yc⟩ := nf C (kF cK)
      have yb : y∈B := by
        rw [kunion]
        exact Finset.mem_biUnion.mpr ⟨C,cK,yc⟩
      by_contra ne
      exact Finset.disjoint_left.mp (d C (kF cK) A aF ne) yc (bSub yb)
    rw [kunion] at xb
    obtain ⟨C,cK,_⟩ := Finset.mem_biUnion.mp xb
    have matchAB : A⊆B := by
      intro p hp
      rw [kunion]
      exact Finset.mem_biUnion.mpr ⟨C,cK,(kOne C cK).symm ▸ hp⟩
    have eq := Finset.Subset.antisymm matchAB bSub
    exact eq.symm ▸ jG bJ
  exact Finset.Subset.antisymm (half F G fNonempty df same) (half G F gNonempty dg (fun X => (same X).symm))

def hiddenBlocks (P : Finset V) (E : Finset (V × V)) (owner : L → Option V) : Finset (Finset V) :=
  (freeBlocks P E).filter (fun K => readPorts owner K = ∅)

def visibleBlocks (P : Finset V) (E : Finset (V × V)) (owner : L → Option V) : Finset (Finset L) :=
  ((freeBlocks P E).image (readPorts owner)).erase ∅

def feasibleMenus (P : Finset V) (E : Finset (V × V)) (owner : L → Option V) (x : Finset L) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun A => Wires P E A ∧ readPorts owner A=x)

lemma readPorts_empty_iff {owner : L → Option V} {J : Finset (Finset V)} :
    readPorts owner (J.biUnion id) = ∅ ↔ ∀ K ∈ J, readPorts owner K=∅ := by
  rw [readPorts_union]
  constructor
  · intro no K hK
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have inUnion : p ∈ (J.image (readPorts owner)).biUnion id :=
      Finset.mem_biUnion.mpr ⟨readPorts owner K,Finset.mem_image.mpr ⟨K,hK,rfl⟩,hp⟩
    rw [no] at inUnion
    exact Finset.notMem_empty _ inUnion
  · intro all
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨Q,hQ,inQ⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hQ
    rw [all K hK] at inQ
    exact Finset.notMem_empty _ inQ

lemma flip_eq_left {α : Type*} [Fintype α] [DecidableEq α] {A D : Finset α} : flip A D = A ↔ D=∅ := by
  constructor
  · intro eq
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have fx : x∈flip A D ↔ x∈A := by rw [eq]
    rw [mem_flip] at fx
    tauto
  · rintro rfl
    exact flip_empty A

lemma multiplicity {P : Finset V} {E : Finset (V × V)} {owner : L → Option V} {A : Finset V}
    (base : Wires P E A) :
    (feasibleMenus P E owner (readPorts owner A)).card = 2 ^ (hiddenBlocks P E owner).card := by
  classical
  let H := hiddenBlocks P E owner
  have h (J : Finset (Finset V)) (sub : J⊆H) :
      flip A (J.biUnion id) ∈ feasibleMenus P E owner (readPorts owner A) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (valid_subsets base).mpr ⟨J,?_,rfl⟩,?_⟩
    · intro K hk
      exact (Finset.mem_filter.mp (sub hk)).1
    · rw [readPorts_flip,flip_eq_left,readPorts_empty_iff]
      intro K hk
      exact (Finset.mem_filter.mp (sub hk)).2
  have count : H.powerset.card = (feasibleMenus P E owner (readPorts owner A)).card := by
    apply Finset.card_bij (fun J _ => flip A (J.biUnion id))
    · intro J hJ
      exact h J (Finset.mem_powerset.mp hJ)
    · intro J hJ K hK equal
      have eq := congrArg (flip A) equal
      rw [flip_twice,flip_twice] at eq
      exact blocks_union_unique
        (fun D hd => components_nonempty (Finset.mem_filter.mp hd).1)
        (fun D hd U hu ne => components_disjoint (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hu).1 ne)
        (fun D hd => (Finset.mem_filter.mp (Finset.mem_powerset.mp hJ hd)).1)
        (fun D hd => (Finset.mem_filter.mp (Finset.mem_powerset.mp hK hd)).1) eq
    · intro D hd
      obtain ⟨_,valid,given⟩ := Finset.mem_filter.mp hd
      obtain ⟨J,sub,rfl⟩ := (valid_subsets base).mp valid
      refine ⟨J,Finset.mem_powerset.mpr ?_,rfl⟩
      rw [readPorts_flip,flip_eq_left,readPorts_empty_iff] at given
      exact fun K hk => Finset.mem_filter.mpr ⟨sub hk,given K hk⟩
  simpa [Finset.card_powerset,H] using count.symm

lemma visible_nonempty {P : Finset V} {E : Finset (V × V)} {owner : L → Option V} {X : Finset L}
    (hx : X ∈ visibleBlocks P E owner) : X.Nonempty := by
  exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hx).1

lemma visible_disjoint {P : Finset V} {E : Finset (V × V)} {owner : L → Option V}
    {X Y : Finset L} (hx : X ∈ visibleBlocks P E owner) (hy : Y ∈ visibleBlocks P E owner) (ne : X≠Y) : Disjoint X Y := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
  apply readPorts_disjoint owner
  exact components_disjoint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1
    (fun eq => ne (congrArg (readPorts owner) eq))

lemma projected_menus {P : Finset V} {E : Finset (V × V)} {owner : L → Option V} {A : Finset V}
    (base : Wires P E A) (x : Finset L) : (feasibleMenus P E owner x).Nonempty ↔
      ∃ J : Finset (Finset L), J ⊆ visibleBlocks P E owner ∧ x = flip (readPorts owner A) (J.biUnion id) := by
  classical
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨_,valid,view⟩ := Finset.mem_filter.mp hD
    obtain ⟨J,sub,rfl⟩ := (valid_subsets base).mp valid
    let K := (J.image (readPorts owner)).erase ∅
    have subK : K ⊆ visibleBlocks P E owner := Finset.erase_subset_erase _ (Finset.image_subset_image sub)
    refine ⟨K,subK,?_⟩
    rw [← view,readPorts_flip,readPorts_union]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨M,hM,yM⟩ := Finset.mem_biUnion.mp hy
      have nz : M ≠ ∅ := fun eq => by simp [eq] at yM
      exact Finset.mem_biUnion.mpr ⟨M,Finset.mem_erase.mpr ⟨nz,hM⟩,yM⟩
    · intro hy
      obtain ⟨M,hM,yM⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨M,(Finset.mem_erase.mp hM).2,yM⟩
  · rintro ⟨K,sub,rfl⟩
    let J := (freeBlocks P E).filter (fun A => readPorts owner A ∈ K)
    have image : J.image (readPorts owner)=K := by
      ext y
      constructor
      · intro hy
        obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hL).2
      · intro hy
        obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (sub hy)).2
        exact Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hy⟩,rfl⟩
    refine ⟨flip A (J.biUnion id),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    refine ⟨(valid_subsets base).mpr ⟨J,Finset.filter_subset _ _,rfl⟩,?_⟩
    rw [readPorts_flip,readPorts_union,image]

section Physical

abbrev Label (n : ℕ) := Fin 3 × Fin n

def fiber (code : V → Fin 3 → ℕ) (i : Fin 3) (j : ℕ) : Finset V := Finset.univ.filter (fun v => code v i=j)

lemma fiber_spec {code : V → Fin 3 → ℕ} {i : Fin 3} {j : ℕ} {v : V} :
    v ∈ fiber code i j ↔ code v i=j := by simp [fiber]

def AtMostSlots (code : V → Fin 3 → ℕ) (n : ℕ) : Prop :=
  ∀ i j, (fiber code i j).card ≤ if j<n then 1 else 2

noncomputable def ownerAt (code : V → Fin 3 → ℕ) (n : ℕ) (p : Label n) : Option V := by
  classical
  exact if h : ∃ v : V, code v p.1=p.2.val then some (Classical.choose h) else none

lemma ownerAt_exact {code : V → Fin 3 → ℕ} {n : ℕ} (bounded : AtMostSlots code n)
    {p : Label n} {v : V} : ownerAt code n p = some v ↔ code v p.1=p.2.val := by
  classical
  unfold ownerAt
  split_ifs with yes
  · have size := bounded p.1 p.2.val
    rw [if_pos p.2.isLt] at size
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ Classical.choose_spec yes
    · intro fact
      have first : Classical.choose yes ∈ fiber code p.1 p.2.val := fiber_spec.mpr (Classical.choose_spec yes)
      have other : v ∈ fiber code p.1 p.2.val := fiber_spec.mpr fact
      exact congrArg some ((Finset.card_le_one.mp size) _ first _ other)
  · constructor
    · simp
    · intro fact
      exact (yes ⟨v,fact⟩).elim

lemma row_selected {code : V → Fin 3 → ℕ} {n : ℕ} (bounded : AtMostSlots code n)
    (X : Finset V) {p : Label n} :
    (X ∩ fiber code p.1 p.2.val).card = if p ∈ readPorts (ownerAt code n) X then 1 else 0 := by
  classical
  have leOne : (X ∩ fiber code p.1 p.2.val).card ≤ 1 := by
    have h := bounded p.1 p.2.val
    rw [if_pos p.2.isLt] at h
    exact (Finset.card_le_card Finset.inter_subset_right).trans h
  have exactly : p ∈ readPorts (ownerAt code n) X ↔ (X ∩ fiber code p.1 p.2.val).Nonempty := by
    simp only [readPorts_spec,Finset.Nonempty,Finset.mem_inter,fiber_spec,ownerAt_exact bounded]
  split_ifs with h
  · have := Finset.card_pos.mpr (exactly.mp h)
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp (fun nonempty => h (exactly.mpr nonempty))
    simp [empty]

structure WireModel (code : V → Fin 3 → ℕ) (n q : ℕ) : Type _ where
  rep : (Fin 3 × Fin q) → V × Option V
  shape : ∀ p : Fin 3 × Fin q, match (rep p).2 with
    | none => fiber code p.1 (n+p.2.val) = {(rep p).1}
    | some b => (rep p).1 ≠ b ∧ fiber code p.1 (n+p.2.val) = {(rep p).1,b}

lemma wireModel_exists {code : V → Fin 3 → ℕ} {n q : ℕ} (bounded : AtMostSlots code n)
    (used : ∀ p : Fin 3 × Fin q, (fiber code p.1 (n+p.2.val)).Nonempty) :
    Nonempty (WireModel code n q) := by
  classical
  have existsRep (p : Fin 3 × Fin q) : ∃ x : V × Option V, match x.2 with
    | none => fiber code p.1 (n+p.2.val) = {x.1}
    | some b => x.1≠b ∧ fiber code p.1 (n+p.2.val) = {x.1,b} := by
    have size := bounded p.1 (n+p.2.val)
    rw [if_neg (by omega)] at size
    have imp := Finset.card_pos.mpr (used p)
    rcases (show (fiber code p.1 (n+p.2.val)).card=1 ∨ (fiber code p.1 (n+p.2.val)).card=2 by omega) with one | two
    · obtain ⟨v,hs⟩ := Finset.card_eq_one.mp one
      exact ⟨(v,none),hs⟩
    · obtain ⟨v,w,ne,hs⟩ := Finset.card_eq_two.mp two
      exact ⟨(v,some w),ne,hs⟩
  choose rep spec using existsRep
  exact ⟨⟨rep,spec⟩⟩

noncomputable def pins {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) : Finset V :=
  (Finset.univ.filter (fun p => (M.rep p).2=none)).image (fun p => (M.rep p).1)

noncomputable def edges {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) : Finset (V × V) :=
  Finset.univ.biUnion (fun p => (M.rep p).2.toFinset.image (fun b => ((M.rep p).1,b)))

lemma pins_spec {code : V → Fin 3 → ℕ} {n q : ℕ} {M : WireModel code n q} {v : V} :
    v ∈ pins M ↔ ∃ p, (M.rep p).2=none ∧ (M.rep p).1=v := by
  simp [pins]

lemma edges_spec {code : V → Fin 3 → ℕ} {n q : ℕ} {M : WireModel code n q} {a b : V} :
    (a,b) ∈ edges M ↔ ∃ j, (M.rep j).1=a ∧ (M.rep j).2=some b := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hj
    have tu := Prod.mk.inj e
    exact ⟨j,tu.1, by simpa [tu.2] using hv⟩
  · rintro ⟨j,ha,hb⟩
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,by simp [hb],by simp [ha]⟩⟩

lemma one_pin {A : Finset V} {a : V} : (A ∩ {a}).card=1 ↔ a∈A := by
  classical
  by_cases ha : a∈A <;> simp [Finset.inter_comm,ha]

lemma one_of_pair {A : Finset V} {a b : V} (ne : a≠b) : (A ∩ {a,b}).card=1 ↔ (a∈A ↔ b∉A) := by
  classical
  have eq : A ∩ {a,b} = ({a,b} : Finset V).filter (· ∈ A) := by ext; simp [and_comm]
  rw [eq]
  by_cases ha : a∈A <;> by_cases hb : b∈A <;> simp [Finset.filter_insert,Finset.filter_singleton,ha,hb,ne]

lemma auxiliary_exact {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) (A : Finset V) :
    (∀ p : Fin 3 × Fin q, (A ∩ fiber code p.1 (n+p.2.val)).card=1) ↔ Wires (pins M) (edges M) A := by
  classical
  constructor
  · intro exactRows
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨p,e,vp⟩ := pins_spec.mp hv
      have form := M.shape p
      rw [e] at form
      have act := exactRows p
      rwa [form,one_pin,vp] at act
    · intro a b h
      obtain ⟨p,qa,qb⟩ := edges_spec.mp h
      have form := M.shape p
      rw [qb] at form
      have act := exactRows p
      rw [form.2,one_of_pair form.1,qa] at act
      exact act
  · intro valid p
    have form := M.shape p
    cases e : (M.rep p).2 with
    | none =>
      rw [e] at form
      rw [form,one_pin]
      exact valid.1 (pins_spec.mpr ⟨p,e,rfl⟩)
    | some b =>
      rw [e] at form
      rw [form.2,one_of_pair form.1]
      exact valid.2 _ _ (edges_spec.mpr ⟨p,rfl,e⟩)

end Physical

section Accounting

lemma linked_closed {E : Finset (V × V)} {S : Finset V} {a b : V} (ha : a∈S)
    (closed : ∀ x∈S,∀ y, ((x,y)∈E ∨ (y,x)∈E) → y∈S) (path : Linked E a b) : b∈S := by
  induction path with
  | refl => exact ha
  | tail before edge ih => exact closed _ ih _ edge

private lemma connected_set {E : Finset (V × V)} {C : Finset V} (hC : C ∈ components E) :
    (∀ a ∈ C, ∀ b ∈ C, Linked E a b) ∧
    (∀ a ∈ C, ∀ b, (a,b) ∈ E ∨ (b,a) ∈ E → b∈C) := by
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hC
  constructor
  · intro a ha b hb
    exact (linked_symm (block_mem.mp ha)).trans (block_mem.mp hb)
  · intro a ha b ab
    exact block_mem.mpr ((block_mem.mp ha).tail ab)

lemma pair_mem_fiber {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    (p : Fin 3 × Fin q) : (M.rep p).1 ∈ fiber code p.1 (n+p.2.val) := by
  have data := M.shape p
  cases h : (M.rep p).2 with
  | none => rw [h] at data; simp [data]
  | some b => rw [h] at data; simp [data.2]

def pairsInside {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) (C : Finset V) : Finset (Fin 3 × Fin q) := by
  classical
  exact Finset.univ.filter (fun p => (M.rep p).1 ∈ C ∧ ∃ b ∈ C, (M.rep p).2=some b)

lemma pairsInside_spec {code : V → Fin 3 → ℕ} {n q : ℕ} {M : WireModel code n q} {C : Finset V}
    {p : Fin 3 × Fin q} : p ∈ pairsInside M C ↔ (M.rep p).1 ∈ C ∧ ∃ b ∈ C, (M.rep p).2=some b := by
  simp [pairsInside]

lemma pairsInside_mono {code : V → Fin 3 → ℕ} {n q : ℕ} {M : WireModel code n q} {C D : Finset V}
    (incl : C⊆D) : pairsInside M C⊆pairsInside M D := by
  intro p hp
  obtain ⟨a,b,hb,e⟩ := pairsInside_spec.mp hp
  exact pairsInside_spec.mpr ⟨incl a,b,incl hb,e⟩

lemma pairs_count {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) {C : Finset V}
    (component : C∈components (edges M)) : C.card ≤ (pairsInside M C).card+1 := by
  classical
  obtain ⟨conn,closed⟩ := connected_set component
  have growing (W : Finset V) (sub : W⊆C) (nonempty : W.Nonempty) :
      C.card + (pairsInside M W).card ≤ W.card + (pairsInside M C).card := by
    generalize hn : C.card-W.card=m
    induction m using Nat.strong_induction_on generalizing W with
    | ind m ih =>
      by_cases eq : W=C
      · subst W
        exact le_rfl
      obtain ⟨r,hr⟩ := nonempty
      obtain ⟨s,hs,sout⟩ := Finset.not_subset.mp (fun inv => eq (Finset.Subset.antisymm sub inv))
      have cross : ∃ a∈W, ∃ b∈C, b∉W ∧ ((a,b)∈edges M ∨ (b,a)∈edges M) := by
        by_contra bad
        have hw : ∀ a∈W, ∀ b, ((a,b)∈edges M ∨ (b,a)∈edges M) → b∈W := by
          intro a ha b ab
          by_contra no
          exact bad ⟨a,ha,b,closed a (sub ha) b ab,no,ab⟩
        exact sout (linked_closed hr hw (conn r (sub hr) s hs))
      obtain ⟨a,ha,b,hb,no,edge⟩ := cross
      let X := insert b W
      have enter : W⊆X := fun _ h => Finset.mem_insert_of_mem h
      have inc : X⊆C := by
        intro x hx
        exact (Finset.mem_insert.mp hx).elim (fun e=>e.symm ▸ hb) (fun xw=>sub xw)
      have stat : X.card=W.card+1 := Finset.card_insert_of_notMem no
      have more : (pairsInside M W).card < (pairsInside M X).card := by
        apply Finset.card_lt_card
        refine ⟨pairsInside_mono enter,?_⟩
        intro reverse
        rcases edge with ab | ba
        · obtain ⟨p,pa,pb⟩ := edges_spec.mp ab
          have ok : p∈pairsInside M X := pairsInside_spec.mpr ⟨pa.symm ▸ enter ha,b,Finset.mem_insert_self _ _,pb⟩
          obtain ⟨_,z,hz,ez⟩ := pairsInside_spec.mp (reverse ok)
          exact no ((Option.some.inj (ez.symm.trans pb)) ▸ hz)
        · obtain ⟨p,pb,pa⟩ := edges_spec.mp ba
          have ok : p∈pairsInside M X := pairsInside_spec.mpr ⟨pb.symm ▸ Finset.mem_insert_self _ _,a,enter ha,pa⟩
          exact no (pb ▸ (pairsInside_spec.mp (reverse ok)).1)
      have xSize := Finset.card_le_card inc
      have step := ih (C.card-X.card) (by omega) X inc ⟨r,enter hr⟩ rfl
      omega
  obtain ⟨x,hx⟩ := components_nonempty component
  have none : pairsInside M {x} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨left,y,hy,eq⟩ := pairsInside_spec.mp hp
    have f := M.shape p
    rw [eq] at f
    have e1 := Finset.mem_singleton.mp left
    have e2 := Finset.mem_singleton.mp hy
    exact f.1 (e1.trans e2.symm)
  have base := growing ({x} : Finset V) (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
  rw [none,Finset.card_empty,Finset.card_singleton] at base
  omega

lemma aux_used_free_pair {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q) {C : Finset V}
    (free : C∈freeBlocks (pins M) (edges M)) {p : Fin 3 × Fin q} {v : V}
    (vC : v∈C) (codeEq : code v p.1=n+p.2.val) : p∈pairsInside M C := by
  have model := M.shape p
  have loc := fiber_spec.mpr codeEq
  obtain ⟨_,closed⟩ := connected_set (Finset.mem_filter.mp free).1
  cases e : (M.rep p).2 with
  | none =>
    rw [e] at model
    rw [model,Finset.mem_singleton] at loc
    have pV : v∈pins M := pins_spec.mpr ⟨p,e,loc.symm⟩
    exact (Finset.disjoint_left.mp (Finset.mem_filter.mp free).2 pV vC).elim
  | some b =>
    rw [e] at model
    rw [model.2,Finset.mem_insert,Finset.mem_singleton] at loc
    have rel : ((M.rep p).1,b)∈edges M := edges_spec.mpr ⟨p,rfl,e⟩
    apply pairsInside_spec.mpr
    rcases loc with eq | eq
    · exact ⟨eq ▸ vC,b,closed _ (eq ▸ vC) _ (Or.inl rel),e⟩
    · exact ⟨closed _ (eq ▸ vC) _ (Or.inr rel),b,eq ▸ vC,e⟩

lemma inside_pair_fiber {code : V → Fin 3 → ℕ} {n q : ℕ} {M : WireModel code n q} {C : Finset V}
    {p : Fin 3 × Fin q} (inside : p∈pairsInside M C) : (C∩fiber code p.1 (n+p.2.val)).card=2 := by
  classical
  obtain ⟨a,b,hb,rep⟩ := pairsInside_spec.mp inside
  have shape := M.shape p
  rw [rep] at shape
  have complete : fiber code p.1 (n+p.2.val) ⊆ C := by
    intro x hx
    rw [shape.2,Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun e=>e.symm ▸ a) (fun f=>f.symm ▸ hb)
  rw [Finset.inter_eq_right.mpr complete,shape.2]
  simp [shape.1]

end Accounting

section Price
open scoped BigOperators
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def bankCount (S : Finset (Fin 3 × Q)) (i : Fin 3) : ℕ := (S.filter (fun p => p.1=i)).card

def peak (S : Finset (Fin 3 × Q)) : ℕ := max (bankCount S 0) (max (bankCount S 1) (bankCount S 2))

lemma bank_sum (S : Finset (Fin 3 × Q)) : (∑ i : Fin 3, bankCount S i) = S.card := by
  exact (Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)).symm

lemma bank_card (S : Finset (Fin 3 × Q)) (i : Fin 3) :
    bankCount S i = ((Finset.univ : Finset Q).filter (fun j => (i,j)∈S)).card := by
  apply Eq.symm
  apply Finset.card_bij (fun j _ => (i,j))
  · intro j h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2,rfl⟩
  · intro a _ b _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨j,k⟩ h
    obtain ⟨inS,eq⟩ := Finset.mem_filter.mp h
    change j=i at eq
    subst j
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inS⟩,rfl⟩

lemma free_bank_count {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    (limit : ∀ v i, code v i<n+q) (bounded : AtMostSlots code n) {C : Finset V}
    (free : C∈freeBlocks (pins M) (edges M)) (i : Fin 3) :
    C.card = bankCount (readPorts (ownerAt code n) C) i + 2*bankCount (pairsInside M C) i := by
  classical
  let f (v : V) : Fin (n+q) := ⟨code v i,limit v i⟩
  have first : C.card = ∑ j : Fin (n+q), (C ∩ fiber code i j.val).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=f) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext v
    simp only [Finset.mem_filter,Finset.mem_inter,fiber_spec, f]
    exact and_congr_right (fun _ => ⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩)
  have active (j : Fin q) : (C∩fiber code i (n+j.val)).card = if (i,j)∈pairsInside M C then 2 else 0 := by
    by_cases found : (i,j)∈pairsInside M C
    · simpa [found] using inside_pair_fiber found
    · have empty : C ∩ fiber code i (n+j.val) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨vc, vf⟩ := Finset.mem_inter.mp hv
        exact found (aux_used_free_pair M free vc (fiber_spec.mp vf))
      simp [empty,found]
  have visible := Finset.sum_boole (fun j : Fin n => (i,j)∈readPorts (ownerAt code n) C) (R:=ℕ) Finset.univ
  simp only [Nat.cast_id] at visible
  have auxSum : (∑ j : Fin q, if (i,j)∈pairsInside M C then 2 else 0) = 2*bankCount (pairsInside M C) i := by
    calc
      _ = 2*(∑ j : Fin q, if (i,j)∈pairsInside M C then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by rw [Finset.sum_boole,bank_card]; simp
  rw [first,Fin.sum_univ_add]
  have old : (∑ j : Fin n, (C∩fiber code i (Fin.castAdd q j).val).card) =
      bankCount (readPorts (ownerAt code n) C) i := by
    rw [bank_card,← visible]
    apply Finset.sum_congr rfl
    intro j _
    exact row_selected bounded C (p:=(i,j))
  rw [old,← auxSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact active j

lemma free_port_cost {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    (limit : ∀ v i, code v i<n+q) (bounded : AtMostSlots code n) {C : Finset V}
    (free : C∈freeBlocks (pins M) (edges M)) :
    max (peak (readPorts (ownerAt code n) C)) ((readPorts (ownerAt code n) C).card-2) ≤ C.card := by
  let P := readPorts (ownerAt code n) C
  let Q := pairsInside M C
  have given (i : Fin 3) : C.card=bankCount P i+2*bankCount Q i := free_bank_count M limit bounded free i
  have a := given 0
  have b := given 1
  have c := given 2
  have totalP := bank_sum P
  have totalQ := bank_sum Q
  simp only [Fin.sum_univ_three] at totalP totalQ
  have necessary : C.card ≤ Q.card+1 := pairs_count M (Finset.mem_filter.mp free).1
  change max (peak P) (P.card-2) ≤ C.card
  apply max_le_iff.mpr
  constructor
  · unfold peak
    apply max_le_iff.mpr
    constructor
    · omega
    · exact max_le_iff.mpr ⟨by omega,by omega⟩
  · change P.card-2 ≤ C.card
    omega

lemma full_hidden_cost {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    (inject : Function.Injective code) (limit : ∀ v i, code v i<n+q) (bounded : AtMostSlots code n)
    {C : Finset V} (hidden : C∈hiddenBlocks (pins M) (edges M) (ownerAt code n)) : 4≤C.card := by
  classical
  obtain ⟨free,dark⟩ := Finset.mem_filter.mp hidden
  have even := free_bank_count M limit bounded free 0
  rw [dark] at even
  simp [bankCount] at even
  have nonempty := Finset.card_pos.mpr (components_nonempty (Finset.mem_filter.mp free).1)
  by_contra! small
  have c2 : C.card=2 := by omega
  obtain ⟨a,b,ne,ab⟩ := Finset.card_eq_two.mp c2
  have ac : a∈C := by simp [ab]
  have bc : b∈C := by simp [ab]
  apply ne (inject (funext ?_))
  intro i
  have aux : n≤code a i := by
    by_contra! before
    have h : (i,⟨code a i,before⟩) ∈ readPorts (ownerAt code n) C :=
      readPorts_spec.mpr ⟨a,ac,(ownerAt_exact bounded).mpr rfl⟩
    exact Finset.notMem_empty _ (dark ▸ h)
  let j : Fin q := ⟨code a i - n, by have := limit a i; omega⟩
  have r : code a i = n+j.val := by dsimp [j]; omega
  have pair := aux_used_free_pair M free (p:=(i,j)) ac r
  have count := inside_pair_fiber pair
  have eq : C∩fiber code i (n+j.val)=C := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    simp [count,c2]
  have bMember : b∈C∩fiber code i (n+j.val) := eq.symm ▸ bc
  exact r.trans (fiber_spec.mp (Finset.mem_inter.mp bMember).2).symm

end Price

section Lower
open scoped BigOperators

lemma no_aux_free {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    {a : V} (noAux : ∀ i, code a i < n) : block (edges M) a ∈ freeBlocks (pins M) (edges M) := by
  classical
  have noPin : a ∉ pins M := by
    intro pin
    obtain ⟨p,none,eq⟩ := pins_spec.mp pin
    have shape := M.shape p
    rw [none] at shape
    have localMem : a ∈ fiber code p.1 (n+p.2.val) := by rw [shape,eq]; simp
    have phys := fiber_spec.mp localMem
    have lt := noAux p.1
    omega
  have noEdge (b : V) : (a,b)∉edges M ∧ (b,a)∉edges M := by
    constructor <;> intro edge
    · obtain ⟨p,left,right⟩ := edges_spec.mp edge
      have shape := M.shape p
      rw [right] at shape
      have localMem : a ∈ fiber code p.1 (n+p.2.val) := by rw [shape.2,left]; simp
      have phys := fiber_spec.mp localMem
      have lt := noAux p.1
      omega
    · obtain ⟨p,left,right⟩ := edges_spec.mp edge
      have shape := M.shape p
      rw [right] at shape
      have localMem : a ∈ fiber code p.1 (n+p.2.val) := by rw [shape.2]; simp
      have phys := fiber_spec.mp localMem
      have lt := noAux p.1
      omega
  have only {b : V} (h : Linked (edges M) a b) : b=a := by
    induction h with
    | refl => rfl
    | tail path last ih =>
      subst_vars
      exact (last.elim (noEdge _).1 (noEdge _).2).elim
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,
    Finset.disjoint_left.mpr ?_⟩
  intro b bp ab
  exact noPin (only (block_mem.mp ab) ▸ bp)

lemma fixed_port_cost {code : V → Fin 3 → ℕ} {n q : ℕ} (M : WireModel code n q)
    (bounded : AtMostSlots code n) (A : Finset V) :
    let X := readPorts (ownerAt code n) A \ (visibleBlocks (pins M) (edges M) (ownerAt code n)).biUnion id
    let S := A \ (freeBlocks (pins M) (edges M)).biUnion id
    max (peak X) ((X.card+1)/2) ≤ S.card := by
  classical
  dsimp only
  let X := readPorts (ownerAt code n) A \ (visibleBlocks (pins M) (edges M) (ownerAt code n)).biUnion id
  let S := A \ (freeBlocks (pins M) (edges M)).biUnion id
  change max (peak X) ((X.card+1)/2) ≤ S.card
  have found (p : Label n) (hp : p∈X) : ∃ a∈S, ownerAt code n p = some a := by
    obtain ⟨here,no⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨a,ha,eq⟩ := readPorts_spec.mp here
    refine ⟨a,Finset.mem_sdiff.mpr ⟨ha,?_⟩,eq⟩
    intro inUnion
    obtain ⟨C,cFree,ac⟩ := Finset.mem_biUnion.mp inUnion
    have pC := readPorts_spec.mpr ⟨a,ac,eq⟩
    have nonempty : readPorts (ownerAt code n) C ≠ ∅ := fun h => Finset.notMem_empty _ (h ▸ pC)
    have visible : readPorts (ownerAt code n) C ∈ visibleBlocks (pins M) (edges M) (ownerAt code n) :=
      Finset.mem_erase.mpr ⟨nonempty,Finset.mem_image.mpr ⟨C,cFree,rfl⟩⟩
    exact no (Finset.mem_biUnion.mpr ⟨_,visible,pC⟩)
  have chosen (p : Label n) (hp : p∈X) : ownerAt code n p ∈ S.image some := by
    obtain ⟨a,ha,eq⟩ := found p hp
    exact Finset.mem_image.mpr ⟨a,ha,eq.symm⟩
  have value {p r : Label n} {a : V} (pOwn : ownerAt code n p = some a)
      (rOwn : ownerAt code n r = some a) (e : p.1=r.1) : p=r := by
    have lhs := (ownerAt_exact bounded).mp pOwn
    have rhs := (ownerAt_exact bounded).mp rOwn
    rw [e] at lhs
    exact Prod.ext e (Fin.ext (lhs.symm.trans rhs))
  have each (i : Fin 3) : bankCount X i ≤ S.card := by
    unfold bankCount
    rw [← Finset.card_image_of_injective S (Option.some_injective V)]
    apply Finset.card_le_card_of_injOn (ownerAt code n)
    · intro p hp
      exact chosen p (Finset.mem_filter.mp hp).1
    · intro p hp r hr same
      obtain ⟨a,_,h⟩ := found p (Finset.mem_filter.mp hp).1
      exact value h (same.symm.trans h) ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm)
  apply max_le_iff.mpr
  refine ⟨max_le_iff.mpr ⟨each 0,max_le_iff.mpr ⟨each 1,each 2⟩⟩,?_⟩
  have perVertex (x : Option V) (hx : x∈S.image some) :
      (X.filter fun p => ownerAt code n p = x).card ≤ 2 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have aux : ∃ i, n≤code a i := by
      by_contra! small
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨_,no_aux_free M small,block_self _ _⟩)
    obtain ⟨i,hi⟩ := aux
    suffices ct : (X.filter fun p => ownerAt code n p = some a).card ≤ (Finset.univ.erase i).card by
      simpa using ct
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro eq
      have phys := (ownerAt_exact bounded).mp (Finset.mem_filter.mp hp).2
      rw [eq] at phys
      have lt := p.2.isLt
      omega
    · intro p hp r hr eq
      exact value (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2 eq
  have twice : X.card ≤ 2*S.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=ownerAt code n) chosen]
    calc
      _ ≤ ∑ _ ∈ S.image some, 2 := Finset.sum_le_sum perVertex
      _ = _ := by simp [Finset.card_image_of_injective S (Option.some_injective V), Nat.mul_comm]
  omega

end Lower

section Total
open scoped BigOperators

lemma physical_lower {code : V → Fin 3 → ℕ} {n q k : ℕ} (M : WireModel code n q)
    (inject : Function.Injective code) (limit : ∀ a i, code a i<n+q) (bounded : AtMostSlots code n)
    {A : Finset V} (base : Wires (pins M) (edges M) A)
    {F : Finset (Finset (Label n))}
    (hn : ∀ D∈F, (D : Finset (Label n)).Nonempty)
    (hd : ∀ D∈F, ∀ G∈F, D≠G → Disjoint D G)
    (all : ∀ x : Finset (Label n),
      (feasibleMenus (pins M) (edges M) (ownerAt code n) x).card =
        if ∃ J : Finset (Finset (Label n)), J⊆F ∧ x=flip (readPorts (ownerAt code n) A) (J.biUnion id)
        then 2^k else 0) :
    let X := readPorts (ownerAt code n) A \ F.biUnion id
    4*k + max (peak X) ((X.card+1)/2) + F.sum (fun d => max (peak d) (d.card-2)) ≤ Fintype.card V := by
  classical
  let own := ownerAt code n
  let E := edges M
  let P := pins M
  let C := freeBlocks P E
  let H := hiddenBlocks P E own
  let G := visibleBlocks P E own
  let c := readPorts own A
  let X := c \ G.biUnion id
  let S := A \ C.biUnion id
  have eqF : F=G := by
    apply atoms_of_disjoint_unions hn (fun _ => visible_nonempty) hd
      (fun _ h _ j => visible_disjoint h j)
    intro X
    have p := (projected_menus base (owner:=own) (flip c X)).symm
    have pos : 0<2^k := Nat.pow_pos (by decide)
    rw [← Finset.card_pos,all] at p
    split_ifs at p with h
    · apply iff_of_true
      · obtain ⟨J,hJ,eq⟩ := h
        change flip c X=flip c (J.biUnion id) at eq
        exact ⟨J,hJ,by simpa only [flip_twice] using congrArg (flip c) eq⟩
      · obtain ⟨J,hJ,eq⟩ := p.mpr pos
        change flip c X=flip c (J.biUnion id) at eq
        exact ⟨J,hJ,by simpa only [flip_twice] using congrArg (flip c) eq⟩
    · have left : ¬ ∃ J : Finset (Finset (Label n)), J⊆F ∧ X = J.biUnion id := by
        rintro ⟨J,hJ,rfl⟩
        exact h ⟨J,hJ,rfl⟩
      apply iff_of_false left
      rintro ⟨J,hJ,rfl⟩
      exact (Nat.lt_irrefl 0) (p.mp ⟨J,hJ,rfl⟩)
  have hH : H.card=k := by
    have mult := multiplicity (owner:=own) base
    rw [all] at mult
    have atBase : ∃ J : Finset (Finset (Label n)), J⊆F ∧ c=flip c (J.biUnion id) :=
      ⟨∅,Finset.empty_subset F,by simp [flip_empty]⟩
    rw [if_pos atBase] at mult
    exact (Nat.pow_right_injective (by decide : 1<2) mult).symm
  have fixed := fixed_port_cost M bounded A
  change max (peak X) ((X.card+1)/2) ≤ S.card at fixed
  have sumhidden : 4*k ≤ H.sum Finset.card := by
    calc
      4*k = ∑ _ ∈ H, 4 := by simp [hH,Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun _ h => full_hidden_cost M inject limit bounded h)
  let R := C.filter (fun D => readPorts own D ≠ ∅)
  have himage : R.image (readPorts own) = G := by
    ext d
    simp only [R,G,Finset.mem_image,Finset.mem_filter,visibleBlocks,Finset.mem_erase]
    constructor
    · rintro ⟨D,⟨Dmem,ne⟩,rfl⟩
      exact ⟨ne,D,Dmem,rfl⟩
    · rintro ⟨ne,D,Dmem,rfl⟩
      exact ⟨D,⟨Dmem,ne⟩,rfl⟩
  have imaging : Set.InjOn (readPorts own) (R : Set (Finset V)) := by
    intro D hD K hK eq
    by_contra ne
    obtain ⟨d,dd⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hD).2
    apply Finset.disjoint_left.mp (readPorts_disjoint own (components_disjoint
      (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).1 ne)) dd
    exact eq ▸ dd
  have sumvisible : G.sum (fun d => max (peak d) (d.card-2)) ≤ R.sum Finset.card := by
    rw [← himage,Finset.sum_image (fun _ h _ j => imaging h j)]
    exact Finset.sum_le_sum (fun D h => free_port_cost M limit bounded (Finset.mem_filter.mp h).1)
  have total : H.sum Finset.card + R.sum Finset.card = (C.biUnion id).card := by
    rw [Finset.card_biUnion]
    · unfold H hiddenBlocks R
      rw [Finset.sum_filter_add_sum_filter_not]
      rfl
    · intro D dC K kC ne
      exact components_disjoint (Finset.mem_filter.mp dC).1 (Finset.mem_filter.mp kC).1 ne
  have room : S.card + (C.biUnion id).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · exact Finset.sdiff_disjoint
  rw [eqF]
  change 4*k + max (peak X) ((X.card+1)/2) + G.sum (fun d => max (peak d) (d.card-2)) ≤ Fintype.card V
  omega

end Total

section Bridge

noncomputable def cardChoices (B : Finset (Fin 3 → ℕ)) (n q : ℕ) (x : Finset (Label n)) : ℕ := by
  classical
  exact (B.powerset.filter (fun W => ∀ (i : Fin 3) (j : ℕ),
    (W.filter (fun t => t i = j)).card =
    if (∃ a : Fin n, (i,a) ∈ x ∧ a.val = j) ∨ (n ≤ j ∧ j < n+q) then 1 else 0)).card

def physicalSubset (B : Finset (Fin 3 → ℕ)) (A : Finset B) : Finset (Fin 3 → ℕ) :=
  A.image Subtype.val

lemma subset_counts (B : Finset (Fin 3 → ℕ)) (A : Finset B) (i : Fin 3) (j : ℕ) :
    ((physicalSubset B A).filter (fun t => t i=j)).card =
      (A ∩ fiber (Subtype.val : B → Fin 3 → ℕ) i j).card := by
  classical
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext t
  simp only [physicalSubset,Finset.mem_filter,Finset.mem_image,Finset.mem_inter,fiber_spec]
  constructor
  · rintro ⟨⟨v,va,rfl⟩,r⟩
    exact ⟨v,⟨va,r⟩,rfl⟩
  · rintro ⟨v,⟨va,r⟩,rfl⟩
    exact ⟨⟨v,va,rfl⟩,r⟩

lemma subset_univ (B : Finset (Fin 3 → ℕ)) : physicalSubset B Finset.univ=B := by
  ext t
  simp only [physicalSubset,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨b,eq⟩ => eq ▸ b.property,fun tb => ⟨⟨t,tb⟩,rfl⟩⟩

lemma valid_physical {B : Finset (Fin 3 → ℕ)} {n q : ℕ} (M : WireModel (Subtype.val : B → Fin 3 → ℕ) n q)
    (bounded : AtMostSlots (Subtype.val : B → Fin 3 → ℕ) n)
    (limit : ∀ t∈B, ∀ i, t i<n+q) (A : Finset B) (x : Finset (Label n)) :
    (∀ (i : Fin 3) (j : ℕ), ((physicalSubset B A).filter (fun t => t i=j)).card =
      if (∃ a : Fin n, (i,a)∈x ∧ a.val=j) ∨ (n≤j ∧ j<n+q) then 1 else 0) ↔
      Wires (pins M) (edges M) A ∧ readPorts (ownerAt (Subtype.val : B → Fin 3 → ℕ) n) A=x := by
  classical
  change _ ↔ _
  rw [← auxiliary_exact M]
  have vis (i : Fin 3) (j : Fin n) :
      (∃ a : Fin n, (i,a)∈x ∧ a.val=j.val) ∨ (n≤j.val ∧ j.val<n+q) ↔ (i,j)∈x := by
    have lt := j.isLt
    constructor
    · rintro (⟨a,ax,eq⟩ | no)
      · exact (Fin.ext eq : a=j) ▸ ax
      · omega
    · intro jx
      exact Or.inl ⟨j,jx,rfl⟩
  constructor
  · intro h
    constructor
    · rintro ⟨i,j⟩
      have h' := h i (n+j.val)
      have bound := j.isLt
      rw [subset_counts,if_pos (Or.inr ⟨by omega,by omega⟩)] at h'
      exact h'
    · ext p
      rcases p with ⟨i,j⟩
      have a := h i j.val
      rw [subset_counts,if_congr (vis i j) rfl rfl] at a
      have b := row_selected bounded A (p:=(i,j))
      rw [b] at a
      split_ifs at a ⊢ <;> simp_all
  · rintro ⟨aux,view⟩ i j
    rw [subset_counts]
    by_cases before : j<n
    · let a : Fin n := ⟨j,before⟩
      rw [row_selected bounded A (p:=(i,a)),view]
      exact if_congr (vis i a).symm rfl rfl
    · by_cases inside : j<n+q
      · let a : Fin q := ⟨j-n,by omega⟩
        have e : n+a.val=j := by dsimp [a]; omega
        have h := aux (i,a)
        change (A ∩ fiber (Subtype.val : B → Fin 3 → ℕ) i (n+a.val)).card=1 at h
        rw [e] at h
        rw [if_pos (Or.inr ⟨by omega,inside⟩)]
        exact h
      · have empty : fiber (Subtype.val : B → Fin 3 → ℕ) i j = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht
          have e := fiber_spec.mp ht
          have u := limit t t.property i
          change t.val i=j at e
          omega
        have absent : ¬ ((∃ a : Fin n, (i,a)∈x ∧ a.val=j) ∨ (n≤j ∧ j<n+q)) := by
          rintro (⟨a,_,eq⟩ | ht)
          · have lt := a.isLt
            omega
          · exact inside ht.2
        rw [empty,if_neg absent,Finset.inter_empty,Finset.card_empty]

lemma physical_count {B : Finset (Fin 3 → ℕ)} {n q : ℕ} (M : WireModel (Subtype.val : B → Fin 3 → ℕ) n q)
    (bounded : AtMostSlots (Subtype.val : B → Fin 3 → ℕ) n)
    (limit : ∀ t∈B, ∀ i, t i<n+q) (x : Finset (Label n)) :
    (feasibleMenus (pins M) (edges M) (ownerAt (Subtype.val : B → Fin 3 → ℕ) n) x).card =
      cardChoices B n q x := by
  classical
  unfold cardChoices
  apply Finset.card_bij (fun A _ => physicalSubset B A)
  · intro A hA
    obtain ⟨_,w,r⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,(valid_physical M bounded limit A x).mpr ⟨w,r⟩⟩
    intro t tA
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp tA
    exact a.property
  · intro A _ D _ eq
    exact Finset.image_injective Subtype.val_injective eq
  · intro W hW
    obtain ⟨sub,win⟩ := Finset.mem_filter.mp hW
    let A : Finset B := Finset.univ.filter (fun t => t.val∈W)
    have eq : physicalSubset B A=W := by
      ext t
      constructor
      · rintro ht
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact (Finset.mem_filter.mp ha).2
      · intro ht
        let a : B := ⟨t,Finset.mem_powerset.mp sub ht⟩
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
    refine ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(valid_physical M bounded limit A x).mp ?_⟩,eq⟩
    simpa only [eq] using win

end Bridge

section ExactLower
open scoped BigOperators
lemma explicit_lower {n k q : ℕ} {B : Finset (Fin 3 → ℕ)}
    (limit : ∀ t∈B, ∀ i, t i<n+q)
    (bounded : ∀ i j, (B.filter (fun t=>t i=j)).card ≤ if j<n then 1 else 2)
    {c : Finset (Label n)} {F : Finset (Finset (Label n))}
    (nonempty : ∀ D∈F, (D : Finset (Label n)).Nonempty)
    (disjoint : ∀ D∈F, ∀ K∈F, D≠K → Disjoint D K)
    (table : ∀ x : Finset (Label n),
      cardChoices B n q x =
        if ∃ J : Finset (Finset (Label n)), J⊆F ∧ x=flip c (J.biUnion id)
        then 2^k else 0) :
    let X := c \ F.biUnion id
    4*k + max (peak X) ((X.card+1)/2) + F.sum (fun d => max (peak d) (d.card-2)) ≤ B.card := by
  classical
  let code : B → Fin 3 → ℕ := Subtype.val
  have small : AtMostSlots code n := by
    intro i j
    have eq := subset_counts B Finset.univ i j
    rw [subset_univ, Finset.univ_inter] at eq
    exact eq ▸ bounded i j
  have atBase : ∃ J : Finset (Finset (Label n)), J⊆F ∧ c=flip c (J.biUnion id) :=
    ⟨∅,Finset.empty_subset F,by simp [flip_empty]⟩
  have pos : 0<cardChoices B n q c := by
    rw [table,if_pos atBase]
    exact Nat.pow_pos (by decide)
  obtain ⟨W,hW⟩ := Finset.card_pos.mp pos
  obtain ⟨sub,count⟩ := Finset.mem_filter.mp hW
  have used (p : Fin 3 × Fin q) : (fiber code p.1 (n+p.2.val)).Nonempty := by
    have count' := count p.1 (n+p.2.val)
    have l := p.2.isLt
    rw [if_pos (Or.inr ⟨by omega,by omega⟩)] at count'
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (count'.symm ▸ Nat.zero_lt_one)
    obtain ⟨tw,eq⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨t,Finset.mem_powerset.mp sub tw⟩,fiber_spec.mpr eq⟩
  obtain ⟨M⟩ := wireModel_exists small used
  rw [← physical_count M small limit] at pos
  obtain ⟨A,hA⟩ := Finset.card_pos.mp pos
  obtain ⟨_,base,view⟩ := Finset.mem_filter.mp hA
  have all (x : Finset (Label n)) :
      (feasibleMenus (pins M) (edges M) (ownerAt code n) x).card =
        if ∃ J : Finset (Finset (Label n)), J⊆F ∧ x=flip (readPorts (ownerAt code n) A) (J.biUnion id)
        then 2^k else 0 := by
    rw [physical_count M small limit,view]
    exact table x
  have lb := physical_lower M Subtype.val_injective (fun v i=>limit v v.property i)
    small base nonempty disjoint all
  change readPorts (ownerAt code n) A=c at view
  simpa only [view,Fintype.card_coe] using lb

end ExactLower

section EntryBridge

def standardFlip {n : ℕ} (a b : Finset (Label n)) : Finset (Label n) := flip a b

def standardUnion {n : ℕ} (J : Finset (Finset (Label n))) : Finset (Label n) := J.biUnion id

def filterCell (B : Finset (Fin 3→ℕ)) (i : Fin 3) (j : ℕ) :=
  B.filter (fun t=>t i=j)

def boundCell (n j : ℕ) : ℕ := if j<n then 1 else 2

def standardBound (B : Finset (Fin 3→ℕ)) (n : ℕ) : Prop :=
  ∀ i j, (filterCell B i j).card≤boundCell n j

lemma ite_instances {A : Type*} {p q : Prop} (d : Decidable p) (e : Decidable q)
    (eq : p↔q) (x y : A) : @ite A p d x y=@ite A q e x y := by
  classical
  by_cases h : p
  · rw [if_pos h,if_pos (eq.mp h)]
  · rw [if_neg h,if_neg (fun g=>h (eq.mpr g))]

end EntryBridge

section Sizes
open scoped BigOperators
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def BankBalanced (C : Finset (Fin 3 × Q)) : Prop := ∀ i : Fin 3, bankCount C i = bankCount C 0

lemma bank_union_size {C D : Finset (Fin 3 × Q)} (sep : Disjoint C D) (i : Fin 3) :
    bankCount (C∪D) i=bankCount C i+bankCount D i := by
  unfold bankCount
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter sep

lemma peak_ge (D : Finset (Fin 3 × Q)) (i : Fin 3) : bankCount D i≤peak D := by
  fin_cases i
  · exact Nat.le_max_left _ _
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

lemma switch_sizes {C D : Finset (Fin 3 × Q)} (hc : BankBalanced C)
    (hd : BankBalanced (flip C D)) (ne : D.Nonempty) :
    let K := max (peak D) (D.card-2)
    ∃ (r s : ℕ) (m : Fin 3 → ℕ), r+s=K ∧
      (∀ i, r=bankCount (D∩C) i+m i ∧ s=bankCount (D\C) i+m i) ∧
      K-1 ≤ ∑ i, m i ∧ 0<K := by
  classical
  let K := max (peak D) (D.card-2)
  let b := bankCount D
  let p := bankCount (D∩C)
  let q := bankCount (D\C)
  let a := bankCount (C\D)
  have decomp (i : Fin 3) : b i=p i+q i := by
    have e : D = (D∩C) ∪ (D\C) := by ext x; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
    change bankCount D i=_
    nth_rw 1 [e]
    exact bank_union_size (Finset.disjoint_left.mpr (by simp [Finset.mem_sdiff]; tauto)) i
  have original (i : Fin 3) : bankCount C i=a i+p i := by
    have e : C = (C\D) ∪ (D∩C) := by ext x; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
    nth_rw 1 [e]
    exact bank_union_size (Finset.disjoint_left.mpr (by simp [Finset.mem_sdiff]; tauto)) i
  have switched (i : Fin 3) : bankCount (flip C D) i=a i+q i := by
    exact bank_union_size (Finset.disjoint_left.mpr (by simp [Finset.mem_sdiff]; tauto)) i
  have signed (i : Fin 3) : p i + q 0 = q i + p 0 := by
    have h := hc i
    have g := hd i
    rw [original,original] at h
    rw [switched,switched] at g
    omega
  have sum := bank_sum D
  change (∑ i : Fin 3, b i)=D.card at sum
  simp only [Fin.sum_univ_three] at sum
  have parity (i : Fin 3) : b i % 2 = b 0 % 2 := by
    have row := decomp i
    have ref := decomp 0
    have eq := signed i
    omega
  have peakParity : peak D % 2 = b 0 % 2 := by
    have a := parity 1
    have c := parity 2
    change max (b 0) (max (b 1) (b 2)) % 2 = b 0 % 2
    omega
  have sizeParity : (D.card-2) % 2 = b 0 % 2 := by
    have a := parity 1
    have z := parity 2
    by_cases large : 2≤D.card
    · omega
    · have small : D.card=1 := by have := Finset.card_pos.mpr ne; omega
      rw [small] at sum ⊢
      have vals : b 0=0 ∨ b 0=1 := by omega
      rcases vals with h | h
      · omega
      · omega
  have kParity : K % 2 = b 0 % 2 := by
    change max (peak D) (D.card-2) % 2 = b 0 % 2
    omega
  have cap (i : Fin 3) : b i≤K := (peak_ge D i).trans (Nat.le_max_left _ _)
  let m : Fin 3 → ℕ := fun i => (K-b i)/2
  have each (i : Fin 3) : K=b i+2*m i := by
    have p := parity i
    have le := cap i
    dsimp [m]
    omega
  have adjust (i : Fin 3) : p 0+m 0=p i+m i ∧ q 0+m 0=q i+m i := by
    have e0 := each 0
    have e1 := each i
    have d0 := decomp 0
    have di := decomp i
    have eq := signed i
    omega
  refine ⟨p 0+m 0,q 0+m 0,m,?_,adjust,?_,?_⟩
  · have eq := each 0
    have de := decomp 0
    omega
  · have x := each 0
    have y := each 1
    have z := each 2
    have l : D.card-2≤K := Nat.le_max_right _ _
    simp only [Fin.sum_univ_three]
    omega
  · have d0 := cap 0
    have d1 := cap 1
    have d2 := cap 2
    have n := Finset.card_pos.mpr ne
    omega

end Sizes

section Fixed

def rowOffset (b : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  if i=0 then 0 else if i=1 then b 0 else b 0+b 1

lemma row_intervals {b : Fin 3 → ℕ} {i j : Fin 3} (hi : i<j) :
    rowOffset b i+b i≤rowOffset b j := by
  fin_cases i <;> fin_cases j <;> simp_all [rowOffset,Fin.lt_def] <;> omega

lemma row_end (b : Fin 3 → ℕ) (i : Fin 3) :
    rowOffset b i+b i≤b 0+b 1+b 2 := by
  fin_cases i <;> simp_all [rowOffset] <;> omega

lemma wrap_once {a p : ℕ} (hi : a<2*p) : a%p = if a<p then a else a-p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : p≤a), Nat.mod_eq_of_lt (by omega : a-p<p)]

lemma fixed_arrangement {Q : Type*} [Fintype Q] [DecidableEq Q] (T : Finset (Fin 3 × Q)) :
    let p := max (peak T) ((T.card+1)/2)
    ∃ f : T→Fin p,
      (∀ x y, x.val.1=y.val.1 → f x=f y → x=y) ∧
      ∀ v : Fin p, ∃ i : Fin 3, ∀ x : T, x.val.1=i → f x≠v := by
  classical
  let b := bankCount T
  let p := max (peak T) ((T.card+1)/2)
  let colors (i : Fin 3) := T.filter (fun t=>t.1=i)
  let enum (i : Fin 3) : colors i ≃ Fin (b i) :=
    (Fintype.equivFin (colors i)).trans (finCongr (Fintype.card_coe (colors i)))
  let xColor (x : T) : colors x.val.1 :=
    ⟨x.val,Finset.mem_filter.mpr ⟨x.property,rfl⟩⟩
  let position (x : T) : ℕ := rowOffset b x.val.1+(enum _ (xColor x)).val
  have bounded (i : Fin 3) : b i≤p := (peak_ge T i).trans (Nat.le_max_left _ _)
  have sum : b 0 + b 1 + b 2=T.card := by simpa only [Fin.sum_univ_three,add_assoc] using bank_sum T
  have two : T.card ≤ 2*p := by
    have : (T.card+1)/2≤p := Nat.le_max_right _ _
    omega
  have atLess (x : T) : position x<2*p := by
    have own := (enum _ (xColor x)).isLt
    have global := row_end b x.val.1
    dsimp [position]
    omega
  let f (x : T) : Fin p := ⟨position x%p,Nat.mod_lt _ (by have := atLess x; omega)⟩
  have sameWrap (x y : T) (eq : f x=f y) :
      position x=position y ∨ position x=position y+p ∨ position y=position x+p := by
    have h := congrArg Fin.val eq
    change position x%p=position y%p at h
    rw [wrap_once (atLess x),wrap_once (atLess y)] at h
    split_ifs at h <;> omega
  have ordered {x y : T} (e : x.val.1<y.val.1) : position x<position y := by
    have outer := row_intervals (b:=b) e
    have one := (enum _ (xColor x)).isLt
    dsimp [position]
    omega
  refine ⟨f,?_,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ eq same
    let a : T := ⟨x,hx⟩
    let z : T := ⟨y,hy⟩
    have l := (enum _ (xColor a)).isLt
    have r := (enum _ (xColor z)).isLt
    have cap := bounded a.val.1
    have eq' : a.val.1=z.val.1 := eq
    have v := sameWrap a z same
    have en : ∀ (i j : Fin 3) (h : i=j) (x : colors i) (y : colors j),
      (enum i x).val=(enum j y).val → x.val=y.val := by
      rintro i j rfl s t h
      exact congrArg Subtype.val ((enum i).injective (Fin.ext h))
    refine Subtype.ext (en a.val.1 z.val.1 eq' (xColor a) (xColor z) ?_)
    have limit : (enum _ (xColor z)).val < b a.val.1 := (congrArg b eq').symm ▸ r
    dsimp only [position] at v
    rw [← congrArg (rowOffset b) eq'] at v
    omega
  · intro v
    by_contra! all
    obtain ⟨a,a0,fa⟩ := all 0
    obtain ⟨b,b1,fb⟩ := all 1
    obtain ⟨c,c2,fc⟩ := all 2
    have first : position a<position b := ordered (a0.symm ▸ b1.symm ▸ (by decide : (0 : Fin 3)<1))
    have second : position b<position c := ordered (b1.symm ▸ c2.symm ▸ (by decide : (1 : Fin 3)<2))
    have ab := sameWrap a b (fa.trans fb.symm)
    have bc := sameWrap b c (fb.trans fc.symm)
    have limit := atLess c
    omega

end Fixed

section Colored
open scoped BigOperators

def Matching (L R : Finset V) (D : Finset (V × V)) : Prop :=
  D ⊆ L ×ˢ R ∧ Set.InjOn Prod.fst (↑D : Set (V × V)) ∧ Set.InjOn Prod.snd (↑D : Set (V × V))

def colorEdges (E : Fin 3 → Finset (V × V)) : Finset (V × V) := Finset.univ.biUnion E

def ColorConnected (L R : Finset V) (E : Fin 3 → Finset (V × V)) : Prop :=
  ∀ x∈L∪R,∀ y∈L∪R,Linked (colorEdges E) x y

lemma linked_mono {F G : Finset (V × V)} (sub : F⊆G) {a b : V} (rel : Linked F a b) : Linked G a b :=
  ReflTransGen.mono (r := fun v w=> (v,w)∈F ∨ (w,v)∈F)
    (p := fun v w=> (v,w)∈G ∨ (w,v)∈G)
    (fun _ _ h => h.imp (fun h => sub h) (fun h => sub h)) a b rel

lemma matching_mono {L L' R R' : Finset V} {D : Finset (V × V)}
    (h : Matching L R D) (l : L⊆L') (r : R⊆R') : Matching L' R' D :=
  ⟨fun p hp => let y := Finset.mem_product.mp (h.1 hp); Finset.mem_product.mpr ⟨l y.1,r y.2⟩,h.2⟩

lemma add_matching_edge {L R : Finset V} {D : Finset (V × V)} {a b : V}
    (aL : a∈L) (bR : b∈R) (u : a∉D.image Prod.fst) (v : b∉D.image Prod.snd)
    (matchD : Matching L R D) : Matching L R (insert (a,b) D) := by
  classical
  have injSide (f : V × V → V) (old : Set.InjOn f (↑D : Set (V × V)))
      (fresh : f (a,b) ∉ D.image f) : Set.InjOn f (↑(insert (a,b) D) : Set (V × V)) := by
    intro x hx y hy id
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · exact (fresh (Finset.mem_image.mpr ⟨y,hy,id.symm⟩)).elim
    · exact (fresh (Finset.mem_image.mpr ⟨x,hx,id⟩)).elim
    · exact old hx hy id
  refine ⟨?_,injSide Prod.fst matchD.2.1 u,injSide Prod.snd matchD.2.2 v⟩
  intro e he
  exact (Finset.mem_insert.mp he).elim (fun eq => eq.symm ▸ Finset.mem_product.mpr ⟨aL,bR⟩) (fun h => matchD.1 h)

lemma connected_swap {L R : Finset V} {D : Fin 3 → Finset (V × V)} (h : ColorConnected L R D) :
    ColorConnected R L (fun i => (D i).image Prod.swap) := by
  intro x hx y hy
  have rel := h x (by simpa [Finset.union_comm] using hx) y (by simpa [Finset.union_comm] using hy)
  refine ReflTransGen.mono (r:=fun a b=>(a,b)∈colorEdges D ∨ (b,a)∈colorEdges D)
    (p:=fun a b=>(a,b)∈colorEdges (fun i => (D i).image Prod.swap) ∨
      (b,a)∈colorEdges (fun i => (D i).image Prod.swap)) ?_ x y rel
  intro a b h
  have flip (a b : V) (ab : (a,b)∈colorEdges D) : (b,a)∈colorEdges (fun i => (D i).image Prod.swap) := by
    obtain ⟨i,hi,edge⟩ := Finset.mem_biUnion.mp ab
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨(a,b),edge,rfl⟩⟩
  exact h.elim (fun e=>Or.inr (flip a b e)) (fun e=>Or.inl (flip b a e))

lemma matching_swap {L R : Finset V} {D : Finset (V × V)} (h : Matching L R D) :
    Matching R L (D.image Prod.swap) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr (Finset.mem_product.mp (h.1 xy)).symm
  · intro a ha b hb eq
    obtain ⟨x,xD,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,yD,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg Prod.swap (h.2.2 xD yD eq)
  · intro a ha b hb eq
    obtain ⟨x,xD,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,yD,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg Prod.swap (h.2.1 xD yD eq)

lemma sum_set_one {M : Fin 3 → ℕ} (j : Fin 3) (pos : 0<M j) :
    (∑ i : Fin 3, if i=j then M i-1 else M i) + 1 = ∑ i : Fin 3, M i := by
  classical
  have t := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) M (Finset.mem_univ j)
  have u := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
    (fun i => if i=j then M i-1 else M i) (Finset.mem_univ j)
  have e : (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, if i=j then M i-1 else M i) =
      ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, M i := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [(Finset.mem_erase.mp hk).1]
  rw [e,if_pos rfl] at u
  omega

lemma pick_tree_color {l r : ℕ} {M : Fin 3 → ℕ} (rpos : 0<r) (ord : r≤l) (atLeastTwo : 2≤l+r)
    (limit : ∀ i, M i ≤ min l r) (tree : ∑ i, M i = l+r-1) :
    ∃ j : Fin 3, 0<M j ∧ ∀ i, (if i=j then M i-1 else M i) ≤ min (l-1) r := by
  classical
  have some : ∃ j : Fin 3, 0<M j := by
    by_contra h
    push Not at h
    have zero : ∀ j, M j=0 := by intro j; have := h j; omega
    simp [zero] at tree
    omega
  have maxR : ∀ i, M i≤r := fun i => (limit i).trans (min_le_right _ _)
  by_cases equal : l=r
  · subst l
    by_cases cap : ∃ j, M j=r
    · obtain ⟨j,eq⟩ := cap
      refine ⟨j,by omega,?_⟩
      intro i
      by_cases same : i=j
      · subst i
        simp [eq]
      · have low : M i+M j≤∑ k : Fin 3, M k := by
          have sub := Finset.sum_le_sum_of_subset (s:={i,j}) (t:=Finset.univ) (f:=M) (Finset.subset_univ _)
          simpa [same] using sub
        have mi := maxR i
        simp [same]
        omega
    · obtain ⟨j,pos⟩ := some
      refine ⟨j,pos,?_⟩
      intro i
      have mi := maxR i
      have ne : M i≠r := fun h => cap ⟨i,h⟩
      by_cases h : i=j
      · subst i; simp; omega
      · simp [h]; omega
  · obtain ⟨j,pos⟩ := some
    refine ⟨j,pos,?_⟩
    intro i
    have mi := maxR i
    by_cases h : i=j
    · subst i; simp; omega
    · simp [h]; omega

lemma connected_tree_matchings (L R : Finset V) (disj : Disjoint L R) (positive : 0<L.card+R.card)
    (M : Fin 3 → ℕ) (limit : ∀ i, M i≤min L.card R.card)
    (tree : ∑ i, M i = L.card+R.card-1) :
    ∃ D : Fin 3 → Finset (V × V), (∀ i, Matching L R (D i) ∧ (D i).card=M i) ∧ ColorConnected L R D := by
  classical
  generalize budget : L.card+R.card=N
  induction N using Nat.strong_induction_on generalizing L R M with
  | ind N ih =>
    by_cases one : N=1
    · have eq (i) : M i=0 := by
        have h := Finset.single_le_sum (fun k _ => Nat.zero_le (M k)) (Finset.mem_univ i)
        omega
      refine ⟨fun _=>∅,fun i=>⟨by simp [Matching,Set.InjOn],by simp [eq]⟩,?_⟩
      have card : (L∪R).card=1 := by rw [Finset.card_union_of_disjoint disj,budget,one]
      intro a ha b hb
      have eq := (Finset.card_le_one.mp card.le) _ ha _ hb
      subst b
      exact ReflTransGen.refl
    have sorted (L R : Finset V) (disj : Disjoint L R) (positive : 0<L.card+R.card)
        (M : Fin 3 → ℕ) (limit : ∀ i, M i≤min L.card R.card)
        (tree : ∑ i, M i=L.card+R.card-1) (budget : L.card+R.card=N) (ord : R.card≤L.card) :
        ∃ D : Fin 3 → Finset (V × V), (∀ i, Matching L R (D i) ∧ (D i).card=M i) ∧ ColorConnected L R D := by
      have rpos : 0<R.card := by
        by_contra! h
        have zero : ∀ i, M i=0 := by intro i; have := limit i; omega
        simp [zero] at tree
        omega
      obtain ⟨c,pos,caps⟩ := pick_tree_color rpos ord (by omega) limit tree
      obtain ⟨a,aL⟩ := Finset.card_pos.mp (show 0<L.card by omega)
      let L' := L.erase a
      have Lsub : L'⊆L := Finset.erase_subset _ _
      have cc : L'.card=L.card-1 := Finset.card_erase_of_mem aL
      let M' (i : Fin 3) := if i=c then M i-1 else M i
      have sum' := sum_set_one c pos
      have tree' : ∑ i, M' i=L'.card+R.card-1 := by
        change (∑ i, M' i)+1=∑ i, M i at sum'
        omega
      obtain ⟨D,ok,conn⟩ := ih (L'.card+R.card) (by omega) L' R
        (disj.mono Lsub (fun _ h=>h)) (by omega) M'
        (fun i=>by rw [cc]; exact caps i) tree' rfl
      have freshR : ¬ R⊆(D c).image Prod.snd := by
        intro bad
        have w := (Finset.card_le_card bad).trans (Finset.card_image_le)
        have size := (ok c).2
        have mi := (limit c).trans (min_le_right _ _)
        simp [M'] at size
        omega
      obtain ⟨b,bR,freshR⟩ := Finset.not_subset.mp freshR
      have freshL : a∉(D c).image Prod.fst := by
        intro h
        obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
        have al := (Finset.mem_product.mp ((ok c).1.1 hx)).1
        exact (Finset.mem_erase.mp al).1 e
      let D' (i : Fin 3) := if i=c then insert (a,b) (D i) else D i
      refine ⟨D',?_,?_⟩
      · intro i
        by_cases eq : i=c
        · subst i
          simp only [D',if_pos rfl]
          have matched := matching_mono (ok c).1 Lsub (fun _ h=>h)
          have absent : (a,b)∉D c := fun h => freshL (Finset.mem_image.mpr ⟨(a,b),h,rfl⟩)
          refine ⟨add_matching_edge aL bR freshL freshR matched,?_⟩
          rw [Finset.card_insert_of_notMem absent,(ok c).2]
          simp [M']
          omega
        · simp only [D',if_neg eq]
          exact ⟨matching_mono (ok i).1 Lsub (fun _ h=>h),by simpa [M',eq] using (ok i).2⟩
      have subEdges : colorEdges D ⊆ colorEdges D' := by
        intro edge h
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by
          by_cases eq : i=c
          · simp only [D',if_pos eq]
            exact Finset.mem_insert_of_mem hi
          · simpa only [D',if_neg eq] using hi⟩
      have out : (a,b)∈colorEdges D' := Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,by simp [D']⟩
      have via (x : V) (hx : x∈L∪R) : Linked (colorEdges D') x b := by
        by_cases same : x=a
        · subst x
          exact ReflTransGen.single (Or.inl out)
        · have old : x∈L'∪R := by
            rcases Finset.mem_union.mp hx with left | right
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same,left⟩)
            · exact Finset.mem_union_right _ right
          exact linked_mono subEdges (conn x old b (Finset.mem_union_right _ bR))
      intro x hx y hy
      exact (via x hx).trans (linked_symm (via y hy))
    by_cases ord : R.card≤L.card
    · exact sorted L R disj positive M limit tree budget ord
    · obtain ⟨D,okay,conn⟩ := sorted R L disj.symm (by omega) M
        (by simpa [min_comm] using limit) (by simpa [Nat.add_comm] using tree) (by omega) (by omega)
      refine ⟨fun i=>(D i).image Prod.swap,fun i=>⟨matching_swap (okay i).1,?_⟩,connected_swap conn⟩
      change ((D i).image Prod.swap).card=M i
      rw [Finset.card_image_of_injective _ (show Function.Injective (Prod.swap : V×V→V×V) from
        fun x y e => by simpa using congrArg Prod.swap e)]
      exact (okay i).2

end Colored

section ExtendColor
open scoped BigOperators

lemma extend_matching {L R : Finset V} {D : Finset (V × V)} (good : Matching L R D) {k : ℕ}
    (start : D.card≤k) (cap : k≤min L.card R.card) :
    ∃ E, D⊆E ∧ Matching L R E ∧ E.card=k := by
  classical
  generalize hk : k-D.card=s
  induction s using Nat.strong_induction_on generalizing D with
  | ind s ih =>
    by_cases done : D.card=k
    · exact ⟨D,Finset.Subset.refl _,good,done⟩
    have left : ¬ L⊆D.image Prod.fst := by
      intro all
      have count := (Finset.card_le_card all).trans Finset.card_image_le
      have bound := cap.trans (min_le_left _ _)
      omega
    have right : ¬ R⊆D.image Prod.snd := by
      intro all
      have count := (Finset.card_le_card all).trans Finset.card_image_le
      have bound := cap.trans (min_le_right _ _)
      omega
    obtain ⟨a,ha,na⟩ := Finset.not_subset.mp left
    obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp right
    let M := insert (a,b) D
    have absent : (a,b)∉D := fun e => na (Finset.mem_image.mpr ⟨(a,b),e,rfl⟩)
    have count : M.card=D.card+1 := Finset.card_insert_of_notMem absent
    have legal : Matching L R M := add_matching_edge ha hb na nb good
    have bound : M.card≤k := by omega
    obtain ⟨E,sub,new,count'⟩ := ih (k-M.card) (by omega) legal bound rfl
    exact ⟨E,(Finset.subset_insert _ _).trans sub,new,count'⟩

lemma choose_color_counts (M : Fin 3 → ℕ) (k : ℕ) (cap : k≤∑ i, M i) :
    ∃ N : Fin 3 → ℕ, (∀ i, N i≤M i) ∧ ∑ i, N i=k := by
  classical
  induction k with
  | zero => exact ⟨fun _=>0,fun _=>Nat.zero_le _,by simp⟩
  | succ k ih =>
    obtain ⟨N,sub,eq⟩ := ih (by omega)
    have more : ∃ i, N i<M i := by
      by_contra no
      push Not at no
      have equal : M=N := funext (fun i=>le_antisymm (no i) (sub i))
      rw [equal,eq] at cap
      omega
    obtain ⟨j,jp⟩ := more
    let G (i : Fin 3) := if i=j then N i+1 else N i
    refine ⟨G,fun i=>?_ ,?_⟩
    · by_cases e : i=j
      · subst i; simpa [G] using jp
      · simpa [G,e] using sub i
    · have a := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) N (Finset.mem_univ j)
      have b := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) G (Finset.mem_univ j)
      have tail : (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j,G i) =
          ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j,N i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [G,(Finset.mem_erase.mp hi).1]
      rw [tail,show G j=N j+1 by simp [G]] at b
      omega

lemma connected_color_matchings (L R : Finset V) (disj : Disjoint L R) (nonempty : 0<L.card+R.card)
    (M : Fin 3 → ℕ) (cap : ∀ j, M j≤min L.card R.card) (count : L.card+R.card-1≤∑ i, M i) :
    ∃ D : Fin 3 → Finset (V × V), (∀ i, Matching L R (D i) ∧ (D i).card=M i) ∧ ColorConnected L R D := by
  classical
  obtain ⟨N,small,exactTree⟩ := choose_color_counts M _ count
  obtain ⟨T,good,conn⟩ := connected_tree_matchings L R disj nonempty N
    (fun i=>(small i).trans (cap i)) exactTree
  have grow (i : Fin 3) := extend_matching (good i).1 (by rw [(good i).2]; exact small i) (cap i)
  choose D sub matching eq using grow
  refine ⟨D,fun i=>⟨matching i,eq i⟩,?_⟩
  have inc : colorEdges T⊆colorEdges D := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,hi,sub i he⟩
  intro a ha b hb
  exact linked_mono inc (conn a ha b hb)

end ExtendColor

section Raw
open scoped BigOperators

structure RawSlots (n : ℕ) (V : Type*) [DecidableEq V] where
  slot : V → Fin 3 → Sum (Fin n) (Finset V)
  visUnique : ∀ i j a b, slot a i=Sum.inl j → slot b i=Sum.inl j → a=b
  auxSelf : ∀ i a S, slot a i=Sum.inr S → a∈S
  auxAgree : ∀ i a S b, slot a i=Sum.inr S → b∈S → slot b i=Sum.inr S
  auxSmall : ∀ i a S, slot a i=Sum.inr S → S.card≤2

variable {n : ℕ}

def rawAux (R : RawSlots n V) (i : Fin 3) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun S=>∃ a, R.slot a i=Sum.inr S)

lemma rawAux_spec {R : RawSlots n V} {i : Fin 3} {S : Finset V} :
    S∈rawAux R i ↔ ∃ a, R.slot a i=Sum.inr S := by
  classical
  simp [rawAux]

lemma raw_aux_fiber {R : RawSlots n V} {i : Fin 3} {S : Finset V} (h : S∈rawAux R i) :
    Finset.univ.filter (fun a=>R.slot a i=Sum.inr S)=S := by
  classical
  obtain ⟨a,ha⟩ := rawAux_spec.mp h
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨R.auxSelf i v S,R.auxAgree i a S v ha⟩

def rawRead (R : RawSlots n V) (A : Finset V) : Finset (Label n) :=
  Finset.univ.filter (fun p=>∃ a∈A, R.slot a p.1=Sum.inl p.2)

lemma rawRead_spec {R : RawSlots n V} {A : Finset V} {p : Label n} :
    p∈rawRead R A ↔ ∃ a∈A, R.slot a p.1=Sum.inl p.2 := by
  simp only [rawRead,Finset.mem_filter,Finset.mem_univ,true_and]

def RawFit (R : RawSlots n V) (A : Finset V) : Prop :=
  ∀ i : Fin 3, ∀ S∈rawAux R i, (A∩S).card=1

lemma raw_balance {R : RawSlots n V} {A : Finset V} (fit : RawFit R A) (i : Fin 3) :
    (rawAux R i).card+bankCount (rawRead R A) i=A.card := by
  classical
  let all : Finset (Sum (Fin n) (Finset V)) := (Finset.univ : Finset (Fin n)).disjSum (rawAux R i)
  have inAll (a : V) (_ : a∈A) : R.slot a i∈all := by
    cases e : R.slot a i with
    | inl j => simp [all,e]
    | inr S => simpa [all,e] using rawAux_spec.mpr ⟨a,e⟩
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun a=>R.slot a i) inAll]
  change _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).disjSum (rawAux R i), (A.filter (fun a=>R.slot a i=s)).card
  rw [Finset.sum_disjSum,bank_card]
  have one (j : Fin n) : (A.filter (fun a=>R.slot a i=Sum.inl j)).card =
      if (i,j)∈rawRead R A then 1 else 0 := by
    have le : (A.filter (fun a=>R.slot a i=Sum.inl j)).card≤1 :=
      Finset.card_le_one.mpr (fun a ha b hb => R.visUnique i j a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    have occurs : (A.filter (fun a=>R.slot a i=Sum.inl j)).Nonempty ↔ (i,j)∈rawRead R A := by
      simp [Finset.Nonempty,rawRead,Finset.mem_filter]
    split_ifs with h
    · have := Finset.card_pos.mpr (occurs.mpr h)
      omega
    · have := Finset.not_nonempty_iff_eq_empty.mp (fun a=>h (occurs.mp a))
      simp [this]
  have aux (s : Finset V) (hs : s∈rawAux R i) :
      (A.filter (fun a=>R.slot a i=Sum.inr s)).card=1 := by
    have e : A.filter (fun a=>R.slot a i=Sum.inr s)=A∩s := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_inter]
      exact and_congr_right (fun _ => ⟨R.auxSelf i a s,fun h=>by
        obtain ⟨v,hv⟩ := rawAux_spec.mp hs
        exact R.auxAgree i v s a hv h⟩)
    exact e ▸ fit i s hs
  rw [Finset.sum_congr rfl (fun j _=>one j),Finset.sum_congr rfl aux,Finset.sum_boole]
  simp [Nat.add_comm]

end Raw

section Assign

structure MatchingRow (n : ℕ) (V : Type*) [DecidableEq V]
    (L R : Finset V) (D : Finset (V × V)) (P N : Finset (Fin n)) where
  slot : V → Sum (Fin n) (Finset V)
  unique : ∀ j a b, slot a=Sum.inl j → slot b=Sum.inl j → a=b
  aux : ∀ a S, slot a=Sum.inr S ↔ ∃ e∈D, S={e.1,e.2} ∧ a∈S
  leftView : ∀ j, (∃ a∈L, slot a=Sum.inl j) ↔ j∈P
  rightView : ∀ j, (∃ a∈R, slot a=Sum.inl j) ↔ j∈N

lemma matching_rows {n : ℕ} {L R : Finset V} {D : Finset (V × V)} {P N : Finset (Fin n)}
    (cover : L∪R=Finset.univ) (sep : Disjoint L R) (matchD : Matching L R D)
    (sepPort : Disjoint P N) (sl : L.card=P.card+D.card) (sr : R.card=N.card+D.card) :
    Nonempty (MatchingRow n V L R D P N) := by
  classical
  let U := L \ D.image Prod.fst
  let W := R \ D.image Prod.snd
  have leftSub : D.image Prod.fst⊆L := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (matchD.1 he)).1
  have rightSub : D.image Prod.snd⊆R := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (matchD.1 he)).2
  have cardU : U.card=P.card := by
    rw [Finset.card_sdiff_of_subset leftSub,Finset.card_image_of_injOn matchD.2.1,sl]
    omega
  have cardW : W.card=N.card := by
    rw [Finset.card_sdiff_of_subset rightSub,Finset.card_image_of_injOn matchD.2.2,sr]
    omega
  let left := Finset.equivOfCardEq cardU
  let right := Finset.equivOfCardEq cardW
  let Touch (e : V × V) (a : V) : Prop := e.1=a ∨ e.2=a
  have touchSpec (e : V × V) (a : V) : a∈({e.1,e.2} : Finset V) ↔ Touch e a := by
    simp [Touch,eq_comm]
  have uniqueTouch {a : V} {e f : V × V} (he : e∈D) (hf : f∈D) (u : Touch e a) (v : Touch f a) : e=f := by
    obtain ⟨el,er⟩ := Finset.mem_product.mp (matchD.1 he)
    obtain ⟨fl,fr⟩ := Finset.mem_product.mp (matchD.1 hf)
    rcases u with h | h <;> rcases v with j | j
    · exact matchD.2.1 he hf (h.trans j.symm)
    · exact (Finset.disjoint_left.mp sep (h ▸ el) (j ▸ fr)).elim
    · exact (Finset.disjoint_left.mp sep (j ▸ fl) (h ▸ er)).elim
    · exact matchD.2.2 he hf (h.trans j.symm)
  have lMem (a : V) (al : a∈L) (no : ¬ ∃ e∈D, Touch e a) : a∈U := by
    refine Finset.mem_sdiff.mpr ⟨al,?_⟩
    rintro h
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
    exact no ⟨e,he,Or.inl eq⟩
  have rMem (a : V) (al : a∉L) (no : ¬ ∃ e∈D, Touch e a) : a∈W := by
    have both : a∈L∪R := cover.symm ▸ Finset.mem_univ _
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp both).resolve_left al,?_⟩
    rintro h
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
    exact no ⟨e,he,Or.inr eq⟩
  let slot (a : V) : Sum (Fin n) (Finset V) :=
    if h : ∃ e∈D, Touch e a then Sum.inr {h.choose.1,h.choose.2}
    else if ha : a∈L then Sum.inl (left ⟨a,lMem a ha h⟩).val
    else Sum.inl (right ⟨a,rMem a ha h⟩).val
  have aux (a : V) (S : Finset V) :
      slot a=Sum.inr S ↔ ∃ e∈D, S={e.1,e.2} ∧ a∈S := by
    change (dite _ _ _) = _ ↔ _
    split_ifs with h
    · constructor
      · intro eq
        have e := (Sum.inr.inj eq).symm
        exact ⟨h.choose,h.choose_spec.1,e,e.symm ▸ (touchSpec _ _).mpr h.choose_spec.2⟩
      · rintro ⟨e,he,eq,mem⟩
        have touch := (touchSpec e a).mp (eq ▸ mem)
        have choose := uniqueTouch h.choose_spec.1 he h.choose_spec.2 touch
        simpa [choose,eq]
    all_goals
      constructor
      · simp
      · rintro ⟨e,he,eq,mem⟩
        exact (h ⟨e,he,(touchSpec e a).mp (eq ▸ mem)⟩).elim
  have visible (a : V) (j : Fin n) : slot a=Sum.inl j ↔
      (∃ ha : a∈U, (left ⟨a,ha⟩).val=j) ∨ (∃ ha : a∈W, (right ⟨a,ha⟩).val=j) := by
    have cleanL : a∈U → ¬∃ e∈D, Touch e a := by
      intro ha
      obtain ⟨inL,free⟩ := Finset.mem_sdiff.mp ha
      rintro ⟨e,he,t⟩
      rcases t with eq | eq
      · exact free (Finset.mem_image.mpr ⟨e,he,eq⟩)
      · exact Finset.disjoint_left.mp sep inL (eq ▸ (Finset.mem_product.mp (matchD.1 he)).2)
    have cleanR : a∈W → ¬∃ e∈D, Touch e a := by
      intro ha
      obtain ⟨inR,free⟩ := Finset.mem_sdiff.mp ha
      rintro ⟨e,he,t⟩
      rcases t with eq | eq
      · exact Finset.disjoint_left.mp sep (eq ▸ (Finset.mem_product.mp (matchD.1 he)).1) inR
      · exact free (Finset.mem_image.mpr ⟨e,he,eq⟩)
    constructor
    · intro h
      by_cases e : ∃ e∈D, Touch e a
      · unfold slot at h
        rw [dif_pos e] at h
        cases h
      · unfold slot at h
        by_cases aL : a∈L
        · rw [dif_neg e,dif_pos aL] at h
          exact Or.inl ⟨_,Sum.inl.inj h⟩
        · rw [dif_neg e,dif_neg aL] at h
          exact Or.inr ⟨_,Sum.inl.inj h⟩
    · rintro (⟨ha,e⟩ | ⟨ha,e⟩)
      · unfold slot
        rw [dif_neg (cleanL ha),dif_pos (Finset.mem_sdiff.mp ha).1, e]
      · have no : a∉L := fun l => Finset.disjoint_left.mp sep l (Finset.mem_sdiff.mp ha).1
        unfold slot
        rw [dif_neg (cleanR ha),dif_neg no,e]
  refine ⟨⟨slot,?_,aux,?_,?_⟩⟩
  · intro j a b ha hb
    rcases (visible a j).mp ha with ⟨aU,eqA⟩ | ⟨aW,eqA⟩ <;>
      rcases (visible b j).mp hb with ⟨bU,eqB⟩ | ⟨bW,eqB⟩
    · exact congrArg Subtype.val (left.injective (Subtype.ext (eqA.trans eqB.symm)))
    · exact (Finset.disjoint_left.mp sepPort (eqA ▸ (left ⟨a,aU⟩).property) (eqB ▸ (right ⟨b,bW⟩).property)).elim
    · exact (Finset.disjoint_left.mp sepPort (eqB ▸ (left ⟨b,bU⟩).property) (eqA ▸ (right ⟨a,aW⟩).property)).elim
    · exact congrArg Subtype.val (right.injective (Subtype.ext (eqA.trans eqB.symm)))
  · intro j
    constructor
    · rintro ⟨a,al,ha⟩
      rcases (visible a j).mp ha with ⟨aU,eq⟩ | ⟨aW,eq⟩
      · exact eq ▸ (left ⟨a,aU⟩).property
      · exact (Finset.disjoint_left.mp sep al (Finset.mem_sdiff.mp aW).1).elim
    · intro jP
      let a := left.symm ⟨j,jP⟩
      have e : (left a).val=j := congrArg Subtype.val (left.apply_symm_apply _)
      exact ⟨a.val,(Finset.mem_sdiff.mp a.property).1,(visible a.val j).mpr (Or.inl ⟨a.property,e⟩)⟩
  · intro j
    constructor
    · rintro ⟨a,ar,ha⟩
      rcases (visible a j).mp ha with ⟨aU,eq⟩ | ⟨aW,eq⟩
      · exact (Finset.disjoint_left.mp sep (Finset.mem_sdiff.mp aU).1 ar).elim
      · exact eq ▸ (right ⟨a,aW⟩).property
    · intro jN
      let a := right.symm ⟨j,jN⟩
      have e : (right a).val=j := congrArg Subtype.val (right.apply_symm_apply _)
      exact ⟨a.val,(Finset.mem_sdiff.mp a.property).1,(visible a.val j).mpr (Or.inr ⟨a.property,e⟩)⟩

end Assign

section SwLayout

lemma color_fit {L R : Finset V} {D : Fin 3 → Finset (V × V)}
    (cover : L∪R=Finset.univ) (sep : Disjoint L R) (nonempty : (L∪R).Nonempty)
    (good : ∀ i, Matching L R (D i)) (conn : ColorConnected L R D) (A : Finset V) :
    (∀ i, ∀ e∈D i, (A∩{e.1,e.2}).card=1) ↔ A=L ∨ A=R := by
  classical
  have ne (i : Fin 3) (e : V × V) (he : e∈D i) : e.1≠e.2 := by
    obtain ⟨l,r⟩ := Finset.mem_product.mp ((good i).1 he)
    exact fun a=>Finset.disjoint_left.mp sep l (a.symm ▸ r)
  have base : Wires ∅ (colorEdges D) L := by
    refine ⟨Finset.empty_subset _,?_⟩
    intro a b h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l,r⟩ := Finset.mem_product.mp ((good i).1 hi)
    exact ⟨fun _ bl=>Finset.disjoint_left.mp sep bl r,fun _=>l⟩
  have both (x : V) : x∈L∪R := cover.symm ▸ Finset.mem_univ _
  have eqOne : flip L Finset.univ=R := by
    ext x
    simp only [mem_flip,Finset.mem_univ,not_true_eq_false,iff_false]
    exact ⟨fun no=>(Finset.mem_union.mp (both x)).resolve_left no,
      fun r l=>Finset.disjoint_left.mp sep l r⟩
  have wires : (∀ i, ∀ e∈D i, (A∩{e.1,e.2}).card=1) ↔ Wires ∅ (colorEdges D) A := by
    constructor
    · intro fit
      refine ⟨Finset.empty_subset _,?_⟩
      intro a b h
      obtain ⟨i,_,e⟩ := Finset.mem_biUnion.mp h
      exact (one_of_pair (ne i (a,b) e)).mp (fit i (a,b) e)
    · intro fit i e he
      exact (one_of_pair (ne i e he)).mpr (fit.2 e.1 e.2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩))
  rw [wires]
  let g := flip L A
  have eqA : A=flip L g := Eq.symm (flip_twice L A)
  constructor
  · intro h
    have fg : Wires ∅ (colorEdges D) (flip L g) := eqA ▸ h
    have uniform := ((wires_flip_iff base).mp fg).2
    obtain ⟨x,_⟩ := nonempty
    by_cases hx : x∈g
    · have all : g=Finset.univ := by
        ext z
        exact ⟨fun _=>Finset.mem_univ _,fun _=>(agree_linked uniform (conn x (both x) z (both z))).mp hx⟩
      exact Or.inr (eqA.trans (all.symm ▸ eqOne))
    · have none : g=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun z hz => hx ((agree_linked uniform (conn x (both x) z (both z))).mpr hz)
      exact Or.inl (eqA.trans (none.symm ▸ flip_empty L))
  · rintro (rfl | rfl)
    · exact base
    · rw [← eqOne]
      apply (wires_flip_iff base).mpr
      exact ⟨by simp,fun _ _ _=>by simp⟩

lemma switch_raw {n : ℕ} {L R : Finset V} {D : Fin 3 → Finset (V × V)}
    {P N : Fin 3 → Finset (Fin n)}
    (cover : L∪R=Finset.univ) (sep : Disjoint L R) (nonempty : (L∪R).Nonempty)
    (good : ∀ i, Matching L R (D i)) (conn : ColorConnected L R D)
    (sepPort : ∀ i, Disjoint (P i) (N i))
    (sl : ∀ i, L.card=(P i).card+(D i).card)
    (sr : ∀ i, R.card=(N i).card+(D i).card) :
    ∃ slot : RawSlots n V,
      (∀ i S, S∈rawAux slot i ↔ ∃ e∈D i, S={e.1,e.2}) ∧
      (∀ i j, (i,j)∈rawRead slot L ↔ j∈P i) ∧
      (∀ i j, (i,j)∈rawRead slot R ↔ j∈N i) ∧
      ∀ A, RawFit slot A ↔ A=L ∨ A=R := by
  classical
  let Q (i : Fin 3) := Classical.choice (matching_rows cover sep (good i) (sepPort i) (sl i) (sr i))
  let slot : RawSlots n V := {
    slot := fun v i=> (Q i).slot v
    visUnique := fun i=> (Q i).unique
    auxSelf := fun i a S h=>((Q i).aux a S).mp h |>.choose_spec.2.2
    auxAgree := by
      intro i a S b ha hb
      obtain ⟨e,he,eq,_⟩ := ((Q i).aux a S).mp ha
      exact ((Q i).aux b S).mpr ⟨e,he,eq,hb⟩
    auxSmall := by
      intro i a S h
      obtain ⟨e,_,rfl,_⟩ := ((Q i).aux a S).mp h
      exact (Finset.card_insert_le _ _).trans (by simp)
  }
  have aux (i : Fin 3) (S : Finset V) : S∈rawAux slot i ↔ ∃ e∈D i, S={e.1,e.2} := by
    rw [rawAux_spec]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨e,he,eq,_⟩ := ((Q i).aux a S).mp ha
      exact ⟨e,he,eq⟩
    · rintro ⟨e,he,rfl⟩
      exact ⟨e.1,((Q i).aux e.1 _).mpr ⟨e,he,rfl,by simp⟩⟩
  refine ⟨slot,aux,?_,?_,?_⟩
  · intro i j
    simpa [rawRead,slot] using (Q i).leftView j
  · intro i j
    simpa [rawRead,slot] using (Q i).rightView j
  · intro A
    rw [← color_fit cover sep nonempty good conn]
    constructor
    · intro fit i e he
      exact fit i _ ((aux i _).mpr ⟨e,he,rfl⟩)
    · intro fit i S inAux
      obtain ⟨e,he,rfl⟩ := (aux i S).mp inAux
      exact fit i e he

end SwLayout

section Visible
open scoped BigOperators

lemma raw_distinct_of_connected {n : ℕ} {L R : Finset V} {D : Fin 3 → Finset (V × V)}
    (cover : L∪R=Finset.univ) (connected : ColorConnected L R D) {slot : RawSlots n V}
    (aux : ∀ i S, S∈rawAux slot i ↔ ∃ e∈D i, S={e.1,e.2})
    (visible : ∃ (v : V) (i : Fin 3) (j : Fin n), slot.slot v i=Sum.inl j) :
    ∀ a b : V, (∀ i, slot.slot a i=slot.slot b i)→a=b := by
  classical
  intro a b eq
  by_contra ne
  have inner (i : Fin 3) : slot.slot a i=Sum.inr {a,b} ∧ slot.slot b i=Sum.inr {a,b} := by
    cases ah : slot.slot a i with
    | inl j => exact (ne (slot.visUnique i j a b ah ((eq i).symm.trans ah))).elim
    | inr S =>
      have bh := (eq i).symm.trans ah
      have first := slot.auxSelf i a S ah
      have second := slot.auxSelf i b S bh
      have s : ({a,b} : Finset V) = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact first
          · exact (Finset.mem_singleton.mp hx).symm ▸ second
        · simpa [ne] using slot.auxSmall i a S ah
      exact ⟨congrArg Sum.inr s.symm,bh.trans (congrArg Sum.inr s.symm)⟩
  have closed (u : V) (hu : u∈({a,b}:Finset V)) (v : V)
      (h : (u,v)∈colorEdges D ∨ (v,u)∈colorEdges D) : v∈({a,b}:Finset V) := by
    have same (i : Fin 3) : slot.slot u i=Sum.inr {a,b} := slot.auxAgree i a _ u (inner i).1 hu
    rcases h with forward | backward
    · obtain ⟨i,_,edge⟩ := Finset.mem_biUnion.mp forward
      obtain ⟨w,hw⟩ := rawAux_spec.mp ((aux i {u,v}).mpr ⟨(u,v),edge,rfl⟩)
      have d := Sum.inr.inj (((slot.auxAgree i w _ u hw (by simp)).symm.trans (same i)))
      simp [← d]
    · obtain ⟨i,_,edge⟩ := Finset.mem_biUnion.mp backward
      obtain ⟨w,hw⟩ := rawAux_spec.mp ((aux i {v,u}).mpr ⟨(v,u),edge,rfl⟩)
      have d := Sum.inr.inj (((slot.auxAgree i w _ u hw (by simp)).symm.trans (same i)))
      simp [← d]
  obtain ⟨v,i,j,h⟩ := visible
  have within (x : V) : x∈L∪R := cover.symm ▸ Finset.mem_univ _
  have pair := linked_closed (E:=colorEdges D) (S:=({a,b}:Finset V)) (by simp : a∈({a,b}:Finset V))
    closed (connected a (within a) v (within v))
  have bad := slot.auxAgree i a _ v (inner i).1 pair
  rw [h] at bad
  cases bad

lemma visible_gadget {n : ℕ} {c d : Finset (Label n)}
    (bc : BankBalanced c) (bd : BankBalanced (flip c d)) (ne : d.Nonempty) :
    let K := max (peak d) (d.card-2)
    ∃ (slot : RawSlots n (Fin K)) (L R : Finset (Fin K)),
      (∀ a b, (∀ i, slot.slot a i=slot.slot b i)→a=b) ∧
      L≠R ∧ rawRead slot L=d∩c ∧ rawRead slot R=d\c ∧ L∪R=Finset.univ ∧
      ∀ A, RawFit slot A ↔ A=L ∨ A=R := by
  classical
  let K := max (peak d) (d.card-2)
  obtain ⟨r,s,m,sum,size,edges,positive⟩ := switch_sizes bc bd ne
  change r+s=K at sum
  let L : Finset (Fin K) := Finset.univ.filter (·.val<r)
  let R : Finset (Fin K) := Finset.univ.filter (r≤·.val)
  have lMem (a : Fin K) : a∈L ↔ a.val<r := by simp [L]
  have rMem (a : Fin K) : a∈R ↔ r≤a.val := by simp [R]
  have cover : L∪R=Finset.univ := by
    ext a
    simp only [Finset.mem_union,Finset.mem_univ,lMem,rMem,iff_true]
    omega
  have sep : Disjoint L R := Finset.disjoint_left.mpr (fun a al ar=>Nat.not_le_of_lt ((lMem a).mp al) ((rMem a).mp ar))
  have lCard : L.card=r := by
    rw [← Fintype.card_fin r,← Finset.card_univ]
    apply Finset.card_bij (fun a al => (⟨a.val,(lMem a).mp al⟩ : Fin r))
    · exact fun _ _=>Finset.mem_univ _
    · intro a _ b _ eq
      exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) eq)
    · intro j _
      have bound := j.isLt
      have lt : j.val<K := by omega
      exact ⟨⟨j.val,lt⟩,(lMem _).mpr bound,Fin.ext rfl⟩
  have rCard : R.card=s := by
    rw [← Fintype.card_fin s,← Finset.card_univ]
    apply Finset.card_bij (fun a ar => (⟨a.val-r,by have := a.isLt; have := (rMem a).mp ar; omega⟩ : Fin s))
    · exact fun _ _=>Finset.mem_univ _
    · intro a ar b br eq
      have le := (rMem a).mp ar
      have lr := (rMem b).mp br
      apply Fin.ext
      have equality := congrArg Fin.val eq
      change a.val-r=b.val-r at equality
      omega
    · intro j _
      have bound := j.isLt
      have lt : r+j.val<K := by omega
      refine ⟨⟨r+j.val,lt⟩,(rMem _).mpr (by simp),Fin.ext ?_⟩
      simp
  have cost : 0<L.card+R.card := by rw [lCard,rCard,sum]; exact positive
  have enough : L.card+R.card-1≤∑ i,m i := by rw [lCard,rCard,sum]; exact edges
  have cap (i : Fin 3) : m i≤min L.card R.card := by
    have eq := size i
    rw [lCard,rCard]
    exact le_min (by omega) (by omega)
  obtain ⟨D,matchD,connected⟩ := connected_color_matchings L R sep cost m cap enough
  let pl (i : Fin 3) : Finset (Fin n) := Finset.univ.filter (fun j=>(i,j)∈d∩c)
  let nr (i : Fin 3) : Finset (Fin n) := Finset.univ.filter (fun j=>(i,j)∈d\c)
  have pSep (i : Fin 3) : Disjoint (pl i) (nr i) := by
    apply Finset.disjoint_left.mpr
    intro j a b
    simp only [pl,nr,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,Finset.mem_sdiff] at a b
    exact b.2 a.2
  have plCard (i : Fin 3) : L.card=(pl i).card+(D i).card := by
    rw [lCard,(matchD i).2,← bank_card]
    exact (size i).1
  have nrCard (i : Fin 3) : R.card=(nr i).card+(D i).card := by
    rw [rCard,(matchD i).2,← bank_card]
    exact (size i).2
  have nonempty : (L∪R).Nonempty := by
    rw [cover]
    exact ⟨⟨0,positive⟩,Finset.mem_univ _⟩
  obtain ⟨slot,aux,lv,rv,fit⟩ := switch_raw cover sep nonempty (fun i=>(matchD i).1)
    connected pSep plCard nrCard
  have viewL : rawRead slot L=d∩c := by
    ext t
    rcases t with ⟨i,j⟩
    rw [lv]
    simp [pl]
  have viewR : rawRead slot R=d\c := by
    ext t
    rcases t with ⟨i,j⟩
    rw [rv]
    simp [nr]
  have vis : ∃ (v : Fin K) (i : Fin 3) (j : Fin n), slot.slot v i=Sum.inl j := by
    obtain ⟨⟨i,j⟩,hj⟩ := ne
    by_cases c0 : (i,j)∈c
    · have p : (i,j)∈rawRead slot L := viewL.symm ▸ Finset.mem_inter.mpr ⟨hj,c0⟩
      obtain ⟨v,_,h⟩ := rawRead_spec.mp p
      exact ⟨v,i,j,h⟩
    · have p : (i,j)∈rawRead slot R := viewR.symm ▸ Finset.mem_sdiff.mpr ⟨hj,c0⟩
      obtain ⟨v,_,h⟩ := rawRead_spec.mp p
      exact ⟨v,i,j,h⟩
  refine ⟨slot,L,R,raw_distinct_of_connected cover connected aux vis,?_,viewL,viewR,cover,fit⟩
  intro same
  obtain ⟨a,ha⟩ := nonempty
  have aL : a∈L := (Finset.mem_union.mp ha).elim id (fun h=>same.symm ▸ h)
  exact Finset.disjoint_left.mp sep aL (same ▸ aL)

end Visible

section OtherGadgets

lemma fixed_gadget {n : ℕ} (T : Finset (Label n)) :
    let p := max (peak T) ((T.card+1)/2)
    ∃ slot : RawSlots n (Fin p),
      (∀ a b, (∀ i, slot.slot a i=slot.slot b i)→a=b) ∧
      rawRead slot Finset.univ=T ∧ ∀ A, RawFit slot A ↔ A=Finset.univ := by
  classical
  let p := max (peak T) ((T.card+1)/2)
  obtain ⟨place,each,onePin⟩ := fixed_arrangement T
  let Assigned (a : Fin p) (i : Fin 3) := ∃ x : T, x.val.1=i ∧ place x=a
  let code (a : Fin p) (i : Fin 3) : Sum (Fin n) (Finset (Fin p)) :=
    if h : Assigned a i then Sum.inl h.choose.val.2 else Sum.inr {a}
  have vis (a : Fin p) (i : Fin 3) (j : Fin n) :
      code a i=Sum.inl j ↔ ∃ x : T, x.val=(i,j) ∧ place x=a := by
    unfold code
    split_ifs with h
    · constructor
      · intro e
        exact ⟨h.choose,Prod.ext h.choose_spec.1 (Sum.inl.inj e),h.choose_spec.2⟩
      · rintro ⟨x,eq,atA⟩
        have same := each h.choose x (h.choose_spec.1.trans (congrArg Prod.fst eq).symm)
          (h.choose_spec.2.trans atA.symm)
        exact congrArg Sum.inl ((congrArg (fun t : T=>t.val.2) same).trans (congrArg Prod.snd eq))
    · constructor
      · simp
      · rintro ⟨x,eq,loc⟩
        exact (h ⟨x,congrArg Prod.fst eq,loc⟩).elim
  have aux (a : Fin p) (i : Fin 3) (S : Finset (Fin p)) :
      code a i=Sum.inr S ↔ ¬Assigned a i ∧ S={a} := by
    by_cases h : Assigned a i
    · unfold code
      rw [dif_pos h]
      exact iff_of_false (fun e=>Sum.inl_ne_inr e) (fun e=>e.1 h)
    · unfold code
      rw [dif_neg h]
      exact ⟨fun e=>⟨h,(Sum.inr.inj e).symm⟩,fun e=>congrArg Sum.inr e.2.symm⟩
  let slot : RawSlots n (Fin p) := {
    slot := code
    visUnique := by
      intro i j a b ha hb
      obtain ⟨x,sameX,xA⟩ := (vis a i j).mp ha
      obtain ⟨y,sameY,yA⟩ := (vis b i j).mp hb
      have xy : x=y := Subtype.ext (sameX.trans sameY.symm)
      exact xA.symm.trans (xy.symm ▸ yA)
    auxSelf := by
      intro i a S e
      rw [((aux a i S).mp e).2]
      simp
    auxAgree := by
      intro i a S b e hs
      have eq : S={a} := ((aux a i S).mp e).2
      rw [eq,Finset.mem_singleton] at hs
      exact hs.symm ▸ e
    auxSmall := by
      intro i a S e
      simp [((aux a i S).mp e).2]
  }
  have pin (v : Fin p) : ∃ i, slot.slot v i=Sum.inr {v} := by
    obtain ⟨i,ni⟩ := onePin v
    exact ⟨i,(aux v i _).mpr ⟨fun a=>ni _ a.choose_spec.1 a.choose_spec.2,rfl⟩⟩
  refine ⟨slot,?_,?_,?_⟩
  · intro a b eq
    obtain ⟨i,h⟩ := pin a
    have e := slot.auxSelf i b _ ((eq i).symm.trans h)
    exact (Finset.mem_singleton.mp e).symm
  · ext x
    rcases x with ⟨i,j⟩
    simp only [rawRead,Finset.mem_filter,Finset.mem_univ,true_and,slot,vis]
    exact ⟨fun ⟨_,x,eq,_⟩=>eq ▸ x.property,
      fun h=>⟨place ⟨(i,j),h⟩,⟨(i,j),h⟩,rfl,rfl⟩⟩
  · intro A
    constructor
    · intro fit
      ext v
      simp only [Finset.mem_univ,iff_true]
      obtain ⟨i,h⟩ := pin v
      exact one_pin.mp (fit i _ (rawAux_spec.mpr ⟨v,h⟩))
    · rintro rfl i S hS
      obtain ⟨v,hv⟩ := rawAux_spec.mp hS
      simp [((aux v i S).mp hv).2]

def hiddenMate (i : Fin 3) (a : Fin 4) : Fin 4 :=
  if i=2 then 3-a else a+2

def hiddenRow (i : Fin 3) (a : Fin 4) : Finset (Fin 4) := {a,hiddenMate i a}

lemma hidden_agree (i : Fin 3) (a b : Fin 4) (h : b∈hiddenRow i a) :
    hiddenRow i b=hiddenRow i a := by
  revert i a b
  decide

lemma hidden_separates (a b : Fin 4) (h : ∀ i, hiddenRow i a=hiddenRow i b) : a=b := by
  revert a b
  decide

lemma hidden_fit (A : Finset (Fin 4)) :
    (∀ i a, (A∩hiddenRow i a).card=1) ↔ A={0,1} ∨ A={2,3} := by
  revert A
  decide

def hiddenGadget (n : ℕ) : RawSlots n (Fin 4) where
  slot := fun a i=>Sum.inr (hiddenRow i a)
  visUnique := by simp
  auxSelf := by
    intro i a S h
    rw [← Sum.inr.inj h]
    simp [hiddenRow]
  auxAgree := by
    intro i a S b h hb
    have s := Sum.inr.inj h
    have e := hidden_agree i a b (s.symm ▸ hb)
    exact congrArg Sum.inr (e.trans s)
  auxSmall := by
    intro i a S h
    rw [← Sum.inr.inj h]
    exact (Finset.card_insert_le _ _).trans (by simp)

lemma hidden_distinct (n : ℕ) :
    ∀ a b, (∀ i, (hiddenGadget n).slot a i=(hiddenGadget n).slot b i)→a=b := by
  intro a b eq
  exact hidden_separates a b (fun i=>Sum.inr.inj (eq i))

lemma hidden_view (n : ℕ) (A : Finset (Fin 4)) : rawRead (hiddenGadget n) A=∅ := by
  ext p
  simp [rawRead,hiddenGadget]

lemma hidden_exact (n : ℕ) (A : Finset (Fin 4)) :
    RawFit (hiddenGadget n) A ↔ A=({0,1}:Finset (Fin 4)) ∨ A={2,3} := by
  rw [← hidden_fit]
  constructor
  · intro fit i a
    exact fit i (hiddenRow i a) (rawAux_spec.mpr ⟨a,rfl⟩)
  · intro fit i S hS
    obtain ⟨v,e⟩ := rawAux_spec.mp hS
    exact (Sum.inr.inj e) ▸ fit i v

end OtherGadgets

section Kit
open scoped BigOperators
variable {n k : ℕ} {c : Finset (Label n)} {F : Finset (Finset (Label n))}

abbrev Index {n : ℕ} (F : Finset (Finset (Label n))) (k : ℕ) := Option (F ⊕ Fin k)

def fixedOn {n : ℕ} (c : Finset (Label n)) (F : Finset (Finset (Label n))) := c \ F.biUnion id

def partCost (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ) :
    Index F k → ℕ
  | none => max (peak (fixedOn c F)) (((fixedOn c F).card+1)/2)
  | some (Sum.inl d) => max (peak d.val) (d.val.card-2)
  | some (Sum.inr _) => 4

abbrev Vertices (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ)
    (j : Index F k) := Fin (partCost c F k j)

def exposure (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ) :
    Index F k → Finset (Label n)
  | none => fixedOn c F
  | some (Sum.inl d) => d.val
  | some (Sum.inr _) => ∅

def leftExposure (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ) :
    Index F k → Finset (Label n)
  | none => fixedOn c F
  | some (Sum.inl d) => d.val∩c
  | some (Sum.inr _) => ∅

def rightExposure (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ) :
    Index F k → Finset (Label n)
  | none => fixedOn c F
  | some (Sum.inl d) => d.val\c
  | some (Sum.inr _) => ∅

structure GadgetKit (c : Finset (Label n)) (F : Finset (Finset (Label n))) (k : ℕ) where
  slot : ∀ j : Index F k, RawSlots n (Vertices c F k j)
  left : ∀ j : Index F k, Finset (Vertices c F k j)
  right : ∀ j : Index F k, Finset (Vertices c F k j)
  distinct : ∀ j a b, (∀ i,(slot j).slot a i=(slot j).slot b i)→a=b
  different : ∀ j : Index F k, j≠none → left j≠right j
  leftView : ∀ j, rawRead (slot j) (left j)=leftExposure c F k j
  rightView : ∀ j, rawRead (slot j) (right j)=rightExposure c F k j
  covers : ∀ j, left j∪right j=Finset.univ
  fit : ∀ j A, RawFit (slot j) A ↔ A=left j ∨ (j≠none ∧ A=right j)

lemma kit_made (base : BankBalanced c)
    (switch : ∀ D∈F, (D : Finset (Label n)).Nonempty ∧ BankBalanced (flip c D)) :
    Nonempty (GadgetKit c F k) := by
  classical
  obtain ⟨fixed,distinctFixed,viewFixed,fitFixed⟩ := fixed_gadget (fixedOn c F)
  have vis (d : F) := visible_gadget base (switch d.val d.property).2 (switch d.val d.property).1
  choose G L R unique diff viewL viewR cover exactFit using vis
  let slot (j : Index F k) : RawSlots n (Vertices c F k j) :=
    match j with
    | none => fixed
    | some (Sum.inl d) => G d
    | some (Sum.inr _) => hiddenGadget n
  let left (j : Index F k) : Finset (Vertices c F k j) :=
    match j with
    | none => Finset.univ
    | some (Sum.inl d) => L d
    | some (Sum.inr _) => ({0,1} : Finset (Fin 4))
  let right (j : Index F k) : Finset (Vertices c F k j) :=
    match j with
    | none => Finset.univ
    | some (Sum.inl d) => R d
    | some (Sum.inr _) => ({2,3} : Finset (Fin 4))
  refine ⟨⟨slot,left,right,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro (_ | d | h)
    · exact distinctFixed
    · exact unique d
    · exact hidden_distinct n
  · rintro (_ | d | h) hne
    · exact (hne rfl).elim
    · exact diff d
    · exact (by decide : ({0,1} : Finset (Fin 4))≠{2,3})
  · rintro (_ | d | h)
    · exact viewFixed
    · exact viewL d
    · exact hidden_view n _
  · rintro (_ | d | h)
    · exact viewFixed
    · exact viewR d
    · exact hidden_view n _
  · rintro (_ | d | h)
    · exact Finset.union_idempotent _
    · exact cover d
    · exact (by decide : ({0,1} : Finset (Fin 4))∪{2,3}=Finset.univ)
  · rintro (_ | d | h) A
    · exact (fitFixed A).trans ⟨Or.inl,fun h=>h.elim id (fun e=>(e.1 rfl).elim)⟩
    · exact (exactFit d A).trans (or_congr Iff.rfl ⟨fun h=>⟨by simp,h⟩,And.right⟩)
    · exact (hidden_exact n A).trans (or_congr Iff.rfl ⟨fun h=>⟨by simp,h⟩,And.right⟩)

lemma exposures_disjoint
    (disj : ∀ D∈F, ∀ E∈F, D≠E→Disjoint D E)
    (j t : Index F k) (ne : j≠t) : Disjoint (exposure c F k j) (exposure c F k t) := by
  classical
  have fixedSep (d : F) : Disjoint (fixedOn c F) d.val := by
    apply Finset.disjoint_left.mpr
    intro p hp pd
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_biUnion.mpr ⟨d.val,d.property,pd⟩)
  rcases j with (_ | d | h) <;> rcases t with (_ | e | t)
  · exact (ne rfl).elim
  · exact fixedSep e
  · simp [exposure]
  · exact (fixedSep d).symm
  · exact disj d.val d.property e.val e.property (fun eq=>ne (congrArg (fun x:F=>some (Sum.inl x)) (Subtype.ext eq)))
  · simp [exposure]
  · simp [exposure]
  · simp [exposure]
  · simp [exposure]

lemma viewed_left_subset (j : Index F k) : leftExposure c F k j⊆exposure c F k j := by
  rcases j with (_ | d | h)
  · exact Finset.Subset.rfl
  · exact Finset.inter_subset_left
  · exact Finset.Subset.rfl

lemma viewed_right_subset (j : Index F k) : rightExposure c F k j⊆exposure c F k j := by
  rcases j with (_ | d | h)
  · exact Finset.Subset.rfl
  · exact Finset.sdiff_subset
  · exact Finset.Subset.rfl

lemma visible_at_most (K : GadgetKit c F k) (j : Index F k) (a : Vertices c F k j) i p
    (h : (K.slot j).slot a i=Sum.inl p) : (i,p)∈exposure c F k j := by
  have here : a∈K.left j∪K.right j := (K.covers j).symm ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp here with left | right
  · have v : (i,p)∈rawRead (K.slot j) (K.left j) := rawRead_spec.mpr ⟨a,left,h⟩
    exact viewed_left_subset j (K.leftView j ▸ v)
  · have v : (i,p)∈rawRead (K.slot j) (K.right j) := rawRead_spec.mpr ⟨a,right,h⟩
    exact viewed_right_subset j (K.rightView j ▸ v)

end Kit

section Combine
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : I→Type*} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
variable {n : ℕ}

def sigmaEmb (j : I) : S j ↪ Sigma S := ⟨Sigma.mk j, sigma_mk_injective⟩

def piece (A : Finset (Sigma S)) (j : I) : Finset (S j) :=
  Finset.univ.filter (fun a=>Sigma.mk j a∈A)

lemma in_piece {A : Finset (Sigma S)} {j : I} {a : S j} :
    a∈piece A j ↔ Sigma.mk j a∈A := by simp [piece]

lemma piece_inter_card (A : Finset (Sigma S)) (j : I) (D : Finset (S j)) :
    (A∩D.map (sigmaEmb j)).card=(piece A j∩D).card := by
  symm
  apply Finset.card_bij (fun a _=>Sigma.mk j a)
  · intro a ha
    obtain ⟨inA,inD⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨in_piece.mp inA,Finset.mem_map.mpr ⟨a,inD,rfl⟩⟩
  · intro a _ b _ eq
    exact sigma_mk_injective eq
  · intro v hv
    obtain ⟨inA,inD⟩ := Finset.mem_inter.mp hv
    obtain ⟨a,ad,e⟩ := Finset.mem_map.mp inD
    change Sigma.mk j a=v at e
    exact ⟨a,Finset.mem_inter.mpr ⟨in_piece.mpr (e.symm ▸ inA),ad⟩,e⟩

variable (G : ∀ j, RawSlots n (S j))

def joinValues (v : Sigma S) (i : Fin 3) : Sum (Fin n) (Finset (Sigma S)) :=
  (G v.1).slot v.2 i |>.map id (Finset.map (sigmaEmb v.1))

lemma joinValues_vis {j : I} {a : S j} {i : Fin 3} {p : Fin n} :
    joinValues G ⟨j,a⟩ i=Sum.inl p ↔ (G j).slot a i=Sum.inl p := by
  unfold joinValues
  cases (G j).slot a i <;> simp

lemma joinValues_aux {j : I} {a : S j} {i : Fin 3} {D : Finset (Sigma S)} :
    joinValues G ⟨j,a⟩ i=Sum.inr D ↔
      ∃ d : Finset (S j), (G j).slot a i=Sum.inr d ∧ D=d.map (sigmaEmb j) := by
  unfold joinValues
  cases (G j).slot a i <;> simp [eq_comm]

def joinSlots (T : I→Finset (Label n))
    (localVis : ∀ j (a : S j) i p, (G j).slot a i=Sum.inl p → (i,p)∈T j)
    (disjoint : ∀ j k : I, j≠k→Disjoint (T j) (T k)) :
    RawSlots n (Sigma S) where
  slot := joinValues G
  visUnique := by
    rintro i p ⟨j,a⟩ ⟨k,b⟩ ja kb
    have first := (joinValues_vis G).mp ja
    have second := (joinValues_vis G).mp kb
    have eq : j=k := by
      by_contra different
      exact Finset.disjoint_left.mp (disjoint j k different) (localVis j a i p first) (localVis k b i p second)
    subst k
    exact congrArg (Sigma.mk j) ((G j).visUnique i p a b first second)
  auxSelf := by
    rintro i ⟨j,a⟩ D e
    obtain ⟨d,eq,rfl⟩ := (joinValues_aux G).mp e
    exact Finset.mem_map.mpr ⟨a,(G j).auxSelf i a d eq,rfl⟩
  auxAgree := by
    rintro i ⟨j,a⟩ D v e inD
    obtain ⟨d,eq,rfl⟩ := (joinValues_aux G).mp e
    obtain ⟨b,inB,rfl⟩ := Finset.mem_map.mp inD
    exact (joinValues_aux G).mpr ⟨d,(G j).auxAgree i a d b eq inB,rfl⟩
  auxSmall := by
    rintro i ⟨j,a⟩ D e
    obtain ⟨d,eq,rfl⟩ := (joinValues_aux G).mp e
    rw [Finset.card_map]
    exact (G j).auxSmall i a d eq

variable (T : I→Finset (Label n))
variable (localVis : ∀ j (a : S j) i p, (G j).slot a i=Sum.inl p → (i,p)∈T j)
variable (disjoint : ∀ j k : I, j≠k→Disjoint (T j) (T k))

lemma join_aux (i : Fin 3) (D : Finset (Sigma S)) :
    D∈rawAux (joinSlots G T localVis disjoint) i ↔
      ∃ (j : I) (d : Finset (S j)), d∈rawAux (G j) i ∧ D=d.map (sigmaEmb j) := by
  rw [rawAux_spec]
  constructor
  · rintro ⟨⟨j,a⟩,ha⟩
    obtain ⟨d,e,eq⟩ := (joinValues_aux G).mp ha
    exact ⟨j,d,rawAux_spec.mpr ⟨a,e⟩,eq⟩
  · rintro ⟨j,d,h,rfl⟩
    obtain ⟨a,e⟩ := rawAux_spec.mp h
    exact ⟨⟨j,a⟩,(joinValues_aux G).mpr ⟨d,e,rfl⟩⟩

lemma join_fits (A : Finset (Sigma S)) :
    RawFit (joinSlots G T localVis disjoint) A ↔ ∀ j, RawFit (G j) (piece A j) := by
  constructor
  · intro fit j i d hd
    have good := fit i _ ((join_aux G T localVis disjoint ..).mpr ⟨j,d,hd,rfl⟩)
    rwa [piece_inter_card] at good
  · intro every i D hD
    obtain ⟨j,d,hd,rfl⟩ := (join_aux G T localVis disjoint ..).mp hD
    rw [piece_inter_card]
    exact every j i d hd

lemma join_reads (A : Finset (Sigma S)) :
    rawRead (joinSlots G T localVis disjoint) A =
      Finset.univ.biUnion (fun j=>rawRead (G j) (piece A j)) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨⟨j,a⟩,inA,eq⟩ := rawRead_spec.mp hp
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,rawRead_spec.mpr ⟨a,in_piece.mpr inA,(joinValues_vis G).mp eq⟩⟩
  · intro hp
    obtain ⟨j,_,view⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨a,ha,e⟩ := rawRead_spec.mp view
    exact rawRead_spec.mpr ⟨⟨j,a⟩,in_piece.mp ha,(joinValues_vis G).mpr e⟩

lemma join_injective
    (separated : ∀ j (a b : S j), (∀ i, (G j).slot a i=(G j).slot b i)→a=b) :
    ∀ a b, (∀ i, (joinSlots G T localVis disjoint).slot a i=
      (joinSlots G T localVis disjoint).slot b i)→a=b := by
  rintro ⟨j,a⟩ ⟨k,b⟩ e
  have same : j=k := by
    cases h : (G j).slot a 0 with
    | inl p =>
      have va : (joinSlots G T localVis disjoint).slot ⟨j,a⟩ 0=Sum.inl p :=
        (joinValues_vis G).mpr h
      exact congrArg Sigma.fst ((joinSlots G T localVis disjoint).visUnique 0 p _ _ va ((e 0).symm.trans va))
    | inr d =>
      have eq : (joinSlots G T localVis disjoint).slot ⟨k,b⟩ 0=Sum.inr (d.map (sigmaEmb j)) :=
        (e 0).symm.trans ((joinValues_aux G).mpr ⟨d,h,rfl⟩)
      have mem := (joinSlots G T localVis disjoint).auxSelf 0 _ _ eq
      obtain ⟨c,_,same⟩ := Finset.mem_map.mp mem
      exact congrArg Sigma.fst same
  subst k
  apply congrArg (Sigma.mk j)
  apply separated
  intro i
  cases h : (G j).slot a i with
  | inl p =>
    exact ((joinValues_vis G).mp ((e i).symm.trans ((joinValues_vis G).mpr h))).symm
  | inr d =>
    obtain ⟨d',hb,eq⟩ := (joinValues_aux G).mp ((e i).symm.trans ((joinValues_aux G).mpr ⟨d,h,rfl⟩))
    exact (congrArg Sum.inr (Finset.map_injective (sigmaEmb j) eq)).trans hb.symm

lemma all_pieces (B : ∀ j, Finset (S j)) (j : I) :
    piece ((Finset.univ : Finset I).sigma B) j=B j := by
  ext a
  simp [in_piece]

lemma rebuild_pieces (A : Finset (Sigma S)) :
    (Finset.univ : Finset I).sigma (piece A)=A := by
  ext v
  rcases v with ⟨j,a⟩
  simp [in_piece]

end Combine

section Pick
open scoped BigOperators
variable {n k : ℕ} {c : Finset (Label n)} {F : Finset (Finset (Label n))}

def phaseBit (J : Finset F) (H : Finset (Fin k)) : Index F k → Prop
  | none => False
  | some (Sum.inl d) => d∈J
  | some (Sum.inr h) => h∈H

instance phaseBitDecidable (J : Finset F) (H : Finset (Fin k)) (j : Index F k) :
    Decidable (phaseBit J H j) := by
  rcases j with (_ | d | h)
  · change Decidable False
    infer_instance
  · change Decidable (d∈J)
    infer_instance
  · change Decidable (h∈H)
    infer_instance

noncomputable def pick (K : GadgetKit c F k) (J : Finset F) (H : Finset (Fin k)) :
    Finset (Sigma (Vertices c F k)) := by
  classical
  exact (Finset.univ : Finset (Index F k)).sigma (fun j=>if phaseBit J H j then K.right j else K.left j)

lemma pick_part (K : GadgetKit c F k) (J : Finset F) (H : Finset (Fin k)) (j : Index F k) :
    piece (pick K J H) j = if phaseBit J H j then K.right j else K.left j := by
  classical
  exact all_pieces _ j

abbrev slotJoin (K : GadgetKit c F k) (disj : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E) :=
  joinSlots K.slot (exposure c F k) (visible_at_most K) (exposures_disjoint disj)

lemma join_pick_fit (K : GadgetKit c F k) (disj : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E)
    (J : Finset F) (H : Finset (Fin k)) : RawFit (slotJoin K disj) (pick K J H) := by
  classical
  apply (join_fits K.slot _ _ _ _).mpr
  intro j
  rw [pick_part,K.fit]
  split_ifs with p
  · exact Or.inr ⟨fun e=>by subst j; exact p, rfl⟩
  · exact Or.inl rfl

lemma pick_of_fit (K : GadgetKit c F k) (disj : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E)
    {A : Finset (Sigma (Vertices c F k))} (yes : RawFit (slotJoin K disj) A) :
    ∃ (J : Finset F) (H : Finset (Fin k)), A=pick K J H := by
  classical
  let J := Finset.univ.filter (fun d : F=>piece A (some (Sum.inl d))=K.right (some (Sum.inl d)))
  let H := Finset.univ.filter (fun t : Fin k=>piece A (some (Sum.inr t))=K.right (some (Sum.inr t)))
  refine ⟨J,H,?_⟩
  have all := (join_fits K.slot _ _ _ A).mp yes
  rw [← rebuild_pieces A]
  congr 1
  funext j
  have exactFit := (K.fit j (piece A j)).mp (all j)
  have phase : phaseBit J H j ↔ j≠none ∧ piece A j=K.right j := by
    rcases j with (_ | d | h) <;> simp [phaseBit,J,H]
  split_ifs with p
  · exact (phase.mp p).2
  · exact exactFit.elim id (fun fit=>(p (phase.mpr fit)).elim)

lemma pick_inj_hidden (K : GadgetKit c F k) (J : Finset F) : Function.Injective (pick K J) := by
  classical
  intro H A same
  ext t
  let j : Index F k := some (Sum.inr t)
  have eq := congrArg (fun p => piece p j) same
  rw [pick_part,pick_part] at eq
  have e1 : phaseBit J H j ↔ t∈H := Iff.rfl
  have e2 : phaseBit J A j ↔ t∈A := Iff.rfl
  have distinct := K.different j (by simp [j])
  rw [if_congr e1 rfl rfl,if_congr e2 rfl rfl] at eq
  split_ifs at eq <;> tauto

def menuUnion (J : Finset F) : Finset (Label n) := (J.image Subtype.val).biUnion id

lemma menu_union_spec {p : Label n} {J : Finset F} : p∈menuUnion J ↔ ∃ d∈J, p∈(d : F).val := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨v,hv,hp⟩
  · rintro ⟨d,hd,hp⟩
    exact Finset.mem_biUnion.mpr ⟨d.val,Finset.mem_image.mpr ⟨d,hd,rfl⟩,hp⟩

lemma read_pick (K : GadgetKit c F k) (disj : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E)
    (J : Finset F) (H : Finset (Fin k)) :
    rawRead (slotJoin K disj) (pick K J H)=flip c (menuUnion J) := by
  classical
  rw [join_reads]
  have row (j : Index F k) :
      rawRead (K.slot j) (piece (pick K J H) j) =
        if phaseBit J H j then rightExposure c F k j else leftExposure c F k j := by
    rw [pick_part]
    split_ifs
    · exact K.rightView j
    · exact K.leftView j
  have rowNone : rawRead (K.slot none) (piece (pick K J H) none)=fixedOn c F := by
    rw [row,if_neg (show ¬phaseBit J H none from id)]
    rfl
  ext p
  rw [Finset.mem_biUnion,mem_flip,menu_union_spec]
  have single {v w : F} (hp : p∈v.val) (hw : p∈w.val) : v=w := by
    by_contra ne
    exact Finset.disjoint_left.mp (disj v.val v.property w.val w.property (fun eq=>ne (Subtype.ext eq))) hp hw
  by_cases cover : ∃ d : F, p∈d.val
  · obtain ⟨d,here⟩ := cover
    have loc : p∈F.biUnion id := Finset.mem_biUnion.mpr ⟨d.val,d.property,here⟩
    have bit : (∃ e∈J, p∈e.val) ↔ d∈J := by
      constructor
      · rintro ⟨e,eJ,h⟩
        exact single h here ▸ eJ
      · exact fun h=>⟨d,h,here⟩
    rw [bit]
    constructor
    · rintro ⟨(_ | e | h),_,view⟩
      · rw [rowNone] at view
        exact ((Finset.mem_sdiff.mp view).2 loc).elim
      · rw [row] at view
        have both : p∈e.val := by
          split_ifs at view
          · exact (Finset.mem_sdiff.mp view).1
          · exact (Finset.mem_inter.mp view).1
        obtain rfl := single both here
        by_cases dJ : e∈J
        · simp only [phaseBit,dJ,if_true,rightExposure] at view
          simp [dJ,(Finset.mem_sdiff.mp view).2]
        · simp only [phaseBit,dJ,if_false,leftExposure] at view
          simp [dJ,(Finset.mem_inter.mp view).2]
      · rw [row] at view
        split_ifs at view <;> exact (Finset.notMem_empty _ view).elim
    · intro h
      refine ⟨some (Sum.inl d),Finset.mem_univ _,?_⟩
      rw [row]
      by_cases dJ : d∈J
      · simp only [phaseBit,dJ,if_true,rightExposure]
        exact Finset.mem_sdiff.mpr ⟨here,by simpa [dJ] using h⟩
      · simp only [phaseBit,dJ,if_false,leftExposure]
        exact Finset.mem_inter.mpr ⟨here,by simpa [dJ] using h⟩
  · have empty : ¬∃ d∈J,p∈d.val := fun h=>cover ⟨h.choose,h.choose_spec.2⟩
    have loc : p∉F.biUnion id := by
      intro all
      obtain ⟨d,hp,hd⟩ := Finset.mem_biUnion.mp all
      exact cover ⟨⟨d,hp⟩,hd⟩
    simp only [empty,not_false_eq_true,iff_true]
    constructor
    · rintro ⟨(_ | e | h),_,view⟩
      · rw [rowNone] at view
        exact (Finset.mem_sdiff.mp view).1
      · rw [row] at view
        split_ifs at view
        · exact (cover ⟨e,(Finset.mem_sdiff.mp view).1⟩).elim
        · exact (cover ⟨e,(Finset.mem_inter.mp view).1⟩).elim
      · rw [row] at view
        split_ifs at view <;> exact (Finset.notMem_empty _ view).elim
    · intro inC
      refine ⟨none,Finset.mem_univ _,?_⟩
      rw [rowNone]
      exact Finset.mem_sdiff.mpr ⟨inC,loc⟩

end Pick

section Encode
open scoped BigOperators
variable {n q : ℕ}
variable (R : RawSlots n V) (e : ∀ i : Fin 3, (rawAux R i) ≃ Fin q)

def encodeRaw (v : V) (i : Fin 3) : ℕ :=
  match h : R.slot v i with
  | Sum.inl j => j.val
  | Sum.inr S => n+(e i ⟨S,rawAux_spec.mpr ⟨v,h⟩⟩).val

lemma encode_lt (v : V) (i : Fin 3) : encodeRaw R e v i < n+q := by
  unfold encodeRaw
  split
  · rename_i j _
    have := j.isLt
    omega
  · rename_i S z
    have := (e i ⟨S,rawAux_spec.mpr ⟨v,z⟩⟩).isLt
    omega

lemma encode_vis (v : V) (i : Fin 3) (j : Fin n) :
    encodeRaw R e v i = j.val ↔ R.slot v i = Sum.inl j := by
  unfold encodeRaw
  split
  · rename_i a h
    rw [h]
    exact ⟨fun eq=>congrArg Sum.inl (Fin.ext eq),fun eq=>congrArg Fin.val (Sum.inl.inj eq)⟩
  · rename_i S h
    refine iff_of_false ?_ (fun z=>Sum.inr_ne_inl (h.symm.trans z))
    have := j.isLt
    omega

lemma encode_aux (v : V) (i : Fin 3) (j : Fin q) :
    encodeRaw R e v i = n+j.val ↔ R.slot v i = Sum.inr ((e i).symm j).val := by
  unfold encodeRaw
  split
  · rename_i a h
    rw [h]
    simp only [Sum.inl_ne_inr,iff_false]
    have := a.isLt
    omega
  · rename_i S h
    constructor
    · intro eq
      have e' : e i ⟨S,rawAux_spec.mpr ⟨v,h⟩⟩ = j := Fin.ext (by omega)
      exact h.trans (congrArg Sum.inr (congrArg Subtype.val ((Equiv.apply_eq_iff_eq_symm_apply (e i)).mp e')))
    · intro eq
      have eq' : (⟨S,rawAux_spec.mpr ⟨v,h⟩⟩ : rawAux R i) = (e i).symm j := Subtype.ext (Sum.inr.inj (h.symm.trans eq))
      have t := congrArg (fun x => (e i x).val) eq'
      simpa using congrArg (n+·) t

lemma encode_bounded : AtMostSlots (encodeRaw R e) n := by
  classical
  intro i j
  by_cases small : j<n
  · rw [if_pos small]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    let p : Fin n := ⟨j,small⟩
    exact R.visUnique i p a b ((encode_vis R e a i p).mp (fiber_spec.mp ha))
      ((encode_vis R e b i p).mp (fiber_spec.mp hb))
  · rw [if_neg small]
    by_cases inside : j<n+q
    · let p : Fin q := ⟨j-n,by omega⟩
      have num : n+p.val=j := by dsimp [p]; omega
      let S := (e i).symm p
      have ret : fiber (encodeRaw R e) i j = S.val := by
        rw [← num,← raw_aux_fiber S.property]
        ext v
        simp only [fiber_spec,Finset.mem_filter,Finset.mem_univ,true_and]
        exact encode_aux R e v i p
      rw [ret]
      obtain ⟨a,ha⟩ := rawAux_spec.mp S.property
      exact R.auxSmall i a S.val ha
    · have h : fiber (encodeRaw R e) i j=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact inside ((fiber_spec.mp ha) ▸ encode_lt R e a i)
      simp [h]

lemma encode_inj (distinct : ∀ a b : V, (∀ i, R.slot a i=R.slot b i)→a=b) :
    Function.Injective (encodeRaw R e) := by
  intro a b eq
  apply distinct
  intro i
  have row := congrFun eq i
  cases h : R.slot a i with
  | inl j =>
    exact ((encode_vis R e b i j).mp (row.symm.trans ((encode_vis R e a i j).mpr h))).symm
  | inr S =>
    let s : rawAux R i := ⟨S,rawAux_spec.mpr ⟨a,h⟩⟩
    let j := e i s
    have hs : S=((e i).symm j).val := by simp [s,j]
    have hh := (encode_aux R e a i j).mpr (h.trans (congrArg Sum.inr hs))
    exact (congrArg Sum.inr hs).trans ((encode_aux R e b i j).mp (row.symm.trans hh)).symm

lemma encode_vis_count (A : Finset V) (i : Fin 3) (j : Fin n) :
    (A∩fiber (encodeRaw R e) i j.val).card =
      if (i,j)∈rawRead R A then 1 else 0 := by
  classical
  let p : Label n := (i,j)
  have eq : p∈rawRead R A ↔ p∈readPorts (ownerAt (encodeRaw R e) n) A := by
    simp only [rawRead,p,Finset.mem_filter,Finset.mem_univ,true_and,readPorts_spec,
      ownerAt_exact (encode_bounded R e),encode_vis]
  rw [if_congr eq rfl rfl]
  exact row_selected (encode_bounded R e) A (p:=(i,j))

lemma encode_aux_set (i : Fin 3) (j : Fin q) :
    fiber (encodeRaw R e) i (n+j.val)=((e i).symm j).val := by
  rw [← raw_aux_fiber ((e i).symm j).property]
  ext a
  simp only [fiber_spec,Finset.mem_filter,Finset.mem_univ,true_and]
  exact encode_aux R e a i j

lemma encode_fit (A : Finset V) (x : Finset (Label n)) :
    (∀ i j, (A∩fiber (encodeRaw R e) i j).card =
      if (∃ a : Fin n, (i,a)∈x ∧ a.val=j) ∨ (n≤j ∧ j<n+q) then 1 else 0) ↔
      RawFit R A ∧ rawRead R A=x := by
  classical
  have vis (i : Fin 3) (j : Fin n) :
      ((∃ a : Fin n, (i,a)∈x ∧ a.val=j.val) ∨ (n≤j.val ∧ j.val<n+q)) ↔ (i,j)∈x := by
    have lt := j.isLt
    constructor
    · rintro (⟨a,ax,eq⟩ | no)
      · exact (Fin.ext eq : a=j) ▸ ax
      · omega
    · intro jx
      exact Or.inl ⟨j,jx,rfl⟩
  constructor
  · intro h
    constructor
    · intro i S hS
      let j := e i ⟨S,hS⟩
      have count := h i (n+j.val)
      have bound := j.isLt
      rw [encode_aux_set,if_pos (Or.inr ⟨by omega,by omega⟩)] at count
      simpa [j] using count
    · ext p
      rcases p with ⟨i,j⟩
      have count := h i j.val
      rw [if_congr (vis i j) rfl rfl,encode_vis_count] at count
      split_ifs at count ⊢ <;> simp_all
  · rintro ⟨fit,view⟩ i j
    by_cases before : j<n
    · let a : Fin n := ⟨j,before⟩
      change (A∩fiber (encodeRaw R e) i a.val).card=_
      rw [encode_vis_count R e A i a,view]
      exact if_congr (vis i a).symm rfl rfl
    · by_cases inside : j<n+q
      · let a : Fin q := ⟨j-n,by omega⟩
        have e' : n+a.val=j := by dsimp [a]; omega
        rw [← e',encode_aux_set]
        have ins : n≤n+a.val ∧ n+a.val<n+q := by have := a.isLt; omega
        rw [if_pos (Or.inr ins)]
        exact fit i _ ((e i).symm a).property
      · have empty : fiber (encodeRaw R e) i j=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht
          exact inside ((fiber_spec.mp ht) ▸ encode_lt R e t i)
        have absent : ¬ ((∃ a : Fin n, (i,a)∈x ∧ a.val=j) ∨ (n≤j ∧ j<n+q)) := by
          rintro (⟨a,_,eq⟩ | ht)
          · have lt := a.isLt
            omega
          · exact inside ht.2
        rw [empty,if_neg absent,Finset.inter_empty,Finset.card_empty]

end Encode

section ImageBridge
open scoped BigOperators
variable {n : ℕ}

def rawMenus (R : RawSlots n V) (x : Finset (Label n)) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun A=>RawFit R A ∧ rawRead R A=x)

lemma mem_rawMenus {R : RawSlots n V} {x : Finset (Label n)} {A : Finset V} :
    A∈rawMenus R x ↔ RawFit R A ∧ rawRead R A=x := by
  simp only [rawMenus,Finset.mem_filter,Finset.mem_univ,true_and]

lemma image_fiber_card {code : V→Fin 3→ℕ} (inj : Function.Injective code)
    (A : Finset V) (i : Fin 3) (j : ℕ) :
    ((A.image code).filter (fun t=>t i=j)).card=(A∩fiber code i j).card := by
  classical
  rw [← Finset.card_image_of_injective _ inj]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_inter,fiber_spec]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,r⟩
    exact ⟨a,⟨ha,r⟩,rfl⟩
  · rintro ⟨a,⟨ha,r⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,r⟩

lemma show_realization (R : RawSlots n V)
    (distinct : ∀ a b : V, (∀ i,R.slot a i=R.slot b i)→a=b)
    {A : Finset V} (base : RawFit R A) (balanced : BankBalanced (rawRead R A)) :
    ∃ (q : ℕ) (B : Finset (Fin 3→ℕ)), B.card=Fintype.card V ∧
      (∀ t∈B,∀ i,t i<n+q) ∧
      (∀ i j,(B.filter (fun t=>t i=j)).card ≤ (if j<n then 1 else 2)) ∧
      ∀ x : Finset (Label n), cardChoices B n q x=(rawMenus R x).card := by
  classical
  let q := (rawAux R 0).card
  have c (i : Fin 3) : (rawAux R i).card=q := by
    have a := raw_balance base i
    have b := raw_balance base 0
    have eq := balanced i
    dsimp [q]
    omega
  let iso (i : Fin 3) : (rawAux R i) ≃ Fin q :=
    (Fintype.equivFin (rawAux R i)).trans (finCongr ((Fintype.card_coe _).trans (c i)))
  let code := encodeRaw R iso
  have inj : Function.Injective code := encode_inj R iso distinct
  let B := Finset.univ.image code
  refine ⟨q,B,?_,?_,?_,?_⟩
  · exact (Finset.card_image_of_injective _ inj).trans Finset.card_univ
  · rintro t tB i
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp tB
    exact encode_lt R iso a i
  · intro i j
    change ((Finset.univ.image code).filter (fun t=>t i=j)).card≤_
    rw [image_fiber_card inj,Finset.univ_inter]
    exact encode_bounded R iso i j
  · intro x
    symm
    unfold cardChoices
    apply Finset.card_bij (fun C _=>C.image code)
    · intro C hC
      have sub : C.image code⊆B := Finset.image_subset_image (Finset.subset_univ _)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr sub,?_⟩
      intro i j
      rw [image_fiber_card inj]
      exact ((encode_fit R iso C x).mpr (mem_rawMenus.mp hC)) i j
    · intro C _ D _ eq
      exact Finset.image_injective inj eq
    · intro W hW
      obtain ⟨sub,count⟩ := Finset.mem_filter.mp hW
      let C : Finset V := Finset.univ.filter (fun a=>code a∈W)
      have same : C.image code=W := by
        ext t
        simp only [C,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨a,ha,rfl⟩
          exact ha
        · intro ht
          have tB := Finset.mem_powerset.mp sub ht
          obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp tB
          exact ⟨a,ht,rfl⟩
      refine ⟨C,mem_rawMenus.mpr ((encode_fit R iso C x).mp ?_),same⟩
      intro i j
      rw [← image_fiber_card inj,same]
      exact count i j

end ImageBridge

section Upper
open scoped BigOperators
variable {n k : ℕ} {c : Finset (Label n)} {F : Finset (Finset (Label n))}

lemma map_mask (J : Finset F) : J.image Subtype.val⊆F := by
  intro D h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact a.property

lemma find_mask {J : Finset (Finset (Label n))} (sub : J⊆F) :
    ∃ A : Finset F, A.image Subtype.val=J := by
  classical
  refine ⟨Finset.univ.filter (fun x : F=>x.val∈J),?_⟩
  ext D
  constructor
  · intro hd
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp h).2
  · intro hd
    exact Finset.mem_image.mpr ⟨⟨D,sub hd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩,rfl⟩

lemma mask_unique (ne : ∀ D∈F, (D : Finset (Label n)).Nonempty)
    (sep : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E) (J A : Finset F)
    (h : flip c (menuUnion J)=flip c (menuUnion A)) : J=A := by
  have eq := congrArg (flip c) h
  rw [flip_twice,flip_twice] at eq
  apply Finset.image_injective Subtype.val_injective
  exact blocks_union_unique ne sep (map_mask J) (map_mask A) eq

lemma exact_menu_raw (K : GadgetKit c F k) (ne : ∀ D∈F,(D : Finset (Label n)).Nonempty)
    (sep : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E) (x : Finset (Label n)) :
    (rawMenus (slotJoin K sep) x).card =
      if ∃ J : Finset (Finset (Label n)), J⊆F ∧ x=flip c (J.biUnion id)
      then 2^k else 0 := by
  classical
  split_ifs with h
  · obtain ⟨J,sub,view⟩ := h
    obtain ⟨A,mask⟩ := find_mask sub
    have viewA : x=flip c (menuUnion A) := by simpa only [menuUnion,mask] using view
    have count : (Finset.univ : Finset (Finset (Fin k))).card = (rawMenus (slotJoin K sep) x).card := by
      apply Finset.card_bij (fun H _=>pick K A H)
      · intro H _
        exact mem_rawMenus.mpr ⟨join_pick_fit K sep A H,(read_pick K sep A H).trans viewA.symm⟩
      · intro A _ B _ e
        exact pick_inj_hidden K _ e
      · intro C hC
        obtain ⟨ok,read⟩ := mem_rawMenus.mp hC
        obtain ⟨A',H,rfl⟩ := pick_of_fit K sep ok
        have e : flip c (menuUnion A')=flip c (menuUnion A) :=
          (read_pick K sep A' H).symm.trans (read.trans viewA)
        have same := mask_unique ne sep A' A e
        subst A'
        exact ⟨H,Finset.mem_univ _,rfl⟩
    simpa [Fintype.card_finset] using count.symm
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨fit,view⟩ := mem_rawMenus.mp hA
    obtain ⟨J,H,rfl⟩ := pick_of_fit K sep fit
    exact h ⟨J.image Subtype.val,map_mask J,view.symm.trans (read_pick K sep J H)⟩

lemma full_cost :
    Fintype.card (Sigma (Vertices c F k)) =
      4*k + max (peak (fixedOn c F)) (((fixedOn c F).card+1)/2) +
        F.sum (fun d=>max (peak d) (d.card-2)) := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [partCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.univ_eq_attach F]
  have sumEq : (∑ d ∈ F.attach, max (peak d.val) (d.val.card-2)) =
      ∑ d ∈ F, max (peak d) (d.card-2) :=
    Finset.sum_attach F (fun d=>max (peak d) (d.card-2))
  rw [sumEq]
  simp only [Nat.cast_id, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

lemma explicit_upper (balance : BankBalanced c)
    (switch : ∀ D∈F, (D : Finset (Label n)).Nonempty ∧ BankBalanced (flip c D))
    (sep : ∀ D∈F,∀ E∈F,D≠E→Disjoint D E) :
    ∃ (q : ℕ) (B : Finset (Fin 3→ℕ)),
      B.card = 4*k + max (peak (fixedOn c F)) (((fixedOn c F).card+1)/2) +
        F.sum (fun d=>max (peak d) (d.card-2)) ∧
      (∀ t∈B,∀ i,t i<n+q) ∧
      (∀ i j,(B.filter (fun t=>t i=j)).card ≤ (if j<n then 1 else 2)) ∧
      ∀ x : Finset (Label n), cardChoices B n q x =
        if ∃ J : Finset (Finset (Label n)), J⊆F ∧ x=flip c (J.biUnion id)
        then 2^k else 0 := by
  classical
  obtain ⟨K⟩ := kit_made (k:=k) balance switch
  let A := pick K ∅ ∅
  have view : rawRead (slotJoin K sep) A=c := by
    rw [read_pick]
    simp [menuUnion,flip_empty]
  obtain ⟨q,B,count,limit,bound,table⟩ :=
    show_realization (slotJoin K sep) (join_injective K.slot _ _ _ K.distinct)
      (join_pick_fit K sep ∅ ∅) (view.symm ▸ balance)
  rw [full_cost] at count
  exact ⟨q,B,count,limit,bound,fun x=>(table x).trans (exact_menu_raw K (fun D h=>(switch D h).1) sep x)⟩

end Upper

end
end PEqualNP.Outside.L_lib_2497_aux

open PEqualNP.Outside.L_lib_2497_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_2497 : (letI : ∀ A : Prop, Decidable A := Classical.propDecidable
∀ (n k v : Nat),
  let P := Fin 3 × Fin n
  let T := Fin 3 → Nat
  let flip := fun (a d : Finset P) => (a \ d) ∪ (d \ a)
  let bank := fun (a : Finset P) (i : Fin 3) => (a.filter (fun p => p.1 = i)).card
  let balanced := fun (a : Finset P) => ∀ i : Fin 3, bank a i = bank a 0
  let peak := fun (a : Finset P) => max (bank a 0) (max (bank a 1) (bank a 2))
  ∀ (c : Finset P) (F : Finset (Finset P)),
    balanced c → (∀ d ∈ F, d.Nonempty ∧ balanced (flip c d)) →
    (∀ d ∈ F, ∀ e ∈ F, d ≠ e → Disjoint d e) →
    let fixedOn := c \ F.biUnion id
    let price := 4*k + max (peak fixedOn) ((fixedOn.card+1)/2) +
      F.sum (fun d => max (peak d) (d.card-2))
    (∃ (q : Nat) (B : Finset T), B.card ≤ v ∧
      (∀ t ∈ B, ∀ i, t i < n+q) ∧
      (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 2) ∧
      ∀ x : Finset P,
        (B.powerset.filter (fun W => ∀ (i : Fin 3) (j : Nat),
          (W.filter (fun t => t i = j)).card =
            if (∃ a : Fin n, (i,a) ∈ x ∧ a.val = j) ∨ (n ≤ j ∧ j < n+q)
              then 1 else 0)).card =
        if ∃ J ∈ F.powerset, x = flip c (J.biUnion id) then 2^k else 0) ↔ price ≤ v) := by

  classical
  intro n k v P T reverse bank balanced pmax c F base each separate fixedMenu price
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have revEq (a d : Finset P) : reverse a d=standardFlip a d := by
    ext x
    simp only [reverse,standardFlip,L_lib_2497_aux.flip,Finset.mem_union,Finset.mem_sdiff]
  have bankEq (a : Finset P) (i : Fin 3) : bank a i=bankCount a i := by
    unfold bank bankCount
    exact congrArg Finset.card (Finset.ext fun p => by simp only [Finset.mem_filter])
  have maxEq (a : Finset P) : pmax a=peak a := by
    unfold pmax peak
    rw [bankEq,bankEq,bankEq]
  have fixedEq : fixedMenu=fixedOn c F := by
    unfold fixedMenu fixedOn
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_biUnion]
    rfl
  have priceEq : price =
      4*k+max (peak (fixedOn c F)) (((fixedOn c F).card+1)/2)+
        F.sum (fun d=>max (peak d) (d.card-2)) := by
    unfold price
    simp only [fixedEq,maxEq]
  have balanceEq (a : Finset P) : balanced a ↔ BankBalanced a := by
    unfold balanced BankBalanced
    simp only [bankEq]
  have init := (balanceEq c).mp base
  have turn (d : Finset P) (h : d∈F) : d.Nonempty ∧ BankBalanced (standardFlip c d) :=
    ⟨(each d h).1,revEq c d ▸ (balanceEq (reverse c d)).mp (each d h).2⟩
  have standardJoin (J : Finset (Finset P)) :
      J.biUnion id =
        standardUnion J := by
    ext x
    simp only [standardUnion,Finset.mem_biUnion]
    rfl
  have setting (x : Finset P) :
      (∃ J ∈ F.powerset, x = reverse c (J.biUnion id)) ↔
      (∃ J : Finset (Finset P), J⊆F ∧ x=standardFlip c (standardUnion J)) := by
    simp only [Finset.mem_powerset,revEq,standardJoin]
  have filterCellEq (B : Finset T) (i : Fin 3) (j : ℕ) :
      B.filter (fun t=>t i=j) = filterCell B i j := by
    unfold filterCell
    ext t
    simp only [Finset.mem_filter]
  have bounds (B : Finset T) :
      (∀ i j, (B.filter (fun t=>t i=j)).card ≤ if j<n then 1 else 2) ↔ standardBound B n := by
    unfold standardBound
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    have vEq : (if j<n then 1 else 2)=boundCell n j := by
      unfold boundCell
      exact ite_instances _ _ Iff.rfl _ _
    exact Iff.of_eq (congrArg₂ (fun a b : ℕ=>a≤b) (congrArg Finset.card (filterCellEq B i j)) vEq)
  have countEq (q : ℕ) (B : Finset T) (x : Finset P) :
      (B.powerset.filter (fun W => ∀ (i : Fin 3) (j : Nat),
        (W.filter (fun t => t i=j)).card =
          if (∃ a : Fin n, (i,a)∈x ∧ a.val=j) ∨ (n≤j ∧ j<n+q) then 1 else 0)).card =
        cardChoices B n q x := by
    unfold cardChoices
    exact congrArg Finset.card (Finset.ext fun W=>by
      simp only [Finset.mem_filter]
      refine and_congr_right ?_
      intro _
      refine forall_congr' (fun i=>forall_congr' (fun j=>?_))
      apply Iff.of_eq
      apply congrArg₂ (fun a b : ℕ=>a=b)
      · exact congrArg Finset.card (filterCellEq W i j)
      · exact ite_instances _ _ Iff.rfl _ _)
  constructor
  · rintro ⟨q,B,hv,limit,bounded,table⟩
    rw [priceEq]
    apply Nat.le_trans ?_ hv
    apply explicit_lower (k:=k) limit ((bounds B).mp bounded) (fun d h=>(each d h).1) separate
    intro x
    exact (countEq q B x).symm.trans ((table x).trans (ite_instances _ _ (setting x) _ _))
  · intro lePrice
    rw [priceEq] at lePrice
    obtain ⟨q,B,size,limit,bounded,table⟩ := explicit_upper (k:=k) init turn separate
    refine ⟨q,B,size ▸ lePrice,limit,(bounds B).mpr bounded,?_⟩
    intro x
    exact (countEq q B x).trans ((table x).trans (ite_instances _ _ (setting x).symm _ _))
