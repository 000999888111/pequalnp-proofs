import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2905_aux

abbrev Q := Fin 3
abbrev P := Equiv.Perm Q
abbrev Shore (n : Nat) := Fin n ⊕ Fin n
abbrev Word (n : Nat) := Shore n → Q
abbrev Witness (n : Nat) := (P × Fin n) ⊕ P
abbrev Menu (n : Nat) := P × Option (Fin n)

def avoids {X : Type*} (x m : X → Q) : Prop := ∀ v, x v≠m v

def crown {n : Nat} (x : Word n) : Prop :=
  ∀ i j : Fin n, i≠j → x (Sum.inl i)≠x (Sum.inr j)

def defect {n : Nat} (p : P) (i : Fin n) : Word n :=
  Sum.elim (fun j => if j=i then p 2 else p 0)
    (fun j => if j=i then p 2 else p 1)

def splitWord {n : Nat} (p : P) : Word n :=
  Sum.elim (fun _ => p 0) (fun j => if j.val=0 then p 1 else p 2)

def witnessWord {n : Nat} : Witness n → Word n :=
  Sum.elim (fun z => defect z.1 z.2) splitWord

def menuWord {n : Nat} (z : Menu n) : Word n :=
  Sum.elim (fun j => if z.2=some j then z.1 2 else z.1 1)
    (fun j => if z.2=some j then z.1 2 else z.1 0)

def swapL (p : P) : P := (Equiv.swap 0 2).trans p
def swapR (p : P) : P := (Equiv.swap 1 2).trans p

theorem perm_card : Fintype.card P=6 := by decide
theorem witness_card (n : Nat) : Fintype.card (Witness n)=6*(n+1) := by
  simp only [Witness,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,perm_card]
  omega
theorem menu_card (n : Nat) : Fintype.card (Menu n)=6*(n+1) := by
  simp [Menu,perm_card,Nat.add_comm]

theorem witness_crown {n : Nat} (w : Witness n) : crown (witnessWord w) := by
  cases w with
  | inl z =>
    obtain ⟨p,k⟩ := z
    intro i j ne
    by_cases hi : i=k <;> by_cases hj : j=k
    · exact (ne (hi.trans hj.symm)).elim
    · simp [witnessWord,defect,hi,hj]
    · simp [witnessWord,defect,hi,hj]
    · simp [witnessWord,defect,hi,hj]
  | inr p =>
    intro i j _
    by_cases h : j.val=0
    · simp [witnessWord,splitWord,h]
    · simp [witnessWord,splitWord,h]

theorem palette {a b c : Q} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ p : P, p 0=a ∧ p 1=b ∧ p 2=c := by
  have h : ∀ a b c : Q, a≠b → a≠c → b≠c → ∃ p : P, p 0=a ∧ p 1=b ∧ p 2=c := by decide +kernel
  exact h a b c ab ac bc

theorem third_unique (p : P) (c : Q) (h1 : c≠p 0) (h2 : c≠p 1) : c=p 2 := by
  obtain ⟨i,rfl⟩ := p.surjective c
  fin_cases i <;> simp_all

theorem remaining (a b : Q) (ab : a≠b) :
    ∃ c : Q, c≠a ∧ c≠b ∧ ∀ d : Q, d≠a → d≠b → d=c := by
  have h : ∀ a b : Q, a≠b → ∃ c : Q, c≠a ∧ c≠b ∧ ∀ d : Q, d≠a → d≠b → d=c := by decide
  exact h a b ab

theorem outside_three {n : Nat} (hn : 6≤n) (i j k : Fin n) :
    ∃ v : Fin n, v≠i ∧ v≠j ∧ v≠k := by
  classical
  let S : Finset (Fin n) := {i,j,k}
  have sz : S.card≤3 := by
    exact (Finset.card_insert_le _ _).trans (by have h := Finset.card_insert_le j ({k} : Finset (Fin n)); simp at h; omega)
  have h : 0 < ((Finset.univ : Finset (Fin n)) \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp h
  refine ⟨v,?_⟩
  simpa [S] using (Finset.mem_sdiff.mp hv).2

theorem crown_shape {n : Nat} (hn : 6≤n) {x : Word n} (ok : crown x) :
    (∃ p i, x=defect p i) ∨
    (∃ p : P, (∀ i, x (Sum.inl i)=p 0) ∧ ∀ j, x (Sum.inr j)≠p 0) ∨
    (∃ p : P, (∀ j, x (Sum.inr j)=p 1) ∧ ∀ i, x (Sum.inl i)≠p 1) := by
  classical
  let z : Fin n := ⟨0,by omega⟩
  by_cases shares : ∃ i j : Fin n, x (Sum.inl i)=x (Sum.inr j)
  · obtain ⟨i,j,e⟩ := shares
    have eq : i=j := by by_contra ne; exact ok _ _ ne e
    subst j
    obtain ⟨w,wi,_,_⟩ := outside_three hn i i i
    let c := x (Sum.inl i)
    let a := x (Sum.inl w)
    let b := x (Sum.inr w)
    have outL (u : Fin n) (hu : u≠i) : x (Sum.inl u)≠c := fun h => ok u i hu (h.trans e)
    have outR (u : Fin n) (hu : u≠i) : x (Sum.inr u)≠c := (ok i u hu.symm).symm
    have lMono (u v : Fin n) (ui : u≠i) (vi : v≠i) : x (Sum.inl u)=x (Sum.inl v) := by
      by_contra differ
      obtain ⟨j,ji,ju,jv⟩ := outside_three hn i u v
      obtain ⟨e,ec,_,uni⟩ := remaining _ _ differ
      have ⟨_,_,uni'⟩ := remaining _ _ differ
      have h1 := uni _ (outL u ui).symm (outL v vi).symm
      have h2 := uni _ (ok u j ju.symm).symm (ok v j jv.symm).symm
      exact outR j ji (h2.trans h1.symm)
    have rMono (u v : Fin n) (ui : u≠i) (vi : v≠i) : x (Sum.inr u)=x (Sum.inr v) := by
      by_contra differ
      obtain ⟨j,ji,ju,jv⟩ := outside_three hn i u v
      obtain ⟨q,_,_,uni⟩ := remaining _ _ differ
      have h1 := uni _ (outR u ui).symm (outR v vi).symm
      have h2 := uni _ (ok j u ju) (ok j v jv)
      exact outL j ji (h2.trans h1.symm)
    obtain ⟨v,vi,vw,_⟩ := outside_three hn i w w
    have ab : a≠b := fun h => ok w v vw.symm (h.trans (rMono v w vi wi).symm)
    obtain ⟨p,pa,pb,pc⟩ := palette ab (outL w wi) (outR w wi)
    refine Or.inl ⟨p,i,?_⟩
    funext v
    cases v with
    | inl j =>
      by_cases h : j=i
      · subst j
        simp [defect,pc,c]
      · simp [defect,h,pa,a,lMono j w h wi]
    | inr j =>
      by_cases h : j=i
      · subst j
        simp [defect,pc,c,e]
      · simp [defect,h,pb,b,rMono j w h wi]
  · have no (i j : Fin n) : x (Sum.inl i)≠x (Sum.inr j) := fun e => shares ⟨i,j,e⟩
    by_cases mono : ∀ i, x (Sum.inl i)=x (Sum.inl z)
    · let a := x (Sum.inl z)
      let b := x (Sum.inr z)
      obtain ⟨c,ac,bc,_⟩ := remaining _ _ (no z z)
      obtain ⟨p,pa,_,_⟩ := palette (no z z) ac.symm bc.symm
      exact Or.inr (Or.inl ⟨p,fun i => (mono i).trans pa.symm,fun j => pa.symm ▸ (no z j).symm⟩)
    · push Not at mono
      obtain ⟨i,ne⟩ := mono
      obtain ⟨b,bi,bz,uniq⟩ := remaining _ _ ne
      obtain ⟨p,_,pb,_⟩ := palette (no i z) ne (no z z).symm
      refine Or.inr (Or.inr ⟨p,?_,?_⟩)
      · intro j
        exact (uniq _ (no i j).symm (no z j).symm).trans
          ((uniq _ (no i z).symm (no z z).symm).symm.trans pb.symm)
      · intro j
        exact pb.symm ▸ no j z


noncomputable def menuHits {n : Nat} (x : Word n) : Finset (Menu n) := by
  classical
  exact Finset.univ.filter (fun p => avoids x (menuWord p))

theorem mem_menu {n : Nat} {x : Word n} {z : Menu n} :
    z∈menuHits x ↔ avoids x (menuWord z) := by simp [menuHits]

theorem swapL_vals (p : P) : swapL p 0=p 2 ∧ swapL p 1=p 1 ∧ swapL p 2=p 0 := by
  simp [swapL,Equiv.swap_apply_of_ne_of_ne]
theorem swapR_vals (p : P) : swapR p 0=p 0 ∧ swapR p 1=p 2 ∧ swapR p 2=p 1 := by
  simp [swapR,Equiv.swap_apply_of_ne_of_ne]

theorem perm_ne (p : P) (i j : Q) (h : i≠j) : p i≠p j := p.injective.ne h

theorem perm01 (p : P) : p 0≠p 1 := perm_ne p _ _ (by decide)
theorem perm02 (p : P) : p 0≠p 2 := perm_ne p _ _ (by decide)
theorem perm12 (p : P) : p 1≠p 2 := perm_ne p _ _ (by decide)

theorem swapL_ne (p : P) : swapL p≠p := by
  intro h
  have e := congrArg (fun q : P => q 0) h
  exact (perm02 p) (e.symm.trans (swapL_vals p).1)
theorem swapR_ne (p : P) : swapR p≠p := by
  intro h
  have e := congrArg (fun q : P => q 1) h
  exact (perm12 p) (e.symm.trans (swapR_vals p).2.1)
theorem swap_ne (p : P) : swapL p≠swapR p := by
  intro h
  have e := congrArg (fun q : P => q 0) h
  exact (perm02 p) (((swapR_vals p).1.symm.trans e.symm).trans (swapL_vals p).1)

theorem defect_menu {n : Nat} (p : P) (i : Fin n) :
    n+2 ≤ (menuHits (defect p i)).card := by
  classical
  let S := ((Finset.univ : Finset (Fin n)).erase i).image (fun j => (p,some j))
  let T : Finset (Menu n) := {(p,none),(swapL p,some i),(swapR p,some i)}
  have sc : S.card=n-1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (fun u v eq => Option.some.inj (congrArg (fun z : Menu n => z.2) eq)),
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  have tc : T.card=3 := by
    have d : (swapL p,some i) ≠ (swapR p,some i) := fun eq => swap_ne p (congrArg Prod.fst eq)
    simp [T,d]
  have dj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z hs ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have neq := Finset.ne_of_mem_erase hj
    simpa [T,neq] using ht
  have hS : S ⊆ menuHits (defect p i) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have neq := Finset.ne_of_mem_erase hj
    apply mem_menu.mpr
    intro v
    cases v with
    | inl v =>
      by_cases v1 : v=i <;> by_cases v2 : v=j
      · exact (neq (v2.symm.trans v1)).elim
      · simpa [defect,menuWord,v1,v2,neq,Ne.symm neq] using (perm12 p).symm
      · simpa [defect,menuWord,v1,v2,neq,Ne.symm neq] using perm02 p
      · simpa [defect,menuWord,v1,v2,Ne.symm v2] using perm01 p
    | inr v =>
      by_cases v1 : v=i <;> by_cases v2 : v=j
      · exact (neq (v2.symm.trans v1)).elim
      · simpa [defect,menuWord,v1,v2,neq,Ne.symm neq] using (perm02 p).symm
      · simpa [defect,menuWord,v1,v2,neq,Ne.symm neq] using perm12 p
      · simpa [defect,menuWord,v1,v2,Ne.symm v2] using (perm01 p).symm
  have hT : T ⊆ menuHits (defect p i) := by
    intro z hz
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> apply mem_menu.mpr <;> intro v <;> cases v with
    | inl v =>
      all_goals
        by_cases h : v=i <;> have hh : (i=v) ↔ (v=i) := eq_comm <;>
          simp [defect,menuWord,h,hh,swapL_vals,swapR_vals,perm01,perm02,perm12,
            Ne.symm (perm01 p),Ne.symm (perm02 p),Ne.symm (perm12 p)]
    | inr v =>
      all_goals
        by_cases h : v=i <;> have hh : (i=v) ↔ (v=i) := eq_comm <;>
          simp [defect,menuWord,h,hh,swapL_vals,swapR_vals,perm01,perm02,perm12,
            Ne.symm (perm01 p),Ne.symm (perm02 p),Ne.symm (perm12 p)]
  have b := Finset.card_le_card (Finset.union_subset hS hT)
  rw [Finset.card_union_of_disjoint dj,sc,tc] at b
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  omega

theorem mono_left_menu {n : Nat} (p : P) (x : Word n)
    (mono : ∀ i, x (Sum.inl i)=p 0) (outside : ∀ i, x (Sum.inr i)≠p 0) :
    n+2 ≤ (menuHits x).card := by
  classical
  let select (j : Fin n) := if x (Sum.inr j)=p 2 then swapR p else p
  let S : Finset (Menu n) := Finset.univ.image (fun j => (select j,some j))
  let T : Finset (Menu n) := {(p,none),(swapR p,none)}
  have dj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    simp [T] at ht
  have sc : S.card=n := by
    unfold S
    rw [Finset.card_image_of_injective _ (fun v w eq => Option.some.inj (congrArg (fun z : Menu n => z.2) eq)),
      Finset.card_univ,Fintype.card_fin]
  have tc : T.card=2 := by simp [T,Ne.symm (swapR_ne p)]
  have hS : S⊆menuHits x := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    apply mem_menu.mpr
    intro v
    cases v with
    | inl i =>
      by_cases eq : j=i
      · subst i
        by_cases h : x (Sum.inr j)=p 2 <;> simp [select,menuWord,mono,h,swapR_vals]
      · by_cases h : x (Sum.inr j)=p 2 <;> simp [select,menuWord,mono,h,eq,swapR_vals]
    | inr i =>
      by_cases eq : j=i
      · subst i
        by_cases h : x (Sum.inr j)=p 2
        · simp [select,menuWord,h,swapR_vals,Ne.symm (perm12 p)]
        · simpa [select,menuWord,h] using h
      · by_cases h : x (Sum.inr j)=p 2 <;>
          simpa [select,menuWord,h,eq,swapR_vals] using outside i
  have hT : T⊆menuHits x := by
    intro z hz
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> apply mem_menu.mpr <;> intro v <;> cases v with
    | inl i => all_goals simp [menuWord,mono,perm01,perm02,swapR_vals]
    | inr i => all_goals simpa [menuWord,swapR_vals] using outside i
  have b := Finset.card_le_card (Finset.union_subset hS hT)
  rwa [Finset.card_union_of_disjoint dj,sc,tc] at b

theorem mono_right_menu {n : Nat} (p : P) (x : Word n)
    (mono : ∀ i, x (Sum.inr i)=p 1) (outside : ∀ i, x (Sum.inl i)≠p 1) :
    n+2 ≤ (menuHits x).card := by
  classical
  let phase := (Equiv.swap 0 1 : P)
  let theta : Menu n → Menu n := fun z => (phase.trans z.1,z.2)
  let flip : Word n := fun v => x (Equiv.sumComm _ _ v)
  have pm : ∀ i, flip (Sum.inl i)=(phase.trans p) 0 := by simp [flip,phase,mono]
  have po : ∀ i, flip (Sum.inr i)≠(phase.trans p) 0 := by simpa [flip,phase] using outside
  have inject : Function.Injective theta := by
    intro u v eq
    have same := congrArg (fun z : Menu n => z.2) eq
    refine Prod.ext ?_ same
    have h := congrArg Prod.fst eq
    change phase.trans u.1=phase.trans v.1 at h
    apply Equiv.ext
    intro a
    simpa using congrArg (fun e : P => e (phase.symm a)) h
  have sub : (menuHits flip).image theta ⊆ menuHits x := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    apply mem_menu.mpr
    intro v
    cases v with
    | inl i =>
      have h := mem_menu.mp hq (Sum.inr i)
      by_cases is : q.2=some i <;> simpa [flip,theta,phase,menuWord,is,Equiv.swap_apply_of_ne_of_ne] using h
    | inr i =>
      have h := mem_menu.mp hq (Sum.inl i)
      by_cases is : q.2=some i <;> simpa [flip,theta,phase,menuWord,is,Equiv.swap_apply_of_ne_of_ne] using h
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inject] at b
  exact (mono_left_menu _ _ pm po).trans b

theorem menu_lower {n : Nat} (hn : 6≤n) {x : Word n} (ok : crown x) :
    n+2 ≤ (menuHits x).card := by
  rcases crown_shape hn ok with ⟨p,i,rfl⟩|⟨p,h₁,h₂⟩|⟨p,h₁,h₂⟩
  · exact defect_menu p i
  · exact mono_left_menu p x h₁ h₂
  · exact mono_right_menu p x h₁ h₂


theorem perm_ext01 (p q : P) (a : p 0=q 0) (b : p 1=q 1) : p=q := by
  apply Equiv.ext
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact third_unique q (p 2) (a ▸ (perm02 p).symm) (b ▸ (perm12 p).symm)

theorem perm_ext02 (p q : P) (a : p 0=q 0) (b : p 2=q 2) : p=q := by
  apply perm_ext01 p q a
  have h := third_unique (swapR q) (p 1)
  exact (h (by simpa [swapR_vals,← a] using (perm01 p).symm)
    (by simpa [swapR_vals,← b] using perm12 p)).trans (swapR_vals q).2.2

theorem perm_cases (p : P) (c : Q) : c=p 0 ∨ c=p 1 ∨ c=p 2 := by
  by_cases h : c=p 0
  · exact Or.inl h
  by_cases g : c=p 1
  · exact Or.inr (Or.inl g)
  exact Or.inr (Or.inr (third_unique p c h g))

theorem perm_two (p q : P) (h : q 0≠p 1) (g : q 1≠p 0) :
    q=p ∨ q=swapL p ∨ q=swapR p := by
  rcases perm_cases p (q 0) with a|a|a
  · rcases perm_cases p (q 1) with b|b|b
    · exact (g b).elim
    · exact Or.inl (perm_ext01 q p a b)
    · exact Or.inr (Or.inr (perm_ext01 q _ (a.trans (swapR_vals p).1.symm)
        (b.trans (swapR_vals p).2.1.symm)))
  · exact (h a).elim
  · rcases perm_cases p (q 1) with b|b|b
    · exact (g b).elim
    · exact Or.inr (Or.inl (perm_ext01 q _ (a.trans (swapL_vals p).1.symm)
        (b.trans (swapL_vals p).2.1.symm)))
    · exact (perm01 q (a.trans b.symm)).elim

def fits {n : Nat} (L R : Fin n → Q) (p : P) (i : Fin n) : Prop :=
  (∀ j, j≠i → L j≠p 0 ∧ R j≠p 1) ∧ L i≠p 2 ∧ R i≠p 2

noncomputable def defectHits {n : Nat} (L R : Fin n → Q) : Finset (P × Fin n) := by
  classical
  exact Finset.univ.filter (fun z => fits L R z.1 z.2)

theorem mem_defect {n : Nat} {L R : Fin n→Q} {z : P × Fin n} :
    z∈defectHits L R ↔ fits L R z.1 z.2 := by simp [defectHits]

theorem fits_avoid {n : Nat} (L R : Fin n→Q) (p : P) (i : Fin n) :
    fits L R p i ↔ avoids (defect p i) (Sum.elim L R) := by
  constructor
  · rintro ⟨away,l,r⟩ v
    cases v with
    | inl j =>
      by_cases h : j=i
      · subst j
        simpa [defect] using l.symm
      · simpa [defect,h] using (away j h).1.symm
    | inr j =>
      by_cases h : j=i
      · subst j
        simpa [defect] using r.symm
      · simpa [defect,h] using (away j h).2.symm
  · intro h
    refine ⟨fun j ne => ⟨?_,?_⟩,?_,?_⟩
    · simpa [defect,ne] using (h (Sum.inl j)).symm
    · simpa [defect,ne] using (h (Sum.inr j)).symm
    · simpa [defect] using (h (Sum.inl i)).symm
    · simpa [defect] using (h (Sum.inr i)).symm

theorem card_le_of_inj {T U : Type*} [Fintype U] (s : Finset T) (g : T→U)
    (h : Set.InjOn g ↑s) : s.card ≤ Fintype.card U := by
  classical
  simpa [Finset.card_image_of_injOn h] using Finset.card_le_univ (s.image g)

theorem defect_const {n : Nat} (hn : 6≤n) (L R : Fin n→Q)
    (hL : ∃ a, ∀ i, L i=a) : (defectHits L R).card ≤ n := by
  classical
  obtain ⟨a,ha⟩ := hL
  have main {p i} (h : fits L R p i) : p 1=a := by
    obtain ⟨j,ji,_,_⟩ := outside_three hn i i i
    rcases perm_cases p a with e|e|e
    · exact ((h.1 j ji).1 ((ha j).trans e)).elim
    · exact e.symm
    · exact (h.2.1 ((ha i).trans e)).elim
  by_cases hr : ∃ j, R j=a
  · obtain ⟨j,hj⟩ := hr
    have fix {p i} (h : fits L R p i) : i=j := by
      by_contra ne
      exact (h.1 j (Ne.symm ne)).2 (hj.trans (main h).symm)
    calc
      _ ≤ Fintype.card P := card_le_of_inj _ Prod.fst (by
        intro u hu v hv h
        exact Prod.ext h ((fix (mem_defect.mp hu)).trans (fix (mem_defect.mp hv)).symm))
      _ ≤ n := perm_card ▸ hn
  · have fix {p i} (h : fits L R p i) : p 0=R i := by
      rcases perm_cases p (R i) with e|e|e
      · exact e.symm
      · exact (hr ⟨i,e.trans (main h)⟩).elim
      · exact (h.2.2 e).elim
    refine (card_le_of_inj _ Prod.snd ?_).trans (Fintype.card_fin n).le
    intro u hu v hv uv
    have h := mem_defect.mp hu
    have g := mem_defect.mp hv
    exact Prod.ext (perm_ext01 _ _ ((fix h).trans ((congrArg R uv).trans (fix g).symm))
      ((main h).trans (main g).symm)) uv

def turn (p : P) : P := (Equiv.swap 0 1).trans p

theorem turn_vals (p : P) : turn p 0=p 1 ∧ turn p 1=p 0 ∧ turn p 2=p 2 := by
  simp [turn,Equiv.swap_apply_of_ne_of_ne]

theorem defect_const_right {n : Nat} (hn : 6≤n) (L R : Fin n→Q)
    (hR : ∃ a, ∀ i, R i=a) : (defectHits L R).card ≤ n := by
  classical
  let g : P × Fin n → P × Fin n := fun z => (turn z.1,z.2)
  have inj : Function.Injective g := by
    intro u v e
    have t := congrArg Prod.fst e
    change turn u.1=turn v.1 at t
    have same := congrArg (fun z : P × Fin n => z.2) e
    exact Prod.ext (perm_ext01 _ _
      (by simpa [turn_vals] using congrArg (fun p : P => p 1) t)
      (by simpa [turn_vals] using congrArg (fun p : P => p 0) t)) same
  have sub : (defectHits L R).image g ⊆ defectHits R L := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    have h := mem_defect.mp hu
    apply mem_defect.mpr
    refine ⟨fun j ne => ⟨?_,?_⟩,?_,?_⟩
    · simpa [g,turn_vals] using (h.1 j ne).2
    · simpa [g,turn_vals] using (h.1 j ne).1
    · simpa [g,turn_vals] using h.2.2
    · simpa [g,turn_vals] using h.2.1
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at h
  exact h.trans (defect_const hn R L hR)

theorem defect_bound {n : Nat} (hn : 6≤n) (L R : Fin n→Q) :
    (defectHits L R).card ≤ n ∨
      ∃ p h, Sum.elim L R = menuWord (p,some h) ∧ (defectHits L R).card≤n+1 := by
  classical
  by_cases lconst : ∃ a, ∀ i, L i=a
  · exact Or.inl (defect_const hn L R lconst)
  by_cases rconst : ∃ a, ∀ i, R i=a
  · exact Or.inl (defect_const_right hn L R rconst)
  by_cases heavy : ∃ p i j, i≠j ∧ fits L R p i ∧ fits L R p j
  swap
  · left
    calc
      _ ≤ Fintype.card P := card_le_of_inj _ Prod.fst (by
        intro u hu v hv same
        apply Prod.ext same
        by_contra ne
        exact heavy ⟨u.1,u.2,v.2,ne,mem_defect.mp hu,same.symm ▸ mem_defect.mp hv⟩)
      _ ≤ n := perm_card ▸ hn
  obtain ⟨p,i,j,ij,hi,hj⟩ := heavy
  have away (t : Fin n) : L t≠p 0 ∧ R t≠p 1 := by
    by_cases e : t=i
    · subst t
      exact hj.1 i ij
    · exact hi.1 t e
  have at_base (t : Fin n) (h : fits L R p t) : L t=p 1 ∧ R t=p 0 := by
    exact ⟨(third_unique (swapR p) _ (by simpa [swapR_vals] using (away t).1)
      (by simpa [swapR_vals] using h.2.1)).trans (swapR_vals p).2.2,
      (third_unique (swapL p) _ (by simpa [swapL_vals] using h.2.2)
      (by simpa [swapL_vals] using (away t).2)).trans (swapL_vals p).2.2⟩
  have choices (q : P) (t : Fin n) (h : fits L R q t) :
      q=p ∨ q=swapL p ∨ q=swapR p := by
    obtain ⟨z,zne,b⟩ : ∃ z, z≠t ∧ L z=p 1 ∧ R z=p 0 := by
      by_cases e : i=t
      · exact ⟨j,fun f => ij (e.trans f.symm),at_base j hj⟩
      · exact ⟨i,e,at_base i hi⟩
    exact perm_two _ _ (fun e => (h.1 z zne).1 (b.1.trans e.symm))
      (fun e => (h.1 z zne).2 (b.2.trans e.symm))
  have rareL : ∃ t, L t=p 2 := by
    by_contra h
    apply lconst
    refine ⟨p 1,fun t => ?_⟩
    rcases perm_cases p (L t) with e|e|e
    · exact ((away t).1 e).elim
    · exact e
    · exact (h ⟨t,e⟩).elim
  have rareR : ∃ t, R t=p 2 := by
    by_contra h
    apply rconst
    refine ⟨p 0,fun t => ?_⟩
    rcases perm_cases p (R t) with e|e|e
    · exact e
    · exact ((away t).2 e).elim
    · exact (h ⟨t,e⟩).elim
  have excL (t : Fin n) (h : fits L R (swapL p) t) :
      (∀ z, z≠t → L z=p 1) ∧ L t=p 2 ∧ R t=p 2 := by
    have a (z) (ne : z≠t) : L z=p 1 :=
      (third_unique (swapR p) _ (by simpa [swapR_vals] using (away z).1)
        (by simpa [swapR_vals,swapL_vals] using (h.1 z ne).1)).trans (swapR_vals p).2.2
    obtain ⟨z,hz⟩ := rareL
    have e : z=t := by
      by_contra ne
      exact perm12 p ((a z ne).symm.trans hz)
    exact ⟨a,e ▸ hz,third_unique p _ (by simpa [swapL_vals] using h.2.2) (away t).2⟩
  have excR (t : Fin n) (h : fits L R (swapR p) t) :
      (∀ z, z≠t → R z=p 0) ∧ L t=p 2 ∧ R t=p 2 := by
    have a (z) (ne : z≠t) : R z=p 0 :=
      (third_unique (swapL p) _ (by simpa [swapR_vals,swapL_vals] using (h.1 z ne).2)
        (by simpa [swapL_vals] using (away z).2)).trans (swapL_vals p).2.2
    obtain ⟨z,hz⟩ := rareR
    have e : z=t := by
      by_contra ne
      exact perm02 p ((a z ne).symm.trans hz)
    exact ⟨a,third_unique p _ (away t).1 (by simpa [swapR_vals] using h.2.1),e ▸ hz⟩
  have apart (t : Fin n) (b : fits L R p t) (e : L t=p 2) : False :=
    perm12 p ((at_base t b).1.symm.trans e)
  by_cases both : (∃ t, fits L R (swapL p) t) ∧ ∃ t, fits L R (swapR p) t
  · obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := both
    have tt := excL t ht
    have uu := excR u hu
    have eq : u=t := by
      by_contra ne
      exact perm12 p ((tt.1 u ne).symm.trans uu.2.1)
    subst u
    right
    refine ⟨p,t,?_,?_⟩
    · funext v
      cases v with
      | inl z =>
        by_cases h : z=t
        · subst z
          simpa [menuWord] using tt.2.1
        · simpa [menuWord,Ne.symm h] using tt.1 z h
      | inr z =>
        by_cases h : z=t
        · subst z
          simpa [menuWord] using uu.2.2
        · simpa [menuWord,Ne.symm h] using uu.1 z h
    · let g : P × Fin n → Fin n ⊕ Bool :=
        fun z => if z.1=p then Sum.inl z.2 else Sum.inr (decide (z.1=swapL p))
      have sub : (defectHits L R).image g ⊆
          (Finset.univ.erase t).disjSum (Finset.univ : Finset Bool) := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
        by_cases e : u.1=p
        · have h : u.2≠t := by
            intro h
            exact apart t (h ▸ e ▸ mem_defect.mp hu) tt.2.1
          simp [g,e,h]
        · by_cases h : u.1=swapL p <;> simp [g,e,h,swapL_ne]
      have inj : Set.InjOn g ↑(defectHits L R) := by
        rintro ⟨q,v⟩ hv ⟨q',v'⟩ hv' he
        have b := mem_defect.mp hv
        have b' := mem_defect.mp hv'
        change fits L R q v at b
        change fits L R q' v' at b'
        rcases choices q v b with e|e|e <;> subst q <;>
          rcases choices q' v' b' with e|e|e <;> subst q' <;>
          simp [g,swapL_ne,swapR_ne,swap_ne,Ne.symm (swap_ne p)] at he ⊢
        · exact he
        · have a (z) (hz : fits L R (swapL p) z) : z=t := by
            by_contra ne
            exact perm12 p ((tt.1 z ne).symm.trans (excL z hz).2.1)
          exact (a _ b).trans (a _ b').symm
        · have a (z) (hz : fits L R (swapR p) z) : z=t := by
            by_contra ne
            exact perm02 p ((uu.1 z ne).symm.trans (excR z hz).2.2)
          exact (a _ b).trans (a _ b').symm
      have h := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn inj,Finset.card_disjSum,
        Finset.card_erase_of_mem (Finset.mem_univ t),Finset.card_univ,Fintype.card_fin,
        Finset.card_univ,Fintype.card_bool] at h
      omega
  · left
    refine (card_le_of_inj _ Prod.snd ?_).trans (Fintype.card_fin n).le
    rintro ⟨q,t⟩ b ⟨q',u⟩ b' e
    change t=u at e
    subst u
    have h : fits L R q t := mem_defect.mp b
    have h' : fits L R q' t := mem_defect.mp b'
    rcases choices q t h with rfl|rfl|rfl <;> rcases choices q' t h' with rfl|rfl|rfl
    · rfl
    · exact (apart t h (excL t h').2.1).elim
    · exact (apart t h (excR t h').2.1).elim
    · exact (apart t h' (excL t h).2.1).elim
    · rfl
    · exact (both ⟨⟨t,h⟩,⟨t,h'⟩⟩).elim
    · exact (apart t h' (excR t h).2.1).elim
    · exact (both ⟨⟨t,h'⟩,⟨t,h⟩⟩).elim
    · rfl

noncomputable def splitHits {n : Nat} (m : Word n) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => avoids (splitWord p) m)

theorem mem_split {n : Nat} {m : Word n} {p : P} :
    p∈splitHits m ↔ avoids (splitWord p) m := by simp [splitHits]

def tripleHits (a b c : Q) : Finset P :=
  Finset.univ.filter (fun p => p 0≠a ∧ p 1≠b ∧ p 2≠c)

theorem triple_bound : ∀ a b c : Q, (tripleHits a b c).card ≤ 2 := by decide +kernel

theorem split_bound {n : Nat} (hn : 6≤n) (m : Word n) : (splitHits m).card ≤ 2 := by
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  apply (Finset.card_le_card (t := tripleHits (m (Sum.inl z)) (m (Sum.inr z)) (m (Sum.inr o))) ?_).trans
    (triple_bound _ _ _)
  intro p hp
  have h := mem_split.mp hp
  simp only [tripleHits,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨by simpa [splitWord] using h (Sum.inl z),
    by simpa [splitWord,z] using h (Sum.inr z),
    by simpa [splitWord,o] using h (Sum.inr o)⟩

theorem changed_split_bound {n : Nat} (hn : 6≤n) (p : P) (t : Fin n) :
    (splitHits (menuWord (p,some t))).card ≤ 1 := by
  classical
  obtain ⟨z,zt,_,_⟩ := outside_three hn t t t
  have information (q : P) (h : avoids (splitWord q) (menuWord (p,some t))) :
      q 0=p 0 ∧ (if t.val=0 then q 1 else q 2)=p 1 := by
    have a := (third_unique (swapL p) (q 0)
      (by simpa [splitWord,menuWord,swapL_vals] using h (Sum.inl t))
      (by simpa [splitWord,menuWord,swapL_vals,Ne.symm zt] using h (Sum.inl z))).trans (swapL_vals p).2.2
    refine ⟨a,?_⟩
    apply Eq.trans (third_unique (swapR p) _ ?_ ?_) (swapR_vals p).2.2
    · by_cases b : t.val=0
      · simpa [b,swapR_vals,← a] using (perm01 q).symm
      · simpa [b,swapR_vals,← a] using (perm02 q).symm
    · simpa [splitWord,menuWord,swapR_vals] using h (Sum.inr t)
  apply Finset.card_le_one.mpr
  intro q h q' h'
  obtain ⟨a,b⟩ := information _ (mem_split.mp h)
  obtain ⟨a',b'⟩ := information _ (mem_split.mp h')
  by_cases hz : t.val=0
  · exact perm_ext01 _ _ (a.trans a'.symm) (by simpa [hz] using b.trans b'.symm)
  · exact perm_ext02 _ _ (a.trans a'.symm) (by simpa [hz] using b.trans b'.symm)

noncomputable def witnessHits {n : Nat} (m : Word n) : Finset (Witness n) := by
  classical
  exact Finset.univ.filter (fun w => avoids (witnessWord w) m)

theorem mem_witness {n : Nat} {m : Word n} {w : Witness n} :
    w∈witnessHits m ↔ avoids (witnessWord w) m := by simp [witnessHits]

theorem witness_upper {n : Nat} (hn : 6≤n) (m : Word n) :
    (witnessHits m).card ≤ n+2 := by
  let L : Fin n→Q := fun t => m (Sum.inl t)
  let R : Fin n→Q := fun t => m (Sum.inr t)
  have shape : Sum.elim L R = m := by funext v; cases v <;> rfl
  have eq : witnessHits m = (defectHits L R).disjSum (splitHits m) := by
    ext w
    cases w with
    | inl z => simpa [mem_witness,mem_defect,witnessWord,shape] using (fits_avoid L R z.1 z.2).symm
    | inr p => simp [mem_witness,mem_split,witnessWord]
  rw [eq,Finset.card_disjSum]
  rcases defect_bound hn L R with a|⟨p,t,e,a⟩
  · exact Nat.add_le_add a (split_bound hn m)
  · rw [shape] at e
    rw [e]
    have b := changed_split_bound hn p t
    omega

open scoped BigOperators

def Covers (U : Type) (k : Nat) (ok : (U→Q) → Prop) : Prop :=
  ∃ m : Fin k→U→Q, ∀ x, ok x → ∃ i, avoids x (m i)

def Proper (n r : Nat) (x : Fin r × Shore n → Q) : Prop :=
  ∀ j, crown (fun u => x (j,u))

theorem pi_lower {r : Nat} {T : Type*} [DecidableEq T] (S : Fin r → Finset T) (d : Nat)
    (h : ∀ j, d ≤ (S j).card) : d^r ≤ (Fintype.piFinset S).card := by
  rw [Fintype.card_piFinset]
  simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r))) (fun j _ => h j)

theorem pi_upper {r : Nat} {T : Type*} [DecidableEq T] (S : Fin r → Finset T) (d : Nat)
    (h : ∀ j, (S j).card ≤ d) : (Fintype.piFinset S).card ≤ d^r := by
  rw [Fintype.card_piFinset]
  simpa using Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r))) (fun j _ => h j)

theorem bound_lower {n r s f N : Nat} (hn : 6≤n) {OK : (Fin s→Q)→Prop}
    (hf : ∀ k, Covers (Fin s) k OK ↔ f≤k)
    (h : Covers (Fin r × Shore n ⊕ Fin s) N
      (fun x => OK (fun v => x (Sum.inr v)) ∧ Proper n r (fun v => x (Sum.inl v)))) :
    f*(6*(n+1))^r ≤ N*(n+2)^r := by
  classical
  obtain ⟨m,hm⟩ := h
  let W := Fin r → Witness n
  let hits (i : Fin N) : Finset W := Fintype.piFinset
    (fun j => witnessHits (fun u => m i (Sum.inl (j,u))))
  let fiber (w : W) : Finset (Fin N) := Finset.univ.filter (fun i => w ∈ hits i)
  have hc (w : W) : f ≤ (fiber w).card := by
    apply (hf _).mp
    let e : ↥(fiber w) ≃ Fin (fiber w).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
    refine ⟨fun i v => m (e.symm i).val (Sum.inr v),?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := hm (Sum.elim (fun v => witnessWord (w v.1) v.2) x)
      ⟨hx,fun j => witness_crown (w j)⟩
    have mem : i ∈ fiber w := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Fintype.mem_piFinset.mpr (fun j =>
        mem_witness.mpr (fun u => hi (Sum.inl (j,u))))⟩
    exact ⟨e ⟨i,mem⟩,by simpa [avoids] using fun v => hi (Sum.inr v)⟩
  have hd (i : Fin N) : (hits i).card≤(n+2)^r :=
    pi_upper _ _ (fun _ => witness_upper hn _)
  have hcW : Fintype.card W=(6*(n+1))^r := by simp only [W,Fintype.card_fun,Fintype.card_fin,witness_card]
  have hswap : (∑ w : W, (fiber w).card) = ∑ i : Fin N, (hits i).card := by
    simp only [fiber,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  calc
    f*(6*(n+1))^r = ∑ _ : W, f := by simp [hcW,Nat.mul_comm]
    _ ≤ ∑ w : W, (fiber w).card := Finset.sum_le_sum (fun w _ => hc w)
    _ = ∑ i : Fin N, (hits i).card := hswap
    _ ≤ ∑ _ : Fin N, (n+2)^r := Finset.sum_le_sum (fun i _ => hd i)
    _ = N*(n+2)^r := by simp

theorem sampling_inequality (v a d k : Nat) (ha : 0<a) (hd : d≤a)
    (hk : (4*v+1)*a≤k*d) : 3^(2*v)*(a-d)^k < a^k := by
  have a0 : (0:ℝ)<a := by exact_mod_cast ha
  have d0 : (0:ℝ)≤d := by positivity
  have da : (d:ℝ)≤a := by exact_mod_cast hd
  have ka : (4*(v:ℝ)+1)*(a:ℝ)≤(k:ℝ)*d := by exact_mod_cast hk
  have htime : 4*(v:ℝ)+1≤(k:ℝ)*d/a := (le_div_iff₀ a0).mpr ka
  have hpow : ((1-(d:ℝ)/a)^k)≤Real.exp (-((k:ℝ)*d/a)) := by
    have b : (0:ℝ)≤1-(d:ℝ)/a := sub_nonneg.mpr ((div_le_iff₀ a0).mpr (by simpa using da))
    have h := pow_le_pow_left₀ b (Real.one_sub_le_exp_neg ((d:ℝ)/a)) k
    rw [← Real.exp_nat_mul] at h
    exact h.trans_eq (congrArg Real.exp (by ring))
  have hthree : (3:ℝ)^(2*v)≤Real.exp (4*(v:ℝ)) := by
    have h : (3:ℝ)≤Real.exp 2 := calc
      (3:ℝ) = 2+1 := by norm_num
      _ ≤ Real.exp 2 := Real.add_one_le_exp 2
    calc
      _ ≤ Real.exp 2 ^ (2*v) := pow_le_pow_left₀ (by norm_num) h _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  have hlt : (3:ℝ)^(2*v) * (1-(d:ℝ)/a)^k < 1 := calc
    _ ≤ Real.exp (4*(v:ℝ)) * Real.exp (-((k:ℝ)*d/a)) :=
      mul_le_mul hthree hpow (pow_nonneg (sub_nonneg.mpr ((div_le_iff₀ a0).mpr (by simpa using da))) _) (by positivity)
    _ = Real.exp (4*(v:ℝ)-((k:ℝ)*d/a)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have main : (3:ℝ)^(2*v)*((a:ℝ)-d)^k < (a:ℝ)^k := by
    have e : (a:ℝ)*(1-(d:ℝ)/a)=(a:ℝ)-d := by field_simp
    simp only [← e,mul_pow]
    calc
      _ = (a:ℝ)^k*((3:ℝ)^(2*v)*(1-(d:ℝ)/a)^k) := by ring
      _ < _ := by simpa using mul_lt_mul_of_pos_left hlt (pow_pos a0 k)
  exact_mod_cast (show (3:ℝ)^(2*v)*((a-d : Nat):ℝ)^k < (a:ℝ)^k by
    simpa [Nat.cast_sub hd] using main)

theorem bound_upper {n r k : Nat} (hn : 6≤n)
    (hk : (4*n*r+1)*(6*(n+1))^r≤k*(n+2)^r) :
    Covers (Fin r × Shore n) k (Proper n r) := by
  classical
  let W := Fin r → Menu n
  let WordV := Fin r × Shore n → Q
  let a := (6*(n+1))^r
  let d := (n+2)^r
  let good (x : WordV) : Finset W := Fintype.piFinset
    (fun j => menuHits (fun u => x (j,u)))
  let bad (x : WordV) : Finset (Fin k→W) := Fintype.piFinset
    (fun _ => Finset.univ \ good x)
  let legal : Finset WordV := Finset.univ.filter (Proper n r)
  have ac : Fintype.card W=a := by simp only [W,a,Fintype.card_fun,Fintype.card_fin,menu_card]
  have ha : 0<a := by dsimp [a]; positivity
  have hd : d≤a := by
    apply Nat.pow_le_pow_left
    omega
  have lc : legal.card ≤ 3^(2*(n*r)) := by
    have h := Finset.card_le_univ legal
    have c : Fintype.card WordV=3^(2*(n*r)) := by simp [WordV,Shore,Q]; ring_nf
    exact h.trans c.le
  have bc (x : WordV) (hx : x∈legal) : (bad x).card ≤ (a-d)^k := by
    have h := (Finset.mem_filter.mp hx).2
    have g : d≤(good x).card := pi_lower _ _ (fun j => menu_lower hn (h j))
    apply (pi_upper _ _ ?_)
    intro j
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,ac]
    exact Nat.sub_le_sub_left g a
  have hh : (legal.biUnion bad).card < Fintype.card (Fin k→W) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ac]
    apply (Finset.card_biUnion_le_card_mul _ _ _ bc).trans_lt
    apply (Nat.mul_le_mul_right _ lc).trans_lt
    apply sampling_inequality _ _ _ _ ha hd
    simpa only [a,d,Nat.mul_assoc] using hk
  obtain ⟨sample,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (legal.biUnion bad).card < (Finset.univ : Finset (Fin k→W)).card by simpa using hh)
  refine ⟨fun i v => menuWord (sample i v.1) v.2,?_⟩
  intro x hx
  have lm : x∈legal := by simp [legal,hx]
  have fail : sample∉bad x := fun h => hs (Finset.mem_biUnion.mpr ⟨x,lm,h⟩)
  by_contra h
  apply fail
  apply Fintype.mem_piFinset.mpr
  intro i
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro g
  exact h ⟨i,fun v => mem_menu.mp (Fintype.mem_piFinset.mp g v.1) v.2⟩

theorem combine {V F : Type} {k f : Nat} {R : (V→Q)→Prop} {S : (F→Q)→Prop}
    (a : Covers V k R) (b : Covers F f S) :
    Covers (V ⊕ F) (k*f) (fun x => S (fun v => x (Sum.inr v)) ∧ R (fun v => x (Sum.inl v))) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  let e : Fin k × Fin f ≃ Fin (k*f) := finProdFinEquiv
  refine ⟨fun i => Sum.elim (m (e.symm i).1) (n (e.symm i).2),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hm _ hx.2
  obtain ⟨j,hj⟩ := hn _ hx.1
  refine ⟨e (i,j),?_⟩
  intro v
  cases v with
  | inl w => simpa using hi w
  | inr w => simpa using hj w

end PEqualNP.Outside.L_lib_2905_aux

open PEqualNP.Outside.L_lib_2905_aux in
theorem PEqualNP.Outside.L_lib_2905 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n r s : Nat), 6 ≤ n →
  let Q := Fin 3
  let F := Fin s
  let V := Fin r × (Fin n ⊕ Fin n)
  let X := V ⊕ F
  let A := 6*(n+1)
  let D := n+2
  let covers := fun (U : Type) (k : Nat) (ok : (U → Q) → Prop) =>
    ∃ miss : Fin k → U → Q, ∀ x, ok x → ∃ i, ∀ v, x v ≠ miss i v
  ∀ (P : (F → Q) → Prop) (f : Nat), (∀ k, covers F k P ↔ f ≤ k) →
    let ok := fun x : X → Q => P (fun v => x (.inr v)) ∧
      ∀ (j : Fin r) (u v : Fin n), u ≠ v →
        x (.inl (j, .inl u)) ≠ x (.inl (j, .inr v))
    (∀ N, covers X N ok → f*A^r ≤ N*D^r) ∧
      (∀ k, (4*n*r+1)*A^r ≤ k*D^r → covers X (k*f) ok) := by
  intro n r s hn
  dsimp only
  intro P f hf
  constructor
  · intro N h
    exact bound_lower hn hf h
  · intro k hk
    exact combine (bound_upper hn hk) ((hf f).mpr le_rfl)
