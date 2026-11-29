import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3300
open Finset
abbrev Word (q n : Nat) := Fin n → Fin q
abbrev Entry (q n : Nat) := Word q n × Nat
variable {q n : Nat}

noncomputable def agree (x y : Word q n) : Finset (Fin n) :=
  @Finset.filter _ (fun i => x i = y i) (fun _ => Classical.propDecidable _) univ
noncomputable def hits (x y : Word q n) := (agree x y).card
noncomputable def miss (x y : Word q n) := univ \ agree x y
noncomputable def dist (x y : Word q n) := n - hits x y
def total (A : Finset (Entry q n)) := A.sum (fun p => p.2)
def valid (A : Finset (Entry q n)) :=
  (∀ p ∈ A, 0 < p.2) ∧ (∀ p ∈ A, ∀ z ∈ A, p ≠ z → ∀ i, p.1 i ≠ z.1 i)
def rejects (A : Finset (Entry q n)) (y : Word q n) := ∀ p ∈ A, p.2 ≤ hits p.1 y
noncomputable def bound (A : Finset (Entry q n)) (w : Word q n) := A.sup (fun p => p.2 - dist p.1 w)

@[simp] theorem mem_agree {x y : Word q n} {i : Fin n} : i ∈ agree x y ↔ x i = y i := by
  simp [agree]
@[simp] theorem mem_miss {x y : Word q n} {i : Fin n} : i ∈ miss x y ↔ x i ≠ y i := by
  simp [miss]
@[simp] theorem card_miss (x y : Word q n) : (miss x y).card = dist x y := by
  simp [miss,dist,hits,card_sdiff_of_subset (subset_univ _)]
theorem dist_zero {x y : Word q n} (h : dist x y = 0) : x = y := by
  have e : miss x y = ∅ := card_eq_zero.mp ((card_miss _ _).trans h)
  funext i
  by_contra ne
  simpa [e] using (mem_miss.mpr ne : i ∈ miss x y)
theorem dist_symm (x y : Word q n) : dist x y = dist y x := by
  have eq : agree x y = agree y x := by
    ext i
    simp only [mem_agree]
    exact eq_comm
  simp only [dist,hits,eq]
theorem triangle (x y z : Word q n) : dist x z ≤ dist x y + dist y z := by
  have sub : miss x z ⊆ miss x y ∪ miss y z := by
    intro i hi
    simp only [mem_miss,mem_union] at hi ⊢
    by_cases eq : x i = y i
    · exact Or.inr (fun e => hi (eq.trans e))
    · exact Or.inl eq
  simpa using (card_le_card sub).trans (card_union_le _ _)
theorem quota_le_total {A : Finset (Entry q n)} {p : Entry q n} (h : p ∈ A) : p.2 ≤ total A :=
  Finset.single_le_sum (f := fun z : Entry q n => z.2) (fun _ _ => Nat.zero_le _) h
theorem pair_le_total {A : Finset (Entry q n)} {p z : Entry q n}
    (hp : p ∈ A) (hz : z ∈ A) (ne : p ≠ z) : p.2+z.2 ≤ total A := by
  have sub : ({p,z} : Finset (Entry q n)) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hp
    · exact Finset.mem_singleton.mp h ▸ hz
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : Entry q n => z.2) sub
    (fun _ _ _ => Nat.zero_le _)
  simpa [total,ne] using h
theorem agree_disjoint {A : Finset (Entry q n)} (va : valid A) {p z : Entry q n}
    (hp : p ∈ A) (hz : z ∈ A) (ne : p ≠ z) (w : Word q n) :
    Disjoint (agree p.1 w) (agree z.1 w) := by
  apply Finset.disjoint_left.mpr
  intro i h g
  exact va.2 p hp z hz ne i ((mem_agree.mp h).trans (mem_agree.mp g).symm)
theorem disjoint_dist {A : Finset (Entry q n)} (va : valid A) {p z : Entry q n}
    (hp : p ∈ A) (hz : z ∈ A) (ne : p ≠ z) : dist p.1 z.1 = n := by
  have ea : agree p.1 z.1 = ∅ := eq_empty_iff_forall_notMem.mpr (fun i h =>
    va.2 p hp z hz ne i (mem_agree.mp h))
  simp [dist,hits,ea]
theorem feasible {A : Finset (Entry q n)} (va : valid A) {y} (hy : rejects A y) : total A ≤ n := by
  have pd : (A : Set (Entry q n)).PairwiseDisjoint (fun p => agree p.1 y) :=
    fun p hp z hz ne => agree_disjoint va hp hz ne y
  calc
    total A ≤ ∑ p ∈ A, (agree p.1 y).card := sum_le_sum hy
    _ = (A.biUnion (fun p => agree p.1 y)).card := (card_biUnion pd).symm
    _ ≤ n := by simpa using (A.biUnion (fun p => agree p.1 y)).card_le_univ

theorem lower {A : Finset (Entry q n)} (w y : Word q n) (hy : rejects A y) :
    bound A w ≤ hits w y := by
  apply Finset.sup_le
  intro p hp
  have sub : agree p.1 y ⊆ miss p.1 w ∪ agree w y := by
    intro i hi
    by_cases e : p.1 i = w i
    · exact mem_union_right _ (mem_agree.mpr (e.symm.trans (mem_agree.mp hi)))
    · exact mem_union_left _ (mem_miss.mpr e)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_miss] at h
  have := hy p hp
  change hits p.1 y ≤ dist p.1 w + hits w y at h
  omega

theorem exceptions {A : Finset (Entry q n)} (va : valid A) (cap : total A ≤ n) (w : Word q n) :
    ∃ E : Finset (Fin n), E.card ≤ bound A w ∧
      ∀ p ∈ A, p.2 ≤ (miss p.1 w ∪ E).card := by
  classical
  by_cases bad : ∃ p ∈ A, dist p.1 w < p.2
  · obtain ⟨p,hp,under⟩ := bad
    have pd := (quota_le_total hp).trans cap
    have size : p.2 - dist p.1 w ≤ (agree p.1 w).card := by
      dsimp [dist,hits] at *
      omega
    obtain ⟨E,hE,num⟩ := Finset.exists_subset_card_eq size
    refine ⟨E,num.trans_le (Finset.le_sup (f := fun z : Entry q n => z.2 - dist z.1 w) hp),?_⟩
    intro z hz
    by_cases eq : z = p
    · subst z
      have dis : Disjoint (miss p.1 w) E := Finset.disjoint_left.mpr (fun _ hn he =>
        (mem_sdiff.mp hn).2 (hE he))
      rw [card_union_of_disjoint dis,card_miss,num]
      omega
    · have both := pair_le_total hz hp eq
      have dj := agree_disjoint va hz hp eq w
      have sum := (agree z.1 w ∪ agree p.1 w).card_le_univ
      rw [card_union_of_disjoint dj,Fintype.card_fin] at sum
      have good : z.2 ≤ dist z.1 w := by dsimp [dist,hits] at under ⊢; omega
      exact good.trans ((card_miss _ _).symm.trans_le (card_le_card subset_union_left))
  · refine ⟨∅,by simp,?_⟩
    intro p hp
    have good : p.2 ≤ dist p.1 w := by by_contra! gt; exact bad ⟨p,hp,gt⟩
    simpa using good

end PEqualNP.Outside.L_lib_3300


namespace PEqualNP.Outside.L_lib_3300
open Finset
variable {q n : Nat}
abbrev Copy (A : Finset (Entry q n)) := (p : ↥A) × Fin p.val.2

theorem count_copy (A : Finset (Entry q n)) : Fintype.card (Copy A) = total A := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach A _

theorem assign {A : Finset (Entry q n)} (va : valid A) (cap : total A ≤ n) (w : Word q n)
    (E : Finset (Fin n)) (limits : ∀ p ∈ A, p.2 ≤ (miss p.1 w ∪ E).card) :
    ∃ f : Copy A → Fin n, Function.Injective f ∧ ∀ u, f u ∈ miss u.1.val.1 w ∪ E := by
  classical
  let N (u : Copy A) := miss u.1.val.1 w ∪ E
  have hall (S : Finset (Copy A)) : S.card ≤ (S.biUnion N).card := by
    by_cases ne : S.Nonempty
    · obtain ⟨u,hu⟩ := ne
      by_cases same : ∀ v ∈ S, v.1 = u.1
      · let index (v : ↥S) : Fin u.1.val.2 :=
          Fin.cast (congrArg (fun p : ↥A => p.val.2) (same v.val v.property)) v.val.2
        have inj : Function.Injective index := by
          intro a b h
          apply Subtype.ext
          have first := (same _ a.property).trans (same _ b.property).symm
          apply Sigma.ext first
          exact (Fin.heq_ext_iff (congrArg (fun p : ↥A => p.val.2) first)).2 (congrArg Fin.val h)
        have num := Fintype.card_le_of_injective index inj
        rw [Fintype.card_coe,Fintype.card_fin] at num
        exact (num.trans (limits u.1.val u.1.property)).trans (card_le_card (subset_biUnion_of_mem N hu))
      · push Not at same
        obtain ⟨v,hv,neq⟩ := same
        have diff : v.1.val ≠ u.1.val := fun h => neq (Subtype.ext h)
        have everywhere : S.biUnion N = univ := by
          apply eq_univ_of_forall
          intro i
          by_cases ee : v.1.val.1 i = w i
          · have other : u.1.val.1 i ≠ w i := fun g =>
              va.2 _ v.1.property _ u.1.property diff i (ee.trans g.symm)
            exact mem_biUnion.mpr ⟨u,hu,mem_union_left _ (mem_miss.mpr other)⟩
          · exact mem_biUnion.mpr ⟨v,hv,mem_union_left _ (mem_miss.mpr ee)⟩
        rw [everywhere,card_univ,Fintype.card_fin]
        exact S.card_le_univ.trans ((count_copy A).trans_le cap)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  exact (all_card_le_biUnion_card_iff_existsInjective' N).mp hall

theorem attain {A : Finset (Entry q n)} (va : valid A) (cap : total A ≤ n) (hq : 2 ≤ q)
    (w : Word q n) : ∃ y, rejects A y ∧ hits w y = bound A w := by
  classical
  obtain ⟨E,hE,lim⟩ := exceptions va cap w
  obtain ⟨f,inj,place⟩ := assign va cap w E lim
  let _ : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  let y (i : Fin n) : Fin q := if h : ∃ u, f u = i then
    (Classical.choose h).1.val.1 i else Classical.choose (exists_ne (w i))
  have assigned (u : Copy A) : y (f u) = u.1.val.1 (f u) := by
    have h : ∃ v, f v = f u := ⟨u,rfl⟩
    have hit := inj (Classical.choose_spec h)
    simp only [y,dite_eq_left h,hit]
  have yes : rejects A y := by
    intro p hp
    let enc (v : Fin p.2) : ↥(agree p.1 y) :=
      ⟨f ⟨⟨p,hp⟩,v⟩,mem_agree.mpr (assigned ⟨⟨p,hp⟩,v⟩).symm⟩
    have one : Function.Injective enc := by
      intro x z he
      have h : (⟨⟨p,hp⟩,x⟩ : Copy A) = ⟨⟨p,hp⟩,z⟩ := inj (congrArg Subtype.val he)
      exact Fin.ext (congrArg (fun u : Copy A => u.2.val) h)
    simpa only [Fintype.card_fin,Fintype.card_coe,hits] using Fintype.card_le_of_injective enc one
  have sub : agree w y ⊆ E := by
    intro i hi
    have eq := mem_agree.mp hi
    by_cases h : ∃ u, f u = i
    · obtain ⟨u,rfl⟩ := h
      exact (mem_union.mp (place u)).resolve_left (fun hn =>
        (mem_miss.mp hn) ((assigned u).symm.trans eq.symm))
    · have e : y i ≠ w i := by simpa only [y,dite_eq_right h] using Classical.choose_spec (exists_ne (w i))
      exact False.elim (e eq.symm)
  exact ⟨y,yes,Nat.le_antisymm ((card_le_card sub).trans hE) (lower _ _ yes)⟩

end PEqualNP.Outside.L_lib_3300


namespace PEqualNP.Outside.L_lib_3300
open Finset
variable {q n : Nat} {A B : Finset (Entry q n)}

theorem dominates (va : valid A) (vb : valid B) (cb : total B ≤ n) (hq : 2 ≤ q)
    (inc : ∀ y, rejects B y → rejects A y) {p : Entry q n} (hp : p ∈ A) :
    ∃ z ∈ B, p.2 + dist p.1 z.1 ≤ z.2 := by
  obtain ⟨y,hy,eq⟩ := attain vb cb hq p.1
  have amount : p.2 ≤ bound B p.1 := (inc y hy p hp).trans_eq eq
  obtain ⟨z,hz,l⟩ := (Finset.le_sup_iff (s := B) (f := fun z : Entry q n => z.2-dist z.1 p.1)
    (va.1 p hp)).1 amount
  rw [dist_symm] at l
  have pos := va.1 p hp
  exact ⟨z,hz,by omega⟩

theorem family_subset (va : valid A) (vb : valid B) (ca : total A ≤ n) (cb : total B ≤ n)
    (hq : 2 ≤ q) (same : ∀ y, rejects A y ↔ rejects B y) : A ⊆ B := by
  intro p hp
  obtain ⟨z,hz,hpz⟩ := dominates va vb cb hq (fun y => (same y).2) hp
  obtain ⟨r,hr,hzr⟩ := dominates vb va ca hq (fun y => (same y).1) hz
  have dist3 := triangle p.1 z.1 r.1
  have back : p = r := by
    by_contra ne
    rw [disjoint_dist va hp hr ne] at dist3
    have maxr := (quota_le_total hr).trans ca
    have pos := va.1 p hp
    omega
  subst r
  have w : p.1 = z.1 := dist_zero (by omega)
  have e : p = z := Prod.ext w (by omega)
  exact e ▸ hz

theorem classification (va : valid A) (vb : valid B) (hq : 2 ≤ q) :
    (∀ y, rejects A y ↔ rejects B y) ↔
      (n < total A ∧ n < total B) ∨ (total A ≤ n ∧ A = B) := by
  constructor
  · intro same
    let w : Word q n := fun _ => ⟨0,by omega⟩
    by_cases ca : total A ≤ n
    · obtain ⟨y,hy,_⟩ := attain va ca hq w
      have cb := feasible vb ((same y).1 hy)
      exact Or.inr ⟨ca,Finset.Subset.antisymm (family_subset va vb ca cb hq same)
        (family_subset vb va cb ca hq (fun y => (same y).symm))⟩
    · refine Or.inl ⟨by omega,?_⟩
      by_contra! cb
      obtain ⟨y,hy,_⟩ := attain vb cb hq w
      exact ca (feasible va ((same y).2 hy))
  · rintro (⟨ca,cb⟩ | ⟨_,rfl⟩) y
    · exact ⟨fun h => False.elim (Nat.not_le_of_gt ca (feasible va h)),
        fun h => False.elim (Nat.not_le_of_gt cb (feasible vb h))⟩
    · rfl

end PEqualNP.Outside.L_lib_3300

open PEqualNP.Outside.L_lib_3300 in
theorem PEqualNP.Outside.L_lib_3300 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q n : Nat), 2 ≤ q →
  let W := Fin n → Fin q
  let hits := fun (x y : W) => (Finset.univ.filter (fun i => x i = y i)).card
  let valid := fun (A : Finset (W × Nat)) =>
    (∀ p ∈ A, 0 < p.2) ∧
    (∀ p ∈ A, ∀ z ∈ A, p ≠ z → ∀ i, p.1 i ≠ z.1 i)
  let total := fun (A : Finset (W × Nat)) => A.sum (fun p => p.2)
  let rejects := fun (A : Finset (W × Nat)) (y : W) => ∀ p ∈ A, p.2 ≤ hits p.1 y
  let bound := fun (A : Finset (W × Nat)) (w : W) =>
    A.sup (fun p => p.2 - (n - hits p.1 w))
  ∀ A B, valid A → valid B →
    (total A ≤ n → ∀ w, (∀ y, rejects A y → bound A w ≤ hits w y) ∧
      ∃ y, rejects A y ∧ hits w y = bound A w) ∧
    ((∀ y, rejects A y ↔ rejects B y) ↔
      (n < total A ∧ n < total B) ∨ (total A ≤ n ∧ A = B))) := by
  classical
  change ∀ (q n : Nat), 2 ≤ q → ∀ A B : Finset (Entry q n), valid A → valid B →
    (total A ≤ n → ∀ w, (∀ y, rejects A y → bound A w ≤ hits w y) ∧ ∃ y, rejects A y ∧ hits w y = bound A w) ∧
    ((∀ y, rejects A y ↔ rejects B y) ↔ (n < total A ∧ n < total B) ∨ (total A ≤ n ∧ A = B))
  intro q n hq A B va vb
  exact ⟨fun cap w => ⟨fun y hy => lower w y hy, attain va cap hq w⟩,classification va vb hq⟩
