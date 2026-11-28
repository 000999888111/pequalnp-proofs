import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_1622_aux

namespace Lib1622Copies

abbrev Copies {n : Nat} (w : Fin n → Nat) := Sigma fun i => Fin (w i)

def rep {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i) (i : Fin n) : Copies w :=
  ⟨i,⟨0,hw i⟩⟩

theorem rep_injective {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i) :
    Function.Injective (rep w hw) := by
  intro i j h
  exact congrArg Sigma.fst h

def full {n : Nat} (w : Fin n → Nat) (T : Finset (Fin n)) : Finset (Copies w) :=
  T.sigma (fun i => Finset.univ)

theorem mem_full {n : Nat} (w : Fin n → Nat) (T : Finset (Fin n)) (z : Copies w) :
    z ∈ full w T ↔ z.1 ∈ T := by
  simp [full]

theorem card_full {n : Nat} (w : Fin n → Nat) (T : Finset (Fin n)) :
    (full w T).card = T.sum w := by
  simp [full,Finset.card_sigma]

def expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (T P : Finset (Fin n)) : Finset (Copies w) :=
  full w T ∪ (P \ T).image (rep w hw)

theorem mem_expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (T P : Finset (Fin n)) (z : Copies w) :
    z ∈ expand w hw T P ↔ z.1 ∈ T ∨ ∃ i ∈ P \ T, rep w hw i = z := by
  simp only [expand,Finset.mem_union,mem_full,Finset.mem_image]

theorem rep_mem_expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (T P : Finset (Fin n)) (i : Fin n) :
    rep w hw i ∈ expand w hw T P ↔ i ∈ T ∪ P := by
  rw [mem_expand]
  simp only [rep,Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro (hi | ⟨j,⟨hj,hjt⟩,he⟩)
    · exact Or.inl hi
    · have he' : j = i := congrArg Sigma.fst he
      subst j
      exact Or.inr hj
  · rintro (hi | hi)
    · exact Or.inl hi
    · by_cases ht : i ∈ T
      · exact Or.inl ht
      · exact Or.inr ⟨i,⟨hi,ht⟩,rfl⟩

theorem card_expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (T P : Finset (Fin n)) :
    (expand w hw T P).card = T.sum w + (P \ T).card := by
  have hd : Disjoint (full w T) ((P \ T).image (rep w hw)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_sdiff.mp hi).2 ((mem_full w T _).mp hz)
  rw [expand,Finset.card_union_of_disjoint hd,card_full,
    Finset.card_image_of_injective _ (rep_injective w hw)]

def wholeClasses {n : Nat} (w : Fin n → Nat) (C : Finset (Copies w)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ j : Fin (w i), (⟨i,j⟩ : Copies w) ∈ C)

theorem mem_wholeClasses {n : Nat} (w : Fin n → Nat) (C : Finset (Copies w)) (i : Fin n) :
    i ∈ wholeClasses w C ↔ ∀ j : Fin (w i), (⟨i,j⟩ : Copies w) ∈ C := by
  simp [wholeClasses]

theorem full_whole_subset {n : Nat} (w : Fin n → Nat) (C : Finset (Copies w)) :
    full w (wholeClasses w C) ⊆ C := by
  intro z hz
  exact (mem_wholeClasses w C z.1).mp ((mem_full w _ z).mp hz) z.2

theorem expand_whole_subset {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (C : Finset (Copies w)) (P : Finset (Fin n))
    (hp : ∀ i ∈ P, rep w hw i ∈ C) : expand w hw (wholeClasses w C) P ⊆ C := by
  intro z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact full_whole_subset w C hz
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hp i (Finset.mem_sdiff.mp hi).1

theorem cost_lower {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (C : Finset (Copies w)) (P : Finset (Fin n))
    (hp : ∀ i ∈ P, rep w hw i ∈ C) :
    (wholeClasses w C).sum w + (P \ wholeClasses w C).card ≤ C.card := by
  rw [←card_expand w hw]
  exact Finset.card_le_card (expand_whole_subset w hw C P hp)

theorem two_of_partial {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (C : Finset (Copies w)) (i : Fin n)
    (hi : i ∉ wholeClasses w C) (hr : rep w hw i ∈ C) : 2 ≤ w i := by
  by_contra hn
  have hw1 : w i = 1 := by have := hw i; omega
  apply hi
  apply (mem_wholeClasses w C i).mpr
  intro j
  have hj : j = ⟨0,hw i⟩ := by
    apply Fin.ext
    have := j.isLt
    simp only [Fin.val_mk]
    omega
  simpa only [hj,rep,Copies] using hr

end Lib1622Copies
namespace Lib1622Copies

def hit {α : Type} (G : Finset (α × α)) (C : Finset α) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def big {n : Nat} (w : Fin n → Nat) (G : Finset (Fin n × Fin n)) :
    Finset (Copies w × Copies w) :=
  Finset.univ.filter (fun z => (z.1.1,z.2.1) ∈ G)

theorem mem_big {n : Nat} (w : Fin n → Nat) (G : Finset (Fin n × Fin n))
    (z : Copies w × Copies w) : z ∈ big w G ↔ (z.1.1,z.2.1) ∈ G := by
  simp [big]

theorem hit_projection {n : Nat} (w : Fin n → Nat) (G : Finset (Fin n × Fin n))
    (C : Finset (Copies w)) (hc : hit (big w G) C) : hit G (wholeClasses w C) := by
  classical
  intro e he
  by_cases hleft : e.1 ∈ wholeClasses w C
  · exact Or.inl hleft
  · right
    apply (mem_wholeClasses w C e.2).mpr
    intro j
    have hex : ∃ i : Fin (w e.1), (⟨e.1,i⟩ : Copies w) ∉ C := by
      by_contra hn
      push_neg at hn
      exact hleft ((mem_wholeClasses w C e.1).mpr hn)
    obtain ⟨i,hi⟩ := hex
    have h := hc ((⟨e.1,i⟩ : Copies w),(⟨e.2,j⟩ : Copies w))
      ((mem_big w G _).mpr he)
    exact h.resolve_left hi

theorem hit_expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (G : Finset (Fin n × Fin n)) (T P : Finset (Fin n))
    (ht : hit G T) : hit (big w G) (expand w hw T P) := by
  intro e he
  have h := ht (e.1.1,e.2.1) ((mem_big w G e).mp he)
  rcases h with h | h
  · exact Or.inl ((mem_expand w hw T P e.1).mpr (Or.inl h))
  · exact Or.inr ((mem_expand w hw T P e.2).mpr (Or.inl h))

theorem cover_iff {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (G : Finset (Fin n × Fin n)) (P Q : Finset (Fin n)) (hpq : Disjoint P Q) (B : Nat) :
    (∃ C : Finset (Copies w), hit (big w G) C ∧
      (∀ i ∈ P, rep w hw i ∈ C) ∧ (∀ i ∈ Q, rep w hw i ∉ C) ∧ C.card ≤ B) ↔
    ∃ T : Finset (Fin n), hit G T ∧ Disjoint T Q ∧
      (∀ i ∈ P \ T, 2 ≤ w i) ∧ T.sum w+(P \ T).card ≤ B := by
  constructor
  · rintro ⟨C,hc,hp,hq,hb⟩
    refine ⟨wholeClasses w C,hit_projection w G C hc,?_,?_,(cost_lower w hw C P hp).trans hb⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hqi
      exact hq i hqi ((mem_wholeClasses w C i).mp hi ⟨0,hw i⟩)
    · intro i hi
      obtain ⟨hpi,hni⟩ := Finset.mem_sdiff.mp hi
      exact two_of_partial w hw C i hni (hp i hpi)
  · rintro ⟨T,ht,htq,hweight,hb⟩
    refine ⟨expand w hw T P,hit_expand w hw G T P ht,?_,?_,?_⟩
    · intro i hi
      exact (rep_mem_expand w hw T P i).mpr (Finset.mem_union_right _ hi)
    · intro i hi hmem
      have h := (rep_mem_expand w hw T P i).mp hmem
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.disjoint_left.mp htq h hi
      · exact Finset.disjoint_left.mp hpq h hi
    · rw [card_expand]
      exact hb

end Lib1622Copies
namespace Lib1622Copies

def bip {α : Type} (G : Finset (α × α)) (T S : Finset α) : Prop :=
  ∀ e ∈ G, e.1 ∉ T → e.2 ∉ T → (e.1 ∈ S ↔ e.2 ∉ S)

theorem choose_survivor {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (C : Finset (Copies w)) :
    ∃ pick : (i : Fin n) → Fin (w i),
      (∀ i, i ∉ wholeClasses w C → (⟨i,pick i⟩ : Copies w) ∉ C) ∧
      (∀ i, rep w hw i ∉ C → pick i = ⟨0,hw i⟩) := by
  classical
  have hex : ∀ i : Fin n, ∃ j : Fin (w i),
      (i ∉ wholeClasses w C → (⟨i,j⟩ : Copies w) ∉ C) ∧
      (rep w hw i ∉ C → j = ⟨0,hw i⟩) := by
    intro i
    by_cases hr : rep w hw i ∈ C
    · by_cases hi : i ∈ wholeClasses w C
      · exact ⟨⟨0,hw i⟩,fun hn => (hn hi).elim,fun hn => (hn hr).elim⟩
      · have hj : ∃ j : Fin (w i), (⟨i,j⟩ : Copies w) ∉ C := by
          by_contra h
          push_neg at h
          exact hi ((mem_wholeClasses w C i).mpr h)
        obtain ⟨j,hj⟩ := hj
        exact ⟨j,fun _ => hj,fun hn => (hn hr).elim⟩
    · exact ⟨⟨0,hw i⟩,fun _ => hr,fun _ => rfl⟩
  choose pick hp using hex
  exact ⟨pick,fun i => (hp i).1,fun i => (hp i).2⟩

theorem bip_projection {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (G : Finset (Fin n × Fin n)) (T S : Finset (Copies w))
    (hb : bip (big w G) T S) :
    ∃ V : Finset (Fin n), bip G (wholeClasses w T) V ∧
      ∀ i, rep w hw i ∉ T → (i ∈ V ↔ rep w hw i ∈ S) := by
  classical
  obtain ⟨pick,hp,hr⟩ := choose_survivor w hw T
  let V := Finset.univ.filter (fun i : Fin n => (⟨i,pick i⟩ : Copies w) ∈ S)
  refine ⟨V,?_,?_⟩
  · intro e he h1 h2
    have h := hb ((⟨e.1,pick e.1⟩ : Copies w),(⟨e.2,pick e.2⟩ : Copies w))
      ((mem_big w G _).mpr he) (hp e.1 h1) (hp e.2 h2)
    simpa only [V,Finset.mem_filter,Finset.mem_univ,true_and] using h
  · intro i hi
    simp only [V,Finset.mem_filter,Finset.mem_univ,true_and,hr i hi,rep]

theorem bip_expand {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (G : Finset (Fin n × Fin n)) (T S P : Finset (Fin n))
    (hb : bip G T S) : bip (big w G) (expand w hw T P) (full w S) := by
  intro e he h1 h2
  have hn1 : e.1.1 ∉ T := fun h => h1 ((mem_expand w hw T P e.1).mpr (Or.inl h))
  have hn2 : e.2.1 ∉ T := fun h => h2 ((mem_expand w hw T P e.2).mpr (Or.inl h))
  simpa only [mem_full] using hb (e.1.1,e.2.1) ((mem_big w G e).mp he) hn1 hn2

theorem deletion_iff {n : Nat} (w : Fin n → Nat) (hw : ∀ i, 0 < w i)
    (G : Finset (Fin n × Fin n)) (D R U : Finset (Fin n))
    (hur : U ⊆ R) (hrd : R ⊆ D) (B : Nat) :
    (∃ T S : Finset (Copies w), bip (big w G) T S ∧
      (∀ i ∈ D, rep w hw i ∉ T ↔ i ∈ R) ∧
      (∀ i ∈ R, rep w hw i ∈ S ↔ i ∈ U) ∧ T.card ≤ B) ↔
    ∃ T S : Finset (Fin n), bip G T S ∧ Disjoint T R ∧
      (∀ i ∈ R, i ∈ S ↔ i ∈ U) ∧
      (∀ i ∈ (D \ R) \ T, 2 ≤ w i) ∧ T.sum w+((D \ R) \ T).card ≤ B := by
  classical
  constructor
  · rintro ⟨T,S,hb,hR,hU,hcard⟩
    obtain ⟨V,hV,hrep⟩ := bip_projection w hw G T S hb
    have hpos : ∀ i ∈ D \ R, rep w hw i ∈ T := by
      intro i hi
      obtain ⟨hdi,hri⟩ := Finset.mem_sdiff.mp hi
      by_contra hn
      exact hri ((hR i hdi).mp hn)
    refine ⟨wholeClasses w T,V,hV,?_,?_,?_,(cost_lower w hw T (D \ R) hpos).trans hcard⟩
    · apply Finset.disjoint_left.mpr
      intro i ht hi
      exact (hR i (hrd hi)).mpr hi ((mem_wholeClasses w T i).mp ht ⟨0,hw i⟩)
    · intro i hi
      exact (hrep i ((hR i (hrd hi)).mpr hi)).trans (hU i hi)
    · intro i hi
      obtain ⟨hdi,hni⟩ := Finset.mem_sdiff.mp hi
      exact two_of_partial w hw T i hni (hpos i hdi)
  · rintro ⟨T,S,hb,htr,hU,hweight,hcard⟩
    refine ⟨expand w hw T (D \ R),full w S,bip_expand w hw G T S (D \ R) hb,?_,?_,?_⟩
    · intro i hi
      rw [rep_mem_expand]
      constructor
      · intro hn
        by_contra hnr
        exact hn (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hnr⟩))
      · intro hir hin
        rcases Finset.mem_union.mp hin with hit | hid
        · exact Finset.disjoint_left.mp htr hit hir
        · exact (Finset.mem_sdiff.mp hid).2 hir
    · intro i hi
      exact (mem_full w S (rep w hw i)).trans (hU i hi)
    · rw [card_expand]
      exact hcard

end Lib1622Copies
end PEqualNP.Outside.L_lib_1622_aux
open PEqualNP.Outside.L_lib_1622_aux

theorem PEqualNP.Outside.L_lib_1622 : (
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  ∀ (n : Nat) (w : Fin n → Nat) (hw : ∀ i, 0 < w i),
  let E := Sigma fun i : Fin n => Fin (w i)
  let rep := fun i : Fin n => (⟨i, ⟨0, hw i⟩⟩ : E)
  ∀ (G : Finset (Fin n × Fin n)), (∀ e ∈ G, e.1 < e.2) →
  let edges := fun z : E × E => (z.1.1, z.2.1) ∈ G
  let big := (Finset.univ : Finset (E × E)).filter edges
  let hit := fun {V : Type} (H : Finset (V × V)) (C : Finset V) =>
    ∀ e ∈ H, e.1 ∈ C ∨ e.2 ∈ C
  let bip := fun {V : Type} (H : Finset (V × V)) (T S : Finset V) =>
    ∀ e ∈ H, e.1 ∉ T → e.2 ∉ T → (e.1 ∈ S ↔ e.2 ∉ S)
  (∀ (P Q : Finset (Fin n)), Disjoint P Q → ∀ B : Nat,
    (∃ C : Finset E, hit big C ∧ (∀ i ∈ P, rep i ∈ C) ∧
      (∀ i ∈ Q, rep i ∉ C) ∧ C.card ≤ B) ↔
    ∃ C : Finset (Fin n), hit G C ∧ Disjoint C Q ∧
      (∀ i ∈ P \ C, 2 ≤ w i) ∧ C.sum w + (P \ C).card ≤ B) ∧
  ∀ (D R U : Finset (Fin n)), U ⊆ R → R ⊆ D → ∀ B : Nat,
    (∃ T S : Finset E, bip big T S ∧ (∀ i ∈ D, rep i ∉ T ↔ i ∈ R) ∧
      (∀ i ∈ R, rep i ∈ S ↔ i ∈ U) ∧ T.card ≤ B) ↔
    ∃ T S : Finset (Fin n), bip G T S ∧ Disjoint T R ∧
      (∀ i ∈ R, i ∈ S ↔ i ∈ U) ∧ (∀ i ∈ (D \ R) \ T, 2 ≤ w i) ∧
      T.sum w + ((D \ R) \ T).card ≤ B
) := by
  classical
  intro n w hw
  dsimp only
  intro G hG
  constructor
  · intro P Q hpq B
    have hall := Lib1622Copies.cover_iff w hw G P Q hpq B
    unfold Lib1622Copies.hit Lib1622Copies.big Lib1622Copies.rep Lib1622Copies.Copies at hall
    convert hall using 1 <;> congr! <;> try simp only [decide_eq_decide]
  · intro D R U hur hrd B
    have hall := Lib1622Copies.deletion_iff w hw G D R U hur hrd B
    unfold Lib1622Copies.bip Lib1622Copies.big Lib1622Copies.rep Lib1622Copies.Copies at hall
    convert hall using 1 <;> congr! <;> try simp only [decide_eq_decide]
