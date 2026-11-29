import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_2433.Aux

variable {n k : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Edge (n : ℕ) := V n × V n
abbrev Cut (n : ℕ) := Finset (V n) × Finset (V n)

def conn (E : Finset (Edge n)) := ∀ A B : Finset (V n),
  (∀ p ∈ E, p.1 ∈ A ↔ p.2 ∈ B) →
  (A = ∅ ∧ B = ∅) ∨ (A = Finset.univ ∧ B = Finset.univ)

def regular (k : ℕ) (E : Finset (Edge n)) := ∀ i : V n,
  (E.filter (fun p => p.1 = i)).card = k ∧ (E.filter (fun p => p.2 = i)).card = k

def outgoing (E : Finset (Edge n)) (X : Cut n) :=
  E.filter (fun p => p.1 ∈ X.1 ∧ p.2 ∉ X.2)

def incoming (E : Finset (Edge n)) (X : Cut n) :=
  E.filter (fun p => p.1 ∉ X.1 ∧ p.2 ∈ X.2)

def emptyCut (n : ℕ) : Cut n := (∅, ∅)
def fullCut (n : ℕ) : Cut n := (Finset.univ, Finset.univ)

def admiss (E : Finset (Edge n)) (e : Edge n) (X : Cut n) :=
  ∀ p ∈ E, p ≠ e → p.1 ∈ X.1 → p.2 ∈ X.2

def eligible (E : Finset (Edge n)) (e : Edge n) (X : Cut n) :=
  X.1.card = X.2.card ∧ admiss E e X

def separated (E : Finset (Edge n)) (e f : Edge n) (X : Cut n) :=
  e.1 ∈ X.1 ∧ e.2 ∉ X.2 ∧ f.1 ∉ X.1 ∧ f.2 ∈ X.2 ∧
    ∀ p ∈ E, p ≠ e → p ≠ f → (p.1 ∈ X.1 ↔ p.2 ∈ X.2)

lemma fibers (E : Finset (Edge n)) (g : Edge n → V n) (A : Finset (V n))
    (d : ∀ i, (E.filter (fun p => g p = i)).card = k) :
    (E.filter (fun p => g p ∈ A)).card = A.card * k := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := E.filter (fun p => g p ∈ A))
    (t := A) (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [h]
  calc
    _ = ∑ _i ∈ A, k := by
      apply Finset.sum_congr rfl
      intro i hi
      have eq : (E.filter (fun p => g p ∈ A)).filter (fun p => g p = i) = E.filter (fun p => g p = i) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h₁, _⟩, h₂⟩; exact ⟨h₁, h₂⟩
        · rintro ⟨h₁, h₂⟩; exact ⟨⟨h₁, h₂ ▸ hi⟩, h₂⟩
      rw [eq, d]
    _ = _ := by simp

lemma conservation {E : Finset (Edge n)} (reg : regular k E) (X : Cut n) :
    X.1.card * k + (incoming E X).card = X.2.card * k + (outgoing E X).card := by
  classical
  have hl := fibers E Prod.fst X.1 (fun i => (reg i).1)
  have hr := fibers E Prod.snd X.2 (fun i => (reg i).2)
  let both := E.filter (fun p => p.1 ∈ X.1 ∧ p.2 ∈ X.2)
  have x := (E.filter (fun p => p.1 ∈ X.1)).card_filter_add_card_filter_not
    (p := fun p => p.2 ∈ X.2)
  have y := (E.filter (fun p => p.2 ∈ X.2)).card_filter_add_card_filter_not
    (p := fun p => p.1 ∈ X.1)
  simp only [Finset.filter_filter] at x y
  change both.card + (outgoing E X).card = _ at x
  have y' : both.card + (incoming E X).card = (E.filter (fun p => p.2 ∈ X.2)).card := by
    simpa only [both,incoming,and_comm] using y
  omega

lemma shore_le {E : Finset (Edge n)} (hk : 3 ≤ k) (reg : regular k E)
    (X : Cut n) (h : (outgoing E X).card ≤ 2) : X.1.card ≤ X.2.card := by
  by_contra! hx
  have ht := Nat.mul_le_mul_right k (show X.2.card+1 ≤ X.1.card by omega)
  rw [Nat.add_mul, Nat.one_mul] at ht
  have hc := conservation reg X
  omega

lemma shore_eq {E : Finset (Edge n)} (hk : 3 ≤ k) (reg : regular k E)
    (X : Cut n) (ho : (outgoing E X).card ≤ 2) (hi : (incoming E X).card ≤ 2) :
    X.1.card = X.2.card := by
  apply Nat.le_antisymm (shore_le hk reg X ho)
  by_contra! hx
  have ht := Nat.mul_le_mul_right k (show X.1.card+1 ≤ X.2.card by omega)
  rw [Nat.add_mul, Nat.one_mul] at ht
  have hc := conservation reg X
  omega

lemma outgoing_sub {E : Finset (Edge n)} {e : Edge n} {X : Cut n} (h : admiss E e X) :
    outgoing E X ⊆ {e} := by
  intro p hp
  obtain ⟨hp,h₁,h₂⟩ := Finset.mem_filter.mp hp
  by_contra hn
  exact h₂ (h p hp (by simpa using hn) h₁)

lemma oriented_eligible {E : Finset (Edge n)} {e f : Edge n} (hk : 3 ≤ k)
    (reg : regular k E) {X : Cut n} (h : separated E e f X) : eligible E e X := by
  obtain ⟨he₁,he₂,hf₁,hf₂,align⟩ := h
  have a : admiss E e X := by
    intro p hp hpe hx
    by_cases hpf : p = f
    · subst p; exact (hf₁ hx).elim
    · exact (align p hp hpe hpf).mp hx
  have s : incoming E X ⊆ {f} := by
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := Finset.mem_filter.mp hp
    by_contra hpf
    have hpe : p ≠ e := fun h => he₂ (h ▸ h₂)
    exact h₁ ((align p hp hpe (by simpa using hpf)).mpr h₂)
  have ho := Finset.card_le_card (outgoing_sub a)
  have hi := Finset.card_le_card s
  simp only [Finset.card_singleton] at ho hi
  exact ⟨shore_eq hk reg X (by omega) (by omega), a⟩

lemma split_trivial {E : Finset (Edge n)} (connE : conn E) {X : Cut n}
    (h : ∀ p ∈ E, p.1 ∈ X.1 ↔ p.2 ∈ X.2) : X = emptyCut n ∨ X = fullCut n := by
  rcases connE X.1 X.2 h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (Prod.ext a b)
  · exact Or.inr (Prod.ext a b)

lemma orient_of_eligible {E : Finset (Edge n)} {e : Edge n} {X : Cut n}
    (connE : conn E) (reg : regular k E) (h : eligible E e X)
    (hn₀ : X ≠ emptyCut n) (hn₁ : X ≠ fullCut n) :
    ∃ f ∈ E.erase e, separated E e f X := by
  classical
  have eqc : (outgoing E X).card = (incoming E X).card := by
    have hc := conservation reg X
    rw [h.1] at hc
    omega
  have ne : (outgoing E X).Nonempty := by
    by_contra hn
    have em := Finset.not_nonempty_iff_eq_empty.mp hn
    have ei : incoming E X = ∅ := Finset.card_eq_zero.mp (by simpa [em] using eqc.symm)
    apply (split_trivial connE (X := X) ?_).elim hn₀ hn₁
    intro p hp
    constructor
    · intro hp₁
      by_contra hp₂
      have v : p ∈ outgoing E X := Finset.mem_filter.mpr ⟨hp,hp₁,hp₂⟩
      simp [em] at v
    · intro hp₂
      by_contra hp₁
      have v : p ∈ incoming E X := Finset.mem_filter.mpr ⟨hp,hp₁,hp₂⟩
      simp [ei] at v
  obtain ⟨p,hp⟩ := ne
  have hpe : p = e := Finset.mem_singleton.mp (outgoing_sub h.2 hp)
  subst p
  obtain ⟨he,he₁,he₂⟩ := Finset.mem_filter.mp hp
  have ho := Finset.card_le_card (outgoing_sub h.2)
  simp only [Finset.card_singleton] at ho
  have pos := Finset.card_pos.mpr (show (outgoing E X).Nonempty from ⟨e,hp⟩)
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (incoming E X).card by omega)
  obtain ⟨hfe,hf₁,hf₂⟩ := Finset.mem_filter.mp hf
  refine ⟨f, Finset.mem_erase.mpr ⟨fun q => he₂ (q ▸ hf₂), hfe⟩, he₁, he₂, hf₁, hf₂, ?_⟩
  intro r hr hre hrf
  refine ⟨h.2 r hr hre, ?_⟩
  intro hr₂
  by_contra hr₁
  have hh : r ∈ incoming E X := Finset.mem_filter.mpr ⟨hr,hr₁,hr₂⟩
  exact hrf (Finset.card_le_one.mp (by omega : (incoming E X).card ≤ 1) r hh f hf)

lemma oriented_unique_cut {E : Finset (Edge n)} (connE : conn E) {e f : Edge n} {X Y : Cut n}
    (hx : separated E e f X) (hy : separated E e f Y) : X = Y := by
  classical
  obtain ⟨x₁,x₂,x₃,x₄,rx⟩ := hx
  obtain ⟨y₁,y₂,y₃,y₄,ry⟩ := hy
  let A := Finset.univ.filter (fun v => v ∈ X.1 ↔ v ∈ Y.1)
  let B := Finset.univ.filter (fun v => v ∈ X.2 ↔ v ∈ Y.2)
  have aligned : ∀ p ∈ E, p.1 ∈ A ↔ p.2 ∈ B := by
    intro p hp
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hpe : p = e
    · subst p; simp [x₁,y₁,x₂,y₂]
    by_cases hpf : p = f
    · subst p; simp [x₃,y₃,x₄,y₄]
    · rw [rx p hp hpe hpf, ry p hp hpe hpf]
  obtain ⟨hA, _⟩ | ⟨hA,hB⟩ := connE A B aligned
  · have v : e.1 ∈ A := by simp [A,x₁,y₁]
    simp [hA] at v
  · apply Prod.ext
    · ext v
      have hv : v ∈ A := hA ▸ Finset.mem_univ v
      simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using hv
    · ext v
      have hv : v ∈ B := hB ▸ Finset.mem_univ v
      simpa only [B,Finset.mem_filter,Finset.mem_univ,true_and] using hv

lemma oriented_bridge {E : Finset (Edge n)} {e f : Edge n} {X : Cut n}
    (h : separated E e f X) : ¬conn ((E.erase e).erase f) := by
  rintro con
  obtain ⟨hl,hr,_,_,align⟩ := h
  have hc := con X.1 X.2 (fun p hp => by
    obtain ⟨hpf,hpe,hE⟩ := Finset.mem_erase.mp hp |>.imp_right Finset.mem_erase.mp
    exact align p hE hpe hpf)
  rcases hc with ⟨a,b⟩|⟨a,b⟩
  · simp [a] at hl
  · simp [b] at hr

lemma cut_of_bridge {E : Finset (Edge n)} {e f : Edge n} (connE : conn E)
    (hk : 3 ≤ k) (reg : regular k E) (dis : ¬ conn ((E.erase e).erase f)) :
    ∃ X, separated E e f X := by
  classical
  unfold conn at dis
  push Not at dis
  obtain ⟨A,B,closed,h₀,h₁⟩ := dis
  let X : Cut n := (A,B)
  have align : ∀ p ∈ E, p ≠ e → p ≠ f → (p.1 ∈ A ↔ p.2 ∈ B) :=
    fun p hp he hf => closed p (Finset.mem_erase.mpr ⟨hf,Finset.mem_erase.mpr ⟨he,hp⟩⟩)
  have bad : ¬ ∀ p ∈ E, p.1 ∈ A ↔ p.2 ∈ B := by
    intro h
    rcases connE A B h with ⟨ha,hb⟩|⟨ha,hb⟩
    · simpa [hb] using h₀ ha
    · exact h₁ ha hb
  have subo : outgoing E X ⊆ {e,f} := by
    intro p hp
    obtain ⟨hp,ha,hb⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! hn
    exact hb ((align p hp hn.1 hn.2).mp ha)
  have subi : incoming E X ⊆ {e,f} := by
    intro p hp
    obtain ⟨hp,ha,hb⟩ := Finset.mem_filter.mp hp
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! hn
    exact ha ((align p hp hn.1 hn.2).mpr hb)
  have bound : ({e,f} : Finset (Edge n)).card ≤ 2 := by
    by_cases eq : e = f
    · simp [eq]
    · simp [eq]
  have hbal := shore_eq hk reg X ((Finset.card_le_card subo).trans bound)
    ((Finset.card_le_card subi).trans bound)
  have hc := conservation reg X
  rw [hbal] at hc
  have same : (outgoing E X).card = (incoming E X).card := by omega
  have pos : (outgoing E X).Nonempty := by
    by_contra hn
    have ho := Finset.not_nonempty_iff_eq_empty.mp hn
    have hi : incoming E X = ∅ := Finset.card_eq_zero.mp (by simpa [ho] using same.symm)
    apply bad
    intro p hp
    constructor
    · intro ha
      by_contra hb
      have v : p ∈ outgoing E X := Finset.mem_filter.mpr ⟨hp,ha,hb⟩
      simp [ho] at v
    · intro hb
      by_contra ha
      have v : p ∈ incoming E X := Finset.mem_filter.mpr ⟨hp,ha,hb⟩
      simp [hi] at v
  obtain ⟨p,hp⟩ := pos
  have z := Finset.card_pos.mpr (show (outgoing E X).Nonempty from ⟨p,hp⟩)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (incoming E X).card)
  have pmem := subo hp
  have qmem := subi hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at pmem qmem
  obtain ⟨_,pa,pb⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,qa,qb⟩ := Finset.mem_filter.mp hq
  have diff : p ≠ q := fun eq => qa (eq ▸ pa)
  rcases pmem with rfl|rfl <;> rcases qmem with rfl|rfl
  · exact (diff rfl).elim
  · exact ⟨X,pa,pb,qa,qb,align⟩
  · refine ⟨(Aᶜ,Bᶜ), ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_compl.mpr qa
    · exact fun h => Finset.mem_compl.mp h qb
    · exact fun h => Finset.mem_compl.mp h pa
    · exact Finset.mem_compl.mpr pb
    · intro r hr hrq hrp
      simp only [Finset.mem_compl]
      exact not_congr (align r hr hrq hrp)
  · exact (diff rfl).elim

lemma only_edge {E : Finset (Edge n)} {e f g : Edge n} {X : Cut n}
    (hf : f ∈ E.erase e) (a : separated E e f X) (b : separated E e g X) : f = g := by
  by_contra hfg
  have z := b.2.2.2.2 f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf) hfg
  exact a.2.2.1 (z.mpr a.2.2.2.1)

lemma nontriv_of_oriented {E : Finset (Edge n)} {e f : Edge n} {X : Cut n}
    (h : separated E e f X) : X ≠ emptyCut n ∧ X ≠ fullCut n := by
  constructor
  · rintro rfl
    exact Finset.notMem_empty _ h.1
  · rintro rfl
    exact h.2.1 (Finset.mem_univ _)

noncomputable def optimal (E : Finset (Edge n)) (e : Edge n) : Finset (Cut n) := by
  classical exact Finset.univ.filter (eligible E e)

noncomputable def bridges (E : Finset (Edge n)) (e : Edge n) : Finset (Edge n) := by
  classical exact (E.erase e).filter (fun f => ¬ conn ((E.erase e).erase f))

lemma optimal_count {E : Finset (Edge n)} {e : Edge n} (_he : e ∈ E)
    (con : conn E) (hk : 3 ≤ k) (reg : regular k E) :
    (optimal E e).card = 2 + (bridges E e).card := by
  classical
  let S := optimal E e
  let T := (S.erase (emptyCut n)).erase (fullCut n)
  have charS (X : Cut n) : X ∈ S ↔ eligible E e X := by simp [S,optimal]
  have charT (X : Cut n) : X ∈ T ↔ X ≠ fullCut n ∧ X ≠ emptyCut n ∧ eligible E e X := by
    simp only [T, Finset.mem_erase, charS]
  have em : emptyCut n ∈ S := (charS _).mpr ⟨rfl, by simp [emptyCut,admiss]⟩
  have fu : fullCut n ∈ S := (charS _).mpr ⟨rfl, by simp [fullCut,admiss]⟩
  have different : fullCut n ≠ emptyCut n := by
    intro h
    have z := congrArg Prod.fst h
    have a : e.1 ∈ (fullCut n).1 := Finset.mem_univ _
    rw [z] at a
    exact Finset.notMem_empty _ a
  have c₁ := Finset.card_erase_add_one em
  have c₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨different,fu⟩)
  have ex : ∀ X ∈ T, ∃ f ∈ bridges E e, separated E e f X := by
    intro X hX
    obtain ⟨hn₁,hn₀,opt⟩ := (charT _).mp hX
    obtain ⟨f,hf,h⟩ := orient_of_eligible con reg opt hn₀ hn₁
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,oriented_bridge h⟩,h⟩
  choose F hmem hrel using ex
  have eq : T.card = (bridges E e).card := by
    apply Finset.card_bij F hmem
    · intro X hx Y hy same
      exact oriented_unique_cut con (hrel X hx) (same ▸ hrel Y hy)
    · intro f hf
      have z : f ∈ E.erase e ∧ ¬conn ((E.erase e).erase f) := Finset.mem_filter.mp hf
      obtain ⟨X,h⟩ := cut_of_bridge con hk reg z.2
      obtain ⟨hn₀,hn₁⟩ := nontriv_of_oriented h
      have hx := (charT X).mpr ⟨hn₁,hn₀,oriented_eligible hk reg h⟩
      refine ⟨X,hx,?_⟩
      exact (only_edge z.1 h (hrel X hx)).symm
  change S.card = 2 + (bridges E e).card
  change T.card + 1 = _ at c₂
  omega

def indep (D : Finset (Edge n)) (X : Cut n) :=
  ∀ p ∈ D, ¬(p.1 ∈ X.1 ∧ p.2 ∈ X.2)

def flip (X : Cut n) : Cut n := (X.1, X.2ᶜ)

lemma flip_indep {E : Finset (Edge n)} {e : Edge n} {X : Cut n} :
    indep (E.erase e) X ↔ admiss E e (flip X) := by
  classical
  constructor
  · intro ind p hp hpe h₁
    exact Finset.mem_compl.mpr (fun h₂ => ind p (Finset.mem_erase.mpr ⟨hpe,hp⟩) ⟨h₁,h₂⟩)
  · rintro adm p hp ⟨h₁,h₂⟩
    obtain ⟨hpe,hp⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_compl.mp (adm p hp hpe h₁) h₂

noncomputable def independentSets (D : Finset (Edge n)) : Finset (Cut n) := by
  classical exact Finset.univ.filter (fun X : Cut n => indep D X ∧ X.1.card + X.2.card = n)

lemma finalResult (n k : ℕ) (hk : 3 ≤ k) (E : Finset (Edge n)) (con : conn E)
    (reg : regular k E) (e : Edge n) (he : e ∈ E) :
    (∀ X, indep (E.erase e) X → X.1.card + X.2.card ≤ n) ∧
    (independentSets (E.erase e)).card = 2 + (bridges E e).card := by
  classical
  have hc (X : Cut n) : X.2.card + (flip X).2.card = n := by
    simpa only [flip,Fintype.card_fin] using Finset.card_add_card_compl X.2
  constructor
  · intro X hx
    have adm := flip_indep.mp hx
    have c := Finset.card_le_card (outgoing_sub adm)
    simp only [Finset.card_singleton] at c
    have le := shore_le hk reg (flip X) (by omega)
    change X.1.card ≤ (flip X).2.card at le
    have h := hc X
    omega
  · rw [← optimal_count he con hk reg]
    apply Finset.card_nbij' flip flip
    · intro X hx
      obtain ⟨_, h, hcard⟩ := Finset.mem_filter.mp hx
      have cnt := hc X
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show (flip X).1.card = (flip X).2.card by
        change X.1.card = (flip X).2.card; omega), flip_indep.mp h⟩
    · intro X hx
      obtain ⟨_,hcard,h⟩ := Finset.mem_filter.mp hx
      have cnt := hc X
      have invol : flip (flip X) = X := by simp [flip]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, flip_indep.mpr (invol.symm ▸ h), ?_⟩
      change X.1.card + (flip X).2.card = n
      omega
    · intro X _; simp [flip]
    · intro X _; simp [flip]

end PEqualNP.Outside.L_lib_2433.Aux

open PEqualNP.Outside.L_lib_2433.Aux

theorem PEqualNP.Outside.L_lib_2433 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat), 3 ≤ k →
  let V := Fin n
  let connected := fun (F : Finset (V × V)) =>
    ∀ A B : Finset V, (∀ p ∈ F, p.1 ∈ A ↔ p.2 ∈ B) →
      (A = ∅ ∧ B = ∅) ∨ (A = Finset.univ ∧ B = Finset.univ)
  ∀ E : Finset (V × V), connected E →
    (∀ i : V, (E.filter (fun p => p.1 = i)).card = k ∧
      (E.filter (fun p => p.2 = i)).card = k) →
    ∀ e ∈ E,
      let D := E.erase e
      let independent := fun (X : Finset V × Finset V) =>
        ∀ p ∈ D, ¬(p.1 ∈ X.1 ∧ p.2 ∈ X.2)
      (∀ X, independent X → X.1.card + X.2.card ≤ n) ∧
        ((Finset.univ : Finset (Finset V × Finset V)).filter
          (fun X => independent X ∧ X.1.card + X.2.card = n)).card =
            2 + (D.filter (fun f => ¬connected (D.erase f))).card := by
  intro n k hk
  dsimp only
  intro E hcon hreg e he
  classical
  have reg : regular k E := by
    unfold regular
    convert! hreg using 8
  have h := finalResult n k hk E hcon reg e he
  unfold independentSets bridges indep conn at h
  convert! h using 12 <;> simp only [Finset.mem_erase] 
