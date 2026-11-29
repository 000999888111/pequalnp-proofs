import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

abbrev Square (n : Nat) := Fin n × Fin n
abbrev Placement (n : Nat) := Finset (Square n)

def rook {n : Nat} (D : Placement n) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b

variable {n : Nat}

def shadow (D : Placement n) (z : Square n) : Placement n :=
  D.filter (fun a => a.1 ≠ z.1 ∧ a.2 ≠ z.2)

def measure (D : Placement n) (z : Square n) : Nat := (shadow D z).card

def allowed (D : Placement n) (z : Square n) (π : Equiv.Perm (Fin n)) : Prop :=
  π z.1 = z.2 ∧ ∀ a ∈ D, π a.1 ≠ a.2

def obs (D : Placement n) (z : Square n) : Nat :=
  (univ.filter (fun π : Equiv.Perm (Fin n) =>
    π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card

lemma recover_shadow (D : Placement n) (z : Square n) :
    obs D z = (univ.filter (allowed (shadow D z) z)).card := by
  unfold obs
  apply congrArg Finset.card
  apply Finset.ext
  intro π
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [allowed,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hp,ha⟩
    exact ⟨hp,fun a h => ha a (mem_filter.mp h).1 (mem_filter.mp h).2.1⟩
  · rintro ⟨hp,ha⟩
    refine ⟨hp,fun a hD hrow hbad => ?_⟩
    have hcol : a.2 ≠ z.2 := by
      intro h
      exact hrow (π.injective (hbad.trans (h.trans hp.symm)))
    exact ha a (mem_filter.mpr ⟨hD,hrow,hcol⟩) hbad

lemma shadow_rook {D : Placement n} (h : rook D) (z : Square n) : rook (shadow D z) :=
  fun a ha b hb => h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1

lemma rook_restrict {D E : Placement n} (hD : rook D) (h : E ⊆ D) : rook E :=
  fun a ha b hb => hD a (h ha) b (h hb)

lemma rook_fst {D : Placement n} (h : rook D) :
    Function.Injective (fun a : D => a.val.1) := by
  intro a b he
  exact Subtype.ext (h a a.property b b.property (Or.inl he))

lemma rook_snd {D : Placement n} (h : rook D) :
    Function.Injective (fun a : D => a.val.2) := by
  intro a b he
  exact Subtype.ext (h a a.property b b.property (Or.inr he))

lemma rook_extend {D : Placement n} (hD : rook D) :
    ∃ π : Equiv.Perm (Fin n), ∀ a ∈ D, π a.1 = a.2 := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : D => a.val.1) (fun a : D => a.val.2) (rook_fst hD) (rook_snd hD)
  exact ⟨π,fun a ha => hπ ⟨a,ha⟩⟩

lemma append_rook {D : Placement n} (hd : rook D) (z : Square n)
    (hz : ∀ a ∈ D, a.1 ≠ z.1 ∧ a.2 ≠ z.2) : rook (insert z D) := by
  intro a ha b hb he
  rcases mem_insert.mp ha with h | ha'
  · subst a
    rcases mem_insert.mp hb with h | hb'
    · exact h.symm
    · exact False.elim (he.elim (fun h => (hz b hb').1 h.symm) (fun h => (hz b hb').2 h.symm))
  · rcases mem_insert.mp hb with h | hb'
    · subst b
      exact False.elim (he.elim (hz a ha').1 (hz a ha').2)
    · exact hd a ha' b hb' he

lemma inject_pinned_coordinate {D : Placement n} (hD : rook D) {z : Square n}
    (hz : ∀ a ∈ D, a.1 ≠ z.1 ∧ a.2 ≠ z.2) :
    Function.Injective (fun a : Option ↥D => a.elim z.1 (fun p => p.val.1)) ∧
    Function.Injective (fun a : Option ↥D => a.elim z.2 (fun p => p.val.2)) := by
  constructor
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact ((hz b b.property).1 h.symm).elim
    · exact ((hz a a.property).1 h).elim
    · exact congrArg some (rook_fst hD h)
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact ((hz b b.property).2 h.symm).elim
    · exact ((hz a a.property).2 h).elim
    · exact congrArg some (rook_snd hD h)

lemma relabel_placement {D E : Placement n} (hD : rook D) (hE : rook E)
    {z w : Square n} (hz : ∀ a ∈ D, a.1 ≠ z.1 ∧ a.2 ≠ z.2)
    (hw : ∀ a ∈ E, a.1 ≠ w.1 ∧ a.2 ≠ w.2) (he : D.card = E.card) :
    ∃ (r s : Equiv.Perm (Fin n)), r z.1 = w.1 ∧ s z.2 = w.2 ∧
      (∀ a, a ∈ D ↔ (r a.1,s a.2) ∈ E) := by
  let e : ↥D ≃ ↥E := D.equivOfCardEq he
  let e' : Option ↥D ≃ Option ↥E := Equiv.optionCongr e
  have hD' := inject_pinned_coordinate hD hz
  have hE' := inject_pinned_coordinate hE hw
  obtain ⟨r,hr⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Option ↥D => a.elim z.1 (fun p => p.val.1))
    (fun a : Option ↥D => (e' a).elim w.1 (fun p => p.val.1))
    hD'.1 (hE'.1.comp e'.injective)
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Option ↥D => a.elim z.2 (fun p => p.val.2))
    (fun a : Option ↥D => (e' a).elim w.2 (fun p => p.val.2))
    hD'.2 (hE'.2.comp e'.injective)
  refine ⟨r,s,hr none,hs none,?_⟩
  intro a
  constructor
  · intro ha
    have ha' : (r a.1,s a.2) = (e ⟨a,ha⟩).val :=
      Prod.ext (hr (some ⟨a,ha⟩)) (hs (some ⟨a,ha⟩))
    exact ha'.symm ▸ (e ⟨a,ha⟩).property
  · intro ha
    let b := e.symm ⟨(r a.1,s a.2),ha⟩
    have heq : (e b).val = (r a.1,s a.2) := by simp [b]
    have hr' : r b.val.1 = r a.1 := (hr (some b)).trans (congrArg Prod.fst heq)
    have hs' : s b.val.2 = s a.2 := (hs (some b)).trans (congrArg Prod.snd heq)
    have hba : b.val = a := Prod.ext (r.injective hr') (s.injective hs')
    exact hba ▸ b.property

def changed (r s π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  r.symm.trans (π.trans s)

lemma allowed_change {D E : Placement n} {z w : Square n}
    (r s : Equiv.Perm (Fin n)) (hr : r z.1 = w.1) (hs : s z.2 = w.2)
    (ht : ∀ a, a ∈ D ↔ (r a.1,s a.2) ∈ E) (π : Equiv.Perm (Fin n)) :
    allowed E w (changed r s π) ↔ allowed D z π := by
  have hz : r.symm w.1 = z.1 := by rw [← hr]; simp
  simp only [allowed,changed,Equiv.trans_apply,hz,← hs,Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨h,ha⟩
    refine ⟨h,fun a hD hbad => ?_⟩
    have hE := (ht a).mp hD
    exact ha (r a.1,s a.2) hE (by simpa using congrArg s hbad)
  · rintro ⟨h,ha⟩
    refine ⟨h,fun a hE hbad => ?_⟩
    let b : Square n := (r.symm a.1,s.symm a.2)
    have hb : b ∈ D := (ht b).mpr (by simpa [b] using hE)
    exact ha b hb (s.injective (by simpa [b] using hbad))

lemma equal_count {D E : Placement n} (hD : rook D) (hE : rook E)
    (z w : Square n) (hc : measure D z = measure E w) : obs D z = obs E w := by
  obtain ⟨r,s,hr,hs,h⟩ := relabel_placement (shadow_rook hD z) (shadow_rook hE w)
    (fun a ha => (mem_filter.mp ha).2) (fun a ha => (mem_filter.mp ha).2) hc
  rw [recover_shadow,recover_shadow]
  refine Finset.card_bij (fun π _ => changed r s π) ?_ ?_ ?_
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _,(allowed_change r s hr hs h π).mpr (mem_filter.mp hπ).2⟩
  · intro a _ b _ he
    apply Equiv.ext
    intro i
    exact s.injective (by simpa [changed] using DFunLike.congr_fun he (r i))
  · intro π hπ
    let τ := changed r.symm s.symm π
    have he : changed r s τ = π := by ext i; simp [τ,changed]
    exact ⟨τ,mem_filter.mpr ⟨mem_univ _,(allowed_change r s hr hs h τ).mp (he.symm ▸ (mem_filter.mp hπ).2)⟩,he⟩

def containsGraph (π : Equiv.Perm (Fin n)) : Placement n :=
  univ.image (fun x : Fin n => (x,π x))

@[simp] lemma mem_graph {π : Equiv.Perm (Fin n)} {a : Square n} :
    a ∈ containsGraph π ↔ π a.1 = a.2 := by
  rcases a with ⟨a,b⟩
  simp [containsGraph]

lemma graph_rook (π : Equiv.Perm (Fin n)) : rook (containsGraph π) := by
  intro a ha b hb h
  have ha' := mem_graph.mp ha
  have hb' := mem_graph.mp hb
  have hfst : a.1 = b.1 := h.elim id (fun h => π.injective (ha'.trans (h.trans hb'.symm)))
  exact Prod.ext hfst (ha'.symm.trans ((congrArg π hfst).trans hb'))

@[simp] lemma card_graph (π : Equiv.Perm (Fin n)) : (containsGraph π).card = n := by
  rw [containsGraph,card_image_of_injective _ (fun a b h => congrArg Prod.fst h),card_univ,Fintype.card_fin]

lemma graph_inj : Function.Injective (@containsGraph n) := by
  intro π σ h
  apply Equiv.ext
  intro a
  symm
  apply (mem_graph (π:=σ) (a:=(a,π a))).mp
  rw [← h]
  exact mem_graph.mpr rfl

def rowUsed (D : Placement n) (i : Fin n) : Prop := ∃ a ∈ D, a.1 = i
def colUsed (D : Placement n) (j : Fin n) : Prop := ∃ a ∈ D, a.2 = j

lemma score_formula (D : Placement n) (hd : rook D) (z : Square n) :
    measure D z + (if rowUsed D z.1 then 1 else 0) + (if colUsed D z.2 then 1 else 0) =
      D.card + (if z ∈ D then 1 else 0) := by
  let R := D.filter (fun a => a.1 = z.1)
  let C := D.filter (fun a => a.2 = z.2)
  have hr : R.card = if rowUsed D z.1 then 1 else 0 := by
    by_cases h : rowUsed D z.1
    · obtain ⟨a,ha,hea⟩ := h
      have hR : R = {a} := by
        ext b
        simp only [R,mem_filter,mem_singleton]
        exact ⟨fun ⟨hb,heb⟩ => hd b hb a ha (Or.inl (heb.trans hea.symm)),fun h => h.symm ▸ ⟨ha,hea⟩⟩
      rw [hR,card_singleton,if_pos ⟨a,ha,hea⟩]
    · rw [if_neg h,card_eq_zero]
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      exact h ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hc : C.card = if colUsed D z.2 then 1 else 0 := by
    by_cases h : colUsed D z.2
    · obtain ⟨a,ha,hea⟩ := h
      have hC : C = {a} := by
        ext b
        simp only [C,mem_filter,mem_singleton]
        exact ⟨fun ⟨hb,heb⟩ => hd b hb a ha (Or.inr (heb.trans hea.symm)),fun h => h.symm ▸ ⟨ha,hea⟩⟩
      rw [hC,card_singleton,if_pos ⟨a,ha,hea⟩]
    · rw [if_neg h,card_eq_zero]
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      exact h ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hI : (R ∩ C).card = if z ∈ D then 1 else 0 := by
    have he : R ∩ C = D ∩ {z} := by
      ext a
      simp only [R,C,mem_inter,mem_filter,mem_singleton,Prod.ext_iff]
      tauto
    rw [he]
    by_cases h : z ∈ D
    · rw [if_pos h,inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton]
    · rw [if_neg h]
      have hz : D ∩ {z} = ∅ := by ext a; simp_all
      simp [hz]
  have hs : shadow D z = D \ (R ∪ C) := by
    ext a
    simp only [shadow,R,C,mem_filter,mem_sdiff,mem_union]
    tauto
  have hsub : R ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum := card_union_add_card_inter R C
  have hle := card_le_card hsub
  rw [measure,hs,card_sdiff_of_subset hsub,← hr,← hc,← hI]
  omega

lemma graph_full_score (π : Equiv.Perm (Fin n)) (z : Square n) :
    measure (containsGraph π) z + 2 = n + (if π z.1 = z.2 then 1 else 0) := by
  have hr : rowUsed (containsGraph π) z.1 :=
    ⟨(z.1,π z.1),mem_graph.mpr rfl,rfl⟩
  have hc : colUsed (containsGraph π) z.2 :=
    ⟨(π.symm z.2,z.2),mem_graph.mpr (π.apply_symm_apply _),rfl⟩
  have h := score_formula (containsGraph π) (graph_rook π) z
  rw [if_pos hr,if_pos hc,card_graph] at h
  simpa only [mem_graph,Nat.add_assoc,Nat.reduceAdd] using h

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

lemma rotate_away {m : Nat} (hm : 2 ≤ m) (a : Fin m) : finRotate m a ≠ a := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, m = k+1 := ⟨m-1, by omega⟩
  intro he
  have h := congrArg Fin.val he
  rw [coe_finRotate] at h
  split at h
  · rename_i heq
    have hv : a.val = k := by simpa using congrArg Fin.val heq
    omega
  · omega

lemma avoid_two (hn : 4 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin n), p a = a ∧ p b = b ∧
      ∀ x, x ≠ a → x ≠ b → p x ≠ x := by
  let E : Finset (Fin n) := {a,b}
  let C : Finset (Fin n) := univ \ E
  have hc : C.card = n-2 := by
    rw [card_sdiff_of_subset (subset_univ E), card_univ,Fintype.card_fin]
    simp [E,hab]
  let e : C ≃ Fin (n-2) := Fintype.equivFinOfCardEq (by simpa using hc)
  let r : Equiv.Perm C := (e.trans (finRotate (n-2))).trans e.symm
  let p : Equiv.Perm (Fin n) := Equiv.Perm.subtypeCongr r (Equiv.refl {x // x ∉ C})
  refine ⟨p,?_ ,?_ ,?_⟩
  · exact Equiv.Perm.subtypeCongr.right_apply r _ (by simp [C,E])
  · exact Equiv.Perm.subtypeCongr.right_apply r _ (by simp [C,E])
  · intro x xa xb h
    have hx : x ∈ C := by simp [C,E,xa,xb]
    have H : p x = (r ⟨x,hx⟩).val := Equiv.Perm.subtypeCongr.left_apply r _ hx
    have Heq : r ⟨x,hx⟩ = (⟨x,hx⟩ : C) := Subtype.ext (H.symm.trans h)
    have Hrot : finRotate (n-2) (e ⟨x,hx⟩) = e ⟨x,hx⟩ := by
      simpa only [r,Equiv.trans_apply,Equiv.apply_symm_apply] using congrArg e Heq
    exact rotate_away (by omega) _ Hrot

lemma strict_allowed {A B : Placement n} {z : Square n} (hn : 4 ≤ n)
    (hB : rook B) (hApart : A ⊆ B) (hne : A ≠ B)
    (hz : ∀ a ∈ B, a.1 ≠ z.1 ∧ a.2 ≠ z.2) :
    (univ.filter (allowed B z)).card < (univ.filter (allowed A z)).card := by
  obtain ⟨a,ha,hna⟩ : ∃ a ∈ B, a ∉ A := by
    by_contra h
    apply hne
    exact Subset.antisymm hApart (fun a ha => by
      by_contra hn
      exact h ⟨a,ha,hn⟩)
  obtain ⟨r,hr₁,hr₂,hr⟩ := avoid_two hn (hz a ha).1.symm
  obtain ⟨p,hp⟩ := rook_extend (append_rook hB z hz)
  let π := r.trans p
  have hpz : π z.1 = z.2 := by
    simp only [π,Equiv.trans_apply,hr₁]
    exact hp z (mem_insert_self _ _)
  have nohit : allowed A z π := by
    refine ⟨hpz,fun b hb he => ?_⟩
    have hb' := hApart hb
    have hne : b.1 ≠ a.1 := by
      intro h
      exact hna (hB b hb' a ha (Or.inl h) ▸ hb)
    have hp' := hp b (mem_insert_of_mem hb')
    have hz' := (hz b hb').1
    exact hr b.1 hz' hne (p.injective (he.trans hp'.symm))
  have hit : ¬ allowed B z π := by
    intro h
    apply h.2 a ha
    simp only [π,Equiv.trans_apply,hr₂]
    exact hp a (mem_insert_of_mem ha)
  have hs : univ.filter (allowed B z) ⊆ univ.filter (allowed A z) := by
    intro a ha
    obtain ⟨_,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _,h.1,fun b hb => h.2 b (hApart hb)⟩
  apply card_lt_card
  refine (ssubset_iff_subset_ne).mpr ⟨hs,fun he => ?_⟩
  have hm : π ∈ univ.filter (allowed A z) := mem_filter.mpr ⟨mem_univ _,nohit⟩
  rw [← he] at hm
  exact hit (mem_filter.mp hm).2

lemma obs_strict {D E : Placement n} (hn : 4 ≤ n) (hD : rook D) (hE : rook E)
    (z w : Square n) (h : measure D z < measure E w) : obs E w < obs D z := by
  let B := shadow E w
  obtain ⟨A,hAs,hAc⟩ := exists_subset_card_eq (s:=B) (Nat.le_of_lt h)
  have hB : rook B := shadow_rook hE w
  have hAv : ∀ a ∈ A, a.1 ≠ w.1 ∧ a.2 ≠ w.2 := fun a ha => (mem_filter.mp (hAs ha)).2
  have hBv : ∀ a ∈ B, a.1 ≠ w.1 ∧ a.2 ≠ w.2 := fun a ha => (mem_filter.mp ha).2
  have heq : shadow A w = A := filter_eq_self.mpr hAv
  have hm : measure A w = measure D z := by rw [measure,heq,hAc]
  have he := equal_count (rook_restrict hB hAs) hD w z hm
  rw [← he,recover_shadow A w,heq,recover_shadow E w]
  have hne : A ≠ B := by
    intro he
    rw [he] at hAc
    have hB' : B.card = measure E w := rfl
    omega
  exact strict_allowed hn hB hAs hne hBv

lemma obs_eq_iff {D E : Placement n} (hn : 4 ≤ n) (hD : rook D) (hE : rook E)
    (z w : Square n) : obs D z = obs E w ↔ measure D z = measure E w := by
  constructor
  · intro he
    by_contra! hn'
    rcases lt_or_gt_of_ne hn' with h | h
    · exact (Nat.ne_of_lt (obs_strict hn hD hE z w h)) he.symm
    · exact (Nat.ne_of_lt (obs_strict hn hE hD w z h)) he
  · exact equal_count hD hE z w

def interpret (n : Nat) (m : Nat) : Nat :=
  if h : ∃ (D : Placement n) (z : Square n), rook D ∧ obs D z = m then
    measure h.choose h.choose_spec.choose
  else 0

lemma interpret_obs (hn : 4 ≤ n) {D : Placement n} (hd : rook D) (z : Square n) :
    interpret n (obs D z) = measure D z := by
  have h : ∃ (D' : Placement n) (z' : Square n), rook D' ∧ obs D' z' = obs D z :=
    ⟨D,z,hd,rfl⟩
  rw [interpret,dif_pos h]
  exact (obs_eq_iff hn h.choose_spec.choose_spec.1 hd _ _).mp h.choose_spec.choose_spec.2

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

def transcript {S Q : Type*} (answer : S → Q → Nat) (ask : List Nat → Q) (d : Nat) (s : S) :
    List Nat := ((fun h : List Nat => answer s (ask h) :: h)^[d]) []

inductive Resolves {S Q : Type*} (answer : S → Q → Nat) : Set S → Nat → Prop
  | known {U d} : U.Subsingleton → Resolves answer U d
  | query {U d} (q : Q) :
      (∀ m : Nat, Resolves answer {s ∈ U | answer s q = m} d) →
      Resolves answer U (d+1)

namespace Resolves

variable {S Q : Type*} {ans : S → Q → Nat} {U V : Set S} {d e : Nat}

theorem restrict (h : Resolves ans V d) (hsub : U ⊆ V) : Resolves ans U d := by
  induction h generalizing U with
  | known hs => exact .known (fun _ hx _ hy => hs (hsub hx) (hsub hy))
  | query q _ ih => exact .query q (fun m => ih m (fun _ h => ⟨hsub h.1,h.2⟩))

theorem pad (h : Resolves ans U d) (le : d ≤ e) : Resolves ans U e := by
  induction h generalizing e with
  | known hs => exact .known hs
  | @query U d q h ih =>
    cases e with
    | zero => omega
    | succ e => exact .query q (fun m => ih m (by omega))

theorem empty [DecidableEq S] (h : ¬ ∃ s, s ∈ U) : Resolves ans U d :=
  .known (fun a ha _ _ => (h ⟨a,ha⟩).elim)

lemma inspect (l : List Q) (k : Nat)
    (h : ∀ a ∈ U, Resolves ans {b ∈ U | ∀ q ∈ l, ans b q = ans a q} k) :
    Resolves ans U (l.length + k) := by
  induction l generalizing U with
  | nil =>
    by_cases hn : ∃ a, a ∈ U
    · obtain ⟨a,ha⟩ := hn
      have hp := h a ha
      simpa using hp
    · exact .known (fun a ha _ _ => (hn ⟨a,ha⟩).elim)
  | cons q l ih =>
    simp only [List.length_cons,Nat.succ_add]
    apply Resolves.query q
    intro m
    have matchU (a) (ha : a ∈ {s ∈ U | ans s q = m}) :
        Resolves ans {b ∈ {s ∈ U | ans s q = m} | ∀ z ∈ l, ans b z = ans a z} k := by
      apply (h a ha.1).restrict
      rintro b ⟨hb,hbr⟩
      refine ⟨hb.1,?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hb.2.trans ha.2.symm
      · exact hbr z hz
    exact ih matchU

lemma inspect_finset [DecidableEq Q] (T : Finset Q) (k : Nat)
    (h : ∀ a ∈ U, Resolves ans {b ∈ U | ∀ q ∈ T, ans b q = ans a q} k) :
    Resolves ans U (T.card + k) := by
  simpa only [Finset.length_toList] using
    (inspect T.toList k (fun a ha => by simpa only [Finset.mem_toList] using h a ha))

lemma split {z : Q} (f : Nat → Set S) (h : ∀ m, Resolves ans (f m) d)
    (hf : ∀ s ∈ U, s ∈ f (ans s z)) : Resolves ans U (d+1) :=
  .query z (fun m => (h m).restrict (fun s hs => hs.2 ▸ hf s hs.1))

def root (z : Q) (k : Nat → List Nat → Q) (h : List Nat) : Q :=
  match h.getLast? with
  | none => z
  | some a => k a h.dropLast

lemma root_tail (z : Q) (k : Nat → List Nat → Q) (a : Nat) (w : List Nat) :
    root z k (w ++ [a]) = k a w := by
  simp [root,List.getLast?_append,List.dropLast_append]

lemma transcript_root (z : Q) (k : Nat → List Nat → Q) (d : Nat) (s : S) :
    transcript ans (root z k) (d+1) s =
      transcript ans (k (ans s z)) d s ++ [ans s z] := by
  let a := ans s z
  let f := fun h : List Nat => ans s (root z k h) :: h
  let g := fun h : List Nat => ans s (k a h) :: h
  have h (t : Nat) (w : List Nat) : (f^[t]) (w ++ [a]) = (g^[t]) w ++ [a] := by
    induction t generalizing w with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      change (f^[t]) (ans s (root z k (w ++ [a])) :: (w ++ [a])) = _
      rw [root_tail]
      exact ih (g w)
  rw [transcript,transcript,Function.iterate_succ_apply]
  exact h d []

theorem to_ask [Nonempty Q] (h : Resolves ans U d) :
    ∃ ask : List Nat → Q,
      ∀ s ∈ U, ∀ t ∈ U, transcript ans ask d s = transcript ans ask d t → s = t := by
  induction h with
  | known hs =>
    exact ⟨fun _ => Classical.choice inferInstance,fun s hs' t ht' _ => hs hs' ht'⟩
  | @query U d z h ih =>
    choose k hk using ih
    refine ⟨root z k,?_⟩
    intro s hs t ht he
    rw [transcript_root,transcript_root] at he
    have ha : ans s z = ans t z := by
      have h := congrArg List.getLast? he
      simpa [List.getLast?_append] using h
    apply hk (ans s z) s ⟨hs,rfl⟩ t ⟨ht,ha.symm⟩
    rw [← ha] at he
    exact List.append_cancel_right he

end Resolves

variable {n : Nat}

def works (full : Bool) (d : Nat) : Prop :=
  ∃ ask : List Nat → Square n,
    ∀ D E : Placement n, rook D → rook E → (full = true → D.card = n ∧ E.card = n) →
      transcript obs ask d D = transcript obs ask d E → D = E

def relevant (n : Nat) (full : Bool) : Set (Placement n) :=
  {D | rook D ∧ (full = true → D.card = n)}

lemma transcript_interpret (hn : 4 ≤ n) {D : Placement n} (hd : rook D)
    (ask : List Nat → Square n) (d : Nat) :
    (transcript obs (fun h => ask (h.map (interpret n))) d D).map (interpret n) =
      transcript measure ask d D := by
  let f := fun h : List Nat => obs D (ask (h.map (interpret n))) :: h
  let g := fun h : List Nat => measure D (ask h) :: h
  have h (k : Nat) (w : List Nat) : ((f^[k]) w).map (interpret n) = (g^[k]) (w.map (interpret n)) := by
    induction k generalizing w with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
      congr 1
      simp [f,g,interpret_obs hn hd]
  exact h d []

theorem works_of_resolves (h : Resolves (@measure n) (relevant n full) d)
    (hn : 4 ≤ n) : works (n:=n) full d := by
  letI : Nonempty (Square n) := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  obtain ⟨a,ha⟩ := h.to_ask
  refine ⟨fun h => a (h.map (interpret n)),?_⟩
  intro D E hd he hcard h
  have hD : D ∈ relevant n full := ⟨hd,fun h => (hcard h).1⟩
  have hE : E ∈ relevant n full := ⟨he,fun h => (hcard h).2⟩
  apply ha D hD E hE
  rw [← transcript_interpret hn hd,← transcript_interpret hn he,h]

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

def consistent (N : Placement n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ z ∈ N, π z.1 ≠ z.2

lemma consistent_mono {N L : Placement n} (h : N ⊆ L)
    {π : Equiv.Perm (Fin n)} (hπ : consistent L π) : consistent N π :=
  fun z hz => hπ z (h hz)

lemma same_membership_obs (p r : Equiv.Perm (Fin n)) (z : Square n)
    (h : (p z.1 = z.2) ↔ (r z.1 = z.2)) :
    obs (containsGraph p) z = obs (containsGraph r) z := by
  apply equal_count (graph_rook p) (graph_rook r)
  have hp := graph_full_score p z
  have hr := graph_full_score r z
  by_cases hpz : p z.1 = z.2
  · rw [if_pos hpz] at hp
    rw [if_pos (h.mp hpz)] at hr
    omega
  · rw [if_neg hpz] at hp
    rw [if_neg (fun he => hpz (h.mpr he))] at hr
    omega

lemma adversary (ask : List Nat → Square n) (d : Nat) (N : Placement n)
    (hist : List Nat) (h : ∃ π, consistent N π) :
    ∃ L : Placement n, N ⊆ L ∧ L.card ≤ N.card + d ∧ (∃ π, consistent L π) ∧
      ∀ p r : Equiv.Perm (Fin n), consistent L p → consistent L r →
        ((fun w : List Nat => obs (containsGraph p) (ask w) :: w)^[d]) hist =
        ((fun w : List Nat => obs (containsGraph r) (ask w) :: w)^[d]) hist := by
  induction d generalizing N hist with
  | zero => exact ⟨N,Subset.rfl,by simp,h,fun _ _ _ _ => rfl⟩
  | succ d ih =>
    let z := ask hist
    have new : ∃ N' : Placement n, N ⊆ N' ∧ N'.card ≤ N.card + 1 ∧
        (∃ p, consistent N' p) ∧ ∀ p r : Equiv.Perm (Fin n),
          consistent N' p → consistent N' r → (p z.1 = z.2 ↔ r z.1 = z.2) := by
      by_cases hm : ∃ p, consistent (insert z N) p
      · refine ⟨insert z N,subset_insert _ _,card_insert_le _ _,hm,?_⟩
        intro p r hp hr
        exact iff_of_false (hp z (mem_insert_self _ _)) (hr z (mem_insert_self _ _))
      · refine ⟨N,Subset.rfl,by omega,h,?_⟩
        have force (p : Equiv.Perm (Fin n)) (hp : consistent N p) : p z.1 = z.2 := by
          by_contra hz
          apply hm
          refine ⟨p,?_⟩
          intro x hx
          rcases mem_insert.mp hx with h₁ | h₂
          · rwa [h₁]
          · exact hp x h₂
        exact fun p r hp hr => iff_of_true (force p hp) (force r hr)
    obtain ⟨N',hsub,hb,⟨p₀,hp₀⟩,hfixed⟩ := new
    let hist' := obs (containsGraph p₀) z :: hist
    obtain ⟨L,hL,hbL,hrest,htr⟩ := ih N' hist' ⟨p₀,hp₀⟩
    refine ⟨L,hsub.trans hL,by omega,hrest,?_⟩
    intro p r hp hr
    have hep : obs (containsGraph p) z = obs (containsGraph p₀) z :=
      same_membership_obs p p₀ z (hfixed p p₀ (consistent_mono hL hp) hp₀)
    have her : obs (containsGraph r) z = obs (containsGraph p₀) z :=
      same_membership_obs r p₀ z (hfixed r p₀ (consistent_mono hL hr) hp₀)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    change ((fun w : List Nat => obs (containsGraph p) (ask w) :: w)^[d])
        (obs (containsGraph p) z :: hist) =
      ((fun w : List Nat => obs (containsGraph r) (ask w) :: w)^[d])
        (obs (containsGraph r) z :: hist)
    rw [hep,her]
    exact htr p r hp hr

lemma unique_requires_pairs (N : Placement n) (π : Equiv.Perm (Fin n)) (hp : consistent N π)
    (h : ∀ p : Equiv.Perm (Fin n), consistent N p → p = π) :
    n.choose 2 ≤ N.card := by
  let blame (z : Square n) : Finset (Fin n) := {z.1, π.symm z.2}
  have hs : (univ : Finset (Fin n)).powersetCard 2 ⊆ N.image blame := by
    intro T hT
    have hT₂ := (mem_powersetCard.mp hT).2
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hT₂
    have cross : (a,π b) ∈ N ∨ (b,π a) ∈ N := by
      by_contra hh
      have ha : (a,π b) ∉ N := fun he => hh (Or.inl he)
      have hb : (b,π a) ∉ N := fun he => hh (Or.inr he)
      let r := (Equiv.swap a b).trans π
      have hr : consistent N r := by
        rintro ⟨i,j⟩ hij he
        change π (Equiv.swap a b i) = j at he
        by_cases hia : i = a
        · subst i
          rw [Equiv.swap_apply_left] at he
          exact ha (he.symm ▸ hij)
        · by_cases hib : i = b
          · subst i
            rw [Equiv.swap_apply_right] at he
            exact hb (he.symm ▸ hij)
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib] at he
            exact hp (i,j) hij he
      have heq := DFunLike.congr_fun (h r hr) a
      have he' : π b = π a := by simpa [r] using heq
      exact hab (π.injective he'.symm)
    rcases cross with ha | hb
    · exact mem_image.mpr ⟨(a,π b),ha,by simp [blame]⟩
    · exact mem_image.mpr ⟨(b,π a),hb,by simp [blame,pair_comm]⟩
  have hd := (card_le_card hs).trans (card_image_le (s:=N) (f:=blame))
  simpa [card_powersetCard] using hd

theorem works_lower {b : Bool} {d : Nat} (hw : works (n:=n) b d) :
    n.choose 2 ≤ d := by
  obtain ⟨ask,hw⟩ := hw
  have h : ∃ π : Equiv.Perm (Fin n), consistent ∅ π :=
    ⟨Equiv.refl _,by simp [consistent]⟩
  obtain ⟨N,_,hN,⟨p,hp⟩,had⟩ := adversary ask d ∅ [] h
  have hu (π : Equiv.Perm (Fin n)) (hπ : consistent N π) : π = p := by
    apply graph_inj
    refine hw _ _ (graph_rook π) (graph_rook p) (by simp) ?_
    exact had π p hπ hp
  exact (unique_requires_pairs N p hp hu).trans (by simpa using hN)

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

lemma fixed_rank_cell {D E : Placement n} (hd : rook D) (he : rook E)
    (hcard : D.card = E.card) (z : Square n) (hr : rowUsed D z.1 ↔ rowUsed E z.1)
    (hc : colUsed D z.2 ↔ colUsed E z.2) (h : measure D z = measure E z) :
    z ∈ D ↔ z ∈ E := by
  have h₁ := score_formula D hd z
  have h₂ := score_formula E he z
  have hr' : (if rowUsed D z.1 then 1 else 0) = if rowUsed E z.1 then 1 else 0 := by
    by_cases h : rowUsed D z.1
    · simp [h,hr.mp h]
    · have hn : ¬ rowUsed E z.1 := fun hp => h (hr.mpr hp)
      simp [h,hn]
  have hc' : (if colUsed D z.2 then 1 else 0) = if colUsed E z.2 then 1 else 0 := by
    by_cases h : colUsed D z.2
    · simp [h,hc.mp h]
    · have hn : ¬ colUsed E z.2 := fun hp => h (hc.mpr hp)
      simp [h,hn]
  rw [h,hr',hc',hcard] at h₁
  by_cases hD : z ∈ D <;> by_cases hE : z ∈ E <;> simp [hD,hE] at h₁ h₂ ⊢ <;> omega

lemma choose_succ_two (m : Nat) : (m+1).choose 2 = m.choose 2 + m := by
  calc
    (m+1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    _ = m.choose 2 + m := by rw [Nat.choose_one_right,Nat.add_comm]

theorem find_matching (U : Set (Placement n)) (R C : Finset (Fin n)) (heq : R.card = C.card)
    (hRook : ∀ D ∈ U, rook D)
    (hCard : ∀ D ∈ U, ∀ E ∈ U, D.card = E.card)
    (hRow : ∀ D ∈ U, ∀ i ∈ R, ∃ j ∈ C, (i,j) ∈ D)
    (hCol : ∀ D ∈ U, ∀ j ∈ C, ∃ i ∈ R, (i,j) ∈ D)
    (hOutside : ∀ D ∈ U, ∀ E ∈ U, ∀ z : Square n, z.1 ∉ R → (z ∈ D ↔ z ∈ E)) :
    Resolves (@measure n) U (R.card.choose 2) := by
  generalize hh : R.card = m
  induction m generalizing U R C with
  | zero =>
    have r : R = ∅ := card_eq_zero.mp hh
    apply Resolves.known
    intro D hd E he
    ext z
    exact hOutside D hd E he z (by simp [r])
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < R.card)
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < C.card)
    let Q : Finset (Square n) := (C.erase b).image (fun j => (a,j))
    have hQ : Q.card = m := by
      rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),card_erase_of_mem hb]
      omega
    have bd : (m+1).choose 2 = Q.card + m.choose 2 := by
      rw [choose_succ_two,hQ,Nat.add_comm]
    rw [bd]
    apply Resolves.inspect_finset Q (m.choose 2)
    intro D hD
    let U' : Set (Placement n) := {E ∈ U | ∀ z ∈ Q, measure E z = measure D z}
    change Resolves (@measure n) U' (m.choose 2)
    obtain ⟨p,hp,hpD⟩ := hRow D hD a ha
    have shares (E : Placement n) (hE : E ∈ U') : (a,p) ∈ E := by
      obtain ⟨v,hv,hvE⟩ := hRow E hE.1 a ha
      by_cases hh : v = p
      · simpa only [hh] using hvE
      · have no_other_D : (a,v) ∉ D := by
          intro hn
          exact hh (congrArg Prod.snd ((hRook D hD) (a,v) hn (a,p) hpD (Or.inl rfl)))
        have no_other_E : (a,p) ∉ E := by
          intro hn
          exact hh (congrArg Prod.snd ((hRook E hE.1) (a,v) hvE (a,p) hn (Or.inl rfl)))
        have same (j : Fin n) (hj : j ∈ C) (hbj : j ≠ b) :
            (a,j) ∈ E ↔ (a,j) ∈ D := by
          have hQj : (a,j) ∈ Q := mem_image.mpr ⟨j,mem_erase.mpr ⟨hbj,hj⟩,rfl⟩
          obtain ⟨x,hx,hxD⟩ := hCol D hD j hj
          obtain ⟨y,hy,hyE⟩ := hCol E hE.1 j hj
          exact fixed_rank_cell (hRook E hE.1) (hRook D hD) (hCard E hE.1 D hD) (a,j)
            (iff_of_true ⟨(a,v),hvE,rfl⟩ ⟨(a,p),hpD,rfl⟩)
            (iff_of_true ⟨(y,j),hyE,rfl⟩ ⟨(x,j),hxD,rfl⟩) (hE.2 _ hQj)
        by_cases hpb : p = b
        · exact (no_other_D ((same v hv (fun h => hh (h.trans hpb.symm))).mp hvE)).elim
        · exact (no_other_E ((same p hp hpb).mpr hpD)).elim
    have hRa : (R.erase a).card = m := by rw [card_erase_of_mem ha,hh]; omega
    have hCp : (C.erase p).card = m := by rw [card_erase_of_mem hp,← heq,hh]; omega
    refine ih U' (R.erase a) (C.erase p) (hRa.trans hCp.symm)
      (fun E hE => hRook E hE.1) (fun E hE L hL => hCard E hE.1 L hL.1) ?_ ?_ ?_ hRa
    · intro E hE i hi
      obtain ⟨j,hj,hij⟩ := hRow E hE.1 i (mem_erase.mp hi).2
      have hjne : j ≠ p := by
        intro hh
        have he := (hRook E hE.1) (i,j) hij (a,p) (shares E hE) (Or.inr hh)
        exact (mem_erase.mp hi).1 (congrArg Prod.fst he)
      exact ⟨j,mem_erase.mpr ⟨hjne,hj⟩,hij⟩
    · intro E hE j hj
      obtain ⟨i,hi,hij⟩ := hCol E hE.1 j (mem_erase.mp hj).2
      have hine : i ≠ a := by
        intro hh
        have he := (hRook E hE.1) (i,j) hij (a,p) (shares E hE) (Or.inl hh)
        exact (mem_erase.mp hj).1 (congrArg Prod.snd he)
      exact ⟨i,mem_erase.mpr ⟨hine,hi⟩,hij⟩
    · intro E hE L hL z hz
      by_cases hzr : z.1 ∈ R
      · have he : z.1 = a := by by_contra hh; exact hz (mem_erase.mpr ⟨hh,hzr⟩)
        have eq_cell {D : Placement n} (hd : D ∈ U') : z ∈ D ↔ z = (a,p) :=
          ⟨fun h => (hRook D hd.1) z h (a,p) (shares D hd) (Or.inl he),
            fun h => h.symm ▸ shares D hd⟩
        exact (eq_cell hE).trans (eq_cell hL).symm
      · exact hOutside E hE.1 L hL.1 z hzr

lemma full_eq_graph {D : Placement n} (hD : rook D) (hc : D.card = n) :
    ∃ π : Equiv.Perm (Fin n), D = containsGraph π := by
  obtain ⟨π,hπ⟩ := rook_extend hD
  have hs : D ⊆ containsGraph π := fun a ha => mem_graph.mpr (hπ a ha)
  exact ⟨π,eq_of_subset_of_card_le hs (by rw [hc,card_graph])⟩

theorem resolves_full :
    Resolves (@measure n) (relevant n true) (n.choose 2) := by
  have h := find_matching (relevant n true) (univ : Finset (Fin n)) (univ : Finset (Fin n)) rfl
     (fun _ h => h.1) (fun _ h _ h' => (h.2 rfl).trans (h'.2 rfl).symm)
     (by
       intro D h a _
       obtain ⟨π,rfl⟩ := full_eq_graph h.1 (h.2 rfl)
       exact ⟨π a,mem_univ _,mem_graph.mpr rfl⟩)
     (by
       intro D h b _
       obtain ⟨π,rfl⟩ := full_eq_graph h.1 (h.2 rfl)
       exact ⟨π.symm b,mem_univ _,mem_graph.mpr (π.apply_symm_apply b)⟩)
     (fun _ _ _ _ z h => (h (mem_univ z.1)).elim)
  simpa using h

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

def bit (P : Prop) : Nat := if P then 1 else 0

def belowRow (D : Placement n) (p : Fin n) : Placement n := D.filter (fun x => x.1 ≠ p)
def getRows (D : Placement n) : Finset (Fin n) := D.image Prod.fst
def getCols (D : Placement n) : Finset (Fin n) := D.image Prod.snd
def rowCount (D : Placement n) (p : Fin n) : Nat := (belowRow D p).card
def lowCols (D : Placement n) (p : Fin n) := getCols (belowRow D p)
def highCols (D : Placement n) (p : Fin n) := univ \ lowCols D p
def otherRows (p : Fin n) : Finset (Fin n) := univ.erase p

lemma low_mem {D : Placement n} {p j : Fin n} :
    j ∈ lowCols D p ↔ ∃ i : Fin n, i ≠ p ∧ (i,j) ∈ D := by
  simp only [lowCols,getCols,belowRow,mem_image,mem_filter]
  exact ⟨fun ⟨⟨i,b⟩,⟨hi,hip⟩,he⟩ => he ▸ ⟨i,hip,hi⟩,
    fun ⟨i,hn,hi⟩ => ⟨(i,j),⟨hi,hn⟩,rfl⟩⟩

lemma high_mem {D : Placement n} {p j : Fin n} : j ∈ highCols D p ↔ j ∉ lowCols D p := by
  simp [highCols]

lemma row_mem {D : Placement n} {p i : Fin n} :
    i ∈ getRows (belowRow D p) ↔ i ≠ p ∧ rowUsed D i := by
  simp only [getRows,belowRow,mem_image,mem_filter,rowUsed]
  constructor
  · rintro ⟨a,⟨ha,ha'⟩,rfl⟩
    exact ⟨ha',a,ha,rfl⟩
  · rintro ⟨hi,a,ha,rfl⟩
    exact ⟨a,⟨ha,hi⟩,rfl⟩

lemma card_rows {D : Placement n} (h : rook D) : (getRows D).card = D.card :=
  card_image_of_injOn (fun a ha b hb hEq => h a ha b hb (Or.inl hEq))

lemma card_cols {D : Placement n} (h : rook D) : (getCols D).card = D.card :=
  card_image_of_injOn (fun a ha b hb hEq => h a ha b hb (Or.inr hEq))

lemma below_rook {D : Placement n} (h : rook D) (p : Fin n) : rook (belowRow D p) :=
  rook_restrict h (filter_subset _ _)

lemma card_low {D : Placement n} (h : rook D) (p : Fin n) : (lowCols D p).card = rowCount D p :=
  card_cols (below_rook h p)

lemma card_high {D : Placement n} (h : rook D) (p : Fin n) : (highCols D p).card = n-rowCount D p := by
  rw [highCols,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_low h]

lemma card_other (p : Fin n) : (otherRows p).card = n-1 := by
  rw [otherRows,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

lemma other_mem {p i : Fin n} : i ∈ otherRows p ↔ i ≠ p := by simp [otherRows]

lemma occupied_subset (D : Placement n) (p : Fin n) :
    getRows (belowRow D p) ⊆ otherRows p := by
  intro i hi
  exact other_mem.mpr (row_mem.mp hi).1

lemma rowCount_le {D : Placement n} (h : rook D) (p : Fin n) : rowCount D p ≤ n-1 := by
  have le := card_le_card (occupied_subset D p)
  rw [card_rows (below_rook h p),card_other] at le
  exact le

lemma high_nonempty {D : Placement n} (h : rook D) (p : Fin n) : (highCols D p).Nonempty := by
  apply card_pos.mp
  rw [card_high h]
  have le := rowCount_le h p
  have hn := p.isLt
  omega

lemma cut_card {D : Placement n} (h : rook D) (p : Fin n) :
    D.card = rowCount D p + bit (rowUsed D p) := by
  let P := D.filter (fun x => x.1 = p)
  have he : belowRow D p ∪ P = D := by
    ext a
    simp only [belowRow,P,mem_union,mem_filter]
    tauto
  have hDis : Disjoint (belowRow D p) P := by
    rw [disjoint_left]
    simp only [belowRow,P,mem_filter]
    tauto
  have hc : P.card = bit (rowUsed D p) := by
    by_cases hr : rowUsed D p
    · obtain ⟨a,ha,hf⟩ := hr
      have hh : P = {a} := by
        ext b
        simp only [P,mem_filter,mem_singleton]
        exact ⟨fun ⟨hb,hb'⟩ => h b hb a ha (Or.inl (hb'.trans hf.symm)),fun he => he.symm ▸ ⟨ha,hf⟩⟩
      rw [hh,card_singleton]
      exact (if_pos ⟨a,ha,hf⟩).symm
    · have hE : P = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨a,ha⟩
        exact hr ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
      simp [hE,bit,hr]
  calc
    D.card = (belowRow D p ∪ P).card := congrArg Finset.card he.symm
    _ = (belowRow D p).card + P.card := card_union_of_disjoint hDis
    _ = rowCount D p + bit (rowUsed D p) := by rw [hc]; rfl

lemma no_pivot_low {D : Placement n} (h : rook D) {p j : Fin n} (hj : j ∈ lowCols D p) :
    (p,j) ∉ D := by
  obtain ⟨i,hip,hi⟩ := low_mem.mp hj
  exact fun hp => hip (congrArg Prod.fst (h (i,j) hi (p,j) hp (Or.inr rfl)))

lemma col_high_iff {D : Placement n} {p j : Fin n} (hj : j ∈ highCols D p) :
    colUsed D j ↔ (p,j) ∈ D := by
  constructor
  · rintro ⟨⟨i,b⟩,ha,he⟩
    change b = j at he
    subst b
    by_cases h : i=p
    · exact h ▸ ha
    · exact (high_mem.mp hj (low_mem.mpr ⟨i,h,ha⟩)).elim
  · exact fun h => ⟨(p,j),h,rfl⟩

lemma bit_congr {P Q : Prop} (h : P ↔ Q) : bit P = bit Q := by
  by_cases hp : P
  · simp [bit,hp,h.mp hp]
  · have hq : ¬Q := fun hq => hp (h.mpr hq)
    simp [bit,hp,hq]

lemma score_bit {D : Placement n} (h : rook D) (z : Square n) :
    measure D z + bit (rowUsed D z.1) + bit (colUsed D z.2) = D.card + bit (z ∈ D) := by
  by_cases hr : rowUsed D z.1 <;> by_cases hc : colUsed D z.2 <;> by_cases hz : z ∈ D <;>
    simpa only [bit,hr,hc,hz,ite_true,ite_false] using score_formula D h z

lemma initial_row {D : Placement n} (h : rook D) (p j : Fin n) :
    measure D (p,j) + bit (j ∈ lowCols D p) = rowCount D p := by
  have he := score_bit h (p,j)
  change measure D (p,j) + bit (rowUsed D p) + bit (colUsed D j) = D.card + bit ((p,j) ∈ D) at he
  rw [cut_card h p] at he
  by_cases hl : j ∈ lowCols D p
  · have hh := no_pivot_low h hl
    obtain ⟨i,_,hD⟩ := low_mem.mp hl
    have hc : colUsed D j := ⟨(i,j),hD,rfl⟩
    simp only [bit,hl,hh,hc,ite_true,ite_false,Nat.add_zero] at he ⊢
    omega
  · have hm := bit_congr (col_high_iff (high_mem.mpr hl))
    rw [hm] at he
    simp only [bit,hl,ite_false,Nat.add_zero]
    omega

lemma first_scan {D E : Placement n} (hD : rook D) (hE : rook E) (p : Fin n)
    (hSame : ∀ j, measure D (p,j) = measure E (p,j)) :
    rowCount D p = rowCount E p ∧ lowCols D p = lowCols E p := by
  obtain ⟨j,hj⟩ := high_nonempty hD p
  obtain ⟨k,hk⟩ := high_nonempty hE p
  have h₁ := initial_row hD p j
  have h₂ := initial_row hE p j
  have h₃ := initial_row hD p k
  have h₄ := initial_row hE p k
  simp only [bit,high_mem.mp hj,high_mem.mp hk,ite_false,Nat.add_zero] at h₁ h₄
  have he : rowCount D p = rowCount E p := by
    rw [hSame j] at h₁
    rw [hSame k] at h₃
    omega
  refine ⟨he,?_⟩
  ext b
  have h₅ := initial_row hD p b
  have h₆ := initial_row hE p b
  rw [hSame b,he] at h₅
  by_cases hdb : b ∈ lowCols D p <;> by_cases heb : b ∈ lowCols E p <;>
    simp [bit,hdb,heb] at h₅ h₆ ⊢ <;> omega

def highFlag (D : Placement n) (p h : Fin n) : Nat :=
  bit (rowUsed D p ∧ (p,h) ∉ D)

lemma high_bit (D : Placement n) (p h : Fin n) : highFlag D p h ≤ 1 := by
  unfold highFlag bit
  split <;> omega

lemma high_formula {D : Placement n} (h : rook D) (p : Fin n) {i j : Fin n}
    (hi : i ≠ p) (hj : j ∈ highCols D p) :
    measure D (i,j) + bit (rowUsed D i) = rowCount D p + highFlag D p j := by
  have hS := score_bit h (i,j)
  change measure D (i,j) + bit (rowUsed D i) + bit (colUsed D j) = D.card + bit ((i,j) ∈ D) at hS
  have hNo : (i,j) ∉ D := fun h => (high_mem.mp hj) (low_mem.mpr ⟨i,hi,h⟩)
  rw [cut_card h p,bit_congr (col_high_iff hj)] at hS
  by_cases h₁ : (p,j) ∈ D
  · have h₂ : rowUsed D p := ⟨(p,j),h₁,rfl⟩
    simp only [highFlag,bit,hNo,h₁,h₂,not_true_eq_false,and_false,ite_false,ite_true] at hS ⊢
    omega
  · by_cases h₂ : rowUsed D p <;> simp [highFlag,bit,hNo,h₁,h₂] at hS ⊢ <;> omega

lemma high_zero {D : Placement n} (h : rook D) (p : Fin n) :
    ∃ j ∈ highCols D p, highFlag D p j = 0 := by
  by_cases he : rowUsed D p
  · obtain ⟨⟨i,j⟩,hD,hp⟩ := he
    change i=p at hp
    subst i
    exact ⟨j,high_mem.mpr (fun hL => no_pivot_low h hL hD),by simp [highFlag,bit,hD]⟩
  · obtain ⟨j,hj⟩ := high_nonempty h p
    exact ⟨j,hj,by simp [highFlag,bit,he]⟩

lemma flags_determine_pivot {D E : Placement n} (hD : rook D) (hE : rook E)
    (p : Fin n) (hH : highCols D p = highCols E p) (hcard : 2 ≤ (highCols D p).card)
    (hflag : ∀ j ∈ highCols D p, highFlag D p j = highFlag E p j) :
    ∀ j, (p,j) ∈ D ↔ (p,j) ∈ E := by
  have go {A B : Placement n} (hA : rook A) (hB : rook B)
      (hH : highCols A p = highCols B p) (hc : 2 ≤ (highCols A p).card)
      (hg : ∀ j ∈ highCols A p, highFlag A p j = highFlag B p j)
      {j} (ha : (p,j) ∈ A) : (p,j) ∈ B := by
    have hja : j ∈ highCols A p := high_mem.mpr (fun hh => no_pivot_low hA hh ha)
    obtain ⟨k,hk⟩ := card_pos.mp (by rw [card_erase_of_mem hja]; omega :
      0 < ((highCols A p).erase j).card)
    have hn : (p,k) ∉ A := by
      intro hx
      exact (mem_erase.mp hk).1 (congrArg Prod.snd (hA (p,k) hx (p,j) ha (Or.inl rfl)))
    have h₁ := hg k (mem_erase.mp hk).2
    have h₂ := hg j hja
    have hpa : rowUsed A p := ⟨(p,j),ha,rfl⟩
    simp only [highFlag,bit,hpa,hn,not_false_eq_true,true_and,ite_true] at h₁
    have hpb : rowUsed B p := by
      by_contra he
      simp [highFlag,bit,he] at h₁
    by_contra hn'
    simp [highFlag,bit,ha,hpb,hn'] at h₂
  intro j
  refine ⟨go hD hE hH hcard hflag,go hE hD hH.symm (hH ▸ hcard) ?_⟩
  intro b hb
  exact (hflag b (hH.symm ▸ hb)).symm

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

structure Profile (p : Fin n) (U : Set (Placement n)) (L : Finset (Fin n)) (t : Nat) : Prop where
  rook_case : ∀ D ∈ U, rook D
  rows_count : ∀ D ∈ U, rowCount D p = t
  columns : ∀ D ∈ U, lowCols D p = L

abbrev High {n : Nat} (L : Finset (Fin n)) := univ \ L

lemma Profile.subset {p : Fin n} {U V : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) (h : V ⊆ U) : Profile p V L t :=
  ⟨fun D hD => hp.rook_case D (h hD),fun D hD => hp.rows_count D (h hD),fun D hD => hp.columns D (h hD)⟩

lemma Profile.high {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) {D : Placement n} (hD : D ∈ U) : highCols D p = High L := by
  unfold highCols High
  rw [hp.columns D hD]

lemma Profile.occupants {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) {D : Placement n} (hD : D ∈ U) :
    (getRows (belowRow D p)).card = t :=
  (card_rows (below_rook (hp.rook_case D hD) p)).trans (hp.rows_count D hD)

lemma Profile.band {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) {D : Placement n} (hD : D ∈ U) {i j : Fin n}
    (hi : i ∈ otherRows p) (hj : j ∈ High L) :
    measure D (i,j) + bit (rowUsed D i) = t + highFlag D p j := by
  rw [← hp.rows_count D hD]
  exact high_formula (hp.rook_case D hD) p (other_mem.mp hi) ((hp.high hD).symm ▸ hj)

lemma Profile.remaining {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) {D : Placement n} (hD : D ∈ U) {i j : Fin n}
    (hi : i ≠ p) (hz : (i,j) ∈ D) : j ∈ L := by
  rw [← hp.columns D hD]
  exact low_mem.mpr ⟨i,hi,hz⟩

lemma row_bit_exact {D E : Placement n} {i : Fin n}
    (h : bit (rowUsed D i) = bit (rowUsed E i)) : rowUsed D i ↔ rowUsed E i := by
  by_cases hD : rowUsed D i <;> by_cases hE : rowUsed E i <;> simp_all [bit]

lemma bit_le (q : Prop) : bit q ≤ 1 := by unfold bit; split <;> omega

lemma same_card_agree_except {α : Type*} (A B : Finset α) (x : α)
    (he : A.card = B.card) (ha : ∀ y, y ≠ x → (y ∈ A ↔ y ∈ B)) : A = B := by
  have hb : A.erase x = B.erase x := by
    ext y
    simp only [mem_erase]
    exact and_congr_right (ha y)
  have hB : x ∈ A ↔ x ∈ B := by
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
    · exact iff_of_true hx hy
    · have hc := congrArg Finset.card hb
      rw [card_erase_of_mem hx,erase_eq_of_notMem hy,he] at hc
      have hh := card_pos.mpr ⟨x,hx⟩
      omega
    · have hc := congrArg Finset.card hb
      rw [erase_eq_of_notMem hx,card_erase_of_mem hy,he] at hc
      have hh := card_pos.mpr ⟨x,hy⟩
      omega
    · exact iff_of_false hx hy
  ext y
  by_cases h : y=x
  · simpa only [h] using hB
  · exact ha y h

lemma Profile.finished {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t)
    (hRows : ∀ D ∈ U, ∀ E ∈ U, getRows (belowRow D p) = getRows (belowRow E p))
    (hTop : ∀ D ∈ U, ∀ E ∈ U, ∀ j, (p,j) ∈ D ↔ (p,j) ∈ E) :
    Resolves (@measure n) U (t.choose 2) := by
  by_cases hm : ∃ A, A ∈ U
  · obtain ⟨A,hA⟩ := hm
    let R := getRows (belowRow A p)
    have hR : R.card = t := hp.occupants hA
    have hL : L.card = t := by rw [← hp.columns A hA,card_low (hp.rook_case A hA),hp.rows_count A hA]
    rw [← hR]
    refine find_matching U R L (hR.trans hL.symm) hp.rook_case ?_ ?_ ?_ ?_
    · intro D hD E hE
      have he : rowUsed D p ↔ rowUsed E p := by
        unfold rowUsed
        constructor
        · rintro ⟨⟨i,j⟩,hD',h⟩
          change i=p at h
          subst i
          exact ⟨(p,j),(hTop D hD E hE j).mp hD',rfl⟩
        · rintro ⟨⟨i,j⟩,hE',h⟩
          change i=p at h
          subst i
          exact ⟨(p,j),(hTop D hD E hE j).mpr hE',rfl⟩
      rw [cut_card (hp.rook_case D hD) p,cut_card (hp.rook_case E hE) p,hp.rows_count D hD,
        hp.rows_count E hE,bit_congr he]
    · intro D hD i hi
      have hir : i ∈ getRows (belowRow D p) := (hRows A hA D hD) ▸ hi
      obtain ⟨hn,⟨⟨a,j⟩,hD',he⟩⟩ := row_mem.mp hir
      change a=i at he
      subst a
      exact ⟨j,hp.remaining hD hn hD',hD'⟩
    · intro D hD j hj
      have hj' : j ∈ lowCols D p := (hp.columns D hD).symm ▸ hj
      obtain ⟨i,hi,hD'⟩ := low_mem.mp hj'
      have hir : i ∈ getRows (belowRow D p) := row_mem.mpr ⟨hi,(i,j),hD',rfl⟩
      have hiR : i ∈ getRows (belowRow A p) := (hRows D hD A hA) ▸ hir
      exact ⟨i,hiR,hD'⟩
    · intro D hD E hE z hz
      rcases z with ⟨i,j⟩
      change i ∉ R at hz
      by_cases he : i = p
      · subst i
        exact hTop D hD E hE j
      · have here {D : Placement n} (hD : D ∈ U) : (i,j) ∉ D := by
          intro hd
          have hiD : i ∈ getRows (belowRow D p) := row_mem.mpr ⟨he,(i,j),hd,rfl⟩
          have hiA : i ∈ getRows (belowRow A p) := (hRows D hD A hA) ▸ hiD
          exact hz hiA
        exact iff_of_false (here hD) (here hE)
  · exact Resolves.known (fun D hd _ _ => (hm ⟨D,hd⟩).elim)

lemma Profile.same_flags {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) {D E : Placement n} (hD : D ∈ U) (hE : E ∈ U)
    (hc : 2 ≤ (High L).card) (he : ∀ j ∈ High L, highFlag D p j = highFlag E p j) :
    ∀ j, (p,j) ∈ D ↔ (p,j) ∈ E := by
  have hd := hp.high hD
  have he' := hp.high hE
  exact flags_determine_pivot (hp.rook_case D hD) (hp.rook_case E hE) p (hd.trans he'.symm)
    (hd.symm ▸ hc) (fun j h => he j (hd ▸ h))

lemma Profile.complete_rows {p : Fin n} {U : Set (Placement n)} {L S : Finset (Fin n)} {t : Nat}
    (hp : Profile p U L t) (hc : 2 ≤ (High L).card)
    (hFlag : ∀ D ∈ U, ∀ E ∈ U, ∀ j ∈ High L, highFlag D p j = highFlag E p j)
    (hKnown : ∀ D ∈ U, ∀ E ∈ U, ∀ i ∈ S, bit (rowUsed D i) = bit (rowUsed E i)) :
    Resolves (@measure n) U (((otherRows p \ S).card-1)+t.choose 2) := by
  let R := otherRows p
  let T := R \ S
  have hTop {D E : Placement n} (hD : D ∈ U) (hE : E ∈ U) : ∀ j, (p,j) ∈ D ↔ (p,j) ∈ E :=
    hp.same_flags hD hE hc (hFlag D hD E hE)
  by_cases hne : T.Nonempty
  · obtain ⟨a,ha⟩ := hne
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (High L).card by omega)
    let Q := (T.erase a).image (fun i => (i,b))
    have hQ : Q.card = T.card-1 := by
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_erase_of_mem ha]
    change Resolves (@measure n) U (T.card-1+t.choose 2)
    rw [← hQ]
    apply Resolves.inspect_finset Q (t.choose 2)
    intro D hD
    let U' : Set (Placement n) := {E ∈ U | ∀ z ∈ Q, measure E z = measure D z}
    change Resolves (@measure n) U' (t.choose 2)
    have hp' := hp.subset (V:=U') (fun _ h => h.1)
    refine hp'.finished ?_ (fun E hE G hG => hTop hE.1 hG.1)
    intro E hE G hG
    apply same_card_agree_except _ _ a ((hp.occupants hE.1).trans (hp.occupants hG.1).symm)
    intro i hi
    by_cases hip : i=p
    · simp [row_mem,hip]
    · simp only [row_mem]
      apply and_congr_right
      intro _
      apply row_bit_exact
      by_cases him : i ∈ S
      · exact hKnown E hE.1 G hG.1 i him
      · have ht : i ∈ T := mem_sdiff.mpr ⟨other_mem.mpr hip,him⟩
        have hb' : (i,b) ∈ Q := mem_image.mpr ⟨i,mem_erase.mpr ⟨hi,ht⟩,rfl⟩
        have he := hp.band hE.1 (other_mem.mpr hip) hb
        have hg := hp.band hG.1 (other_mem.mpr hip) hb
        rw [hE.2 _ hb',hFlag E hE.1 G hG.1 b hb] at he
        rw [hG.2 _ hb'] at hg
        omega
  · have hF : Resolves (@measure n) U (t.choose 2) := by
      refine hp.finished ?_ (fun E hE G hG => hTop hE hG)
      intro D hD E hE
      ext i
      by_cases hip : i=p
      · simp [row_mem,hip]
      · simp only [row_mem]
        apply and_congr_right
        intro _
        have hi : i ∈ S := by
          by_contra hni
          exact hne ⟨i,mem_sdiff.mpr ⟨other_mem.mpr hip,hni⟩⟩
        exact row_bit_exact (hKnown D hD E hE i hi)
    exact hF.pad (by omega)

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat} {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}

lemma zero_bit {P : Prop} : bit P = 0 ↔ ¬P := by
  by_cases h : P <;> simp [bit,h]

lemma one_bit {P : Prop} : bit P = 1 ↔ P := by
  by_cases h : P <;> simp [bit,h]

lemma no_pair_holes (hp : Profile p U L t) (hN : t+1 = (otherRows p).card)
    {D : Placement n} (hD : D ∈ U) {r s : Fin n} (hr : r ∈ otherRows p)
    (hs : s ∈ otherRows p) (hne : r ≠ s)
    (hR : bit (rowUsed D r) = 0) (hS : bit (rowUsed D s) = 0) : False := by
  let R := otherRows p
  have hRdef : R.card = (otherRows p).card := rfl
  let O := getRows (belowRow D p)
  have hx : O ⊆ (R.erase r).erase s := by
    intro i hi
    have he := row_mem.mp hi
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_,occupied_subset D p hi⟩⟩
    · rintro rfl; exact zero_bit.mp hS he.2
    · rintro rfl; exact zero_bit.mp hR he.2
  have h := card_le_card hx
  rw [hp.occupants hD,card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hs⟩),card_erase_of_mem hr] at h
  have h₂ := card_pos.mpr ⟨r,hr⟩
  have h₃ := card_pos.mpr ⟨s,mem_erase.mpr ⟨hne.symm,hs⟩⟩
  rw [card_erase_of_mem hr] at h₃
  omega

lemma pair_query_flags (hp : Profile p U L t) (hN : t+1 = (otherRows p).card)
    {D E : Placement n} (hD : D ∈ U) (hE : E ∈ U) {r s j : Fin n}
    (hr : r ∈ otherRows p) (hs : s ∈ otherRows p) (hne : r ≠ s)
    (hj : j ∈ High L) (he₁ : measure D (r,j) = measure E (r,j))
    (he₂ : measure D (s,j) = measure E (s,j)) :
    highFlag D p j = highFlag E p j ∧
      bit (rowUsed D r) = bit (rowUsed E r) ∧ bit (rowUsed D s) = bit (rowUsed E s) := by
  have hd₁ := hp.band hD hr hj
  have hd₂ := hp.band hD hs hj
  have he₁' := hp.band hE hr hj
  have he₂' := hp.band hE hs hj
  have h0D := high_bit D p j
  have h0E := high_bit E p j
  have rD := bit_le (rowUsed D r)
  have sD := bit_le (rowUsed D s)
  have rE := bit_le (rowUsed E r)
  have sE := bit_le (rowUsed E s)
  have dh : ¬ (bit (rowUsed D r) = 0 ∧ bit (rowUsed D s) = 0) :=
    fun h => no_pair_holes hp hN hD hr hs hne h.1 h.2
  have eh : ¬ (bit (rowUsed E r) = 0 ∧ bit (rowUsed E s) = 0) :=
    fun h => no_pair_holes hp hN hE hr hs hne h.1 h.2
  omega

lemma Profile.with_hole (hp : Profile p U L t) (hN : t+1 = (otherRows p).card)
    (hc : 2 ≤ (High L).card) {r : Fin n} (hr : r ∈ otherRows p)
    (hHole : ∀ D ∈ U, bit (rowUsed D r) = 0)
    (hF : ∀ D ∈ U, ∀ E ∈ U, ∀ j ∈ High L, highFlag D p j = highFlag E p j) :
    Resolves (@measure n) U (t.choose 2) := by
  refine hp.finished ?_ (fun D hd E he => hp.same_flags hd he hc (hF D hd E he))
  intro D hD E hE
  ext i
  by_cases hip : i=p
  · simp [row_mem,hip]
  · by_cases hir : i=r
    · subst i
      simp [row_mem,zero_bit.mp (hHole D hD),zero_bit.mp (hHole E hE)]
    · have hi := other_mem.mpr hip
      have used {D : Placement n} (hD : D ∈ U) : rowUsed D i := by
        by_contra he
        exact no_pair_holes hp hN hD hi hr hir (zero_bit.mpr he) (hHole D hD)
      simp [row_mem,hip,used hD,used hE]

lemma one_defect (hp : Profile p U L t) (hN : t+1 = (otherRows p).card)
    (hSmall : 4 ≤ (otherRows p).card) (hHigh : (High L).card = 2) :
    Resolves (@measure n) U ((otherRows p).card-1+t.choose 2) := by
  let R := otherRows p
  have hRdef : R.card = (otherRows p).card := rfl
  let N := R.card
  let C := t.choose 2
  obtain ⟨A,B,hAB,hPair⟩ := card_eq_two.mp hHigh
  have hA : A ∈ High L := by simp [hPair]
  have hB : B ∈ High L := by simp [hPair]
  obtain ⟨r0,hr0⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨r1,hr1⟩ := card_pos.mp (by rw [card_erase_of_mem hr0]; omega : 0 < (R.erase r0).card)
  obtain ⟨r2,hr2⟩ := card_pos.mp
    (by rw [card_erase_of_mem hr1,card_erase_of_mem hr0]; omega : 0 < ((R.erase r0).erase r1).card)
  have r1R : r1 ∈ R := (mem_erase.mp hr1).2
  have r2R : r2 ∈ R := (mem_erase.mp (mem_erase.mp hr2).2).2
  have distinct01 : r0 ≠ r1 := (mem_erase.mp hr1).1.symm
  have distinct02 : r0 ≠ r2 := (mem_erase.mp (mem_erase.mp hr2).2).1.symm
  have distinct12 : r1 ≠ r2 := (mem_erase.mp hr2).1.symm
  have only_zero {D : Placement n} (hD : D ∈ U) (h : highFlag D p A = 1) :
      highFlag D p B = 0 := by
    obtain ⟨j,hj,hz⟩ := high_zero (hp.rook_case D hD) p
    rw [hp.high hD,hPair] at hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [h] at hz
      contradiction
    · exact hz
  have all_flags {D E : Placement n} (ha : highFlag D p A = highFlag E p A)
      (hb : highFlag D p B = highFlag E p B) :
      ∀ j ∈ High L, highFlag D p j = highFlag E p j := by
    intro j hj
    rw [hPair,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have H : Resolves (@measure n) U ((N-2+C)+1) := by
    apply Resolves.query (r0,A)
    intro m
    let U₁ : Set (Placement n) := {D ∈ U | measure D (r0,A) = m}
    change Resolves (@measure n) U₁ (N-2+C)
    let hp₁ := hp.subset (V:=U₁) (fun _ h => h.1)
    by_cases hm : m < t
    · let qs : List (Square n) := [(r1,B),(r2,B)]
      have low {D : Placement n} (hD : D ∈ U₁) :
          highFlag D p A = 0 ∧ bit (rowUsed D r0) = 1 := by
        have he := hp.band hD.1 hr0 hA
        rw [hD.2] at he
        have bD := bit_le (rowUsed D r0)
        omega
      have HH : Resolves (@measure n) U₁ (qs.length+(N-4+C)) := by
        apply Resolves.inspect qs (N-4+C)
        intro F hF
        let V : Set (Placement n) := {D ∈ U₁ | ∀ z ∈ qs, measure D z = measure F z}
        change Resolves (@measure n) V (N-4+C)
        let S : Finset (Fin n) := {r0,r1,r2}
        have hs : S ⊆ R := by
          intro i hi
          simp only [S,mem_insert,mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> assumption
        have hsc : S.card = 3 := by simp [S,distinct01,distinct02,distinct12]
        have pair {D E : Placement n} (hD : D ∈ V) (hE : E ∈ V) :
            highFlag D p B = highFlag E p B ∧
              bit (rowUsed D r1) = bit (rowUsed E r1) ∧
              bit (rowUsed D r2) = bit (rowUsed E r2) := by
          have hh1 : (r1,B) ∈ qs := by simp [qs]
          have hh2 : (r2,B) ∈ qs := by simp [qs]
          exact pair_query_flags hp hN hD.1.1 hE.1.1 r1R r2R distinct12 hB
            ((hD.2 _ hh1).trans (hE.2 _ hh1).symm) ((hD.2 _ hh2).trans (hE.2 _ hh2).symm)
        have hp' := hp.subset (V:=V) (fun _ h => h.1.1)
        have H' := hp'.complete_rows (S:=S) (by omega)
          (fun D hD E hE => all_flags ((low hD.1).1.trans (low hE.1).1.symm) (pair hD hE).1)
          (by
            intro D hD E hE i hi
            simp only [S,mem_insert,mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · exact (low hD.1).2.trans (low hE.1).2.symm
            · exact (pair hD hE).2.1
            · exact (pair hD hE).2.2)
        apply H'.pad
        rw [card_sdiff_of_subset hs,hsc]
        dsimp [N,C]
        omega
      apply HH.pad
      dsimp [qs,N,C]
      omega
    · let qs : List (Square n) := [(r1,A)]
      have HH : Resolves (@measure n) U₁ (qs.length+(N-3+C)) := by
        apply Resolves.inspect qs (N-3+C)
        intro F hF
        let V : Set (Placement n) := {D ∈ U₁ | ∀ z ∈ qs, measure D z = measure F z}
        change Resolves (@measure n) V (N-3+C)
        have hFV : F ∈ V := ⟨hF,fun _ _ => rfl⟩
        have pair {D E : Placement n} (hD : D ∈ V) (hE : E ∈ V) :
            highFlag D p A = highFlag E p A ∧
              bit (rowUsed D r0) = bit (rowUsed E r0) ∧
              bit (rowUsed D r1) = bit (rowUsed E r1) := by
          have hh : (r1,A) ∈ qs := by simp [qs]
          exact pair_query_flags hp hN hD.1.1 hE.1.1 hr0 r1R distinct01 hA
            (hD.1.2.trans hE.1.2.symm) ((hD.2 _ hh).trans (hE.2 _ hh).symm)
        by_cases hz : highFlag F p A = 0
        · have hole {D : Placement n} (hD : D ∈ V) : bit (rowUsed D r0) = 0 := by
            have he := hp.band hD.1.1 hr0 hA
            rw [hD.1.2,(pair hD hFV).1,hz] at he
            omega
          have finish : Resolves (@measure n) V (C+1) := by
            apply Resolves.query (r0,B)
            intro b
            let W : Set (Placement n) := {D ∈ V | measure D (r0,B) = b}
            change Resolves (@measure n) W C
            have hp' := hp.subset (V:=W) (fun _ h => h.1.1.1)
            apply hp'.with_hole hN (by omega) hr0 (fun _ h => hole h.1)
            intro D hD E hE
            have hd := hp.band hD.1.1.1 hr0 hB
            have he := hp.band hE.1.1.1 hr0 hB
            rw [hD.2,hole hD.1] at hd
            rw [hE.2,hole hE.1] at he
            exact all_flags (pair hD.1 hE.1).1 (by omega)
          exact finish.pad (by dsimp [N,C]; omega)
        · have FLAG : highFlag F p A = 1 := by have H := high_bit F p A; omega
          let S : Finset (Fin n) := {r0,r1}
          have hsc : S.card = 2 := by simp [S,distinct01]
          have hs : S ⊆ R := by
            intro i hi
            simp only [S,mem_insert,mem_singleton] at hi
            rcases hi with rfl | rfl <;> assumption
          have hp' := hp.subset (V:=V) (fun _ h => h.1.1)
          have H' := hp'.complete_rows (S:=S) (by omega)
            (by
              intro D hD E hE
              have hd := (pair hD hFV).1.trans FLAG
              have he := (pair hE hFV).1.trans FLAG
              exact all_flags (pair hD hE).1
                ((only_zero hD.1.1 hd).trans (only_zero hE.1.1 he).symm))
            (by
              intro D hD E hE i hi
              simp only [S,mem_insert,mem_singleton] at hi
              rcases hi with rfl | rfl
              · exact (pair hD hE).2.1
              · exact (pair hD hE).2.2)
          apply H'.pad
          rw [card_sdiff_of_subset hs,hsc]
          dsimp [N,C]
          omega
      apply HH.pad
      dsimp [qs,N,C]
      omega
  exact H.pad (by dsimp [N,C]; omega)

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat} {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}

lemma self_le_choose (N : Nat) (h : 3 ≤ N) : N ≤ N.choose 2 := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, N = 3+k := ⟨N-3,by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3+(k+1) = (3+k)+1 from by omega,choose_succ_two]
    omega

lemma many_budget (t e : Nat) (hN : 4 ≤ t+e) (ht : 1 ≤ t) (he : 2 ≤ e) :
    (t+e)+e-1+t.choose 2 ≤ (t+e).choose 2 := by
  have climb (b : Nat) (h₀ : (t+b)+b-1+t.choose 2 ≤ (t+b).choose 2) (h₂ : 2≤t+b)
      (j : Nat) : (t+(b+j))+(b+j)-1+t.choose 2 ≤ (t+(b+j)).choose 2 := by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      rw [show t+(b+(j+1)) = (t+(b+j))+1 from by omega,choose_succ_two]
      omega
  by_cases hz : t=1
  · have h₃ : 3 ≤ e := by omega
    obtain ⟨j, rfl⟩ : ∃ j : Nat, e=3+j := ⟨e-3,by omega⟩
    exact climb 3 (by rw [hz]; decide) (by omega) j
  · obtain ⟨j,rfl⟩ : ∃ j : Nat, e=2+j := ⟨e-2,by omega⟩
    apply climb 2 _ (by omega) j
    rw [show t+2=(t+1)+1 from rfl,choose_succ_two,choose_succ_two]
    omega

theorem several_defects (hp : Profile p U L t) {e : Nat}
    (hN : t+e = (otherRows p).card) (hN4 : 4 ≤ (otherRows p).card)
    (ht : 1 ≤ t) (he : 2 ≤ e) (hsize : (High L).card = e+1) :
    Resolves (@measure n) U ((otherRows p).card.choose 2) := by
  let R := otherRows p
  have hRdef : R.card = (otherRows p).card := rfl
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
  let Q : Finset (Square n) := (High L).image (fun c => (r,c))
  have hQ : Q.card = e+1 := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),hsize]
  have hh : Resolves (@measure n) U (Q.card+(R.card-2+t.choose 2)) := by
    apply Resolves.inspect_finset Q
    intro D hD
    let V : Set (Placement n) := {E ∈ U | ∀ z ∈ Q, measure E z = measure D z}
    change Resolves (@measure n) V (R.card-2+t.choose 2)
    have hc : 2≤(High L).card := by omega
    have hp' := hp.subset (V:=V) (fun _ h => h.1)
    have eq_answer {E G : Placement n} (he : E ∈ V) (hg : G ∈ V) {c : Fin n}
        (hc : c ∈ High L) : measure E (r,c) = measure G (r,c) := by
      have hz : (r,c) ∈ Q := mem_image.mpr ⟨c,hc,rfl⟩
      exact (he.2 _ hz).trans (hg.2 _ hz).symm
    have erow {E G : Placement n} (he : E ∈ V) (hg : G ∈ V) :
        bit (rowUsed E r) = bit (rowUsed G r) := by
      obtain ⟨c,hc,hz⟩ := high_zero (hp'.rook_case E he) p
      obtain ⟨c',hc',hz'⟩ := high_zero (hp'.rook_case G hg) p
      have hC : c ∈ High L := (hp'.high he) ▸ hc
      have hC' : c' ∈ High L := (hp'.high hg) ▸ hc'
      have h₁ := hp'.band he hr hC
      have h₂ := hp'.band hg hr hC
      have h₃ := hp'.band he hr hC'
      have h₄ := hp'.band hg hr hC'
      rw [eq_answer he hg hC,hz] at h₁
      rw [eq_answer he hg hC'] at h₃
      rw [hz'] at h₄
      omega
    have eflag (E : Placement n) (he : E ∈ V) (G : Placement n) (hg : G ∈ V)
        (c : Fin n) (hc : c ∈ High L) : highFlag E p c = highFlag G p c := by
      have h₁ := hp'.band he hr hc
      have h₂ := hp'.band hg hr hc
      rw [eq_answer he hg hc,erow he hg] at h₁
      omega
    have hf := hp'.complete_rows (S:={r}) hc eflag (by
      intro E he G hg i hi
      rw [mem_singleton] at hi
      subst i
      exact erow he hg)
    apply hf.pad
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hr),card_singleton]
    dsimp [R]
    omega
  apply hh.pad
  have hb := many_budget t e (by omega) ht he
  rw [hQ,hRdef]
  rw [hN] at hb
  omega

lemma pivot_elsewhere {D : Placement n} (hD : rook D) {p c j : Fin n}
    (hp : (p,c) ∈ D) (hne : j ≠ c) : (p,j) ∉ D := by
  intro h
  exact hne (congrArg Prod.snd (hD (p,j) h (p,c) hp (Or.inl rfl)))

lemma flag_at_pivot {D : Placement n} {p c : Fin n} (h : (p,c) ∈ D) :
    highFlag D p c = 0 := by simp [highFlag,bit,h]

lemma flag_elsewhere {D : Placement n} (hD : rook D) {p c j : Fin n}
    (hp : (p,c) ∈ D) (hne : j ≠ c) : highFlag D p j = 1 := by
  have hu : rowUsed D p := ⟨(p,c),hp,rfl⟩
  simp [highFlag,bit,hu,pivot_elsewhere hD hp hne]

lemma flags_without_one (hp : Profile p U L t) {a : Fin n}
    (ha : a ∈ High L) (hH : 3 ≤ (High L).card)
    {D E : Placement n} (hd : D ∈ U) (he : E ∈ U)
    (hFlag : ∀ c ∈ (High L).erase a, highFlag D p c = highFlag E p c) :
    ∀ c, (p,c) ∈ D ↔ (p,c) ∈ E := by
  have go {D E : Placement n} (hd : D ∈ U) (he : E ∈ U)
      (hf : ∀ c ∈ (High L).erase a, highFlag D p c = highFlag E p c)
      {c : Fin n} (h : (p,c) ∈ D) : (p,c) ∈ E := by
    have cm : c ∈ High L := (hp.high hd) ▸ high_mem.mpr
      (fun hc => no_pivot_low (hp.rook_case D hd) hc h)
    let T := (High L).erase a
    have hT : 2 ≤ T.card := by rw [card_erase_of_mem ha]; omega
    have hrest : (T.erase c).Nonempty := by
      apply card_pos.mp
      by_cases hc : c ∈ T
      · rw [card_erase_of_mem hc]; omega
      · rw [erase_eq_of_notMem hc]; omega
    obtain ⟨j,hj⟩ := hrest
    have ej := hf j (mem_erase.mp hj).2
    rw [flag_elsewhere (hp.rook_case D hd) h (mem_erase.mp hj).1] at ej
    have hE : rowUsed E p := by
      by_contra hn
      simp [highFlag,bit,hn] at ej
    obtain ⟨⟨i,b⟩,hb,hpb⟩ := hE
    change i=p at hpb
    subst i
    by_contra hn
    have hbc : b ≠ c := fun e => hn (e ▸ hb)
    have bm : b ∈ High L := (hp.high he) ▸ high_mem.mpr
      (fun hc => no_pivot_low (hp.rook_case E he) hc hb)
    by_cases hac : c=a
    · have hbQ : b ∈ T := mem_erase.mpr ⟨fun e => hbc (e.trans hac.symm),bm⟩
      have heq := hf b hbQ
      rw [flag_elsewhere (hp.rook_case D hd) h hbc,flag_at_pivot hb] at heq
      contradiction
    · have hQ : c ∈ T := mem_erase.mpr ⟨hac,cm⟩
      have heq := hf c hQ
      rw [flag_at_pivot h,flag_elsewhere (hp.rook_case E he) hb hbc.symm] at heq
      contradiction
  intro c
  exact ⟨go hd he hFlag,go he hd (fun c hc => (hFlag c hc).symm)⟩

theorem no_remaining_rooks (hp : Profile p U L 0) (hN : 4 ≤ (otherRows p).card)
    (hsize : (High L).card = (otherRows p).card+1) :
    Resolves (@measure n) U ((otherRows p).card.choose 2) := by
  let R := otherRows p
  have hRdef : R.card = (otherRows p).card := rfl
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (High L).card by omega)
  let Q : Finset (Square n) := ((High L).erase h).image (fun c => (r,c))
  have hQ : Q.card = R.card := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_erase_of_mem hh,hsize]
    change R.card+1-1 = R.card
    omega
  have hp₁ : Resolves (@measure n) U (Q.card+0) := by
    apply Resolves.inspect_finset Q 0
    intro D hD
    let V : Set (Placement n) := {E ∈ U | ∀ z ∈ Q, measure E z = measure D z}
    change Resolves (@measure n) V 0
    have empty_above {E : Placement n} (hE : E ∈ U) : belowRow E p = ∅ :=
      card_eq_zero.mp (hp.rows_count E hE)
    apply Resolves.known
    intro E hE G hG
    have hFlag : ∀ c ∈ (High L).erase h, highFlag E p c = highFlag G p c := by
      intro c hc
      have hcH := (mem_erase.mp hc).2
      have hcQ : (r,c) ∈ Q := mem_image.mpr ⟨c,hc,rfl⟩
      have he := hp.band hE.1 hr hcH
      have hg := hp.band hG.1 hr hcH
      have er {E : Placement n} (hE : E ∈ U) : ¬ rowUsed E r := by
        intro hn
        have hn' := row_mem.mpr ⟨other_mem.mp hr,hn⟩
        rw [empty_above hE] at hn'
        simp [getRows] at hn'
      rw [hE.2 _ hcQ,zero_bit.mpr (er hE.1)] at he
      rw [hG.2 _ hcQ,zero_bit.mpr (er hG.1)] at hg
      omega
    have hTop := flags_without_one hp hh (by omega) hE.1 hG.1 hFlag
    ext ⟨i,j⟩
    by_cases he : i=p
    · subst i
      exact hTop j
    · have hn {E : Placement n} (hE : E ∈ U) : (i,j) ∉ E := by
        intro h
        have he' : (i,j) ∈ belowRow E p := mem_filter.mpr ⟨h,he⟩
        rw [empty_above hE] at he'
        simpa using he'
      exact iff_of_false (hn hE.1) (hn hG.1)
  exact hp₁.pad (by rw [hQ,Nat.add_zero]; exact self_le_choose _ (by omega))

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical
noncomputable section

variable {n : Nat} {p : Fin n} {U : Set (Placement n)} {L : Finset (Fin n)} {t : Nat}

lemma all_rows_used (hp : Profile p U L t) (ht : t = (otherRows p).card)
    {D : Placement n} (hD : D ∈ U) {i : Fin n} (hi : i ∈ otherRows p) : rowUsed D i := by
  have he : getRows (belowRow D p) = otherRows p := eq_of_subset_of_card_le
    (occupied_subset D p) (by rw [hp.occupants hD,ht])
  have hm : i ∈ getRows (belowRow D p) := he.symm ▸ hi
  exact (row_mem.mp hm).2

lemma covered_low (hp : Profile p U L t) {D : Placement n} (hD : D ∈ U) {j : Fin n}
    (hj : j ∈ L) : ∃ i ∈ otherRows p, (i,j) ∈ D := by
  have h := low_mem.mp ((hp.columns D hD).symm ▸ hj)
  obtain ⟨i,hi,hD'⟩ := h
  exact ⟨i,other_mem.mpr hi,hD'⟩

lemma occupied_cell (hp : Profile p U L t) (ht : t = (otherRows p).card)
    {D : Placement n} (hD : D ∈ U) {i : Fin n} (hi : i ∈ otherRows p) :
    ∃ j ∈ L, (i,j) ∈ D := by
  obtain ⟨⟨a,j⟩,hM,he⟩ := all_rows_used hp ht hD hi
  change a=i at he
  subst a
  exact ⟨j,hp.remaining hD (other_mem.mp hi) hM,hM⟩

lemma sole_high (hp : Profile p U L t) {D E : Placement n} (hd : D ∈ U) (he : E ∈ U)
    (hH : (High L).card = 1) (hP : rowUsed D p ↔ rowUsed E p) :
    ∀ j, (p,j) ∈ D ↔ (p,j) ∈ E := by
  obtain ⟨a,ha⟩ := card_eq_one.mp hH
  have unique {D : Placement n} (hD : D ∈ U) {j : Fin n} (hj : (p,j) ∈ D) : j = a := by
    have h : j ∈ High L := (hp.high hD) ▸ high_mem.mpr
      (fun hb => no_pivot_low (hp.rook_case D hD) hb hj)
    rwa [ha,mem_singleton] at h
  have get {D : Placement n} (hD : D ∈ U) (h : rowUsed D p) : (p,a) ∈ D := by
    obtain ⟨⟨i,j⟩,hm,hi⟩ := h
    change i=p at hi
    subst i
    rw [unique hD hm] at hm
    exact hm
  intro j
  constructor
  · intro hj
    rw [unique hd hj]
    exact get he (hP.mp ⟨(p,j),hj,rfl⟩)
  · intro hj
    rw [unique he hj]
    exact get hd (hP.mpr ⟨(p,j),hj,rfl⟩)

theorem no_defect (hp : Profile p U L t) (ht : t = (otherRows p).card) (hSmall : 4 ≤ t)
    (hHigh : (High L).card = 1) :
    Resolves (@measure n) U (t.choose 2) := by
  by_cases hU : ∃ D, D ∈ U
  · obtain ⟨D₀,hD₀⟩ := hU
    have hL : L.card = t := by rw [← hp.columns D₀ hD₀,card_low (hp.rook_case D₀ hD₀),hp.rows_count D₀ hD₀]
    let R := otherRows p
    have hRdef : R.card = t := ht.symm
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < R.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < L.card by omega)
    let Q := (L.erase b).image (fun j => (a,j))
    have hQ : Q.card = t-1 := by
      rw [card_image_of_injective _ (fun _ _ z => congrArg Prod.snd z),card_erase_of_mem hb,hL]
    have hBudget : t.choose 2 = Q.card+(t-1).choose 2 := by
      rw [hQ]
      obtain ⟨k,rfl⟩ : ∃ k : Nat, t=k+1 := ⟨t-1,by omega⟩
      rw [choose_succ_two, Nat.add_sub_cancel, Nat.add_comm]
    rw [hBudget]
    apply Resolves.inspect_finset Q
    intro F hF
    let V : Set (Placement n) := {D ∈ U | ∀ z ∈ Q, measure D z = measure F z}
    change Resolves (@measure n) V ((t-1).choose 2)
    have hFV : F ∈ V := ⟨hF,fun _ _ => rfl⟩
    have band {D : Placement n} (hD : D ∈ V) {j : Fin n} (hj : j ∈ L) :
        measure D (a,j) + 2 = t + bit (rowUsed D p) + bit ((a,j) ∈ D) := by
      obtain ⟨i,hi,ha'⟩ := covered_low hp hD.1 hj
      have hc : colUsed D j := ⟨(i,j),ha',rfl⟩
      have hrow := all_rows_used hp ht hD.1 ha
      have h := score_bit (hp.rook_case D hD.1) (a,j)
      change measure D (a,j) + bit (rowUsed D a) + bit (colUsed D j) =
        D.card + bit ((a,j) ∈ D) at h
      rw [cut_card (hp.rook_case D hD.1) p,hp.rows_count D hD.1,one_bit.mpr hc,one_bit.mpr hrow] at h
      omega
    have eqScore {D E : Placement n} (hd : D ∈ V) (he : E ∈ V) {j : Fin n} (hj : j ∈ L.erase b) :
        measure D (a,j) = measure E (a,j) := by
      have hq : (a,j) ∈ Q := mem_image.mpr ⟨j,hj,rfl⟩
      exact (hd.2 _ hq).trans (he.2 _ hq).symm
    obtain ⟨j,hj⟩ := card_pos.mp (by rw [card_erase_of_mem hb,hL]; omega : 0 < (L.erase b).card)
    obtain ⟨k,hk⟩ := card_pos.mp (by rw [card_erase_of_mem hj,card_erase_of_mem hb,hL]; omega :
      0 < ((L.erase b).erase j).card)
    have hk' := (mem_erase.mp hk).2
    have pivot_eq {D E : Placement n} (hd : D ∈ V) (he : E ∈ V) :
        bit (rowUsed D p) = bit (rowUsed E p) := by
      have no_lt {D E : Placement n} (hd : D ∈ V) (he : E ∈ V) :
          ¬ bit (rowUsed D p) < bit (rowUsed E p) := by
        intro hlt
        have hCell (q : Fin n) (hq : q ∈ L.erase b) : (a,q) ∈ D := by
          have h₁ := band hd (mem_erase.mp hq).2
          have h₂ := band he (mem_erase.mp hq).2
          rw [eqScore hd he hq] at h₁
          have h₃ := bit_le ((a,q) ∈ D)
          exact one_bit.mp (show bit ((a,q) ∈ D) = 1 by omega)
        have heq := (hp.rook_case D hd.1) (a,k) (hCell k hk') (a,j) (hCell j hj) (Or.inl rfl)
        exact (mem_erase.mp hk).1 (congrArg Prod.snd heq)
      exact le_antisymm (Nat.le_of_not_gt (no_lt he hd)) (Nat.le_of_not_gt (no_lt hd he))
    obtain ⟨c,hc,hcF⟩ := occupied_cell hp ht hF ha
    have share {E : Placement n} (hE : E ∈ V) : (a,c) ∈ E := by
      obtain ⟨d,hd,hdE⟩ := occupied_cell hp ht hE.1 ha
      by_contra hn
      have hdiff : d ≠ c := fun h => hn (h ▸ hdE)
      have same {q : Fin n} (hq : q ∈ L.erase b) : (a,q) ∈ E ↔ (a,q) ∈ F := by
        have h₁ := band hE (mem_erase.mp hq).2
        have h₂ := band hFV (mem_erase.mp hq).2
        rw [eqScore hE hFV hq,pivot_eq hE hFV] at h₁
        have hbit : bit ((a,q) ∈ E) = bit ((a,q) ∈ F) := by omega
        constructor
        · intro h
          exact one_bit.mp (hbit.symm.trans (one_bit.mpr h))
        · intro h
          exact one_bit.mp (hbit.trans (one_bit.mpr h))
      by_cases hcb : c=b
      · have hdb : d ≠ b := fun h => hdiff (h.trans hcb.symm)
        have hdF := (same (mem_erase.mpr ⟨hdb,hd⟩)).mp hdE
        exact hdiff (congrArg Prod.snd ((hp.rook_case F hF) (a,d) hdF (a,c) hcF (Or.inl rfl)))
      · exact hn ((same (mem_erase.mpr ⟨hcb,hc⟩)).mpr hcF)
    have hr' : (R.erase a).card = t-1 := by rw [card_erase_of_mem ha,ht]
    have hc' : (L.erase c).card = t-1 := by rw [card_erase_of_mem hc,hL]
    rw [← hr']
    refine find_matching V (R.erase a) (L.erase c) (hr'.trans hc'.symm)
      (fun D hD => hp.rook_case D hD.1) ?_ ?_ ?_ ?_
    · intro D hd E he
      rw [cut_card (hp.rook_case D hd.1) p,cut_card (hp.rook_case E he.1) p,
        hp.rows_count D hd.1,hp.rows_count E he.1,pivot_eq hd he]
    · intro D hd i hi
      obtain ⟨j,hj,hj'⟩ := occupied_cell hp ht hd.1 (mem_erase.mp hi).2
      have hn : j ≠ c := by
        intro hh
        exact (mem_erase.mp hi).1 (congrArg Prod.fst ((hp.rook_case D hd.1) (i,j) hj' (a,c)
          (share hd) (Or.inr hh)))
      exact ⟨j,mem_erase.mpr ⟨hn,hj⟩,hj'⟩
    · intro D hd j hj
      obtain ⟨i,hi,hiD⟩ := covered_low hp hd.1 (mem_erase.mp hj).2
      have hn : i ≠ a := by
        intro hh
        exact (mem_erase.mp hj).1 (congrArg Prod.snd ((hp.rook_case D hd.1) (i,j) hiD (a,c)
          (share hd) (Or.inl hh)))
      exact ⟨i,mem_erase.mpr ⟨hn,hi⟩,hiD⟩
    · intro D hd E he z hz
      rcases z with ⟨i,j⟩
      by_cases hip : i=p
      · subst i
        exact sole_high hp hd.1 he.1 hHigh (row_bit_exact (pivot_eq hd he)) j
      · have hir : i ∈ R := other_mem.mpr hip
        have hEq : i=a := by
          by_contra hne
          exact hz (mem_erase.mpr ⟨hne,hir⟩)
        subst i
        have same {D : Placement n} (hd : D ∈ V) : (a,j) ∈ D ↔ j = c := by
          constructor
          · intro h
            exact congrArg Prod.snd ((hp.rook_case D hd.1) (a,j) h (a,c) (share hd) (Or.inl rfl))
          · intro h
            exact h.symm ▸ share hd
        exact (same hd).trans (same he).symm
  · exact Resolves.known (fun D h _ _ => (hU ⟨D,h⟩).elim)

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset

abbrev FourPlacement := Fin 4 → Option (Fin 4)

inductive FourTree where
  | leaf (out : FourPlacement)
  | ask (z : Square 4) (zero one two three : FourTree)

def FourTree.height : FourTree → Nat
  | .leaf _ => 0
  | .ask _ a b c d => 1 + max (max a.height b.height) (max c.height d.height)

def FourTree.run (answer : Square 4 → Nat) : FourTree → FourPlacement
  | .leaf s => s
  | .ask z a b c d =>
    if answer z = 0 then a.run answer
    else if answer z = 1 then b.run answer
    else if answer z = 2 then c.run answer
    else d.run answer

abbrev legalVector (v : FourPlacement) : Prop :=
  ∀ i j : Fin 4, ∀ c : Fin 4, v i = some c → v j = some c → i = j

def scoreVector (v : FourPlacement) (z : Square 4) : Nat :=
  ((univ : Finset (Fin 4)).filter (fun i => i ≠ z.1 ∧ ∃ j : Fin 4, v i = some j ∧ j ≠ z.2)).card

def planFour : FourTree :=
  .ask (0, 0)
  (.ask (1, 1)
    (.ask (2, 2)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (0, 1)
        (.leaf (fun i => ([some 1, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 0, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([some 1, some 0, none, none] : List (Option (Fin 4))).getD i.val none))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.ask (1, 2)
      (.ask (0, 1)
        (.leaf (fun i => ([some 2, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 2, some 0, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, some 0, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (0, 1)
          (.ask (1, 0)
            (.leaf (fun i => ([some 0, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([some 3, some 0, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 1)
        (.leaf (fun i => ([some 1, none, some 0, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 1, none, none, some 0] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.ask (2, 2)
      (.leaf (fun i => ([some 2, none, some 0, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (1, 2)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 2, none, none, some 0] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 3, none, some 0, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([some 3, none, none, some 0] : List (Option (Fin 4))).getD i.val none))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
  (.ask (0, 1)
    (.ask (1, 0)
      (.ask (1, 1)
        (.leaf (fun i => ([none, some 1, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, some 1, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 0)
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, some 1, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, none, some 1, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, none, none, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 2)
          (.leaf (fun i => ([some 2, some 1, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 3, some 1, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 2)
        (.leaf (fun i => ([some 2, none, some 1, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (1, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 2, none, none, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 3, none, some 1, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([some 3, none, none, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.ask (0, 2)
      (.ask (1, 0)
        (.ask (1, 1)
          (.leaf (fun i => ([none, some 2, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, some 2, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 1)
            (.leaf (fun i => ([some 1, some 2, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 1)
          (.leaf (fun i => ([some 1, none, some 2, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, none, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([some 3, none, none, some 2] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 0)
        (.ask (1, 1)
          (.leaf (fun i => ([none, some 3, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, some 3, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 1)
            (.leaf (fun i => ([some 1, some 3, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 1)
          (.leaf (fun i => ([some 1, none, some 3, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, none, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, none, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([some 2, none, none, some 3] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 0)
        (.ask (2, 1)
          (.leaf (fun i => ([none, some 1, some 0, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 1, none, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 1)
          (.ask (2, 0)
            (.leaf (fun i => ([none, some 0, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, none, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 0, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 1, some 0, none] : List (Option (Fin 4))).getD i.val none))
            (.ask (1, 2)
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 2, some 1, none, some 0] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 3, some 1, some 0, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
            (.leaf (fun i => ([some 3, some 1, none, some 0] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 0, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 0, none, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.ask (2, 0)
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 2, none, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 2, none, some 0, some 1] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
            (.leaf (fun i => ([some 3, some 0, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 0, none, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 0, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.ask (1, 2)
      (.ask (2, 0)
        (.leaf (fun i => ([none, some 0, some 2, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 0, none, some 2] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 0)
        (.ask (2, 2)
          (.leaf (fun i => ([none, some 2, some 0, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 2, none, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, some 0, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, some 3, none, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 0, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, some 0, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, none, some 0] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 0, some 2, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 3)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 0, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 0, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 0, none, some 2] : List (Option (Fin 4))).getD i.val none)))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 0, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 0, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (2, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 2, some 0, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 3)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 3, some 0, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 0, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 2, none, some 0] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 3, none, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, some 0, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, none, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 0, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 1, none, some 0, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, some 0, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, none, some 0] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (0, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 0, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, none, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, none, some 0, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
      (.ask (2, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 1, none, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 1, none, some 0, some 3] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
    (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
  (.ask (0, 1)
    (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
    (.ask (1, 2)
      (.ask (2, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 1, some 2, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 1, none, some 2] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 1)
        (.ask (2, 2)
          (.leaf (fun i => ([none, some 2, some 1, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 2, none, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, some 3, none, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 1)
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 1, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, none, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, some 1, some 2, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 3)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 1, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 1, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 1, none, some 2] : List (Option (Fin 4))).getD i.val none)))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 1, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 1, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (2, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 0, some 2, some 1, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 3)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 3, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 1, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 2, none, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.ask (1, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 3, none, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 1, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.ask (2, 1)
          (.leaf (fun i => ([none, none, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
          (.ask (0, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 1, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 1, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, some 1, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, none, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (0, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, none, some 1, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, none, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, none, some 1, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, none, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, none, some 1, some 3] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
    (.ask (0, 2)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (1, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (1, 2)
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, some 2, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, none, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 2, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.ask (1, 1)
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, some 2, none, some 3] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 0, some 3, some 2, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
            (.leaf (fun i => ([some 0, some 3, none, some 2] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 2, some 3, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, some 2, none, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (1, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.ask (2, 0)
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 1, some 3, some 2, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 1, some 3, none, some 2] : List (Option (Fin 4))).getD i.val none)))
            (.ask (2, 0)
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 1, some 2, some 3, none] : List (Option (Fin 4))).getD i.val none))
              (.leaf (fun i => ([some 1, some 2, none, some 3] : List (Option (Fin 4))).getD i.val none)))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 2)
            (.leaf (fun i => ([none, none, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, some 2, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 2)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 0, none, some 2, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
        (.ask (2, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, none, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, none, some 2, some 3] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))))
      (.ask (1, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 2, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 2, some 0, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, some 0, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, some 1, some 2] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 2, some 0, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 1, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 3, some 1, some 0, some 2] : List (Option (Fin 4))).getD i.val none))))
        (.ask (2, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 3, some 0, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 3, some 0, some 1, some 2] : List (Option (Fin 4))).getD i.val none))))
      (.ask (1, 0)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 3, some 0, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 1, some 0, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (1, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.ask (2, 1)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, some 0, some 1, some 3] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, some 1, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 3, some 0, some 1] : List (Option (Fin 4))).getD i.val none)))
          (.ask (2, 0)
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 1, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
            (.leaf (fun i => ([some 2, some 1, some 0, some 3] : List (Option (Fin 4))).getD i.val none))))
        (.ask (2, 1)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 2, some 0, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 2, some 0, some 1, some 3] : List (Option (Fin 4))).getD i.val none)))))
    (.ask (1, 0)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (1, 2)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 3, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 3, some 0, some 2] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 2, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 2, some 0, some 3] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (1, 2)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.ask (2, 2)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 0, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, some 0, some 2, some 3] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 3, some 2, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 3, some 0, some 2] : List (Option (Fin 4))).getD i.val none)))
        (.ask (2, 0)
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 2, some 3, some 0] : List (Option (Fin 4))).getD i.val none))
          (.leaf (fun i => ([some 1, some 2, some 0, some 3] : List (Option (Fin 4))).getD i.val none))))
      (.ask (2, 2)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 1, some 0, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 1, some 0, some 2, some 3] : List (Option (Fin 4))).getD i.val none)))))
  (.ask (1, 1)
    (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
    (.ask (1, 2)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 3, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 3, some 1, some 2] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 2, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 2, some 1, some 3] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
    (.ask (1, 2)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.ask (2, 2)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 1, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, some 1, some 2, some 3] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, some 3, some 2, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, some 3, some 1, some 2] : List (Option (Fin 4))).getD i.val none)))
      (.ask (2, 1)
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, some 2, some 3, some 1] : List (Option (Fin 4))).getD i.val none))
        (.leaf (fun i => ([some 0, some 2, some 1, some 3] : List (Option (Fin 4))).getD i.val none))))
    (.ask (2, 2)
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.leaf (fun i => ([none, none, none, none] : List (Option (Fin 4))).getD i.val none))
      (.leaf (fun i => ([some 0, some 1, some 3, some 2] : List (Option (Fin 4))).getD i.val none))
      (.leaf (fun i => ([some 0, some 1, some 2, some 3] : List (Option (Fin 4))).getD i.val none))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma planFour_identifies : ∀ v : FourPlacement, legalVector v → planFour.run (scoreVector v) = v := by
  decide +kernel

lemma planFour_height : planFour.height = 7 := by decide +kernel

noncomputable section

open Classical

def encodeFour (D : Placement 4) (i : Fin 4) : Option (Fin 4) :=
  if h : ∃ j : Fin 4, (i,j) ∈ D then some (Classical.choose h) else none

lemma encodeFour_mem {D : Placement 4} (hD : rook D) (i j : Fin 4) :
    encodeFour D i = some j ↔ (i,j) ∈ D := by
  by_cases h : ∃ l : Fin 4, (i,l) ∈ D
  · have hP := Classical.choose_spec h
    rw [encodeFour,dif_pos h]
    simp only [Option.some.injEq]
    constructor
    · exact fun he => he ▸ hP
    · exact fun hh => congrArg Prod.snd (hD (i,Classical.choose h) hP (i,j) hh (Or.inl rfl))
  · rw [encodeFour,dif_neg h]
    have hn : (i,j) ∉ D := fun hx => h ⟨j,hx⟩
    simp [hn]

lemma encodeFour_legal {D : Placement 4} (hD : rook D) : legalVector (encodeFour D) := by
  intro i j c hi hj
  exact congrArg Prod.fst (hD (i,c) ((encodeFour_mem hD i c).mp hi)
    (j,c) ((encodeFour_mem hD j c).mp hj) (Or.inr rfl))

lemma encodeFour_inj {D E : Placement 4} (hD : rook D) (hE : rook E)
    (h : encodeFour D = encodeFour E) : D = E := by
  ext ⟨i,j⟩
  rw [← encodeFour_mem hD,← encodeFour_mem hE,h]

lemma encodeFour_score {D : Placement 4} (hD : rook D) (z : Square 4) :
    measure D z = scoreVector (encodeFour D) z := by
  unfold measure scoreVector
  refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
  · intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _,h₂,a.2,(encodeFour_mem hD _ _).mpr h₁,h₃⟩
  · intro a ha b hb h
    exact hD a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (Or.inl h)
  · intro a ha
    obtain ⟨_,h₁,b,h₂,h₃⟩ := mem_filter.mp ha
    exact ⟨(a,b),mem_filter.mpr ⟨(encodeFour_mem hD _ _).mp h₂,h₁,h₃⟩,rfl⟩

lemma FourTree.resolves (t : FourTree) {U : Set (Placement 4)}
    (hR : ∀ D ∈ U, rook D) (h : ∀ D ∈ U, t.run (measure D) = encodeFour D) :
    Resolves (@measure 4) U t.height := by
  induction t generalizing U with
  | leaf v =>
    apply Resolves.known
    intro D hD E hE
    exact encodeFour_inj (hR D hD) (hR E hE) ((h D hD).symm.trans (h E hE))
  | ask z a b c d iha ihb ihc ihd =>
    simp only [height,Nat.one_add]
    apply Resolves.query z
    intro m
    let W : Set (Placement 4) := {D ∈ U | measure D z = m}
    change Resolves (@measure 4) W _
    have hW : ∀ D ∈ W, rook D := fun D hD => hR D hD.1
    by_cases hz : m=0
    · have H := iha (U:=W) hW (by
        intro D hD
        have H := h D hD.1
        simpa [FourTree.run,hD.2,hz] using H)
      exact H.pad (by omega)
    · by_cases ho : m=1
      · have H := ihb (U:=W) hW (by
          intro D hD
          have H := h D hD.1
          simpa [FourTree.run,hD.2,hz,ho] using H)
        exact H.pad (by omega)
      · by_cases ht : m=2
        · have H := ihc (U:=W) hW (by
            intro D hD
            have H := h D hD.1
            simpa [FourTree.run,hD.2,hz,ho,ht] using H)
          exact H.pad (by omega)
        · have H := ihd (U:=W) hW (by
            intro D hD
            have H := h D hD.1
            simpa [FourTree.run,hD.2,hz,ho,ht] using H)
          exact H.pad (by omega)

theorem resolves_four : Resolves (@measure 4) (relevant 4 false) ((4 : Nat).choose 2+1) := by
  change Resolves (@measure 4) (relevant 4 false) 7
  rw [← planFour_height]
  apply planFour.resolves (U:=relevant 4 false) (fun _ h => h.1)
  intro D hD
  rw [show measure D = scoreVector (encodeFour D) from funext (encodeFour_score hD.1)]
  exact planFour_identifies _ (encodeFour_legal hD.1)

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

variable {n : Nat}

theorem resolves_partial_large (hn : 5 ≤ n) :
    Resolves (@measure n) (relevant n false) (n.choose 2 + 1) := by
  let p : Fin n := ⟨0,by omega⟩
  let Q : Finset (Square n) := (univ : Finset (Fin n)).image (fun j => (p,j))
  have hQ : Q.card = n := by
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,Fintype.card_fin]
  let N := (otherRows p).card
  have hN : N=n-1 := card_other p
  have hN4 : 4≤N := by omega
  have hbudget : n.choose 2 + 1 = Q.card + N.choose 2 := by
    rw [hQ]
    obtain ⟨k,hk⟩ : ∃ k : Nat, n=k+1 := ⟨n-1,by omega⟩
    have hNee : N=k := by omega
    conv_lhs => rw [hk,choose_succ_two]
    rw [hNee]
    omega
  rw [hbudget]
  apply Resolves.inspect_finset Q (N.choose 2)
  intro D hD
  let U : Set (Placement n) := {E ∈ relevant n false | ∀ z ∈ Q, measure E z = measure D z}
  change Resolves (@measure n) U (N.choose 2)
  let t := rowCount D p
  let L := lowCols D p
  have hDU : D ∈ U := ⟨hD,fun _ _ => rfl⟩
  have hs {E : Placement n} (hE : E ∈ U) :
      rowCount E p = t ∧ lowCols E p = L :=
    first_scan hE.1.1 hD.1 p (fun j => hE.2 (p,j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  have hp : Profile p U L t := ⟨fun E hE => hE.1.1,fun E hE => (hs hE).1,fun E hE => (hs hE).2⟩
  have hle : t≤N := by rw [hN]; exact rowCount_le hD.1 p
  let e := N-t
  have hsum : t+e=N := Nat.add_sub_of_le hle
  have hhigh : (High L).card=e+1 := by
    rw [← hp.high hDU,card_high hD.1,hp.rows_count D hDU]
    omega
  by_cases he : e=0
  · have hGood : t=(otherRows p).card := by change t=N; omega
    exact (show Resolves (@measure n) U (t.choose 2) from
      no_defect hp hGood (by omega) (by omega)).pad (by change t.choose 2 ≤ (otherRows p).card.choose 2; rw [hGood])
  · by_cases ht : t=0
    · have hp' : Profile p U L 0 := ht ▸ hp
      exact no_remaining_rooks hp' hN4 (by change (High L).card=N+1; omega)
    · by_cases ho : e=1
      · have H := one_defect hp (by change t+1=N; omega) hN4 (by omega)
        have hCard : N=t+1 := by omega
        have heq : N.choose 2 = (otherRows p).card-1+t.choose 2 := by
          change N.choose 2 = N-1+t.choose 2
          rw [hCard,choose_succ_two,Nat.add_sub_cancel,Nat.add_comm]
        rwa [← heq] at H
      · exact several_defects hp hsum hN4 (by omega) (by omega) hhigh

theorem resolves_partial (hn : 4 ≤ n) :
    Resolves (@measure n) (relevant n false) (n.choose 2 + 1) := by
  by_cases h : n=4
  · subst n
    exact resolves_four
  · exact resolves_partial_large (by omega)

lemma proof_core (hn : 4 ≤ n) :
    (∀ d : Nat, works (n:=n) true d ↔ n.choose 2 ≤ d) ∧
      (∀ d : Nat, works (n:=n) false d → n.choose 2 ≤ d) ∧
      works (n:=n) false (n.choose 2+1) := by
  refine ⟨?_,fun d h => works_lower h,works_of_resolves (resolves_partial hn) hn⟩
  intro d
  exact ⟨works_lower,fun h => works_of_resolves (resolves_full.pad h) hn⟩

end
end PEqualNP.Outside.L_meta_61160

namespace PEqualNP.Outside.L_meta_61160

open Finset
open Classical

noncomputable section

lemma same_obs {n : Nat} (D : Placement n) (z : Square n) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card) = obs D z := by
  unfold obs
  apply congrArg Finset.card
  apply Finset.ext
  intro π
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

def rawWorks (n : Nat) (full : Bool) (d : Nat) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let cnt := fun (D : Placement n) (z : Square n) =>
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π z.1 = z.2 ∧
      ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  ∃ ask : List Nat → Square n,
    let tr := fun (D : Placement n) => ((fun h : List Nat => cnt D (ask h) :: h)^[d]) []
    ∀ D E : Placement n, rook D → rook E → (full = true → D.card = n ∧ E.card = n) →
      tr D = tr E → D = E

lemma aligned (n : Nat) (full : Bool) (d : Nat) : rawWorks n full d ↔ works (n:=n) full d := by
  simp only [rawWorks,works,transcript,same_obs]

end
end PEqualNP.Outside.L_meta_61160

open PEqualNP.Outside.L_meta_61160

theorem PEqualNP.Outside.L_meta_61160 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let I := Fin n
  let B := Finset (I × I)
  let rook := fun (D : B) => ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 ∨ a.2 = b.2 → a = b
  let cnt := fun (D : B) (z : I × I) => (Finset.univ.filter
    (fun π : Equiv.Perm I => π z.1 = z.2 ∧ ∀ a ∈ D, a.1 ≠ z.1 → π a.1 ≠ a.2)).card
  let works := fun (full : Bool) (d : Nat) => ∃ ask : List Nat → I × I,
    let transcript := fun (D : B) =>
      ((fun h : List Nat => cnt D (ask h) :: h)^[d]) []
    ∀ D E : B, rook D → rook E → (full = true → D.card = n ∧ E.card = n) →
      transcript D = transcript E → D = E
  (∀ d : Nat, works true d ↔ n.choose 2 ≤ d) ∧
  (∀ d : Nat, works false d → n.choose 2 ≤ d) ∧
  works false (n.choose 2 + 1)) := by
  intro n hn
  change (∀ d : Nat, rawWorks n true d ↔ n.choose 2 ≤ d) ∧
    (∀ d : Nat, rawWorks n false d → n.choose 2 ≤ d) ∧ rawWorks n false (n.choose 2+1)
  simpa only [aligned] using proof_core hn
