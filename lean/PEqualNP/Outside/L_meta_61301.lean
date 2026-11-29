import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61301_aux.Cube

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in

theorem comparableFour : ∀ f : Fin 4 → Finset (Fin 3), ∃ i j, i ≠ j ∧ f i ⊆ f j := by
  decide +kernel

theorem comparableCodes {α : Type*} [DecidableEq α] (signals : Finset α)
    (small : signals.card ≤ 3) (code : Fin 4 → Finset α) (inside : ∀ i, code i ⊆ signals) :
    ∃ i j, i ≠ j ∧ code i ⊆ code j := by
  have hcard : Fintype.card ↥signals ≤ Fintype.card (Fin 3) := by simpa using small
  obtain ⟨embed⟩ : Nonempty (↥signals ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let name (x : α) : Fin 3 := if hx : x ∈ signals then embed ⟨x, hx⟩ else 0
  have injectiveOn : ∀ {a b}, a ∈ signals → b ∈ signals → name a = name b → a = b := by
    intro a b ha hb eq
    have same : embed ⟨a, ha⟩ = embed ⟨b, hb⟩ := by simpa [name, ha, hb] using eq
    exact congrArg Subtype.val (embed.injective same)
  obtain ⟨i, j, diff, comp⟩ := comparableFour (fun k => (code k).image name)
  refine ⟨i, j, diff, ?_⟩
  intro a ha
  have image := comp (Finset.mem_image_of_mem name ha)
  obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp image
  have same := injectiveOn (inside j hb) (inside i ha) eq
  exact same ▸ hb

theorem comparableRestrictions {α : Type*} [DecidableEq α] (signals : Finset α)
    (small : signals.card ≤ 3) (holds : Fin 4 → α → Prop) :
    ∃ i j, i ≠ j ∧ ∀ s ∈ signals, holds i s → holds j s := by
  classical
  let code (i : Fin 4) := signals.filter (holds i)
  obtain ⟨i, j, diff, comp⟩ := comparableCodes signals small code (fun _ => Finset.filter_subset _ _)
  refine ⟨i, j, diff, ?_⟩
  intro s hs hp
  exact (Finset.mem_filter.mp (comp (Finset.mem_filter.mpr ⟨hs, hp⟩))).2

end PEqualNP.Outside.L_meta_61301_aux.Cube

namespace PEqualNP.Outside.L_meta_61301_aux.MatrixWidth

abbrev Pt := Fin 5 × Fin 5
abbrev Sig := Set Pt
abbrev Gate := Sig × Sig × Bool

def gateOut (g : Gate) : Sig := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1

def step (A : Set Sig) (g : Gate) : Set Sig :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = gateOut g}

def Preserves (S : Finset Sig) (p q : Pt) : Prop := ∀ t ∈ S, p ∈ t → q ∈ t

lemma mono_gate (g : Gate) {p q : Pt} (h₁ : p ∈ g.1 → q ∈ g.1)
    (h₂ : p ∈ g.2.1 → q ∈ g.2.1) : p ∈ gateOut g → q ∈ gateOut g := by
  unfold gateOut
  split
  · exact fun h => ⟨h₁ h.1,h₂ h.2⟩
  · exact Or.imp h₁ h₂

theorem slice (gs : List Gate) (A : Set Sig) (F : Finset Sig)
    (h : ∀ t ∈ F, t ∈ gs.foldl step A) :
    ∃ B : Finset Sig, (∀ t ∈ B, t ∈ A) ∧ B.card ≤ F.card + gs.length ∧
      ∀ p q, Preserves B p q → Preserves F p q := by
  classical
  induction gs generalizing A with
  | nil => exact ⟨F,h,by simp,fun _ _ hh => hh⟩
  | cons g gs ih =>
    obtain ⟨B,hs,hsize,hm⟩ := ih (step A g) h
    by_cases hb : ∀ t ∈ B, t ∈ A
    · exact ⟨B,hb,by simp only [List.length_cons]; omega,hm⟩
    · push Not at hb
      obtain ⟨t,ht,hn⟩ := hb
      obtain ⟨h₁,h₂,rfl⟩ := (hs t ht).resolve_left hn
      let D := B.erase (gateOut g)
      let I := insert g.1 (insert g.2.1 D)
      have hD : ∀ t ∈ D, t ∈ A := by
        intro z hz
        obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hz
        exact (hs z hB).elim id (fun hbad => (hne hbad.2.2).elim)
      refine ⟨I,?_,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact h₁
        · rcases Finset.mem_insert.mp hz with rfl|hz
          · exact h₂
          · exact hD z hz
      · have hcard := Finset.card_erase_add_one ht
        have h0 := Finset.card_insert_le g.2.1 D
        have h1 := Finset.card_insert_le g.1 (insert g.2.1 D)
        change (insert g.1 (insert g.2.1 D)).card ≤ F.card + (g::gs).length
        change D.card + 1 = B.card at hcard
        simp only [List.length_cons]; omega
      · intro p q hp
        apply hm
        intro z hz
        by_cases he : z = gateOut g
        · subst z
          exact mono_gate g (hp _ (Finset.mem_insert_self ..))
            (hp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hp z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hz⟩)))

def RowSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}
def ColSig (t : Sig) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

def Turns (T : Sig) (r c : Fin 4 → Fin 5) : Prop :=
  (∀ i j, i ≠ j → ∃ z, (r i,z) ∈ T ∧ (r j,z) ∉ T) ∧
  (∀ i j, i ≠ j → ∃ z, (z,c i) ∈ T ∧ (z,c j) ∉ T)

def ComparableSmall : Prop :=
  ∀ (S : Finset Sig), S.card ≤ 3 → ∀ (f : Fin 4 → Sig → Prop),
    ∃ i j, i ≠ j ∧ ∀ s ∈ S, f i s → f j s

theorem need_eight (small : ComparableSmall) (B : Finset Sig) {T : Sig}
    {r c : Fin 4 → Fin 5} (hw : Turns T r c)
    (hs : ∀ t ∈ B, RowSig t ∨ ColSig t)
    (hm : ∀ p q, Preserves B p q → p ∈ T → q ∈ T) : 8 ≤ B.card := by
  classical
  let R := B.filter RowSig
  let C := B \ R
  have hr : ∀ s ∈ R, RowSig s := fun _ h => (Finset.mem_filter.mp h).2
  have hc : ∀ s ∈ C, ColSig s := by
    intro s h
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp h
    exact (hs s hb).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨hb,h⟩))
  have split (s : Sig) (h : s ∈ B) : s ∈ R ∨ s ∈ C := by
    by_cases e : s ∈ R
    · exact Or.inl e
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h,e⟩)
  have hR : 4 ≤ R.card := by
    by_contra! low
    obtain ⟨i,j,ne,sub⟩ := small R (by omega) (fun n s => (r n,0) ∈ s)
    obtain ⟨z,yes,no⟩ := hw.1 i j ne
    apply no
    apply hm _ _ _ yes
    intro s h
    rcases split s h with hl|hrr
    · obtain ⟨a,ha⟩ := hr s hl
      simpa [ha] using sub s hl
    · obtain ⟨a,ha⟩ := hc s hrr
      simp [ha]
  have hC : 4 ≤ C.card := by
    by_contra! low
    obtain ⟨i,j,ne,sub⟩ := small C (by omega) (fun n s => (0,c n) ∈ s)
    obtain ⟨z,yes,no⟩ := hw.2 i j ne
    apply no
    apply hm _ _ _ yes
    intro s h
    rcases split s h with hl|hrr
    · obtain ⟨a,ha⟩ := hr s hl
      simp [ha]
    · obtain ⟨a,ha⟩ := hc s hrr
      simpa [ha] using sub s hrr
  have hcard : C.card + R.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  omega

theorem no_six (small : ComparableSmall) {T : Sig} {r c : Fin 4 → Fin 5}
    (h : Turns T r c) :
    ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ T ∈ gs.foldl step {t | RowSig t ∨ ColSig t} := by
  classical
  rintro ⟨gs,hlen,hT⟩
  obtain ⟨B,hs,hcount,hord⟩ := slice gs _ {T} (by simpa using hT)
  have bound := need_eight small B h hs (fun p q hp => hord p q hp T (by simp))
  simp only [Finset.card_singleton] at hcount
  omega

end PEqualNP.Outside.L_meta_61301_aux.MatrixWidth

namespace PEqualNP.Outside.L_meta_61301_aux.Matrix

private abbrev Cell := Fin 5 × Fin 5

private def target : Set Cell := {p | Nat.testBit 25833569 (5*p.1.val + p.2.val) = true}

private def rows (i : Fin 4) : Fin 5 := ([0, 2, 3, 4] : List (Fin 5)).getD i.val 0
private def cols (i : Fin 4) : Fin 5 := ([0, 2, 3, 4] : List (Fin 5)).getD i.val 0

set_option maxRecDepth 12000 in
private theorem rowSeparation : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    (rows i, k) ∈ target ∧ (rows j, k) ∉ target := by
  change ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 25833569 (5*(rows i).val+k.val) = true ∧
    ¬ Nat.testBit 25833569 (5*(rows j).val+k.val) = true
  decide +kernel

set_option maxRecDepth 12000 in
private theorem colSeparation : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    (k, cols i) ∈ target ∧ (k, cols j) ∉ target := by
  change ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 5,
    Nat.testBit 25833569 (5*k.val+(cols i).val) = true ∧
    ¬ Nat.testBit 25833569 (5*k.val+(cols j).val) = true
  decide +kernel

theorem hasTurns : PEqualNP.Outside.L_meta_61301_aux.MatrixWidth.Turns target rows cols :=
  ⟨rowSeparation, colSeparation⟩

end PEqualNP.Outside.L_meta_61301_aux.Matrix

theorem PEqualNP.Outside.L_meta_61301 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 25833569 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact PEqualNP.Outside.L_meta_61301_aux.MatrixWidth.no_six
    PEqualNP.Outside.L_meta_61301_aux.Cube.comparableRestrictions PEqualNP.Outside.L_meta_61301_aux.Matrix.hasTurns
