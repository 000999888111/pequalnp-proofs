import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61545_aux.SideFiveCube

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

end PEqualNP.Outside.L_meta_61545_aux.SideFiveCube

namespace PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5

private abbrev Code := Finset (Fin 3)

def Zigzag {α : Type*} (R : α → α → Prop) (p : Fin 5 → α) : Prop :=
  (R (p 0) (p 1) ∧ R (p 2) (p 1) ∧ R (p 2) (p 3) ∧ R (p 4) (p 3)) ∨
  (R (p 1) (p 0) ∧ R (p 1) (p 2) ∧ R (p 3) (p 2) ∧ R (p 3) (p 4))

def CubeShape (R : Fin 5 → Fin 5 → Prop) : Prop :=
  (∃ i j, i ≠ j ∧ R i j ∧ R j i) ∨
  (∃ i, ∀ j, R i j) ∨ (∃ i, ∀ j, R j i) ∨
  (∃ p : Fin 5 → Fin 5, (∀ i j, i ≠ j → p i ≠ p j) ∧ Zigzag R p)

private def cycle (i : Fin 6) : Code :=
  ([{0}, {0, 1}, {1}, {1, 2}, {2}, {0, 2}] : List Code).getD i.val ∅

private def remaining (miss : Fin 6) (i : Fin 5) : Code :=
  cycle ⟨(miss.val + i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

private theorem cycle_injective : Function.Injective cycle := by
  have h : ∀ i j : Fin 6, i ≠ j → cycle i ≠ cycle j := by decide +kernel
  intro i j hi
  by_contra hn
  exact h i j hn hi

private theorem remaining_injective (miss : Fin 6) : Function.Injective (remaining miss) := by
  have h : ∀ m : Fin 6, ∀ i j : Fin 5, i ≠ j → remaining m i ≠ remaining m j := by
    decide +kernel
  intro i j hi
  by_contra hn
  exact h miss i j hn hi

private theorem covered : ∀ (m : Fin 6) (s : Code),
    s = ∅ ∨ s = Finset.univ ∨ s = cycle m ∨ ∃ i, s = remaining m i := by
  decide +kernel

private theorem remaining_zigzag : ∀ m : Fin 6, Zigzag (· ⊆ ·) (remaining m) := by
  unfold Zigzag
  decide +kernel

theorem shapeForced {R : Fin 5 → Fin 5 → Prop} (f : Fin 5 → Code)
    (monotone : ∀ i j, f i ⊆ f j → R i j) : CubeShape R := by
  classical
  by_cases hinj : Function.Injective f
  swap
  · change ¬ (∀ i j, f i = f j → i = j) at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    exact Or.inl ⟨i, j, hne, monotone i j (hij ▸ le_rfl), monotone j i (hij ▸ le_rfl)⟩
  by_cases hempty : ∃ i, f i = ∅
  · obtain ⟨i, hi⟩ := hempty
    exact Or.inr (Or.inl ⟨i, fun j => monotone i j (hi.symm ▸ Finset.empty_subset _)⟩)
  by_cases hfull : ∃ i, f i = Finset.univ
  · obtain ⟨i, hi⟩ := hfull
    exact Or.inr (Or.inr (Or.inl ⟨i, fun j => monotone j i (hi.symm ▸ Finset.subset_univ _)⟩))
  let F := Finset.univ.image f
  have hF : F.card = 5 := by simp [F, Finset.card_image_of_injective _ hinj]
  let C := Finset.univ.image cycle
  have hC : C.card = 6 := by simp [C, Finset.card_image_of_injective _ cycle_injective]
  have missing : ¬ C ⊆ F := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨s, hs, hout⟩ := Finset.not_subset.mp missing
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hs
  let M := Finset.univ.image (remaining m)
  have hM : M.card = 5 := by
    simp [M, Finset.card_image_of_injective _ (remaining_injective m)]
  have contained : F ⊆ M := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rcases covered m (f i) with he | hf | hm | ⟨j, hj⟩
    · exact (hempty ⟨i, he⟩).elim
    · exact (hfull ⟨i, hf⟩).elim
    · exact (hout (hm ▸ hx)).elim
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  have same : F = M := Finset.eq_of_subset_of_card_le contained (by omega)
  have existsIndex (j : Fin 5) : ∃ i : Fin 5, f i = remaining m j := by
    have mem : remaining m j ∈ M := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (same.symm ▸ mem)
    exact ⟨i, hi⟩
  choose p hp using existsIndex
  have inj : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j different eq
    apply different
    apply remaining_injective m
    simpa only [hp] using congrArg f eq
  have sub (i j : Fin 5) (h : remaining m i ⊆ remaining m j) : R (p i) (p j) :=
    monotone _ _ (by simpa only [hp] using h)
  refine Or.inr (Or.inr (Or.inr ⟨p, inj, ?_⟩))
  rcases remaining_zigzag m with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inl ⟨sub _ _ a, sub _ _ b, sub _ _ c, sub _ _ d⟩
  · exact Or.inr ⟨sub _ _ a, sub _ _ b, sub _ _ c, sub _ _ d⟩

theorem forbiddenRestrictions {α : Type*} [DecidableEq α] (signals : Finset α)
    (small : signals.card ≤ 3) (holds : Fin 5 → α → Prop)
    (R : Fin 5 → Fin 5 → Prop) (lack : ¬ CubeShape R) :
    ∃ i j, ¬ R i j ∧ ∀ s ∈ signals, holds i s → holds j s := by
  classical
  have hcard : Fintype.card ↥signals ≤ Fintype.card (Fin 3) := by simpa using small
  obtain ⟨embed⟩ : Nonempty (↥signals ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let code (i : Fin 5) := (Finset.univ.filter (fun s : ↥signals => holds i s)).map embed
  by_contra! h
  apply lack
  apply shapeForced code
  intro i j subset
  by_contra notR
  obtain ⟨s, hs, hp, hn⟩ := h i j notR
  apply hn
  have hi : (⟨s, hs⟩ : ↥signals) ∈ Finset.univ.filter (fun t : ↥signals => holds i t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hj := subset (Finset.mem_map_of_mem embed hi)
  obtain ⟨t, ht, eq⟩ := Finset.mem_map.mp hj
  have he := embed.injective eq
  have hout : holds j (t : α) := (Finset.mem_filter.mp ht).2
  simpa only [he] using hout

end PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixWidth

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
    · exact ⟨B,hb,by simp only [List.length_cons];omega,hm⟩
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
        simp only [List.length_cons];omega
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

end PEqualNP.Outside.L_meta_61545_aux.MatrixWidth

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

abbrev Axis := Set (Fin 5)
abbrev Cell := Fin 5 × Fin 5
abbrev Sig := Set Cell

inductive Formula
  | row (a : Axis)
  | col (a : Axis)
  | join (meet : Bool) (left right : Formula)

def Formula.eval : Formula → Sig
  | .row a => {p | p.1 ∈ a}
  | .col a => {p | p.2 ∈ a}
  | .join op l r => if op then l.eval ∩ r.eval else l.eval ∪ r.eval

def Formula.leafCount : Formula → Nat
  | .row _ | .col _ => 1
  | .join _ l r => l.leafCount + r.leafCount

def Formula.rowCount : Formula → Nat
  | .row _ => 1
  | .col _ => 0
  | .join _ l r => l.rowCount + r.rowCount

def Formula.colCount : Formula → Nat
  | .row _ => 0
  | .col _ => 1
  | .join _ l r => l.colCount + r.colCount

theorem Formula.leaf_eq_sum (f : Formula) : f.leafCount = f.rowCount + f.colCount := by
  induction f with
  | row | col => rfl
  | join op l r hl hr =>
    simp only [leafCount, rowCount, colCount, hl, hr]
    omega

theorem Formula.leaf_pos (f : Formula) : 0 < f.leafCount := by
  induction f with
  | row | col => simp [leafCount]
  | join op l r hl hr =>
    simp only [leafCount]
    omega

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven
open PEqualNP.Outside.L_meta_61545_aux.MatrixWidth

def Cost (s : Sig) (k : Nat) : Prop := ∃ f : Formula, f.eval = s ∧ f.leafCount ≤ k

lemma cost_mono {s k l} (h : Cost s k) (le : k ≤ l) : Cost s l := by
  obtain ⟨f,hf,hk⟩ := h
  exact ⟨f,hf,hk.trans le⟩

lemma cost_gate (g : PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Gate) {a b} (h₁ : Cost g.1 a) (h₂ : Cost g.2.1 b) :
    Cost (gateOut g) (a+b) := by
  obtain ⟨f,hf,hk⟩ := h₁
  obtain ⟨ff,hff,hl⟩ := h₂
  exact ⟨.join g.2.2 f ff,by simp only [Formula.eval,hf,hff,gateOut],Nat.add_le_add hk hl⟩

def Costs (B F : Finset Sig) : Prop :=
  ∀ w : Sig → Nat, (∀ s ∈ B, Cost s (w s)) → ∀ t ∈ F, Cost t (∑ s ∈ B, w s)

theorem weighted_slice (gs : List PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Gate) (A : Set Sig) (F : Finset Sig)
    (h : ∀ t ∈ F, t ∈ gs.foldl step A) :
    ∃ B : Finset Sig, (∀ t ∈ B, t ∈ A) ∧ B.card ≤ F.card + gs.length ∧
      (∀ p q, Preserves B p q → Preserves F p q) ∧
      (B.card = F.card + gs.length → Costs B F) := by
  classical
  induction gs generalizing A with
  | nil =>
    refine ⟨F,h,by simp,fun _ _ hh => hh,fun _ w hw t ht => ?_⟩
    exact cost_mono (hw t ht) (Finset.single_le_sum (fun s (_ : s ∈ F) => Nat.zero_le (w s)) ht)
  | cons g gs ih =>
    obtain ⟨B,hs,hsize,hm,hcost⟩ := ih (step A g) h
    by_cases hb : ∀ t ∈ B, t ∈ A
    · refine ⟨B,hb,by simp only [List.length_cons];omega,hm,?_⟩
      intro ht
      simp only [List.length_cons] at ht
      omega
    · push Not at hb
      obtain ⟨t,ht,hn⟩ := hb
      obtain ⟨h₁,h₂,rfl⟩ := (hs t ht).resolve_left hn
      let z := gateOut g
      let D := B.erase z
      let J := insert g.2.1 D
      let I := insert g.1 J
      have hD : ∀ t ∈ D, t ∈ A := by
        intro s hz
        obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hz
        exact (hs s hB).elim id (fun hbad => (hne hbad.2.2).elim)
      have hcard : D.card + 1 = B.card := Finset.card_erase_add_one ht
      have hj : J.card ≤ D.card + 1 := Finset.card_insert_le ..
      have hi : I.card ≤ J.card + 1 := Finset.card_insert_le ..
      refine ⟨I,?_,by simp only [List.length_cons];omega,?_,?_⟩
      · intro s hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact h₁
        · rcases Finset.mem_insert.mp hv with rfl|hv
          · exact h₂
          · exact hD s hv
      · intro p q hp
        apply hm
        intro s hv
        by_cases he : s = z
        · subst s
          exact mono_gate g (hp _ (Finset.mem_insert_self ..))
            (hp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hp s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hv⟩)))
      · intro he w hw t htf
        simp only [List.length_cons] at he
        have hprev : B.card = F.card+gs.length := by omega
        have ha : g.1 ∉ J := by
          intro bad;have eq : I = J := Finset.insert_eq_of_mem bad
          rw [eq] at he;omega
        have hb : g.2.1 ∉ D := by
          intro bad;have eq : J = D := Finset.insert_eq_of_mem bad
          rw [eq] at hi;omega
        let w' (s : Sig) := if s=z then w g.1 + w g.2.1 else w s
        have cost : ∀ s ∈ B, Cost s (w' s) := by
          intro s hsb
          by_cases heq : s = z
          · subst s
            simpa only [w',ite_true] using cost_gate g (hw _ (Finset.mem_insert_self ..))
              (hw _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
          · simpa only [w',if_neg heq] using
              hw s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq,hsb⟩)))
        have valD : ∑ s ∈ D, w' s = ∑ s ∈ D, w s := by
          apply Finset.sum_congr rfl
          intro s hsd;exact if_neg (Finset.mem_erase.mp hsd).1
        have hz : z ∉ D := Finset.notMem_erase z B
        have bd : insert z D = B := Finset.insert_erase ht
        have eqsum : ∑ s ∈ B, w' s = ∑ s ∈ I, w s := by
          calc ∑ s ∈ B, w' s = w' z + ∑ s ∈ D, w' s := by
                 rw [← Finset.sum_insert hz,bd]
               _ = ∑ s ∈ I, w s := by
                 rw [valD,show I = insert g.1 J from rfl,Finset.sum_insert ha,
                   show J = insert g.2.1 D from rfl,Finset.sum_insert hb]
                 simp [w',Nat.add_assoc]
        rw [← eqsum]
        exact hcost hprev w' cost t htf

theorem tight_program_formula {T : Sig} (gs : List PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Gate) (n : Nat)
    (hg : gs.length ≤ n) (hT : T ∈ gs.foldl step {t | RowSig t ∨ ColSig t})
    (necessary : ∀ B : Finset Sig, (∀ s ∈ B, RowSig s ∨ ColSig s) →
      (∀ p q, Preserves B p q → p ∈ T → q ∈ T) → n+1 ≤ B.card) :
    ∃ f : Formula, f.eval = T ∧ f.leafCount ≤ n+1 := by
  classical
  obtain ⟨B,hs,size,ord,cost⟩ := weighted_slice gs _ {T} (by simpa using hT)
  have need := necessary B hs (fun p q h => ord p q h T (by simp))
  simp at size
  have tight : B.card = ({T} : Finset Sig).card + gs.length := by simp;omega
  obtain ⟨f,hf,hcount⟩ := cost tight (fun _ => 1) (by
    intro s h
    rcases hs s h with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact ⟨.row a,rfl,le_rfl⟩
    · exact ⟨.col a,rfl,le_rfl⟩) T (by simp)
  simp at hcount
  exact ⟨f,hf,by omega⟩

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

def axisCell (row : Bool) (i z : Fin 5) : Cell := if row then (i,z) else (z,i)

noncomputable def Formula.signals (row : Bool) : Formula → Finset Axis
  | .row a => if row then {a} else ∅
  | .col a => if row then ∅ else {a}
  | .join _ l r => by classical exact l.signals row ∪ r.signals row

def Formula.axisCount (row : Bool) (f : Formula) : Nat := if row then f.rowCount else f.colCount

lemma Formula.signals_card (row : Bool) (f : Formula) : (f.signals row).card ≤ f.axisCount row := by
  classical
  induction f with
  | row a => cases row <;> simp [signals,axisCount,rowCount,colCount]
  | col a => cases row <;> simp [signals,axisCount,rowCount,colCount]
  | join op l r il ir =>
    have h := Finset.card_union_le (l.signals row) (r.signals row)
    have sum : (join op l r).axisCount row = l.axisCount row + r.axisCount row := by
      cases row <;> rfl
    change (l.signals row ∪ r.signals row).card ≤ _
    omega

lemma Formula.axis_mono (row : Bool) (f : Formula) {i j z : Fin 5}
    (h : ∀ a ∈ f.signals row, i ∈ a → j ∈ a) :
    axisCell row i z ∈ f.eval → axisCell row j z ∈ f.eval := by
  classical
  induction f with
  | row a =>
    cases row <;> simp_all [axisCell,signals,eval]
  | col a =>
    cases row <;> simp_all [axisCell,signals,eval]
  | join op l r il ir =>
    have hl := il (fun a ha => h a (Finset.mem_union_left _ ha))
    have hr := ir (fun a ha => h a (Finset.mem_union_right _ ha))
    cases op
    · exact Or.imp hl hr
    · exact fun hh => ⟨hl hh.1,hr hh.2⟩

def PartialLE (row : Bool) (T M : Sig) (i j : Fin 5) : Prop :=
  ∀ z, axisCell row i z ∈ T → axisCell row i z ∉ M → axisCell row j z ∈ T

def NoAxisCode (R : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ S : Finset Axis, S.card ≤ 3 → ∃ i j, ¬ R i j ∧ ∀ a ∈ S, i ∈ a → j ∈ a

lemma noAxis_shape {R : Fin 5 → Fin 5 → Prop} (h : ¬ PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape R) : NoAxisCode R := by
  classical
  intro S low
  exact PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.forbiddenRestrictions S low (fun i a => i ∈ a) R h

lemma noAxis_width {R : Fin 5 → Fin 5 → Prop} (v : Fin 4 → Fin 5)
    (h : ∀ i j, i ≠ j → ¬ R (v i) (v j)) : NoAxisCode R := by
  classical
  intro S low
  obtain ⟨i,j,ne,cmp⟩ := PEqualNP.Outside.L_meta_61545_aux.SideFiveCube.comparableRestrictions S low (fun i a => v i ∈ a)
  exact ⟨v i,v j,h i j ne,cmp⟩

theorem needs_four (row : Bool) {T M : Sig} (f : Formula) (sub : f.eval ⊆ T)
    (forced : ∀ p ∈ T, p ∉ M → p ∈ f.eval) (bad : NoAxisCode (PartialLE row T M)) :
    4 ≤ f.axisCount row := by
  by_contra! low
  obtain ⟨i,j,hij,cmp⟩ := bad (f.signals row) (by have := f.signals_card row;omega)
  apply hij
  intro z hz hM
  exact sub (f.axis_mono row cmp (forced _ hz hM))

theorem four_of_eval (row : Bool) {T : Sig} (f : Formula) (eq : f.eval = T)
    (bad : NoAxisCode (PartialLE row T ∅)) : 4 ≤ f.axisCount row :=
  needs_four row f (by rw [eq]) (fun _ hh _ => eq ▸ hh) bad

def ResidualBlocked (T : Sig) : Prop :=
  ∀ (A B : Axis) (f : Formula), (A ×ˢ B) ∪ f.eval = T → f.rowCount ≤ 3 → f.colCount ≤ 3 → False

theorem residual_of_cover {T : Sig}
    (cover : ∀ A B : Axis, A ×ˢ B ⊆ T →
      ∃ (M : Sig) (row : Bool), A ×ˢ B ⊆ M ∧ NoAxisCode (PartialLE row T M)) :
    ResidualBlocked T := by
  intro A B f he hr hc
  have sub : f.eval ⊆ T := he ▸ Set.subset_union_right
  have rect : A ×ˢ B ⊆ T := he ▸ Set.subset_union_left
  obtain ⟨M,row,hm,bad⟩ := cover A B rect
  have h := needs_four row f sub (by
    intro p ht hn
    rw [← he] at ht
    exact ht.resolve_left (fun hh => hn (hm hh))) bad
  cases row <;> simp [Formula.axisCount] at h <;> omega

def setBits (n : Fin 32) : Axis := {i | n.val.testBit i.val = true}

lemma bits_of_axis (A : Axis) : ∃ n : Fin 32, A = setBits n := by
  classical
  have enum : ∀ f : Fin 5 → Bool, ∃ n : Fin 32, ∀ i : Fin 5, f i = n.val.testBit i.val := by
    decide
  obtain ⟨n,h⟩ := enum (fun i => decide (i ∈ A))
  exact ⟨n,Set.ext fun i => by simpa [setBits,← h i]⟩

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

abbrev Rectangle := Axis × Axis

def box (r : Rectangle) : Sig := {p | p.1 ∈ r.1 ∧ p.2 ∈ r.2}
def coveredBy (rs : List Rectangle) : Sig := {p | ∃ r ∈ rs, p ∈ box r}

def NoFullLine (T : Sig) : Prop :=
  (∀ i, ∃ j, (i, j) ∉ T) ∧ (∀ j, ∃ i, (i, j) ∉ T)

private inductive Shape
  | leaf (column : Bool)
  | join (meet : Bool) (left right : Shape)
  deriving DecidableEq

private def Shape.count : Shape → Nat
  | .leaf _ => 1
  | .join _ l r => l.count + r.count

private theorem Shape.positive (s : Shape) : 0 < s.count := by
  induction s with
  | leaf => simp [count]
  | join op l r hl hr =>
    simp only [count]
    omega

private def singles : List Shape := [.leaf false, .leaf true]

private def combine (l r : List Shape) : List Shape :=
  l.flatMap fun a => r.flatMap fun b => [.join false a b, .join true a b]

private theorem mem_combine {a b : Shape} (meet : Bool) {l r : List Shape}
    (ha : a ∈ l) (hb : b ∈ r) : Shape.join meet a b ∈ combine l r := by
  unfold combine
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, ?_⟩⟩
  cases meet <;> simp

private def doubles : List Shape := combine singles singles
private def triples : List Shape := combine singles doubles ++ combine doubles singles
private def quadruples : List Shape :=
  combine singles triples ++ combine doubles doubles ++ combine triples singles

private def enum : Nat → List Shape
  | 1 => singles
  | 2 => doubles
  | 3 => triples
  | 4 => quadruples
  | _ => []

private theorem Shape.in_enum (s : Shape) (h : s.count ≤ 4) : s ∈ enum s.count := by
  induction s with
  | leaf c => cases c <;> simp [count, enum, singles]
  | join op l r ihl ihr =>
    have lp := l.positive
    have rp := r.positive
    change l.count + r.count ≤ 4 at h
    have hcases : (l.count = 1 ∧ r.count = 1) ∨
        (l.count = 1 ∧ r.count = 2) ∨ (l.count = 2 ∧ r.count = 1) ∨
        (l.count = 1 ∧ r.count = 3) ∨ (l.count = 2 ∧ r.count = 2) ∨
        (l.count = 3 ∧ r.count = 1) := by omega
    have hmem := mem_combine op (ihl (by omega)) (ihr (by omega))
    rcases hcases with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ |
        ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
    all_goals simp only [count, hl, hr] at hmem ⊢
    · exact hmem
    · exact List.mem_append_left _ hmem
    · exact List.mem_append_right _ hmem
    · exact List.mem_append_left _ (List.mem_append_left _ hmem)
    · exact List.mem_append_left _ (List.mem_append_right _ hmem)
    · exact List.mem_append_right _ hmem

private abbrev Address := List Bool
private abbrev Term := List Address × List Address

private def shift (b : Bool) (m : Term) : Term :=
  (m.1.map (b :: ·), m.2.map (b :: ·))

private def meetTerm (a b : Term) : Term := (a.1 ++ b.1, a.2 ++ b.2)

private def Shape.terms : Shape → List Term
  | .leaf false => [([[]], [])]
  | .leaf true => [([], [[]])]
  | .join op a b =>
    let l := a.terms.map (shift false)
    let r := b.terms.map (shift true)
    if op then l.flatMap (fun x => r.map (meetTerm x)) else l ++ r

private def Formula.shape : Formula → Shape
  | .row _ => .leaf false
  | .col _ => .leaf true
  | .join op l r => .join op l.shape r.shape

private theorem Formula.shape_count (f : Formula) : f.shape.count = f.leafCount := by
  induction f with
  | row | col => rfl
  | join op l r hl hr => simp only [shape, Shape.count, leafCount, hl, hr]

private def Formula.input : Formula → Address → Axis
  | .row a, _ | .col a, _ => a
  | .join _ l _, false :: bs => l.input bs
  | .join _ _ r, true :: bs => r.input bs
  | .join _ _ _, [] => Set.univ

private def passes (env : Address → Axis) (a : List Address) (x : Fin 5) : Prop :=
  ∀ b ∈ a, x ∈ env b

private def termValue (env : Address → Axis) (m : Term) : Sig :=
  {p | passes env m.1 p.1 ∧ passes env m.2 p.2}

private theorem shift_sound (op : Bool) (l r : Formula) (b : Bool) (m : Term) (p : Cell) :
    p ∈ termValue (Formula.join op l r).input (shift b m) ↔
      p ∈ termValue (if b then r.input else l.input) m := by
  cases b <;> simp [termValue, passes, shift, Formula.input]

private theorem meet_sound (env : Address → Axis) (a b : Term) (p : Cell) :
    p ∈ termValue env (meetTerm a b) ↔ p ∈ termValue env a ∧ p ∈ termValue env b := by
  simp only [termValue, Set.mem_ofPred_eq, meetTerm, passes, List.mem_append]
  constructor
  · rintro ⟨hr, hc⟩
    exact ⟨⟨fun _ h => hr _ (Or.inl h), fun _ h => hc _ (Or.inl h)⟩,
      ⟨fun _ h => hr _ (Or.inr h), fun _ h => hc _ (Or.inr h)⟩⟩
  · rintro ⟨⟨ar, ac⟩, br, bc⟩
    exact ⟨fun x h => h.elim (ar x) (br x), fun x h => h.elim (ac x) (bc x)⟩

private theorem Formula.dnf (f : Formula) (p : Cell) :
    p ∈ f.eval ↔ ∃ m ∈ f.shape.terms, p ∈ termValue f.input m := by
  induction f with
  | row a => simp [eval, shape, Shape.terms, termValue, passes, input]
  | col a => simp [eval, shape, Shape.terms, termValue, passes, input]
  | join op l r hl hr =>
    have hleft : (∃ m ∈ l.shape.terms.map (shift false),
        p ∈ termValue (join op l r).input m) ↔ p ∈ l.eval := by
      rw [hl]
      constructor
      · rintro ⟨m, hm, hv⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        exact ⟨k, hk, (shift_sound op l r false k p).mp hv⟩
      · rintro ⟨k, hk, hv⟩
        exact ⟨shift false k, List.mem_map.mpr ⟨k, hk, rfl⟩, (shift_sound op l r false k p).mpr hv⟩
    have hright : (∃ m ∈ r.shape.terms.map (shift true),
        p ∈ termValue (join op l r).input m) ↔ p ∈ r.eval := by
      rw [hr]
      constructor
      · rintro ⟨m, hm, hv⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        exact ⟨k, hk, (shift_sound op l r true k p).mp hv⟩
      · rintro ⟨k, hk, hv⟩
        exact ⟨shift true k, List.mem_map.mpr ⟨k, hk, rfl⟩, (shift_sound op l r true k p).mpr hv⟩
    cases op
    · simp only [eval, Bool.false_eq_true, shape, Shape.terms]
      constructor
      · rintro (hel | her)
        · obtain ⟨m, hm, hv⟩ := hleft.mpr hel
          exact ⟨m, List.mem_append_left _ hm, hv⟩
        · obtain ⟨m, hm, hv⟩ := hright.mpr her
          exact ⟨m, List.mem_append_right _ hm, hv⟩
      · rintro ⟨m, hm, hv⟩
        exact (List.mem_append.mp hm).elim (fun h => Or.inl (hleft.mp ⟨m, h, hv⟩))
          (fun h => Or.inr (hright.mp ⟨m, h, hv⟩))
    · simp only [eval, shape, Shape.terms]
      constructor
      · rintro ⟨hel, her⟩
        obtain ⟨a, ha, va⟩ := hleft.mpr hel
        obtain ⟨b, hb, vb⟩ := hright.mpr her
        exact ⟨meetTerm a b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
          (meet_sound _ _ _ _).mpr ⟨va, vb⟩⟩
      · rintro ⟨m, hm, hv⟩
        obtain ⟨a, ha, ha'⟩ := List.mem_flatMap.mp hm
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨va, vb⟩ := (meet_sound _ _ _ _).mp hv
        exact ⟨hleft.mp ⟨a, ha, va⟩, hright.mp ⟨b, hb, vb⟩⟩

private def mixed (m : Term) : Bool := !m.1.isEmpty && !m.2.isEmpty

private def proj (other : Bool) (m : Term) : List Address :=
  if other then m.2 else m.1

private def coord (other : Bool) (p : Cell) : Fin 5 :=
  if other then p.2 else p.1

private def orient (other : Bool) (a b : Axis) : Rectangle :=
  if other then (b, a) else (a, b)

private theorem box_orient (other : Bool) (a b : Axis) (p : Cell) :
    p ∈ box (orient other a b) ↔ coord other p ∈ a ∧ coord (!other) p ∈ b := by
  cases other <;> simp [box, orient, coord, and_comm]

private theorem term_proj (other : Bool) (env : Address → Axis) (m : Term) (p : Cell) :
    p ∈ termValue env m ↔
      passes env (proj other m) (coord other p) ∧ passes env (proj (!other) m) (coord (!other) p) := by
  cases other <;> simp [termValue, proj, coord, and_comm]

private def patterns (s : Shape) (other : Bool) : List (List Address) :=
  ((s.terms.filter mixed).map (proj other)).dedup

private def grouped (f : Formula) (other : Bool) : List Rectangle :=
  (patterns f.shape other).map fun a =>
    orient other {i | passes f.input a i}
      {j | ∃ t ∈ f.shape.terms.filter mixed,
        proj other t = a ∧ passes f.input (proj (!other) t) j}

def MixedAt (T : Sig) (p : Cell) : Prop :=
  (∃ j, (p.1, j) ∉ T) ∧ (∃ i, (i, p.2) ∉ T)

private theorem grouped_subset (f : Formula) (other : Bool) :
    coveredBy (grouped f other) ⊆ f.eval := by
  rintro p ⟨s, hs, hp⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hx, t, ht, eq, hy⟩ := (box_orient ..).mp hp
  apply (f.dnf p).mpr
  exact ⟨t, (List.mem_filter.mp ht).1, (term_proj ..).mpr ⟨eq.symm ▸ hx, hy⟩⟩

private theorem grouped_at (f : Formula) (other : Bool) {T : Sig} (inside : f.eval ⊆ T)
    {p : Cell} (hp : p ∈ f.eval) (mixedAt : MixedAt T p) :
    p ∈ coveredBy (grouped f other) := by
  obtain ⟨t, ht, hv⟩ := (f.dnf p).mp hp
  have mix : mixed t = true := by
    obtain ⟨hx, hy⟩ := hv
    have row : t.1 ≠ [] := by
      intro empty
      obtain ⟨i, hi⟩ := mixedAt.2
      apply hi
      apply inside
      apply (f.dnf (i, p.2)).mpr
      exact ⟨t, ht, ⟨by simp [passes, empty], hy⟩⟩
    have col : t.2 ≠ [] := by
      intro empty
      obtain ⟨j, hj⟩ := mixedAt.1
      apply hj
      apply inside
      apply (f.dnf (p.1, j)).mpr
      exact ⟨t, ht, ⟨hx, by simp [passes, empty]⟩⟩
    simpa [mixed] using And.intro row col
  have ht' := List.mem_filter.mpr ⟨ht, mix⟩
  have ha : proj other t ∈ patterns f.shape other :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨t, ht', rfl⟩)
  let rect := orient other {i | passes f.input (proj other t) i}
    {j | ∃ m ∈ f.shape.terms.filter mixed,
      proj other m = proj other t ∧ passes f.input (proj (!other) m) j}
  refine ⟨rect, List.mem_map.mpr ⟨_, ha, rfl⟩, (box_orient ..).mpr ?_⟩
  obtain ⟨hx, hy⟩ := (term_proj ..).mp hv
  exact ⟨hx, t, ht', rfl, hy⟩

private theorem grouped_cover (f : Formula) (other : Bool) (T : Sig)
    (inside : f.eval ⊆ T) (noFull : NoFullLine T) :
    coveredBy (grouped f other) = f.eval :=
  Set.Subset.antisymm (grouped_subset f other)
    (fun p hp => grouped_at f other inside hp ⟨noFull.1 p.1, noFull.2 p.2⟩)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem shape_cover_bound : ∀ n : Fin 5, ∀ s ∈ enum n.val,
    (patterns s false).length ≤ n.val / 2 ∨ (patterns s true).length ≤ n.val / 2 := by
  decide +kernel

private theorem formula_cover_bound (f : Formula) (bound : f.leafCount ≤ 4) :
    ∃ other : Bool, (grouped f other).length ≤ f.leafCount / 2 := by
  have h : f.shape.count < 5 := by rw [f.shape_count]; omega
  have found := shape_cover_bound ⟨_, h⟩ f.shape (f.shape.in_enum (by omega))
  rw [Fin.val_mk, f.shape_count] at found
  rcases found with hr | hc
  · exact ⟨false, by simpa [grouped] using hr⟩
  · exact ⟨true, by simpa [grouped] using hc⟩

theorem Formula.small_cover_on (f : Formula) (h : f.leafCount ≤ 4) {T : Sig}
    (inside : f.eval ⊆ T) :
    ∃ rs : List Rectangle, rs.length ≤ f.leafCount / 2 ∧ coveredBy rs ⊆ f.eval ∧
      ∀ p ∈ f.eval, MixedAt T p → p ∈ coveredBy rs := by
  obtain ⟨other, bound⟩ := formula_cover_bound f h
  exact ⟨grouped f other, bound, grouped_subset f other,
    fun p hp atPoint => grouped_at f other inside hp atPoint⟩

theorem Formula.small_cover (f : Formula) (h : f.leafCount ≤ 4) {T : Sig}
    (inside : f.eval ⊆ T) (noFull : NoFullLine T) :
    ∃ rs : List Rectangle, rs.length ≤ f.leafCount / 2 ∧ coveredBy rs = f.eval := by
  obtain ⟨other, bound⟩ := formula_cover_bound f h
  exact ⟨grouped f other, bound, grouped_cover f other T inside noFull⟩

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

def FoolingFive (T : Sig) (p : Fin 5 → Cell) : Prop :=
  (∀ i, p i ∈ T) ∧
  (∀ i j, i ≠ j → ((p i).1, (p j).2) ∉ T ∨ ((p j).1, (p i).2) ∉ T)

private theorem cover_length {T : Sig} {p : Fin 5 → Cell} (fooling : FoolingFive T p)
    (rs : List Rectangle) (cover : coveredBy rs = T) : 5 ≤ rs.length := by
  classical
  have choice : ∀ i, ∃ j : Fin rs.length, p i ∈ box (rs.get j) := by
    intro i
    obtain ⟨r, hr, hp⟩ : p i ∈ coveredBy rs := cover.symm ▸ fooling.1 i
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j, hj.symm ▸ hp⟩
  choose index hin using choice
  have injective : Function.Injective index := by
    intro i j same
    by_contra different
    have hi := hin i
    have hj : p j ∈ box (rs.get (index i)) := same.symm ▸ hin j
    have rmem : rs.get (index i) ∈ rs := List.mem_iff_get.mpr ⟨index i, rfl⟩
    have cross₁ : ((p i).1, (p j).2) ∈ coveredBy rs :=
      ⟨_, rmem, ⟨hi.1, hj.2⟩⟩
    have cross₂ : ((p j).1, (p i).2) ∈ coveredBy rs :=
      ⟨_, rmem, ⟨hj.1, hi.2⟩⟩
    rcases fooling.2 i j different with bad | bad
    · exact bad (cover ▸ cross₁)
    · exact bad (cover ▸ cross₂)
  simpa using Fintype.card_le_of_injective index injective

private theorem coveredBy_append (l r : List Rectangle) :
    coveredBy (l ++ r) = coveredBy l ∪ coveredBy r := by
  ext p
  simp only [coveredBy, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨rect, hr, hp⟩
    exact hr.elim (fun h => Or.inl ⟨rect, h, hp⟩) (fun h => Or.inr ⟨rect, h, hp⟩)
  · rintro (⟨rect, hr, hp⟩ | ⟨rect, hr, hp⟩)
    · exact ⟨rect, Or.inl hr, hp⟩
    · exact ⟨rect, Or.inr hr, hp⟩

private theorem Formula.preserves_first_coord (f : Formula) (onlyRows : f.colCount = 0)
    {p q : Cell} (eq : p.1 = q.1) : p ∈ f.eval ↔ q ∈ f.eval := by
  induction f with
  | row A => simp only [eval, Set.mem_ofPred_eq, eq]
  | col A => simp [colCount] at onlyRows
  | join op l r hl hr =>
    have lst : l.colCount = 0 := by simp only [colCount] at onlyRows; omega
    have rst : r.colCount = 0 := by simp only [colCount] at onlyRows; omega
    cases op <;> simp [eval, hl lst, hr rst]

private theorem Formula.preserves_second_coord (f : Formula) (onlyCols : f.rowCount = 0)
    {p q : Cell} (eq : p.2 = q.2) : p ∈ f.eval ↔ q ∈ f.eval := by
  induction f with
  | row A => simp [rowCount] at onlyCols
  | col A => simp only [eval, Set.mem_ofPred_eq, eq]
  | join op l r hl hr =>
    have lst : l.rowCount = 0 := by simp only [rowCount] at onlyCols; omega
    have rst : r.rowCount = 0 := by simp only [rowCount] at onlyCols; omega
    cases op <;> simp [eval, hl lst, hr rst]

private theorem Formula.uses_both (f : Formula) {T : Sig} (inside : f.eval ⊆ T)
    (noFull : NoFullLine T) (active : ∃ p, p ∈ f.eval) :
    0 < f.rowCount ∧ 0 < f.colCount := by
  obtain ⟨p, hp⟩ := active
  constructor
  · by_contra! bound
    obtain ⟨i, hi⟩ := noFull.2 p.2
    exact hi (inside ((f.preserves_second_coord (by omega) (p := p) (q := (i, p.2)) rfl).mp hp))
  · by_contra! bound
    obtain ⟨j, hj⟩ := noFull.1 p.1
    exact hj (inside ((f.preserves_first_coord (by omega) (p := p) (q := (p.1, j)) rfl).mp hp))

private def Formula.dual : Formula → Formula
  | .row A => .row Aᶜ
  | .col A => .col Aᶜ
  | .join op l r => .join (!op) l.dual r.dual

private theorem Formula.dual_eval (f : Formula) : f.dual.eval = f.evalᶜ := by
  induction f with
  | row A => rfl
  | col A => rfl
  | join op l r hl hr =>
    cases op <;> simp [dual, eval, hl, hr]

private theorem Formula.dual_rows (f : Formula) : f.dual.rowCount = f.rowCount := by
  induction f with
  | row | col => rfl
  | join op l r hl hr => simp only [dual, rowCount, hl, hr]

private theorem Formula.dual_cols (f : Formula) : f.dual.colCount = f.colCount := by
  induction f with
  | row | col => rfl
  | join op l r hl hr => simp only [dual, colCount, hl, hr]

private theorem Formula.dual_leaves (f : Formula) : f.dual.leafCount = f.leafCount := by
  simp only [leaf_eq_sum, dual_rows, dual_cols]

private theorem impossible_union {T : Sig} {p : Fin 5 → Cell}
    (fooling : FoolingFive T p) (noFull : NoFullLine T) (blocked : ResidualBlocked T)
    (necessary : ∀ f : Formula, f.eval = T → 4 ≤ f.rowCount ∧ 4 ≤ f.colCount)
    (l r : Formula) (h : l.leafCount + r.leafCount ≤ 8) (e : l.eval ∪ r.eval = T) : False := by
  have lsub : l.eval ⊆ T := e ▸ Set.subset_union_left
  have rsub : r.eval ⊆ T := e ▸ Set.subset_union_right
  by_cases balanced : l.leafCount ≤ 4 ∧ r.leafCount ≤ 4
  · obtain ⟨ls, hl, el⟩ := l.small_cover balanced.1 lsub noFull
    obtain ⟨rs, hr, er⟩ := r.small_cover balanced.2 rsub noFull
    have cover : coveredBy (ls ++ rs) = T := by rw [coveredBy_append, el, er, e]
    have lower := cover_length fooling _ cover
    rw [List.length_append] at lower
    omega
  have small_case (a b : Formula) (ha : a.leafCount ≤ 3) (hb : a.leafCount + b.leafCount ≤ 8)
      (e' : a.eval ∪ b.eval = T) : False := by
    have asub : a.eval ⊆ T := e' ▸ Set.subset_union_left
    have aactive : ∃ p, p ∈ a.eval := by
      by_contra! empty
      have ha0 : a.eval = ∅ := by ext p; simpa using empty p
      have eb : b.eval = T := by simpa [ha0] using e'
      have axis := necessary b eb
      have ne := a.leaf_pos
      have total := b.leaf_eq_sum
      omega
    obtain ⟨ar, ac⟩ := a.uses_both asub noFull aactive
    obtain ⟨rs, hlen, hcover⟩ := a.small_cover (by omega) asub noFull
    have ex : ∃ R : Rectangle, a.eval = box R := by
      cases rs with
      | nil =>
        obtain ⟨cell, mem⟩ := aactive
        rw [← hcover] at mem
        simp [coveredBy] at mem
      | cons rect tail =>
        have hnil : tail = [] := by
          rw [← List.length_eq_zero_iff]
          simp only [List.length_cons] at hlen
          omega
        subst tail
        refine ⟨rect, ?_⟩
        rw [← hcover]
        ext q
        simp [coveredBy]
    obtain ⟨⟨A, B⟩, hAB⟩ := ex
    have hu : (Formula.join false a b).eval = T := e'
    obtain ⟨hrows, hcols⟩ := necessary _ hu
    simp only [Formula.rowCount, Formula.colCount] at hrows hcols
    have asum := a.leaf_eq_sum
    have bsum := b.leaf_eq_sum
    apply blocked A B b _ (by omega) (by omega)
    rw [← e', hAB]
    rfl
  by_cases left : l.leafCount ≤ 3
  · exact small_case l r left h e
  · exact small_case r l (by omega) (by omega) (by rwa [Set.union_comm])

theorem no_small_formula {T : Sig} {p q : Fin 5 → Cell}
    (positive : FoolingFive T p) (negative : FoolingFive Tᶜ q)
    (noFull : NoFullLine T) (noEmpty : NoFullLine Tᶜ)
    (blocked : ResidualBlocked T) (dualBlocked : ResidualBlocked Tᶜ)
    (necessary : ∀ f : Formula, f.eval = T → 4 ≤ f.rowCount ∧ 4 ≤ f.colCount)
    (f : Formula) (e : f.eval = T) (h : f.leafCount ≤ 8) : False := by
  have dualNecessary (g : Formula) (eq : g.eval = Tᶜ) :
      4 ≤ g.rowCount ∧ 4 ≤ g.colCount := by
    have hg : g.dual.eval = T := by rw [Formula.dual_eval, eq, compl_compl]
    simpa only [Formula.dual_rows, Formula.dual_cols] using necessary g.dual hg
  cases f with
  | row A =>
    have hc := (necessary (Formula.row A) e).2
    simp [Formula.colCount] at hc
  | col A =>
    have hc := (necessary (Formula.col A) e).1
    simp [Formula.rowCount] at hc
  | join op l r =>
    cases op
    · exact impossible_union positive noFull blocked necessary l r h e
    · have hd : l.dual.eval ∪ r.dual.eval = Tᶜ := by
        rw [Formula.dual_eval, Formula.dual_eval, ← Set.compl_inter, ← e]
        rfl
      exact impossible_union negative noEmpty dualBlocked dualNecessary l.dual r.dual
        (by simpa only [Formula.dual_leaves, Formula.leafCount] using h) hd

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

def BetweenLE (row : Bool) (P U : Sig) (i j : Fin 5) : Prop :=
  ∀ z, axisCell row i z ∈ P → axisCell row j z ∈ U

def NoTwoAxisCode (R : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ S : Finset Axis, S.card ≤ 2 → ∃ i j, ¬R i j ∧ ∀ a ∈ S, i ∈ a → j ∈ a

theorem no_two_by_cuts {R : Fin 5 → Fin 5 → Prop}
    (certificate : ∀ a b : Fin 32, ∃ i j : Fin 5, ¬R i j ∧
      (a.val.testBit i.val = true → a.val.testBit j.val = true) ∧
      (b.val.testBit i.val = true → b.val.testBit j.val = true)) : NoTwoAxisCode R := by
  classical
  intro S hS
  have cover : ∃ a b : Axis, S ⊆ {a, b} := by
    by_cases h : S.card = 2
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h
      exact ⟨a, b, Finset.Subset.refl _⟩
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
      exact ⟨a, a, fun s hs => Finset.mem_insert_of_mem (ha hs)⟩
  obtain ⟨A, B, hcover⟩ := cover
  obtain ⟨a, rfl⟩ := bits_of_axis A
  obtain ⟨b, rfl⟩ := bits_of_axis B
  obtain ⟨i, j, forbidden, ha, hb⟩ := certificate a b
  refine ⟨i, j, forbidden, ?_⟩
  intro s hs
  rcases Finset.mem_insert.mp (hcover hs) with h | h
  · simpa only [h, setBits, Set.mem_ofPred_eq] using ha
  · have h' := Finset.mem_singleton.mp h
    simpa only [h', setBits, Set.mem_ofPred_eq] using hb

theorem needs_three_between (row : Bool) {P U : Sig} (f : Formula)
    (forced : P ⊆ f.eval) (sub : f.eval ⊆ U) (bad : NoTwoAxisCode (BetweenLE row P U)) :
    3 ≤ f.axisCount row := by
  by_contra! low
  have signals := f.signals_card row
  obtain ⟨i, j, sep, cmp⟩ := bad (f.signals row) (by omega)
  exact sep fun z hz => sub (f.axis_mono row cmp (forced hz))

def RelaxAxis (row : Bool) (P U : Sig) : Sig :=
  U ∪ {p | ¬∃ z, axisCell row (if row then p.1 else p.2) z ∈ P}

def PartialFour (P U : Sig) (p : Fin 4 → Cell) : Prop :=
  (∀ i, p i ∈ P ∧ MixedAt U (p i)) ∧
  (∀ i j, i ≠ j → ((p i).1, (p j).2) ∉ U ∨ ((p j).1, (p i).2) ∉ U)

private theorem four_cover_length {P U : Sig} {p : Fin 4 → Cell} (fool : PartialFour P U p)
    (rs : List Rectangle) (cover : ∀ i, p i ∈ coveredBy rs) (sub : coveredBy rs ⊆ U) :
    4 ≤ rs.length := by
  classical
  have pick : ∀ i, ∃ j : Fin rs.length, p i ∈ box (rs.get j) := by
    intro i
    obtain ⟨r, hr, hp⟩ := cover i
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j, hj.symm ▸ hp⟩
  choose index hin using pick
  have inj : Function.Injective index := by
    intro i j same
    by_contra ne
    have hi := hin i
    have hj : p j ∈ box (rs.get (index i)) := same.symm ▸ hin j
    have hmem : rs.get (index i) ∈ rs := List.mem_iff_get.mpr ⟨index i, rfl⟩
    rcases fool.2 i j ne with bad | bad
    · exact bad (sub ⟨_, hmem, ⟨hi.1, hj.2⟩⟩)
    · exact bad (sub ⟨_, hmem, ⟨hj.1, hi.2⟩⟩)
  simpa using Fintype.card_le_of_injective index inj

private theorem partial_balanced_union {P U : Sig} {p : Fin 4 → Cell}
    (fool : PartialFour P U p) (l r : Formula)
    (inside : l.eval ∪ r.eval ⊆ U) (forced : P ⊆ l.eval ∪ r.eval)
    (hl : l.leafCount ≤ 4) (hr : r.leafCount ≤ 4) (budget : l.leafCount + r.leafCount ≤ 6) :
    False := by
  have sl : l.eval ⊆ U := Set.subset_union_left.trans inside
  have sr : r.eval ⊆ U := Set.subset_union_right.trans inside
  obtain ⟨ls, lc, lsub, lcover⟩ := l.small_cover_on hl sl
  obtain ⟨rs, rc, rsub, rcover⟩ := r.small_cover_on hr sr
  have cover : ∀ i, p i ∈ coveredBy (ls ++ rs) := by
    intro i
    obtain ⟨hp, mix⟩ := fool.1 i
    rw [coveredBy_append]
    rcases forced hp with h | h
    · exact Or.inl (lcover _ h mix)
    · exact Or.inr (rcover _ h mix)
  have sub : coveredBy (ls ++ rs) ⊆ U := by
    rw [coveredBy_append]
    exact Set.union_subset (lsub.trans sl) (rsub.trans sr)
  have count := four_cover_length fool _ cover sub
  rw [List.length_append] at count
  omega

private theorem partial_small_union {P U : Sig}
    (rows : NoTwoAxisCode (BetweenLE true P U)) (cols : NoTwoAxisCode (BetweenLE false P U))
    (noFull : NoFullLine U) (a b : Formula) (ha : a.leafCount = 1)
    (budget : a.leafCount + b.leafCount ≤ 6)
    (inside : a.eval ∪ b.eval ⊆ U) (forced : P ⊆ a.eval ∪ b.eval) : False := by
  have empty : a.eval = ∅ := by
    ext p
    constructor
    · intro h
      obtain ⟨ar, ac⟩ := a.uses_both (Set.subset_union_left.trans inside) noFull ⟨p, h⟩
      have sum := a.leaf_eq_sum
      omega
    · simp
  rw [empty, Set.empty_union] at inside forced
  have hr := needs_three_between true b forced inside rows
  have hc := needs_three_between false b forced inside cols
  change 3 ≤ b.rowCount at hr
  change 3 ≤ b.colCount at hc
  have sum := b.leaf_eq_sum
  omega

private theorem partial_small_inter {P U : Sig}
    (rows : NoTwoAxisCode (BetweenLE true P U)) (cols : NoTwoAxisCode (BetweenLE false P U))
    (cropRows : NoTwoAxisCode (BetweenLE true P (RelaxAxis true P U)))
    (cropCols : NoTwoAxisCode (BetweenLE false P (RelaxAxis false P U)))
    (a b : Formula) (ha : a.leafCount = 1) (budget : a.leafCount + b.leafCount ≤ 6)
    (inside : a.eval ∩ b.eval ⊆ U) (forced : P ⊆ a.eval ∩ b.eval) : False := by
  have fullRows := needs_three_between true (Formula.join true a b) forced inside rows
  have fullCols := needs_three_between false (Formula.join true a b) forced inside cols
  have fb : P ⊆ b.eval := fun _ hp => (forced hp).2
  have sum := b.leaf_eq_sum
  cases a with
  | row A =>
    have crop : b.eval ⊆ RelaxAxis true P U := by
      intro p hp
      by_cases active : ∃ z, (p.1, z) ∈ P
      · obtain ⟨z, hz⟩ := active
        exact Or.inl (inside ⟨(forced hz).1, hp⟩)
      · exact Or.inr active
    have br := needs_three_between true b fb crop cropRows
    change 3 ≤ b.rowCount at br
    change 3 ≤ 0 + b.colCount at fullCols
    change 1 + b.leafCount ≤ 6 at budget
    omega
  | col A =>
    have crop : b.eval ⊆ RelaxAxis false P U := by
      intro p hp
      by_cases active : ∃ z, (z, p.2) ∈ P
      · obtain ⟨z, hz⟩ := active
        exact Or.inl (inside ⟨(forced hz).1, hp⟩)
      · exact Or.inr active
    have bc := needs_three_between false b fb crop cropCols
    change 3 ≤ b.colCount at bc
    change 3 ≤ 0 + b.rowCount at fullRows
    change 1 + b.leafCount ≤ 6 at budget
    omega
  | join op l r =>
    have hl := l.leaf_pos
    have hr := r.leaf_pos
    change l.leafCount + r.leafCount = 1 at ha
    omega

theorem no_six_partial {P U : Sig} {p q : Fin 4 → Cell}
    (positive : PartialFour P U p) (negative : PartialFour Uᶜ Pᶜ q)
    (noFull : NoFullLine U)
    (rows : NoTwoAxisCode (BetweenLE true P U)) (cols : NoTwoAxisCode (BetweenLE false P U))
    (cropRows : NoTwoAxisCode (BetweenLE true P (RelaxAxis true P U)))
    (cropCols : NoTwoAxisCode (BetweenLE false P (RelaxAxis false P U)))
    (f : Formula) (forced : P ⊆ f.eval) (inside : f.eval ⊆ U)
    (budget : f.leafCount ≤ 6) : False := by
  cases f with
  | row A =>
    have h := needs_three_between false (Formula.row A) forced inside cols
    change 3 ≤ 0 at h
    omega
  | col A =>
    have h := needs_three_between true (Formula.col A) forced inside rows
    change 3 ≤ 0 at h
    omega
  | join op l r =>
    change l.leafCount + r.leafCount ≤ 6 at budget
    have lp := l.leaf_pos
    have rp := r.leaf_pos
    by_cases balanced : l.leafCount ≤ 4 ∧ r.leafCount ≤ 4
    · cases op
      · exact partial_balanced_union positive l r inside forced balanced.1 balanced.2 budget
      · have eq : l.dual.eval ∪ r.dual.eval = (Formula.join true l r).evalᶜ := by
          rw [Formula.dual_eval, Formula.dual_eval, ← Set.compl_inter]
          rfl
        apply partial_balanced_union negative l.dual r.dual
        · rw [eq]
          exact Set.compl_subset_compl.mpr forced
        · rw [eq]
          exact Set.compl_subset_compl.mpr inside
        · simpa only [Formula.dual_leaves] using balanced.1
        · simpa only [Formula.dual_leaves] using balanced.2
        · simpa only [Formula.dual_leaves] using budget
    · have thin : l.leafCount = 1 ∨ r.leafCount = 1 := by omega
      cases op
      · change l.eval ∪ r.eval ⊆ U at inside
        change P ⊆ l.eval ∪ r.eval at forced
        rcases thin with hl | hr
        · exact partial_small_union rows cols noFull l r hl budget inside forced
        · apply partial_small_union rows cols noFull r l hr (by omega)
          · simpa only [Set.union_comm] using inside
          · simpa only [Set.union_comm] using forced
      · change l.eval ∩ r.eval ⊆ U at inside
        change P ⊆ l.eval ∩ r.eval at forced
        rcases thin with hl | hr
        · exact partial_small_inter rows cols cropRows cropCols l r hl budget inside forced
        · apply partial_small_inter rows cols cropRows cropCols r l hr (by omega)
          · simpa only [Set.inter_comm] using inside
          · simpa only [Set.inter_comm] using forced

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

def RemainderBlocked (T M : Sig) : Prop :=
  ∀ f : Formula, f.eval ⊆ T → T \ M ⊆ f.eval → f.rowCount ≤ 3 → f.colCount ≤ 3 → False

theorem axis_blocks_remainder (row : Bool) {T M : Sig}
    (bad : NoAxisCode (PartialLE row T M)) : RemainderBlocked T M := by
  intro f sub force hr hc
  have bound := needs_four row f sub (fun _ hp hn => force ⟨hp, hn⟩) bad
  cases row <;> simp [Formula.axisCount] at bound <;> omega

theorem samples_block_remainder {T M : Sig} {p q : Fin 4 → Cell}
    (positive : PartialFour (T \ M) T p) (negative : PartialFour Tᶜ (T \ M)ᶜ q)
    (noFull : NoFullLine T)
    (r : NoTwoAxisCode (BetweenLE true (T \ M) T))
    (c : NoTwoAxisCode (BetweenLE false (T \ M) T))
    (rr : NoTwoAxisCode (BetweenLE true (T \ M) (RelaxAxis true (T \ M) T)))
    (cc : NoTwoAxisCode (BetweenLE false (T \ M) (RelaxAxis false (T \ M) T))) :
    RemainderBlocked T M := by
  intro f sub force hr hc
  exact no_six_partial positive negative noFull r c rr cc f force sub (by rw [f.leaf_eq_sum]; omega)

theorem residual_of_local {T : Sig} (cover : ∀ A B : Axis, A ×ˢ B ⊆ T →
    ∃ M : Sig, A ×ˢ B ⊆ M ∧ RemainderBlocked T M) : ResidualBlocked T := by
  intro A B f whole hr hc
  have initial : A ×ˢ B ⊆ T := whole ▸ Set.subset_union_left
  have sub : f.eval ⊆ T := whole ▸ Set.subset_union_right
  obtain ⟨M, extend, blocked⟩ := cover A B initial
  apply blocked f sub _ hr hc
  intro p hp
  have h := hp.1
  rw [← whole] at h
  exact h.resolve_left (fun ha => hp.2 (extend ha))

end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

namespace PEqualNP.Outside.L_meta_61545_aux.MatrixSeven
namespace Cert61545
def tab (n : Nat) : Sig := {p | n.testBit (5*p.1.val+p.2.val) = true}
def rel (n : Nat) (i j : Fin 5) : Prop := n.testBit (5*i.val+j.val) = true
def fits (a b u v : Fin 32) : Prop := ∀ i j : Fin 5, a.val.testBit i.val = true → b.val.testBit j.val = true → u.val.testBit i.val = true ∧ v.val.testBit j.val = true
def inTable (a b : Fin 32) (t : Nat) : Prop := ∀ i j : Fin 5, a.val.testBit i.val = true → b.val.testBit j.val = true → t.testBit (5*i.val+j.val) = true
lemma tsub {a b u v : Fin 32} (h : fits a b u v) : setBits a ×ˢ setBits b ⊆ setBits u ×ˢ setBits v := fun p hp => h p.1 p.2 hp.1 hp.2
def posTable : Sig := tab 30225635
theorem posBad0R : NoAxisCode (PartialLE true posTable (setBits 2 ×ˢ setBits 7)) := by
  have eq : PartialLE true posTable (setBits 2 ×ˢ setBits 7) = rel 17044451 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ ((2 : Nat).testBit i.val = true ∧ (7 : Nat).testBit z.val = true)) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (17044451 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 2, 3, 4];unfold rel;decide
def posPartial1_pos : Fin 4 → Cell := ![(1, 2), (2, 3), (3, 1), (4, 4)]
theorem posPartial1_pos_valid : PartialFour (tab 30225536) posTable posPartial1_pos := by
  unfold PartialFour MixedAt posPartial1_pos posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def posPartial1_neg : Fin 4 → Cell := ![(1, 3), (2, 1), (3, 2), (4, 0)]
theorem posPartial1_neg_valid : PartialFour posTableᶜ (tab 30225536)ᶜ posPartial1_neg := by
  unfold PartialFour MixedAt posPartial1_neg posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial1_row : NoTwoAxisCode (BetweenLE true (tab 30225536) posTable) := by
  have eq : BetweenLE true (tab 30225536) posTable = rel 17044191 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225536 : Nat).testBit (5 * i.val + z.val) = true → (30225635 : Nat).testBit (5 * j.val + z.val) = true) ↔ (17044191 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial1_row_crop : NoTwoAxisCode (BetweenLE true (tab 30225536) (RelaxAxis true (tab 30225536) posTable)) := by
  have eq : BetweenLE true (tab 30225536) (RelaxAxis true (tab 30225536) posTable) = rel 18126591 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225536 : Nat).testBit (5 * i.val + z.val) = true → ((30225635 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (30225536 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (18126591 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial1_col : NoTwoAxisCode (BetweenLE false (tab 30225536) posTable) := by
  have eq : BetweenLE false (tab 30225536) posTable = rel 25432909 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225536 : Nat).testBit (5 * z.val + i.val) = true → (30225635 : Nat).testBit (5 * z.val + j.val) = true) ↔ (25432909 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial1_col_crop : NoTwoAxisCode (BetweenLE false (tab 30225536) (RelaxAxis false (tab 30225536) posTable)) := by
  have eq : BetweenLE false (tab 30225536) (RelaxAxis false (tab 30225536) posTable) = rel 25432909 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225536 : Nat).testBit (5 * z.val + i.val) = true → ((30225635 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (30225536 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (25432909 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem posPartial1_required : posTable \ (setBits 3 ×ˢ setBits 3) = (tab 30225536) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((30225635 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((3 : Nat).testBit i.val = true ∧ (3 : Nat).testBit j.val = true)) ↔ (30225536 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem posPartial1 : RemainderBlocked posTable (setBits 3 ×ˢ setBits 3) := by
  apply samples_block_remainder
  · rw [posPartial1_required]; exact posPartial1_pos_valid
  · rw [posPartial1_required]; exact posPartial1_neg_valid
  · unfold NoFullLine posTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [posPartial1_required]; exact posPartial1_row
  · rw [posPartial1_required]; exact posPartial1_col
  · rw [posPartial1_required]; exact posPartial1_row_crop
  · rw [posPartial1_required]; exact posPartial1_col_crop
def posPartial2_pos : Fin 4 → Cell := ![(0, 0), (1, 2), (3, 1), (4, 3)]
theorem posPartial2_pos_valid : PartialFour (tab 30212323) posTable posPartial2_pos := by
  unfold PartialFour MixedAt posPartial2_pos posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def posPartial2_neg : Fin 4 → Cell := ![(0, 2), (1, 3), (3, 0), (4, 1)]
theorem posPartial2_neg_valid : PartialFour posTableᶜ (tab 30212323)ᶜ posPartial2_neg := by
  unfold PartialFour MixedAt posPartial2_neg posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial2_row : NoTwoAxisCode (BetweenLE true (tab 30212323) posTable) := by
  have eq : BetweenLE true (tab 30212323) posTable = rel 17071171 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30212323 : Nat).testBit (5 * i.val + z.val) = true → (30225635 : Nat).testBit (5 * j.val + z.val) = true) ↔ (17071171 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial2_row_crop : NoTwoAxisCode (BetweenLE true (tab 30212323) (RelaxAxis true (tab 30212323) posTable)) := by
  have eq : BetweenLE true (tab 30212323) (RelaxAxis true (tab 30212323) posTable) = rel 21396679 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30212323 : Nat).testBit (5 * i.val + z.val) = true → ((30225635 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (30212323 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (21396679 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial2_col : NoTwoAxisCode (BetweenLE false (tab 30212323) posTable) := by
  have eq : BetweenLE false (tab 30212323) posTable = rel 25956419 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30212323 : Nat).testBit (5 * z.val + i.val) = true → (30225635 : Nat).testBit (5 * z.val + j.val) = true) ↔ (25956419 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial2_col_crop : NoTwoAxisCode (BetweenLE false (tab 30212323) (RelaxAxis false (tab 30212323) posTable)) := by
  have eq : BetweenLE false (tab 30212323) (RelaxAxis false (tab 30212323) posTable) = rel 25956419 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30212323 : Nat).testBit (5 * z.val + i.val) = true → ((30225635 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (30212323 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (25956419 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem posPartial2_required : posTable \ (setBits 4 ×ˢ setBits 13) = (tab 30212323) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((30225635 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((4 : Nat).testBit i.val = true ∧ (13 : Nat).testBit j.val = true)) ↔ (30212323 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem posPartial2 : RemainderBlocked posTable (setBits 4 ×ˢ setBits 13) := by
  apply samples_block_remainder
  · rw [posPartial2_required]; exact posPartial2_pos_valid
  · rw [posPartial2_required]; exact posPartial2_neg_valid
  · unfold NoFullLine posTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [posPartial2_required]; exact posPartial2_row
  · rw [posPartial2_required]; exact posPartial2_col
  · rw [posPartial2_required]; exact posPartial2_row_crop
  · rw [posPartial2_required]; exact posPartial2_col_crop
theorem posBad3C : NoAxisCode (PartialLE false posTable (setBits 6 ×ˢ setBits 5)) := by
  have eq : PartialLE false posTable (setBits 6 ×ˢ setBits 5) = rel 25456707 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*z.val+i.val) = true → (¬ ((6 : Nat).testBit z.val = true ∧ (5 : Nat).testBit i.val = true)) → (30225635 : Nat).testBit (5*z.val+j.val) = true) ↔ (25456707 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem posBad4R : NoAxisCode (PartialLE true posTable (setBits 7 ×ˢ setBits 1)) := by
  have eq : PartialLE true posTable (setBits 7 ×ˢ setBits 1) = rel 17059915 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ ((7 : Nat).testBit i.val = true ∧ (1 : Nat).testBit z.val = true)) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (17059915 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem posBad5C : NoAxisCode (PartialLE false posTable (setBits 8 ×ˢ setBits 26)) := by
  have eq : PartialLE false posTable (setBits 8 ×ˢ setBits 26) = rel 29757537 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*z.val+i.val) = true → (¬ ((8 : Nat).testBit z.val = true ∧ (26 : Nat).testBit i.val = true)) → (30225635 : Nat).testBit (5*z.val+j.val) = true) ↔ (29757537 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem posBad6R : NoAxisCode (PartialLE true posTable (setBits 11 ×ˢ setBits 2)) := by
  have eq : PartialLE true posTable (setBits 11 ×ˢ setBits 2) = rel 17567943 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ ((11 : Nat).testBit i.val = true ∧ (2 : Nat).testBit z.val = true)) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (17567943 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem posBad7C : NoAxisCode (PartialLE false posTable (setBits 16 ×ˢ setBits 28)) := by
  have eq : PartialLE false posTable (setBits 16 ×ˢ setBits 28) = rel 27530305 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*z.val+i.val) = true → (¬ ((16 : Nat).testBit z.val = true ∧ (28 : Nat).testBit i.val = true)) → (30225635 : Nat).testBit (5*z.val+j.val) = true) ↔ (27530305 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem posBad8R : NoAxisCode (PartialLE true posTable (setBits 20 ×ˢ setBits 12)) := by
  have eq : PartialLE true posTable (setBits 20 ×ˢ setBits 12) = rel 25435203 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ ((20 : Nat).testBit i.val = true ∧ (12 : Nat).testBit z.val = true)) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (25435203 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
def posPartial9_pos : Fin 4 → Cell := ![(0, 0), (2, 3), (3, 1), (4, 4)]
theorem posPartial9_pos_valid : PartialFour (tab 26027107) posTable posPartial9_pos := by
  unfold PartialFour MixedAt posPartial9_pos posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def posPartial9_neg : Fin 4 → Cell := ![(0, 3), (2, 4), (3, 0), (4, 1)]
theorem posPartial9_neg_valid : PartialFour posTableᶜ (tab 26027107)ᶜ posPartial9_neg := by
  unfold PartialFour MixedAt posPartial9_neg posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial9_row : NoTwoAxisCode (BetweenLE true (tab 26027107) posTable) := by
  have eq : BetweenLE true (tab 26027107) posTable = rel 25432163 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (26027107 : Nat).testBit (5 * i.val + z.val) = true → (30225635 : Nat).testBit (5 * j.val + z.val) = true) ↔ (25432163 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial9_row_crop : NoTwoAxisCode (BetweenLE true (tab 26027107) (RelaxAxis true (tab 26027107) posTable)) := by
  have eq : BetweenLE true (tab 26027107) (RelaxAxis true (tab 26027107) posTable) = rel 25432163 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (26027107 : Nat).testBit (5 * i.val + z.val) = true → ((30225635 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (26027107 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (25432163 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial9_col : NoTwoAxisCode (BetweenLE false (tab 26027107) posTable) := by
  have eq : BetweenLE false (tab 26027107) posTable = rel 25459777 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (26027107 : Nat).testBit (5 * z.val + i.val) = true → (30225635 : Nat).testBit (5 * z.val + j.val) = true) ↔ (25459777 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial9_col_crop : NoTwoAxisCode (BetweenLE false (tab 26027107) (RelaxAxis false (tab 26027107) posTable)) := by
  have eq : BetweenLE false (tab 26027107) (RelaxAxis false (tab 26027107) posTable) = rel 29785285 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (26027107 : Nat).testBit (5 * z.val + i.val) = true → ((30225635 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (26027107 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (29785285 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem posPartial9_required : posTable \ (setBits 22 ×ˢ setBits 4) = (tab 26027107) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((30225635 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((22 : Nat).testBit i.val = true ∧ (4 : Nat).testBit j.val = true)) ↔ (26027107 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem posPartial9 : RemainderBlocked posTable (setBits 22 ×ˢ setBits 4) := by
  apply samples_block_remainder
  · rw [posPartial9_required]; exact posPartial9_pos_valid
  · rw [posPartial9_required]; exact posPartial9_neg_valid
  · unfold NoFullLine posTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [posPartial9_required]; exact posPartial9_row
  · rw [posPartial9_required]; exact posPartial9_col
  · rw [posPartial9_required]; exact posPartial9_row_crop
  · rw [posPartial9_required]; exact posPartial9_col_crop
def posPartial10_pos : Fin 4 → Cell := ![(0, 0), (1, 2), (2, 3), (3, 1)]
theorem posPartial10_pos_valid : PartialFour (tab 4273379) posTable posPartial10_pos := by
  unfold PartialFour MixedAt posPartial10_pos posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def posPartial10_neg : Fin 4 → Cell := ![(0, 2), (1, 3), (2, 1), (3, 0)]
theorem posPartial10_neg_valid : PartialFour posTableᶜ (tab 4273379)ᶜ posPartial10_neg := by
  unfold PartialFour MixedAt posPartial10_neg posTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial10_row : NoTwoAxisCode (BetweenLE true (tab 4273379) posTable) := by
  have eq : BetweenLE true (tab 4273379) posTable = rel 23433283 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (4273379 : Nat).testBit (5 * i.val + z.val) = true → (30225635 : Nat).testBit (5 * j.val + z.val) = true) ↔ (23433283 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial10_row_crop : NoTwoAxisCode (BetweenLE true (tab 4273379) (RelaxAxis true (tab 4273379) posTable)) := by
  have eq : BetweenLE true (tab 4273379) (RelaxAxis true (tab 4273379) posTable) = rel 23433283 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (4273379 : Nat).testBit (5 * i.val + z.val) = true → ((30225635 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (4273379 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (23433283 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial10_col : NoTwoAxisCode (BetweenLE false (tab 4273379) posTable) := by
  have eq : BetweenLE false (tab 4273379) posTable = rel 32936001 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (4273379 : Nat).testBit (5 * z.val + i.val) = true → (30225635 : Nat).testBit (5 * z.val + j.val) = true) ↔ (32936001 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem posPartial10_col_crop : NoTwoAxisCode (BetweenLE false (tab 4273379) (RelaxAxis false (tab 4273379) posTable)) := by
  have eq : BetweenLE false (tab 4273379) (RelaxAxis false (tab 4273379) posTable) = rel 33477201 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (4273379 : Nat).testBit (5 * z.val + i.val) = true → ((30225635 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (4273379 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (33477201 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem posPartial10_required : posTable \ (setBits 24 ×ˢ setBits 24) = (tab 4273379) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((30225635 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((24 : Nat).testBit i.val = true ∧ (24 : Nat).testBit j.val = true)) ↔ (4273379 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem posPartial10 : RemainderBlocked posTable (setBits 24 ×ˢ setBits 24) := by
  apply samples_block_remainder
  · rw [posPartial10_required]; exact posPartial10_pos_valid
  · rw [posPartial10_required]; exact posPartial10_neg_valid
  · unfold NoFullLine posTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [posPartial10_required]; exact posPartial10_row
  · rw [posPartial10_required]; exact posPartial10_col
  · rw [posPartial10_required]; exact posPartial10_row_crop
  · rw [posPartial10_required]; exact posPartial10_col_crop
theorem posBad11R : NoAxisCode (PartialLE true posTable (setBits 28 ×ˢ setBits 8)) := by
  have eq : PartialLE true posTable (setBits 28 ×ˢ setBits 8) = rel 17045571 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ ((28 : Nat).testBit i.val = true ∧ (8 : Nat).testBit z.val = true)) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (17045571 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 2, 3, 4];unfold rel;decide
theorem posBad12R : NoAxisCode (PartialLE true posTable (∅ : Sig)) := by
  have eq : PartialLE true posTable (∅ : Sig) = rel 17043523 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*i.val+z.val) = true → (¬ False) → (30225635 : Nat).testBit (5*j.val+z.val) = true) ↔ (17043523 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 2, 3, 4];unfold rel;decide
theorem posBad12C : NoAxisCode (PartialLE false posTable (∅ : Sig)) := by
  have eq : PartialLE false posTable (∅ : Sig) = rel 25432129 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (30225635 : Nat).testBit (5*z.val+i.val) = true → (¬ False) → (30225635 : Nat).testBit (5*z.val+j.val) = true) ↔ (25432129 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 1, 2, 3];unfold rel;decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
theorem posCovers : ∀ a b : Fin 32, inTable a b 30225635 → fits a b 2 7 ∨ fits a b 3 3 ∨ fits a b 4 13 ∨ fits a b 6 5 ∨ fits a b 7 1 ∨ fits a b 8 26 ∨ fits a b 11 2 ∨ fits a b 16 28 ∨ fits a b 20 12 ∨ fits a b 22 4 ∨ fits a b 24 24 ∨ fits a b 28 8 := by
  unfold inTable fits;decide +kernel
theorem posResidual : ResidualBlocked posTable := by
  apply residual_of_local;intro A B h
  obtain ⟨a,rfl⟩ := bits_of_axis A;obtain ⟨b,rfl⟩ := bits_of_axis B
  have hT : inTable a b 30225635 := fun i j hi hj => h (show (i,j) ∈ setBits a ×ˢ setBits b from ⟨hi,hj⟩)
  rcases posCovers a b hT with hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs|hs
  · exact ⟨_, tsub hs, axis_blocks_remainder true posBad0R⟩
  · exact ⟨_, tsub hs, posPartial1⟩
  · exact ⟨_, tsub hs, posPartial2⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false posBad3C⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true posBad4R⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false posBad5C⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true posBad6R⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false posBad7C⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true posBad8R⟩
  · exact ⟨_, tsub hs, posPartial9⟩
  · exact ⟨_, tsub hs, posPartial10⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true posBad11R⟩
theorem posLines : (∀ i : Fin 5, ∃ j : Fin 5, (i,j) ∉ posTable) ∧ (∀ j : Fin 5, ∃ i : Fin 5, (i,j) ∉ posTable) := by unfold posTable tab;simp only [Set.mem_ofPred_eq];decide
def posFool : Fin 5 → Cell := ![(0,0), (1,2), (2,3), (3,1), (4,4)]
theorem posFool_ok : (∀ i, posFool i ∈ posTable) ∧ ∀ i j, i ≠ j → ((posFool i).1,(posFool j).2) ∉ posTable ∨ ((posFool j).1,(posFool i).2) ∉ posTable := by
  unfold posFool posTable tab;simp only [Set.mem_ofPred_eq];decide
def negTable : Sig := tab 3328796
theorem negBad0R : NoAxisCode (PartialLE true negTable (setBits 1 ×ˢ setBits 28)) := by
  have eq : PartialLE true negTable (setBits 1 ×ˢ setBits 28) = rel 17043583 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*i.val+z.val) = true → (¬ ((1 : Nat).testBit i.val = true ∧ (28 : Nat).testBit z.val = true)) → (3328796 : Nat).testBit (5*j.val+z.val) = true) ↔ (17043583 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![1, 2, 3, 4];unfold rel;decide
def negPartial1_pos : Fin 4 → Cell := ![(0, 2), (2, 4), (3, 0), (4, 1)]
theorem negPartial1_pos_valid : PartialFour (tab 3328004) negTable negPartial1_pos := by
  unfold PartialFour MixedAt negPartial1_pos negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def negPartial1_neg : Fin 4 → Cell := ![(0, 0), (2, 2), (3, 1), (4, 4)]
theorem negPartial1_neg_valid : PartialFour negTableᶜ (tab 3328004)ᶜ negPartial1_neg := by
  unfold PartialFour MixedAt negPartial1_neg negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial1_row : NoTwoAxisCode (BetweenLE true (tab 3328004) negTable) := by
  have eq : BetweenLE true (tab 3328004) negTable = rel 17044457 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328004 : Nat).testBit (5 * i.val + z.val) = true → (3328796 : Nat).testBit (5 * j.val + z.val) = true) ↔ (17044457 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial1_row_crop : NoTwoAxisCode (BetweenLE true (tab 3328004) (RelaxAxis true (tab 3328004) negTable)) := by
  have eq : BetweenLE true (tab 3328004) (RelaxAxis true (tab 3328004) negTable) = rel 19209195 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328004 : Nat).testBit (5 * i.val + z.val) = true → ((3328796 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (3328004 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (19209195 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial1_col : NoTwoAxisCode (BetweenLE false (tab 3328004) negTable) := by
  have eq : BetweenLE false (tab 3328004) negTable = rel 19894337 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328004 : Nat).testBit (5 * z.val + i.val) = true → (3328796 : Nat).testBit (5 * z.val + j.val) = true) ↔ (19894337 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial1_col_crop : NoTwoAxisCode (BetweenLE false (tab 3328004) (RelaxAxis false (tab 3328004) negTable)) := by
  have eq : BetweenLE false (tab 3328004) (RelaxAxis false (tab 3328004) negTable) = rel 28291401 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328004 : Nat).testBit (5 * z.val + i.val) = true → ((3328796 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (3328004 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (28291401 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem negPartial1_required : negTable \ (setBits 3 ×ˢ setBits 24) = (tab 3328004) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((3328796 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((3 : Nat).testBit i.val = true ∧ (24 : Nat).testBit j.val = true)) ↔ (3328004 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem negPartial1 : RemainderBlocked negTable (setBits 3 ×ˢ setBits 24) := by
  apply samples_block_remainder
  · rw [negPartial1_required]; exact negPartial1_pos_valid
  · rw [negPartial1_required]; exact negPartial1_neg_valid
  · unfold NoFullLine negTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [negPartial1_required]; exact negPartial1_row
  · rw [negPartial1_required]; exact negPartial1_col
  · rw [negPartial1_required]; exact negPartial1_row_crop
  · rw [negPartial1_required]; exact negPartial1_col_crop
def negPartial2_pos : Fin 4 → Cell := ![(0, 2), (1, 3), (3, 0), (4, 1)]
theorem negPartial2_pos_valid : PartialFour (tab 3310364) negTable negPartial2_pos := by
  unfold PartialFour MixedAt negPartial2_pos negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def negPartial2_neg : Fin 4 → Cell := ![(0, 0), (1, 2), (3, 1), (4, 3)]
theorem negPartial2_neg_valid : PartialFour negTableᶜ (tab 3310364)ᶜ negPartial2_neg := by
  unfold PartialFour MixedAt negPartial2_neg negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial2_row : NoTwoAxisCode (BetweenLE true (tab 3310364) negTable) := by
  have eq : BetweenLE true (tab 3310364) negTable = rel 17071201 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3310364 : Nat).testBit (5 * i.val + z.val) = true → (3328796 : Nat).testBit (5 * j.val + z.val) = true) ↔ (17071201 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial2_row_crop : NoTwoAxisCode (BetweenLE true (tab 3310364) (RelaxAxis true (tab 3310364) negTable)) := by
  have eq : BetweenLE true (tab 3310364) (RelaxAxis true (tab 3310364) negTable) = rel 21396709 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3310364 : Nat).testBit (5 * i.val + z.val) = true → ((3328796 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (3310364 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (21396709 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial2_col : NoTwoAxisCode (BetweenLE false (tab 3310364) negTable) := by
  have eq : BetweenLE false (tab 3310364) negTable = rel 25956449 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3310364 : Nat).testBit (5 * z.val + i.val) = true → (3328796 : Nat).testBit (5 * z.val + j.val) = true) ↔ (25956449 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial2_col_crop : NoTwoAxisCode (BetweenLE false (tab 3310364) (RelaxAxis false (tab 3310364) negTable)) := by
  have eq : BetweenLE false (tab 3310364) (RelaxAxis false (tab 3310364) negTable) = rel 25956449 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3310364 : Nat).testBit (5 * z.val + i.val) = true → ((3328796 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (3310364 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (25956449 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem negPartial2_required : negTable \ (setBits 4 ×ˢ setBits 18) = (tab 3310364) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((3328796 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((4 : Nat).testBit i.val = true ∧ (18 : Nat).testBit j.val = true)) ↔ (3310364 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem negPartial2 : RemainderBlocked negTable (setBits 4 ×ˢ setBits 18) := by
  apply samples_block_remainder
  · rw [negPartial2_required]; exact negPartial2_pos_valid
  · rw [negPartial2_required]; exact negPartial2_neg_valid
  · unfold NoFullLine negTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [negPartial2_required]; exact negPartial2_row
  · rw [negPartial2_required]; exact negPartial2_col
  · rw [negPartial2_required]; exact negPartial2_row_crop
  · rw [negPartial2_required]; exact negPartial2_col_crop
theorem negBad3C : NoAxisCode (PartialLE false negTable (setBits 7 ×ˢ setBits 16)) := by
  have eq : PartialLE false negTable (setBits 7 ×ˢ setBits 16) = rel 33296449 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*z.val+i.val) = true → (¬ ((7 : Nat).testBit z.val = true ∧ (16 : Nat).testBit i.val = true)) → (3328796 : Nat).testBit (5*z.val+j.val) = true) ↔ (33296449 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 1, 2, 3];unfold rel;decide
theorem negBad4C : NoAxisCode (PartialLE false negTable (setBits 8 ×ˢ setBits 5)) := by
  have eq : PartialLE false negTable (setBits 8 ×ˢ setBits 5) = rel 17592387 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*z.val+i.val) = true → (¬ ((8 : Nat).testBit z.val = true ∧ (5 : Nat).testBit i.val = true)) → (3328796 : Nat).testBit (5*z.val+j.val) = true) ↔ (17592387 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
def negPartial5_pos : Fin 4 → Cell := ![(0, 3), (2, 4), (3, 0), (4, 1)]
theorem negPartial5_pos_valid : PartialFour (tab 3197720) negTable negPartial5_pos := by
  unfold PartialFour MixedAt negPartial5_pos negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
def negPartial5_neg : Fin 4 → Cell := ![(0, 0), (2, 3), (3, 1), (4, 4)]
theorem negPartial5_neg_valid : PartialFour negTableᶜ (tab 3197720)ᶜ negPartial5_neg := by
  unfold PartialFour MixedAt negPartial5_neg negTable tab
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial5_row : NoTwoAxisCode (BetweenLE true (tab 3197720) negTable) := by
  have eq : BetweenLE true (tab 3197720) negTable = rel 17567843 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3197720 : Nat).testBit (5 * i.val + z.val) = true → (3328796 : Nat).testBit (5 * j.val + z.val) = true) ↔ (17567843 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial5_row_crop : NoTwoAxisCode (BetweenLE true (tab 3197720) (RelaxAxis true (tab 3197720) negTable)) := by
  have eq : BetweenLE true (tab 3197720) (RelaxAxis true (tab 3197720) negTable) = rel 17567843 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3197720 : Nat).testBit (5 * i.val + z.val) = true → ((3328796 : Nat).testBit (5 * j.val + z.val) = true ∨ ¬ ∃ k : Fin 5, (3197720 : Nat).testBit (5 * j.val + k.val) = true)) ↔ (17567843 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial5_col : NoTwoAxisCode (BetweenLE false (tab 3197720) negTable) := by
  have eq : BetweenLE false (tab 3197720) negTable = rel 17595457 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3197720 : Nat).testBit (5 * z.val + i.val) = true → (3328796 : Nat).testBit (5 * z.val + j.val) = true) ↔ (17595457 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem negPartial5_col_crop : NoTwoAxisCode (BetweenLE false (tab 3197720) (RelaxAxis false (tab 3197720) negTable)) := by
  have eq : BetweenLE false (tab 3197720) (RelaxAxis false (tab 3197720) negTable) = rel 21920965 := by
    funext i j; apply propext; revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3197720 : Nat).testBit (5 * z.val + i.val) = true → ((3328796 : Nat).testBit (5 * z.val + j.val) = true ∨ ¬ ∃ k : Fin 5, (3197720 : Nat).testBit (5 * k.val + j.val) = true)) ↔ (21920965 : Nat).testBit (5 * i.val + j.val) = true
    decide
  rw [eq]
  apply no_two_by_cuts
  unfold rel
  decide +kernel
theorem negPartial5_required : negTable \ (setBits 9 ×ˢ setBits 4) = (tab 3197720) := by
  ext p; obtain ⟨i, j⟩ := p; revert i j
  change ∀ i j : Fin 5, ((3328796 : Nat).testBit (5 * i.val + j.val) = true ∧ ¬ ((9 : Nat).testBit i.val = true ∧ (4 : Nat).testBit j.val = true)) ↔ (3197720 : Nat).testBit (5 * i.val + j.val) = true
  decide
theorem negPartial5 : RemainderBlocked negTable (setBits 9 ×ˢ setBits 4) := by
  apply samples_block_remainder
  · rw [negPartial5_required]; exact negPartial5_pos_valid
  · rw [negPartial5_required]; exact negPartial5_neg_valid
  · unfold NoFullLine negTable tab; simp only [Set.mem_ofPred_eq]; decide
  · rw [negPartial5_required]; exact negPartial5_row
  · rw [negPartial5_required]; exact negPartial5_col
  · rw [negPartial5_required]; exact negPartial5_row_crop
  · rw [negPartial5_required]; exact negPartial5_col_crop
theorem negBad6C : NoAxisCode (PartialLE false negTable (setBits 16 ×ˢ setBits 3)) := by
  have eq : PartialLE false negTable (setBits 16 ×ˢ setBits 3) = rel 17568325 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*z.val+i.val) = true → (¬ ((16 : Nat).testBit z.val = true ∧ (3 : Nat).testBit i.val = true)) → (3328796 : Nat).testBit (5*z.val+j.val) = true) ↔ (17568325 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem negBad7R : NoAxisCode (PartialLE true negTable (setBits 20 ×ˢ setBits 2)) := by
  have eq : PartialLE true negTable (setBits 20 ×ˢ setBits 2) = rel 25435233 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*i.val+z.val) = true → (¬ ((20 : Nat).testBit i.val = true ∧ (2 : Nat).testBit z.val = true)) → (3328796 : Nat).testBit (5*j.val+z.val) = true) ↔ (25435233 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem negBad8R : NoAxisCode (PartialLE true negTable (setBits 24 ×ˢ setBits 1)) := by
  have eq : PartialLE true negTable (setBits 24 ×ˢ setBits 1) = rel 21270625 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*i.val+z.val) = true → (¬ ((24 : Nat).testBit i.val = true ∧ (1 : Nat).testBit z.val = true)) → (3328796 : Nat).testBit (5*j.val+z.val) = true) ↔ (21270625 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_shape;unfold PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.CubeShape PEqualNP.Outside.L_meta_61545_aux.SideFiveCube5.Zigzag rel;decide +kernel
theorem negBad9R : NoAxisCode (PartialLE true negTable (∅ : Sig)) := by
  have eq : PartialLE true negTable (∅ : Sig) = rel 17043553 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*i.val+z.val) = true → (¬ False) → (3328796 : Nat).testBit (5*j.val+z.val) = true) ↔ (17043553 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 2, 3, 4];unfold rel;decide
theorem negBad9C : NoAxisCode (PartialLE false negTable (∅ : Sig)) := by
  have eq : PartialLE false negTable (∅ : Sig) = rel 17567809 := by
    funext i j;apply propext;revert i j
    change ∀ i j : Fin 5, (∀ z : Fin 5, (3328796 : Nat).testBit (5*z.val+i.val) = true → (¬ False) → (3328796 : Nat).testBit (5*z.val+j.val) = true) ↔ (17567809 : Nat).testBit (5*i.val+j.val) = true
    decide
  rw [eq]
  apply noAxis_width ![0, 1, 2, 3];unfold rel;decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 10000 in
theorem negCovers : ∀ a b : Fin 32, inTable a b 3328796 → fits a b 1 28 ∨ fits a b 3 24 ∨ fits a b 4 18 ∨ fits a b 7 16 ∨ fits a b 8 5 ∨ fits a b 9 4 ∨ fits a b 16 3 ∨ fits a b 20 2 ∨ fits a b 24 1 := by
  unfold inTable fits;decide +kernel
theorem negResidual : ResidualBlocked negTable := by
  apply residual_of_local;intro A B h
  obtain ⟨a,rfl⟩ := bits_of_axis A;obtain ⟨b,rfl⟩ := bits_of_axis B
  have hT : inTable a b 3328796 := fun i j hi hj => h (show (i,j) ∈ setBits a ×ˢ setBits b from ⟨hi,hj⟩)
  rcases negCovers a b hT with hs|hs|hs|hs|hs|hs|hs|hs|hs
  · exact ⟨_, tsub hs, axis_blocks_remainder true negBad0R⟩
  · exact ⟨_, tsub hs, negPartial1⟩
  · exact ⟨_, tsub hs, negPartial2⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false negBad3C⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false negBad4C⟩
  · exact ⟨_, tsub hs, negPartial5⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder false negBad6C⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true negBad7R⟩
  · exact ⟨_, tsub hs, axis_blocks_remainder true negBad8R⟩
theorem negLines : (∀ i : Fin 5, ∃ j : Fin 5, (i,j) ∉ negTable) ∧ (∀ j : Fin 5, ∃ i : Fin 5, (i,j) ∉ negTable) := by unfold negTable tab;simp only [Set.mem_ofPred_eq];decide
def negFool : Fin 5 → Cell := ![(0,2), (1,3), (2,4), (3,0), (4,1)]
theorem negFool_ok : (∀ i, negFool i ∈ negTable) ∧ ∀ i j, i ≠ j → ((negFool i).1,(negFool j).2) ∉ negTable ∨ ((negFool j).1,(negFool i).2) ∉ negTable := by
  unfold negFool negTable tab;simp only [Set.mem_ofPred_eq];decide
theorem dual_table : posTableᶜ = negTable := by
  ext p;obtain ⟨i,j⟩ := p;revert i j;change ∀ i j : Fin 5, (¬ (30225635 : Nat).testBit (5*i.val+j.val) = true) ↔ (3328796 : Nat).testBit (5*i.val+j.val) = true;decide
theorem turns : PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Turns posTable ![0, 2, 3, 4] ![0, 1, 2, 3] := by unfold PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Turns posTable tab;simp only [Set.mem_ofPred_eq];decide
theorem necessary : ∀ B : Finset Sig, (∀ s ∈ B, PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.RowSig s ∨ PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.ColSig s) → (∀ p q, PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.Preserves B p q → p ∈ posTable → q ∈ posTable) → 8 ≤ B.card := by
  classical
  intro B hs hm
  exact PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.need_eight PEqualNP.Outside.L_meta_61545_aux.SideFiveCube.comparableRestrictions B turns hs hm
end Cert61545
end PEqualNP.Outside.L_meta_61545_aux.MatrixSeven

theorem PEqualNP.Outside.L_meta_61545 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 7 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30225635 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, length, member⟩
  have program : PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posTable ∈
      gs.foldl PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.step
        {s | PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.RowSig s ∨ PEqualNP.Outside.L_meta_61545_aux.MatrixWidth.ColSig s} := member
  obtain ⟨f, eval, budget⟩ := PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.tight_program_formula
    gs 7 length program PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.necessary
  have necessary (g : PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Formula) (he : g.eval = PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posTable) :
      4 ≤ g.rowCount ∧ 4 ≤ g.colCount :=
    ⟨PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.four_of_eval true g he PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posBad12R,
      PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.four_of_eval false g he PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posBad12C⟩
  have negFool : PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.FoolingFive
      PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posTableᶜ PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.negFool := by
    rw [PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.dual_table]
    exact PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.negFool_ok
  have negLines : PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.NoFullLine PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posTableᶜ := by
    rw [PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.dual_table]
    exact PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.negLines
  have negResidual : PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.ResidualBlocked PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posTableᶜ := by
    rw [PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.dual_table]
    exact PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.negResidual
  exact PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.no_small_formula
    PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posFool_ok negFool PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posLines negLines
    PEqualNP.Outside.L_meta_61545_aux.MatrixSeven.Cert61545.posResidual negResidual necessary f eval budget
