import Mathlib

namespace PEqualNP.Outside.L_meta_61273_aux.TableWidth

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


def RowObstruction (T : Sig) : Prop :=
  ∀ f : Fin 5 → Finset (Fin 3), ∃ i j, f i ⊆ f j ∧
    ∃ k : Fin 5, (i, k) ∈ T ∧ (j, k) ∉ T

def ColObstruction (T : Sig) : Prop :=
  ∀ f : Fin 5 → Finset (Fin 3), ∃ i j, f i ⊆ f j ∧
    ∃ k : Fin 5, (k, i) ∈ T ∧ (k, j) ∉ T

private theorem obstructionRestrictions {α : Type*} (signals : Finset α)
    (small : signals.card ≤ 3) (holds : Fin 5 → α → Prop)
    {bad : Fin 5 → Fin 5 → Prop}
    (obstruction : ∀ f : Fin 5 → Finset (Fin 3), ∃ i j, f i ⊆ f j ∧ bad i j) :
    ∃ i j, (∀ s ∈ signals, holds i s → holds j s) ∧ bad i j := by
  classical
  have hcard : Fintype.card ↥signals ≤ Fintype.card (Fin 3) := by simpa using small
  obtain ⟨embed⟩ : Nonempty (↥signals ↪ Fin 3) := Function.Embedding.nonempty_of_card_le hcard
  let code (i : Fin 5) := (signals.attach.filter (fun s => holds i s.val)).map embed
  obtain ⟨i, j, hsub, hbad⟩ := obstruction code
  refine ⟨i, j, ?_, hbad⟩
  intro s hs hi
  have hfilter : (⟨s, hs⟩ : ↥signals) ∈ signals.attach.filter (fun t => holds i t.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩
  have hmapped : embed ⟨s, hs⟩ ∈ code i := Finset.mem_map.mpr ⟨_, hfilter, rfl⟩
  have hfilter' : (⟨s, hs⟩ : ↥signals) ∈ signals.attach.filter (fun t => holds j t.val) :=
    (Finset.mem_map' embed).mp (hsub hmapped)
  exact (Finset.mem_filter.mp hfilter').2

theorem need_eight (B : Finset Sig) {T : Sig}
    (rows : RowObstruction T) (cols : ColObstruction T)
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
    obtain ⟨i,j,sub,z,yes,no⟩ := obstructionRestrictions R (by omega)
      (fun n s => (n,0) ∈ s) rows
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
    obtain ⟨i,j,sub,z,yes,no⟩ := obstructionRestrictions C (by omega)
      (fun n s => (0,n) ∈ s) cols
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

theorem no_six {T : Sig} (rows : RowObstruction T) (cols : ColObstruction T) :
    ¬ ∃ gs : List Gate, gs.length ≤ 6 ∧ T ∈ gs.foldl step {t | RowSig t ∨ ColSig t} := by
  classical
  rintro ⟨gs,hlen,hT⟩
  obtain ⟨B,hs,hcount,hord⟩ := slice gs _ {T} (by simpa using hT)
  have bound := need_eight B rows cols hs (fun p q hp => hord p q hp T (by simp))
  simp only [Finset.card_singleton] at hcount
  omega

end PEqualNP.Outside.L_meta_61273_aux.TableWidth

namespace PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction

def decode (a : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter fun i => a.val.testBit i.val

theorem decode_surjective : Function.Surjective decode := by
  intro s
  by_cases h0 : (0 : Fin 3) ∈ s <;>
    by_cases h1 : (1 : Fin 3) ∈ s <;>
    by_cases h2 : (2 : Fin 3) ∈ s
  all_goals
    refine ⟨⟨(if (0 : Fin 3) ∈ s then 1 else 0) +
      (if (1 : Fin 3) ∈ s then 2 else 0) +
      (if (2 : Fin 3) ∈ s then 4 else 0), by simp [h0, h1, h2]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [decode, h0, h1, h2] <;> decide

def isSubset (a b : Fin 8) : Bool := a.val &&& b.val == a.val

theorem isSubset_bits : ∀ (a b : Fin 8) (i : Fin 3),
    isSubset a b = true → a.val.testBit i.val = true → b.val.testBit i.val = true := by
  decide

theorem isSubset_sound (a b : Fin 8) (h : isSubset a b = true) : decode a ⊆ decode b := by
  intro i hi
  simpa [decode] using isSubset_bits a b i h (by simpa [decode] using hi)

abbrev Pair := Fin 5 × Fin 5

def badPair (pairs : List Pair) (assigned : List (Fin 8)) : Bool :=
  pairs.any fun (i, j) =>
    match assigned[i.val]?, assigned[j.val]? with
    | some a, some b => isSubset a b
    | _, _ => false

def check (pairs : List Pair) : Nat → List (Fin 8) → Bool
  | 0, assigned => badPair pairs assigned
  | fuel + 1, assigned =>
    badPair pairs assigned || (List.finRange 8).all (fun a => check pairs fuel (assigned ++ [a]))

private theorem badPair_sound (pairs : List Pair) (f : Fin 5 → Fin 8)
    (assigned : List (Fin 8))
    (agrees : ∀ i : Fin 5, i.val < assigned.length → assigned[i.val]? = some (f i))
    (h : badPair pairs assigned = true) :
    ∃ p ∈ pairs, isSubset (f p.1) (f p.2) = true := by
  obtain ⟨⟨i, j⟩, hp, hij⟩ := List.any_eq_true.mp h
  dsimp only at hij
  by_cases hi : i.val < assigned.length
  · rw [agrees i hi] at hij
    by_cases hj : j.val < assigned.length
    · rw [agrees j hj] at hij
      exact ⟨(i, j), hp, hij⟩
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt hj)] at hij
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hij

private theorem check_sound (pairs : List Pair) (f : Fin 5 → Fin 8)
    (fuel : Nat) (assigned : List (Fin 8)) (bound : assigned.length + fuel = 5)
    (agrees : ∀ i : Fin 5, i.val < assigned.length → assigned[i.val]? = some (f i))
    (checked : check pairs fuel assigned = true) :
    ∃ p ∈ pairs, isSubset (f p.1) (f p.2) = true := by
  induction fuel generalizing assigned with
  | zero => exact badPair_sound pairs f assigned agrees checked
  | succ fuel ih =>
    rw [check, Bool.or_eq_true] at checked
    rcases checked with h | h
    · exact badPair_sound pairs f assigned agrees h
    · let n : Fin 5 := ⟨assigned.length, by omega⟩
      apply ih (assigned ++ [f n])
      · simp; omega
      · intro i hi
        by_cases hlt : i.val < assigned.length
        · simpa [List.getElem?_append_left hlt] using agrees i hlt
        · have hie : i = n := Fin.ext (by change i.val = assigned.length; simp at hi; omega)
          subst i
          simp [n]
      · exact List.all_eq_true.mp h (f n) (List.mem_finRange _)

theorem obstruction_of_check (T : Set Pair) (pairs : List Pair)
    (sound : ∀ p ∈ pairs, ∃ k : Fin 5, (p.1, k) ∈ T ∧ (p.2, k) ∉ T)
    (checked : check pairs 5 [] = true) :
    ∀ f : Fin 5 → Finset (Fin 3),
      ∃ i j, f i ⊆ f j ∧ ∃ k : Fin 5, (i, k) ∈ T ∧ (j, k) ∉ T := by
  intro f
  choose g hg using fun i => decode_surjective (f i)
  obtain ⟨⟨i, j⟩, hp, hij⟩ := check_sound pairs g 5 [] (by rfl) (by simp) checked
  exact ⟨i, j, hg i ▸ hg j ▸ isSubset_sound _ _ hij, sound (i,j) hp⟩

end PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction

namespace PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction.Generated

def table : Set Pair := {p | (29012033 : Nat).testBit (5 * p.1.val + p.2.val) = true}

private instance (p : Pair) : Decidable (p ∈ table) :=
  inferInstanceAs (Decidable ((29012033 : Nat).testBit (5 * p.1.val + p.2.val) = true))


private def rowPairs : List Pair := [(0, 1), (0, 2), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3)]

private theorem rowPairs_sound (p : Pair) (hp : p ∈ rowPairs) :
    ∃ k : Fin 5, (p.1, k) ∈ table ∧ (p.2, k) ∉ table := by
  simp only [rowPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

set_option maxHeartbeats 0 in
private theorem rowPairs_check : check rowPairs 5 [] = true := by decide

theorem row_obstruction (f : Fin 5 → Finset (Fin 3)) :
    ∃ i j, f i ⊆ f j ∧ ∃ k : Fin 5, (i, k) ∈ table ∧ (j, k) ∉ table := by
  exact obstruction_of_check (table) rowPairs
    rowPairs_sound rowPairs_check f

private def colPairs : List Pair := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3)]

private theorem colPairs_sound (p : Pair) (hp : p ∈ colPairs) :
    ∃ k : Fin 5, (k, p.1) ∈ table ∧ (k, p.2) ∉ table := by
  simp only [colPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

set_option maxHeartbeats 0 in
private theorem colPairs_check : check colPairs 5 [] = true := by decide

theorem col_obstruction (f : Fin 5 → Finset (Fin 3)) :
    ∃ i j, f i ⊆ f j ∧ ∃ k : Fin 5, (k, i) ∈ table ∧ (k, j) ∉ table := by
  exact obstruction_of_check ({q | (q.2, q.1) ∈ table}) colPairs
    (show (p : Pair) → p ∈ colPairs →
      ∃ k : Fin 5, (k, p.1) ∈ table ∧ (k, p.2) ∉ table from colPairs_sound)
    colPairs_check f

end PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction.Generated

theorem PEqualNP.Outside.L_meta_61273 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 29012033 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  exact PEqualNP.Outside.L_meta_61273_aux.TableWidth.no_six (T := PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction.Generated.table) PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction.Generated.row_obstruction PEqualNP.Outside.L_meta_61273_aux.TemplateObstruction.Generated.col_obstruction
