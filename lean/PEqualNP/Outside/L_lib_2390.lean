import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2390_aux

private def hist (y : ℕ → Bool) (i : ℕ) : List Bool :=
  List.ofFn (fun j : Fin i => y j.val)

private def turn {α : Type} (f : α → α) (b : Bool) (a : α) : α := if b then f a else a

private def flag (bit : Bool) (u : List Bool) : Bool :=
  (u.headD bit) != bit

private def translated (bit : Bool) (u : List Bool) : List Bool :=
  u.map (turn Bool.not (flag bit u))

private theorem flag_hist (bit : Bool) (y : ℕ → Bool) {i : ℕ} (hi : 0 < i) :
    flag bit (hist y i) = (y 0 != bit) := by
  cases i with
  | zero => omega
  | succ i => simp [hist, List.ofFn_succ, flag]

private theorem translated_hist (bit : Bool) (y : ℕ → Bool) (i : ℕ) :
    translated bit (hist y i) = hist (fun j => turn Bool.not (y 0 != bit) (y j)) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [translated, hist]
  · unfold translated
    rw [flag_hist bit y hi]
    simp [hist, List.map_ofFn, Function.comp_def]

private def path {α : Type} [DecidableEq α] (P : List Bool → α)
    (h : ℕ) (I : Finset α) (y : ℕ → Bool) :=
  ∀ i : Fin h, y i.val = decide (P (hist y i.val) ∈ I)

private def noisy {α : Type} [DecidableEq α] (B : List Bool → List α)
    (spent : Finset α → ℕ) (h t z : ℕ) (I : Finset α) (y : ℕ → Bool) (ans : List (Option Bool)) :=
  let word := (B (hist y h)).map (fun x => decide (x ∈ I))
  ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
    spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t

private def works {α : Type} [DecidableEq α] (ideal : Finset α → Prop)
    (A roots : Finset α) (p w : α → ℕ) (spent : Finset α → ℕ) (h t z q : ℕ) :=
  ∃ (P : List Bool → α) (B : List Bool → List α),
    P [] ∈ roots ∧ (∀ u, P u ∈ A) ∧
    (∀ I y, ideal I → spent I ≤ t → path P h I y →
      (∑ i : Fin h, p (P (hist y i.val))) + ((B (hist y h)).map w).sum ≤ q) ∧
    ∀ I J y ans, ideal I → ideal J → path P h I y → path P h J y →
      noisy B spent h t z I y ans → noisy B spent h t z J y ans → I = J

private def adaptP {α : Type} (s : α → α) (c : α) (bit : Bool) (P : List Bool → α) (u : List Bool) :=
  if u.isEmpty then c else turn s (flag bit u) (P (translated bit u))

private def adaptB {α : Type} (s : α → α) (bit : Bool) (B : List Bool → List α) (u : List Bool) :=
  (B (translated bit u)).map (turn s (flag bit u))

private theorem adaptP_pos {α : Type} (s : α → α) (c : α) (bit : Bool) (P : List Bool → α)
    (y : ℕ → Bool) {i : ℕ} (hi : 0 < i) :
    adaptP s c bit P (hist y i) =
    turn s (y 0 != bit) (P (hist (fun j => turn Bool.not (y 0 != bit) (y j)) i)) := by
  have hne : (hist y i).isEmpty = false := by
    cases i with
    | zero => omega
    | succ n => simp [hist, List.ofFn_succ]
  simp [adaptP, hne, flag_hist bit y hi, translated_hist]

private theorem adaptB_hist {α : Type} (s : α → α) (bit : Bool) (B : List Bool → List α)
    (y : ℕ → Bool) {h : ℕ} (hh : 0 < h) :
    adaptB s bit B (hist y h) =
    (B (hist (fun j => turn Bool.not (y 0 != bit) (y j)) h)).map (turn s (y 0 != bit)) := by
  simp [adaptB, flag_hist bit y hh, translated_hist]

private def reflect {α : Type} [Fintype α] [DecidableEq α] (s : α → α) (I : Finset α) :=
  Finset.univ.filter (fun x => s x ∉ I)

private theorem reflect_twice {α : Type} [Fintype α] [DecidableEq α] (s : α → α)
    (hs : ∀ x, s (s x) = x) (I : Finset α) : reflect s (reflect s I) = I := by
  ext x
  simp [reflect,hs]

private theorem bit_mem {α : Type} [Fintype α] [DecidableEq α] (s : α → α)
    (I : Finset α) (flip : Bool) (v : α) :
    decide (v ∈ turn (reflect s) flip I) =
    turn Bool.not flip (decide (turn s flip v ∈ I)) := by
  cases flip <;> simp [turn,reflect]

private theorem flip_twice (b v : Bool) : turn Bool.not b (turn Bool.not b v) = v := by
  cases b <;> cases v <;> rfl

private theorem errors_same (b : Bool) (ans : List (Option Bool)) (word : List Bool) :
    (((ans.map (Option.map (turn Bool.not b))).zip (word.map (turn Bool.not b))).filter
      (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length =
    ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length := by
  induction ans generalizing word with
  | nil => simp
  | cons a l ih =>
    cases word with
    | nil => simp
    | cons v vs =>
      cases b <;> cases a with
      | none => simp_all [List.zip, turn]
      | some u => cases u <;> cases v <;> simp_all [List.zip,turn]

private theorem erasures_same (b : Bool) (ans : List (Option Bool)) :
    ((ans.map (Option.map (turn Bool.not b))).filter (fun x => decide (x = none))).length =
    (ans.filter (fun x => decide (x = none))).length := by
  induction ans with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [ih]


private theorem dualIdeal {α : Type} [Fintype α] [DecidableEq α] (le : α → α → Prop)
    (s : α → α) (rev : ∀ x y, le x y ↔ le (s y) (s x)) (I : Finset α)
    (ideal : ∀ x y, le x y → y ∈ I → x ∈ I) :
    ∀ x y, le x y → y ∈ reflect s I → x ∈ reflect s I := by
  simp only [reflect, Finset.mem_filter, Finset.mem_univ, true_and]
  intro x y hxy hy hx
  exact hy (ideal (s y) (s x) ((rev x y).mp hxy) hx)

private theorem firstAligned (a b : Bool) : turn Bool.not (a != b) a = b := by
  cases a <;> cases b <;> rfl

private theorem transfer {α : Type} [Fintype α] [DecidableEq α]
    (le : α → α → Prop) (s : α → α) (hs : ∀ x, s (s x) = x)
    (rev : ∀ x y, le x y ↔ le (s y) (s x))
    (A : Finset α) (p w : α → ℕ) (spent : Finset α → ℕ)
    (hA : ∀ x, x ∈ A ↔ s x ∈ A) (hw : ∀ x, p (s x) = p x ∧ w (s x) = w x)
    (hspent : ∀ I, (∀ x y, le x y → y ∈ I → x ∈ I) → spent (reflect s I) = spent I)
    (choose : ∀ x ∈ A, ∃ c ∈ A, s c = c ∧ p c ≤ p x ∧ (le x c ∨ le c x))
    (h t z q : ℕ) (hh : 0 < h) :
    works (fun I => ∀ x y, le x y → y ∈ I → x ∈ I) A A p w spent h t z q ↔
    works (fun I => ∀ x y, le x y → y ∈ I → x ∈ I) A (A.filter (fun v => s v = v)) p w spent h t z q := by
  classical
  constructor
  swap
  · rintro ⟨P,B,hroot,hP,hcost,hsound⟩
    exact ⟨P,B,(Finset.mem_filter.mp hroot).1,hP,hcost,hsound⟩
  rintro ⟨P,B,hroot,hP,hcost,hsound⟩
  obtain ⟨c,hc,hsc,hpc,hcomp⟩ := choose (P []) hroot
  let bit := decide (le (P []) c)
  have hdir : (bit = true → le (P []) c) ∧ (bit = false → le c (P [])) := by
    constructor
    · simpa [bit]
    · intro hn
      exact hcomp.resolve_left (by simpa [bit] using hn)
  let mode (y : ℕ → Bool) := y 0 != bit
  let yy (y : ℕ → Bool) := fun j => turn Bool.not (mode y) (y j)
  let II (y : ℕ → Bool) (I : Finset α) := turn (reflect s) (mode y) I
  let ideal (I : Finset α) := ∀ x y, le x y → y ∈ I → x ∈ I
  have hi' (y) (I : Finset α) (hi : ideal I) : ideal (II y I) := by
    cases he : mode y <;> simp only [II,he,turn,cond_false,cond_true]
    · exact hi
    · exact dualIdeal le s rev I hi
  have hs' (y) (I : Finset α) (hi : ideal I) : spent (II y I) = spent I := by
    cases he : mode y <;> simp [II,he,turn,hspent I hi]
  have aligned (I : Finset α) (hi : ideal I) (hcbit : decide (c ∈ I) = bit) :
      decide (P [] ∈ I) = bit := by
    cases e : bit with
    | false =>
      have hn : c ∉ I := by simpa [e] using hcbit
      have hx : P [] ∉ I := fun hx => hn (hi _ _ (hdir.2 e) hx)
      simp [hx]
    | true =>
      have hin : c ∈ I := by simpa [e] using hcbit
      have hx := hi _ _ (hdir.1 e) hin
      simp [hx]
  have hp' (I : Finset α) (y : ℕ → Bool) (hi : ideal I)
      (hp : path (adaptP s c bit P) h I y) : path P h (II y I) (yy y) := by
    intro i
    by_cases e : i.val = 0
    · have h0 : y 0 = decide (c ∈ I) := by simpa [hist, adaptP] using hp ⟨0,hh⟩
      have hf : turn s (mode y) c = c := by cases mode y <;> simp [turn,hsc]
      have hbit : decide (c ∈ II y I) = bit := by
        change decide (c ∈ turn (reflect s) (mode y) I) = bit
        rw [bit_mem, hf, ← h0]
        exact firstAligned _ _
      simpa [e,hist,yy,mode,firstAligned] using (aligned (II y I) (hi' y I hi) hbit).symm
    · have nz : 0 < i.val := by omega
      have hx := hp i
      rw [adaptP_pos _ _ _ _ _ nz] at hx
      change turn Bool.not (mode y) (y i.val) = _
      change _ = decide (P (hist (yy y) i.val) ∈ turn (reflect s) (mode y) I)
      rw [bit_mem]
      exact congrArg (turn Bool.not (mode y)) hx
  have budget (y : ℕ → Bool) :
      (∑ i : Fin h, p (adaptP s c bit P (hist y i.val))) ≤ ∑ i : Fin h, p (P (hist (yy y) i.val)) := by
    apply Finset.sum_le_sum
    intro i _
    rcases Nat.eq_zero_or_pos i.val with e | nz
    · simpa [e,hist,adaptP] using hpc
    · rw [adaptP_pos _ _ _ _ _ nz]
      change p (turn s (mode y) (P (hist (yy y) i.val))) ≤ p (P (hist (yy y) i.val))
      cases mode y <;> simp [turn,hw]
  have bw (y : ℕ → Bool) :
      ((adaptB s bit B (hist y h)).map w).sum = ((B (hist (yy y) h)).map w).sum := by
    rw [adaptB_hist _ _ _ _ hh]
    change (((B (hist (yy y) h)).map (turn s (mode y))).map w).sum = _
    have heq : w ∘ turn s (mode y) = w := by
      funext v
      cases mode y <;> simp [turn, Function.comp_def,hw]
    rw [List.map_map,heq]
  have noise' (I : Finset α) (y : ℕ → Bool) (ans : List (Option Bool))
      (hi : ideal I) (hn : noisy (adaptB s bit B) spent h t z I y ans) :
      noisy B spent h t z (II y I) (yy y) (ans.map (Option.map (turn Bool.not (mode y)))) := by
    let word := ((B (hist (yy y) h)).map (turn s (mode y))).map (fun v => decide (v ∈ I))
    have oldWord : (B (hist (yy y) h)).map (fun v => decide (v ∈ II y I)) =
        word.map (turn Bool.not (mode y)) := by
      simp only [word, List.map_map]
      apply List.map_congr_left
      intro v _
      exact bit_mem s I (mode y) v
    change ans.length = _ ∧ _ at hn
    rw [adaptB_hist _ _ _ _ hh] at hn
    change ans.length = word.length ∧ _ at hn
    unfold noisy
    rw [oldWord, hs' y I hi]
    simpa only [List.length_map, erasures_same, errors_same] using hn
  refine ⟨adaptP s c bit P,adaptB s bit B, ?_,?_,?_,?_⟩
  · simpa [adaptP] using (Finset.mem_filter.mpr ⟨hc,hsc⟩ : c ∈ A.filter (fun v => s v = v))
  · intro u
    by_cases hu : u.isEmpty = true
    · simpa [adaptP,hu] using hc
    · simp only [adaptP, hu, Bool.false_eq_true, if_false]
      cases flag bit u <;> simp [turn,hP,← hA]
  · intro I y hi hsp hp
    rw [bw]
    exact (Nat.add_le_add_right (budget y) _).trans (hcost (II y I) (yy y) (hi' y I hi)
      (by simpa [hs' y I hi] using hsp) (hp' I y hi hp))
  · intro I J y ans hi hj hpI hpJ hnI hnJ
    have eq := hsound (II y I) (II y J) (yy y) _ (hi' y I hi) (hi' y J hj)
      (hp' I y hi hpI) (hp' J y hj hpJ) (noise' I y ans hi hnI) (noise' J y ans hj hnJ)
    cases e : mode y with
    | false => simpa [II,e,turn] using eq
    | true =>
      have deq : reflect s I = reflect s J := by simpa [II,e,turn] using eq
      simpa [reflect_twice s hs] using congrArg (reflect s) deq

end PEqualNP.Outside.L_lib_2390_aux

theorem PEqualNP.Outside.L_lib_2390 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let X := Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (s : X → X), (∀ x, s (s x) = x) → (∀ x y, le x y ↔ le (s y) (s x)) →
  let dual := fun (I : U) => Finset.univ.filter (fun x => s x ∉ I)
  ∀ (A : U) (p w : X → Nat) (spent : U → Nat),
    (∀ x, x ∈ A ↔ s x ∈ A) → (∀ x, p (s x) = p x ∧ w (s x) = w x) →
    (∀ I, ideal I → spent (dual I) = spent I) →
    (∀ x ∈ A, ∃ c ∈ A, s c = c ∧ p c ≤ p x ∧ (le x c ∨ le c x)) →
    ∀ h t z q : Nat, 0 < h →
      let hist := fun (y : Nat → Bool) (i : Nat) => List.ofFn (fun j : Fin i => y j.val)
      let works := fun (roots : U) => ∃ (P : List Bool → X) (B : List Bool → List X),
        P [] ∈ roots ∧ (∀ u, P u ∈ A) ∧
        (let path := fun (I : U) (y : Nat → Bool) => ∀ i : Fin h,
           y i.val = decide (P (hist y i.val) ∈ I)
         let noisy := fun (I : U) (y : Nat → Bool) (ans : List (Option Bool)) =>
           let word := (B (hist y h)).map (fun x => decide (x ∈ I))
           ans.length = word.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
             spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
         (∀ (I : U) (y : Nat → Bool), ideal I → spent I ≤ t → path I y →
           (∑ i : Fin h, p (P (hist y i.val))) + ((B (hist y h)).map w).sum ≤ q) ∧
         ∀ (I J : U) (y : Nat → Bool) (ans : List (Option Bool)), ideal I → ideal J →
           path I y → path J y → noisy I y ans → noisy J y ans → I = J)
      works A ↔ works (A.filter (fun x => s x = x)) := by
  classical
  dsimp only
  intro n le _ _ _ s hs hrev A p w spent ha hw hspent hchoose h t z q hh
  have hsp (I : Finset (Fin n)) (hi : ∀ x y, le x y → y ∈ I → x ∈ I) :
      spent (PEqualNP.Outside.L_lib_2390_aux.reflect s I) = spent I := by
    convert hspent I hi using 2
    ext x
    simp [PEqualNP.Outside.L_lib_2390_aux.reflect]
  have H := PEqualNP.Outside.L_lib_2390_aux.transfer le s hs hrev A p w spent ha hw hsp hchoose h t z q hh
  have irrelevance (prop : Prop) (a b : Decidable prop) : @decide prop a = @decide prop b :=
    congrArg (fun d => @decide prop d) (Subsingleton.elim a b)
  convert! H using 0 <;>
    simp only [PEqualNP.Outside.L_lib_2390_aux.works, PEqualNP.Outside.L_lib_2390_aux.noisy,
      PEqualNP.Outside.L_lib_2390_aux.path, PEqualNP.Outside.L_lib_2390_aux.hist] <;>
    congr! <;> exact irrelevance _ _ _
