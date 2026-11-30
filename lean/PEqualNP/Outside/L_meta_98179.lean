import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98179
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
def one : Sig := BitVec.allOnes 64
def bit (r : Nat) (a : Sig) : Bool := a.getLsbD r
def bin (d : Bool) (a b : Sig) : Sig := if d then a ||| b else a &&& b
def proper (a : Sig) : Prop := a ≠ 0 ∧ a ≠ one
instance : DecidablePred proper := fun a => by unfold proper; infer_instance
def isConstB (a : Sig) : Bool := a == 0 || a == one

theorem bit_ext {a b : Sig} (h : ∀ r, r < 64 → bit r a = bit r b) : a = b :=
  BitVec.eq_of_getLsbD_eq h
theorem bit_zero (r : Nat) : bit r 0 = false := by simp [bit]
theorem bit_one {r : Nat} (h : r < 64) : bit r one = true := by
  simp only [bit, one, BitVec.getLsbD_allOnes]; simp [h]
theorem bit_ge {r : Nat} (h : 64 ≤ r) (a : Sig) : bit r a = false := by
  simp only [bit]; exact BitVec.getLsbD_of_ge a r h
theorem bit_and (r : Nat) (a b : Sig) : bit r (a &&& b) = (bit r a && bit r b) := by simp [bit]
theorem bit_or (r : Nat) (a b : Sig) : bit r (a ||| b) = (bit r a || bit r b) := by simp [bit]
theorem bit_not {r : Nat} (h : r < 64) (a : Sig) : bit r (~~~a) = !bit r a := by simp [bit, h]
theorem bit_bin (r : Nat) (d : Bool) (a b : Sig) :
    bit r (bin d a b) = if d then (bit r a || bit r b) else (bit r a && bit r b) := by
  cases d <;> simp [bin, bit_and, bit_or]
theorem isConstB_false {a : Sig} (h : proper a) : isConstB a = false := by
  simp only [isConstB, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact h
theorem sep_bin {r s : Nat} {d : Bool} {a b : Sig} (h1 : bit r (bin d a b) = true)
    (h2 : bit s (bin d a b) = false) :
    (bit r a = true ∧ bit s a = false) ∨ (bit r b = true ∧ bit s b = false) := by
  rw [bit_bin] at h1 h2
  revert h1 h2
  generalize bit r a = x1
  generalize bit s a = x2
  generalize bit r b = x3
  generalize bit s b = x4
  cases d <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp

def tbl (f : Fin 64 → Bool) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_tbl (f : Fin 64 → Bool) {r : Nat} (h : r < 64) : bit r (tbl f) = f ⟨r, h⟩ := by
  simp only [bit, tbl, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]
  simp [h]

def inpList : List Sig := [0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64,
  0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64]
def inp (j : Nat) : Sig := inpList.getD j 0
theorem bit_inp : ∀ r, r < 64 → ∀ j, j < 6 → bit r (inp j) = r.testBit j := by decide +kernel

def rowfix (v : Nat) (c : Bool) (r : Nat) : Nat := if c then r ||| 2 ^ v else r &&& (63 - 2 ^ v)
def restr (v : Nat) (c : Bool) (a : Sig) : Sig := tbl fun r => bit (rowfix v c r.val) a
def mask (v : Nat) (c : Bool) : Sig := if c then inp v else ~~~(inp v)
theorem rowfix_lt : ∀ v, v < 6 → ∀ c : Bool, ∀ r, r < 64 → rowfix v c r < 64 := by decide
theorem rowfix_mask : ∀ v, v < 6 → ∀ c : Bool, ∀ r, r < 64 → bit (rowfix v c r) (mask v c) = true := by
  decide +kernel
theorem restr_inp : ∀ v, v < 6 → ∀ c : Bool, ∀ j, j < 6 →
    restr v c (inp j) = if j = v then (if c then one else 0) else inp j := by decide +kernel
theorem bit_restr {v : Nat} {c : Bool} {r : Nat} (h : r < 64) (a : Sig) :
    bit r (restr v c a) = bit (rowfix v c r) a := bit_tbl _ h
theorem restr_bin (v : Nat) (c : Bool) (d : Bool) (a b : Sig) :
    restr v c (bin d a b) = bin d (restr v c a) (restr v c b) := by
  apply bit_ext
  intro r hr
  rw [bit_restr hr, bit_bin, bit_bin, bit_restr hr, bit_restr hr]

def cst (M a : Sig) : Bool := (a &&& M == 0) || (a &&& M == M)
theorem cst_bits {M a : Sig} (h : cst M a = true) :
    (∀ r, bit r M = true → bit r a = false) ∨ (∀ r, bit r M = true → bit r a = true) := by
  simp only [cst, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · left
    intro r hr
    have := congrArg (bit r) h
    rw [bit_and, bit_zero, hr] at this
    simpa using this
  · right
    intro r hr
    have := congrArg (bit r) h
    rw [bit_and, hr] at this
    simpa using this
theorem bits_cst {M a : Sig}
    (h : (∀ r, bit r M = true → bit r a = false) ∨ (∀ r, bit r M = true → bit r a = true)) :
    cst M a = true := by
  simp only [cst, Bool.or_eq_true, beq_iff_eq]
  rcases h with h | h
  · left
    apply bit_ext
    intro r _
    rw [bit_and, bit_zero]
    cases hm : bit r M
    · simp
    · simp [h r hm]
  · right
    apply bit_ext
    intro r _
    rw [bit_and]
    cases hm : bit r M
    · simp
    · simp [h r hm]
theorem cst_bin {M a b : Sig} (d : Bool) (ha : cst M a = true) (hb : cst M b = true) :
    cst M (bin d a b) = true := by
  apply bits_cst
  rcases cst_bits ha with ha | ha <;> rcases cst_bits hb with hb | hb
  all_goals first
    | (left; intro r hr; rw [bit_bin, ha r hr, hb r hr]; cases d <;> rfl)
    | (right; intro r hr; rw [bit_bin, ha r hr, hb r hr]; cases d <;> rfl)
    | skip
  · cases d
    · left; intro r hr; rw [bit_bin, ha r hr, hb r hr]; rfl
    · right; intro r hr; rw [bit_bin, ha r hr, hb r hr]; rfl
  · cases d
    · left; intro r hr; rw [bit_bin, ha r hr, hb r hr]; rfl
    · right; intro r hr; rw [bit_bin, ha r hr, hb r hr]; rfl
theorem restr_cst {v : Nat} (hv : v < 6) {c : Bool} {a : Sig} (h : cst (mask v c) a = true) :
    restr v c a = 0 ∨ restr v c a = one := by
  rcases cst_bits h with h | h
  · left
    apply bit_ext
    intro r hr
    rw [bit_restr hr, bit_zero, h _ (rowfix_mask v hv c r hr)]
  · right
    apply bit_ext
    intro r hr
    rw [bit_restr hr, bit_one hr, h _ (rowfix_mask v hv c r hr)]

/-! Forward computations: a bank of tables grown one AND/OR gate at a time. -/

def Avail (bank : List Sig) (v : Sig) : Prop := v ∈ bank ∨ v = 0 ∨ v = one
def Reach (roots : List Sig) : Nat → List Sig → Prop
  | 0, c => c = roots
  | p + 1, c => ∃ bank d a b, Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = bank ++ [bin d a b]
def LowerF (roots : List Sig) (A B : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach roots p bank → Avail bank A → Avail bank B → L ≤ p
theorem lowerF_swap {roots : List Sig} {A B : Sig} {L : Nat} (h : LowerF roots A B L) :
    LowerF roots B A L :=
  fun p bank hr hb ha => h p bank hr ha hb
theorem avail_append {bank : List Sig} {v : Sig} (z : Sig) (h : Avail bank v) : Avail (bank ++ [z]) v :=
  h.imp (fun h => List.mem_append_left _ h) id
theorem avail_mem {bank : List Sig} {v : Sig} (h : Avail bank v) (hp : proper v) : v ∈ bank :=
  h.resolve_right (fun h => h.elim hp.1 hp.2)
theorem avail_degen_bin {bank : List Sig} {x y : Sig} (d : Bool) (hx : Avail bank x) (hy : Avail bank y)
    (hc : x = 0 ∨ x = one ∨ y = 0 ∨ y = one ∨ x = y) : Avail bank (bin d x y) := by
  have z : Avail bank 0 := Or.inr (Or.inl rfl)
  have o : Avail bank one := Or.inr (Or.inr rfl)
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · have e : bin d 0 y = (if d then y else 0) := by
      apply bit_ext; intro r hr; rw [bit_bin]; cases d <;> simp [bit]
    rw [e]; split
    · exact hy
    · exact z
  · have e : bin d one y = (if d then one else y) := by
      apply bit_ext; intro r hr; rw [bit_bin]; cases d <;> simp [bit_one hr]
    rw [e]; split
    · exact o
    · exact hy
  · have e : bin d x 0 = (if d then x else 0) := by
      apply bit_ext; intro r hr; rw [bit_bin]; cases d <;> simp [bit]
    rw [e]; split
    · exact hx
    · exact z
  · have e : bin d x one = (if d then one else x) := by
      apply bit_ext; intro r hr; rw [bit_bin]; cases d <;> simp [bit_one hr]
    rw [e]; split
    · exact o
    · exact hx
  · have e : bin d x x = x := by
      apply bit_ext; intro r hr; cases d <;> simp [bit_bin]
    rw [e]; exact hx

/-! Live runs: the set of tables still to be read, from the roots to the two targets. -/

structure Step where
  a : Sig
  b : Sig
  d : Bool
  U : Finset Sig

def RunL (fin : Finset Sig) : Finset Sig → List Step → Prop
  | S, [] => S = fin
  | S, st :: rest => S = insert st.a (insert st.b st.U) ∧ proper st.a ∧ proper st.b ∧ st.a ≠ st.b ∧
      bin st.d st.a st.b ∉ S ∧ RunL fin (insert (bin st.d st.a st.b) st.U) rest

theorem run_proper {fin : Finset Sig} (hf : ∀ t ∈ fin, proper t) :
    ∀ {S : Finset Sig} {steps : List Step}, RunL fin S steps → ∀ a ∈ S, proper a
  | S, [], h => by intro a ha; exact hf a (h ▸ ha)
  | S, st :: rest, ⟨hS, pa, pb, _, _, tail⟩ => by
      intro x hx
      rw [hS] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact pa
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact pb
      exact run_proper hf tail x (Finset.mem_insert_of_mem hx)

theorem run_size {fin : Finset Sig} :
    ∀ {S : Finset Sig} {steps : List Step}, RunL fin S steps → S.card ≤ steps.length + fin.card
  | S, [], h => by
      have h' : S = fin := h
      simp [h']
  | S, st :: rest, ⟨hS, _, _, _, hg, tail⟩ => by
      have ih := run_size tail
      have hgU : bin st.d st.a st.b ∉ st.U := fun h =>
        hg (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      rw [Finset.card_insert_of_notMem hgU] at ih
      have h1 := Finset.card_insert_le st.a (insert st.b st.U)
      have h2 := Finset.card_insert_le st.b st.U
      rw [hS]
      simp only [List.length_cons]
      omega

theorem run_cover {fin : Finset Sig} {r s : Nat} (hfin : ∃ t ∈ fin, bit r t = true ∧ bit s t = false) :
    ∀ {S : Finset Sig} {steps : List Step}, RunL fin S steps → ∃ a ∈ S, bit r a = true ∧ bit s a = false
  | S, [], h => by subst h; exact hfin
  | S, st :: rest, ⟨hS, _, _, _, _, tail⟩ => by
      obtain ⟨v, hv, h1, h2⟩ := run_cover hfin tail
      rw [hS]
      rcases Finset.mem_insert.mp hv with rfl | hu
      · rcases sep_bin h1 h2 with h | h
        · exact ⟨st.a, Finset.mem_insert_self _ _, h⟩
        · exact ⟨st.b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
      · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), h1, h2⟩

def constCount (M : Sig) (steps : List Step) : Nat := steps.countP fun st => cst M st.a || cst M st.b

theorem run_cst {fin : Finset Sig} {M : Sig} (hfin : ∀ t ∈ fin, cst M t = false) :
    ∀ {S : Finset Sig} {steps : List Step}, RunL fin S steps →
      (S.filter fun a => cst M a = true).card ≤ constCount M steps
  | S, [], h => by
      have h' : S = fin := h
      subst h'
      simp only [constCount, List.countP_nil, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp [hfin x hx]
  | S, st :: rest, ⟨hS, _, _, _, hg, tail⟩ => by
      have ih := run_cst hfin tail
      have hgU : bin st.d st.a st.b ∉ st.U := fun h =>
        hg (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have hle : (st.U.filter fun a => cst M a = true).card ≤
          ((insert (bin st.d st.a st.b) st.U).filter fun a => cst M a = true).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      have cc : constCount M (st :: rest) = constCount M rest + (if (cst M st.a || cst M st.b) = true then 1 else 0) := by
        simp only [constCount, List.countP_cons]
      rw [cc]
      have mem : ∀ x ∈ S.filter (fun a => cst M a = true),
          (x = st.a ∧ cst M st.a = true) ∨ (x = st.b ∧ cst M st.b = true) ∨ x ∈ st.U.filter (fun a => cst M a = true) := by
        intro x hx
        rw [Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_insert] at hx
        obtain ⟨hx | hx | hx, hp⟩ := hx
        · subst hx; exact Or.inl ⟨rfl, hp⟩
        · subst hx; exact Or.inr (Or.inl ⟨rfl, hp⟩)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hx, hp⟩))
      cases ha : cst M st.a <;> cases hb : cst M st.b
      · have sub : S.filter (fun a => cst M a = true) ⊆ st.U.filter (fun a => cst M a = true) := by
          intro x hx
          rcases mem x hx with ⟨_, h⟩ | ⟨_, h⟩ | h
          · rw [ha] at h; exact absurd h (by decide)
          · rw [hb] at h; exact absurd h (by decide)
          · exact h
        have := Finset.card_le_card sub
        simp only [Bool.or_false, Bool.false_eq_true, ite_false]
        omega
      · have sub : S.filter (fun a => cst M a = true) ⊆ insert st.b (st.U.filter (fun a => cst M a = true)) := by
          intro x hx
          rcases mem x hx with ⟨_, h⟩ | ⟨e, _⟩ | h
          · rw [ha] at h; exact absurd h (by decide)
          · rw [e]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem h
        have := Finset.card_le_card sub
        have := Finset.card_insert_le st.b (st.U.filter fun a => cst M a = true)
        simp only [Bool.false_or, ite_true]
        omega
      · have sub : S.filter (fun a => cst M a = true) ⊆ insert st.a (st.U.filter (fun a => cst M a = true)) := by
          intro x hx
          rcases mem x hx with ⟨e, _⟩ | ⟨_, h⟩ | h
          · rw [e]; exact Finset.mem_insert_self _ _
          · rw [hb] at h; exact absurd h (by decide)
          · exact Finset.mem_insert_of_mem h
        have := Finset.card_le_card sub
        have := Finset.card_insert_le st.a (st.U.filter fun a => cst M a = true)
        simp only [Bool.true_or, ite_true]
        omega
      · have sub : S.filter (fun a => cst M a = true) ⊆
            insert st.a (insert st.b (st.U.filter (fun a => cst M a = true))) := by
          intro x hx
          rcases mem x hx with ⟨e, _⟩ | ⟨e, _⟩ | h
          · rw [e]; exact Finset.mem_insert_self _ _
          · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
        have hgc : cst M (bin st.d st.a st.b) = true := cst_bin st.d ha hb
        have e : ((insert (bin st.d st.a st.b) st.U).filter fun a => cst M a = true) =
            insert (bin st.d st.a st.b) (st.U.filter fun a => cst M a = true) := by
          rw [Finset.filter_insert, if_pos hgc]
        have hn : bin st.d st.a st.b ∉ st.U.filter fun a => cst M a = true :=
          fun h => hgU (Finset.mem_filter.mp h).1
        rw [e, Finset.card_insert_of_notMem hn] at ih
        have := Finset.card_le_card sub
        have h1 := Finset.card_insert_le st.a (insert st.b (st.U.filter fun a => cst M a = true))
        have h2 := Finset.card_insert_le st.b (st.U.filter fun a => cst M a = true)
        simp only [Bool.true_or, ite_true]
        omega

/-! From a forward computation to a live run, gate by gate from the last one. -/

theorem reach_run {roots : List Sig} {fin : Finset Sig} (pf : ∀ t ∈ fin, proper t) :
    ∀ {p : Nat} {bank : List Sig}, Reach roots p bank → ∀ {S : Finset Sig} {steps : List Step},
      RunL fin S steps → (∀ a ∈ S, a ∈ bank) →
      ∃ S' steps', RunL fin S' steps' ∧ steps'.length ≤ p + steps.length ∧ ∀ a ∈ S', a ∈ roots
  | 0, bank, h, S, steps, run, sub => ⟨S, steps, run, by omega, fun a ha => h ▸ sub a ha⟩
  | p + 1, _, ⟨bank, d, a, b, h, ha, hb, rfl⟩, S, steps, run, sub => by
      classical
      by_cases hz : bin d a b ∈ S ∧ bin d a b ∉ bank
      · obtain ⟨zS, zb⟩ := hz
        have zp := run_proper pf run _ zS
        have nd : ¬(a = 0 ∨ a = one ∨ b = 0 ∨ b = one ∨ a = b) := fun hc =>
          zb (avail_mem (avail_degen_bin d ha hb hc) zp)
        simp only [not_or] at nd
        obtain ⟨a0, a1, b0, b1, hab⟩ := nd
        have am : a ∈ bank := avail_mem ha ⟨a0, a1⟩
        have bm : b ∈ bank := avail_mem hb ⟨b0, b1⟩
        have run' : RunL fin (insert a (insert b (S.erase (bin d a b))))
            (⟨a, b, d, S.erase (bin d a b)⟩ :: steps) := by
          refine ⟨rfl, ⟨a0, a1⟩, ⟨b0, b1⟩, hab, ?_, ?_⟩
          · dsimp only
            intro hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact zb (by rw [e]; exact am)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact zb (by rw [e]; exact bm)
            exact Finset.notMem_erase _ _ hm
          · show RunL fin (insert (bin d a b) (S.erase (bin d a b))) steps
            rw [Finset.insert_erase zS]
            exact run
        have sub' : ∀ x ∈ insert a (insert b (S.erase (bin d a b))), x ∈ bank := by
          intro x hx
          rcases Finset.mem_insert.mp hx with e | hx
          · rw [e]; exact am
          rcases Finset.mem_insert.mp hx with e | hx
          · rw [e]; exact bm
          obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
          rcases List.mem_append.mp (sub x hxS) with h' | h'
          · exact h'
          · exact absurd (by simpa using h') hne
        obtain ⟨S', st', r', l', s'⟩ := reach_run pf h run' sub'
        exact ⟨S', st', r', by simp only [List.length_cons] at l'; omega, s'⟩
      · have sub' : ∀ x ∈ S, x ∈ bank := by
          intro x hx
          rcases List.mem_append.mp (sub x hx) with h' | h'
          · exact h'
          · have e : x = bin d a b := by simpa using h'
            subst e
            by_contra hn
            exact hz ⟨hx, hn⟩
        obtain ⟨S', st', r', l', s'⟩ := reach_run pf h run sub'
        exact ⟨S', st', r', by omega, s'⟩

/-! The search over live runs, as a Boolean function checked by the kernel. -/

def kept (k : Bool) (a : Sig) (xs : List Sig) : List Sig := if k then a :: xs else xs
def child (S : List Sig) (a b : Sig) (d ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((S.erase a).erase b))
def finSize (A B : Sig) : Nat := if A = B then 1 else 2
def finCheck (A B : Sig) (S : List Sig) : Bool :=
  S.contains A && S.contains B && S.length == finSize A B
def sepMask (r : Nat) : List Sig → Sig
  | [] => 0
  | a :: S => if bit r a then sepMask r S ||| ~~~a else sepMask r S
def coverOK (S : List Sig) (t : Sig) : Bool :=
  (List.range 64).all fun r => !bit r t || (sepMask r S ||| t == one)
def pruned (S : List Sig) (rs : List (Sig × Nat)) : Bool :=
  rs.any fun q => decide (q.2 ≤ S.countP fun a => cst q.1 a)
def stepRules (rs : List (Sig × Nat)) (a b : Sig) : List (Sig × Nat) :=
  rs.map fun q => (q.1, q.2 - if cst q.1 a || cst q.1 b then 1 else 0)

def search (A B : Sig) : Nat → List Sig → List (Sig × Nat) → Bool
  | 0, S, rs => pruned S rs || !finCheck A B S
  | r + 1, S, rs => pruned S rs || (!finCheck A B S &&
      (!decide (S.length ≤ r + 1 + finSize A B) || !coverOK S A || !coverOK S B ||
        S.all fun a => S.all fun b => a == b || [false, true].all fun d =>
          isConstB (bin d a b) || S.contains (bin d a b) ||
            [false, true].all fun ka => [false, true].all fun kb =>
              search A B r (child S a b d ka kb) (stepRules rs a b)))

theorem mem_rest {S : List Sig} (hn : S.Nodup) {a b x : Sig} :
    x ∈ (S.erase a).erase b ↔ x ≠ b ∧ x ≠ a ∧ x ∈ S := by
  rw [(hn.erase a).mem_erase_iff, hn.mem_erase_iff]

theorem child_spec {S : List Sig} {U : Finset Sig} {a b : Sig} (d : Bool) (hn : S.Nodup)
    (hS : S.toFinset = insert a (insert b U)) (hab : a ≠ b) (hg : bin d a b ∉ S.toFinset) :
    (child S a b d (decide (a ∈ U)) (decide (b ∈ U))).Nodup ∧
    (child S a b d (decide (a ∈ U)) (decide (b ∈ U))).toFinset = insert (bin d a b) U := by
  have inS : ∀ x, x ∈ S ↔ x = a ∨ x = b ∨ x ∈ U := by
    intro x
    rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
  have rn : ((S.erase a).erase b).Nodup := (hn.erase a).erase b
  have ar : a ∉ (S.erase a).erase b := fun h => ((mem_rest hn).mp h).2.1 rfl
  have br : b ∉ (S.erase a).erase b := fun h => ((mem_rest hn).mp h).1 rfl
  have ga : bin d a b ≠ a := fun h => hg (List.mem_toFinset.mpr ((inS _).mpr (Or.inl h)))
  have gb : bin d a b ≠ b := fun h => hg (List.mem_toFinset.mpr ((inS _).mpr (Or.inr (Or.inl h))))
  have gr : bin d a b ∉ (S.erase a).erase b := fun h => hg (List.mem_toFinset.mpr ((mem_rest hn).mp h).2.2)
  constructor
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      simp only [kept] at h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · exact ga h
        split at h
        · rcases List.mem_cons.mp h with h | h
          · exact gb h
          · exact gr h
        · exact gr h
      · split at h
        · rcases List.mem_cons.mp h with h | h
          · exact gb h
          · exact gr h
        · exact gr h
    · simp only [kept]
      split
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · split
          · intro h
            rcases List.mem_cons.mp h with h | h
            · exact hab h
            · exact ar h
          · exact ar
        · split
          · exact List.nodup_cons.mpr ⟨br, rn⟩
          · exact rn
      · split
        · exact List.nodup_cons.mpr ⟨br, rn⟩
        · exact rn
  · ext x
    simp only [child, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, kept]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        split at h
        · rename_i ka
          rcases List.mem_cons.mp h with h | h
          · subst h; simpa using ka
          split at h
          · rename_i kb
            rcases List.mem_cons.mp h with h | h
            · subst h; simpa using kb
            · obtain ⟨xb, xa, xS⟩ := (mem_rest hn).mp h
              rcases (inS x).mp xS with h | h | h
              · exact absurd h xa
              · exact absurd h xb
              · exact h
          · obtain ⟨xb, xa, xS⟩ := (mem_rest hn).mp h
            rcases (inS x).mp xS with h | h | h
            · exact absurd h xa
            · exact absurd h xb
            · exact h
        · split at h
          · rename_i kb
            rcases List.mem_cons.mp h with h | h
            · subst h; simpa using kb
            · obtain ⟨xb, xa, xS⟩ := (mem_rest hn).mp h
              rcases (inS x).mp xS with h | h | h
              · exact absurd h xa
              · exact absurd h xb
              · exact h
          · obtain ⟨xb, xa, xS⟩ := (mem_rest hn).mp h
            rcases (inS x).mp xS with h | h | h
            · exact absurd h xa
            · exact absurd h xb
            · exact h
    · rintro (h | h)
      · exact Or.inl h
      · right
        by_cases xa : x = a
        · subst xa
          simp [h]
        by_cases xb : x = b
        · subst xb
          have : (if decide (x ∈ U) = true then x :: (S.erase a).erase x else (S.erase a).erase x) =
              x :: (S.erase a).erase x := by simp [h]
          split <;> simp_all
        have hr : x ∈ (S.erase a).erase b := (mem_rest hn).mpr ⟨xb, xa, (inS x).mpr (Or.inr (Or.inr h))⟩
        split <;> split <;> simp_all

theorem finCheck_of {A B : Sig} {S : List Sig} (hn : S.Nodup) (h : S.toFinset = {A, B}) :
    finCheck A B S = true := by
  have hA : A ∈ S := List.mem_toFinset.mp (h ▸ Finset.mem_insert_self _ _)
  have hB : B ∈ S := List.mem_toFinset.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hl : S.length = ({A, B} : Finset Sig).card := by rw [← h, List.toFinset_card_of_nodup hn]
  have hc : ({A, B} : Finset Sig).card = finSize A B := by
    unfold finSize
    split
    · rename_i e; subst e; simp
    · rename_i e; exact Finset.card_pair e
  simp [finCheck, hA, hB, hl, hc]

theorem sepMask_bit {r s : Nat} (hs : s < 64) :
    ∀ {S : List Sig} {a : Sig}, a ∈ S → bit r a = true → bit s a = false → bit s (sepMask r S) = true
  | x :: S, a, ha, h1, h2 => by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp only [sepMask, h1, if_true, bit_or, bit_not hs, h2, Bool.not_false, Bool.or_true]
      · have ih := sepMask_bit hs ha h1 h2
        simp only [sepMask]
        split
        · rw [bit_or, ih, Bool.true_or]
        · exact ih

theorem coverOK_of {S : List Sig} {t : Sig}
    (h : ∀ r s, bit r t = true → bit s t = false → ∃ a ∈ S, bit r a = true ∧ bit s a = false) :
    coverOK S t = true := by
  unfold coverOK
  rw [List.all_eq_true]
  intro r _
  cases ht : bit r t
  · rfl
  · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
    apply bit_ext
    intro s hs
    rw [bit_or, bit_one hs]
    cases hst : bit s t
    · obtain ⟨a, ha, h1, h2⟩ := h r s ht hst
      rw [sepMask_bit hs ha h1 h2, Bool.true_or]
    · rw [Bool.or_true]

theorem countP_card {S : List Sig} (hn : S.Nodup) (M : Sig) :
    S.countP (fun a => cst M a) = (S.toFinset.filter fun a => cst M a = true).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]

theorem search_sound {A B : Sig} (hA : proper A) (hB : proper B) :
    ∀ (r : Nat) (S : List Sig) (rs : List (Sig × Nat)) (steps : List Step),
      search A B r S rs = true → S.Nodup → RunL {A, B} S.toFinset steps → steps.length ≤ r →
      (∀ q ∈ rs, cst q.1 A = false ∧ cst q.1 B = false ∧ constCount q.1 steps < q.2) → False := by
  have pf : ∀ t ∈ ({A, B} : Finset Sig), proper t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hA
    · rw [Finset.mem_singleton.mp ht]; exact hB
  have notPruned : ∀ (S : List Sig) (rs : List (Sig × Nat)) (steps : List Step), S.Nodup →
      RunL {A, B} S.toFinset steps →
      (∀ q ∈ rs, cst q.1 A = false ∧ cst q.1 B = false ∧ constCount q.1 steps < q.2) →
      pruned S rs = false := by
    intro S rs steps hn run hq
    simp only [pruned, List.any_eq_false, decide_eq_true_eq, not_le]
    intro q hmq
    obtain ⟨qa, qb, qc⟩ := hq q hmq
    have fin0 : ∀ t ∈ ({A, B} : Finset Sig), cst q.1 t = false := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact qa
      · rw [Finset.mem_singleton.mp ht]; exact qb
    have := run_cst fin0 run
    rw [countP_card hn]
    omega
  intro r
  induction r with
  | zero =>
    intro S rs steps hs hn run len hq
    simp only [search, notPruned S rs steps hn run hq, Bool.false_or, Bool.not_eq_true'] at hs
    cases steps with
    | nil => rw [finCheck_of hn run] at hs; exact Bool.noConfusion hs
    | cons st rest => simp at len
  | succ r ih =>
    intro S rs steps hs hn run len hq
    simp only [search, notPruned S rs steps hn run hq, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true'] at hs
    obtain ⟨hf, hs⟩ := hs
    cases steps with
    | nil => rw [finCheck_of hn run] at hf; exact Bool.noConfusion hf
    | cons st rest =>
      have size := run_size run
      rw [List.toFinset_card_of_nodup hn] at size
      have hc : ({A, B} : Finset Sig).card = finSize A B := by
        unfold finSize
        split
        · rename_i e; subst e; simp
        · rename_i e; exact Finset.card_pair e
      have sz : decide (S.length ≤ r + 1 + finSize A B) = true := by
        simp only [List.length_cons] at size len
        rw [decide_eq_true_eq]
        omega
      have cov : ∀ t ∈ ({A, B} : Finset Sig), coverOK S t = true := by
        intro t ht
        apply coverOK_of
        intro x y hx hy
        obtain ⟨a, ha, h1, h2⟩ := run_cover ⟨t, ht, hx, hy⟩ run
        exact ⟨a, List.mem_toFinset.mp ha, h1, h2⟩
      rw [sz, cov A (Finset.mem_insert_self _ _),
        cov B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at hs
      simp only [Bool.not_true, Bool.false_or] at hs
      obtain ⟨hS, pa, pb, hab, hg, tail⟩ := run
      have aS : st.a ∈ S := List.mem_toFinset.mp (hS ▸ Finset.mem_insert_self _ _)
      have bS : st.b ∈ S :=
        List.mem_toFinset.mp (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h1 := (List.all_eq_true.mp hs) st.a aS
      have h2 := (List.all_eq_true.mp h1) st.b bS
      have hne : (st.a == st.b) = false := beq_eq_false_iff_ne.mpr hab
      rw [hne, Bool.false_or] at h2
      have h3 := (List.all_eq_true.mp h2) st.d (by cases st.d <;> simp)
      have gp : proper (bin st.d st.a st.b) := run_proper pf tail _ (Finset.mem_insert_self _ _)
      have gS : S.contains (bin st.d st.a st.b) = false := by
        simpa [List.contains_iff_mem] using fun h => hg (List.mem_toFinset.mpr h)
      rw [isConstB_false gp, gS] at h3
      simp only [Bool.false_or] at h3
      have h4 := (List.all_eq_true.mp h3) (decide (st.a ∈ st.U)) (by cases decide (st.a ∈ st.U) <;> simp)
      have h5 := (List.all_eq_true.mp h4) (decide (st.b ∈ st.U)) (by cases decide (st.b ∈ st.U) <;> simp)
      obtain ⟨cn, cf⟩ := child_spec st.d hn hS hab hg
      apply ih _ _ rest h5 cn (cf ▸ tail) (by simp only [List.length_cons] at len; omega)
      intro q hmq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hmq
      obtain ⟨qa, qb, qc⟩ := hq q0 hq0
      refine ⟨qa, qb, ?_⟩
      simp only [constCount, List.countP_cons] at qc ⊢
      by_cases hh : (cst q0.1 st.a || cst q0.1 st.b) = true
      · simp only [hh, if_true] at qc ⊢
        omega
      · simp only [hh, if_false, Bool.false_eq_true] at qc ⊢
        omega

def essCheck (A B : Sig) (V : List Nat) (W : List (Nat × Nat)) : Bool :=
  V.all fun j => W.any fun p => p.1 == j &&
    (bit p.2 (inp j) && !bit (p.2 - 2 ^ j) (inp j) &&
      ((bit p.2 A && !bit (p.2 - 2 ^ j) A) || (bit p.2 B && !bit (p.2 - 2 ^ j) B)) &&
      V.all fun u => u == j || !(bit p.2 (inp u) && !bit (p.2 - 2 ^ j) (inp u)))

theorem ess_sound {A B : Sig} {V : List Nat} {W : List (Nat × Nat)} (h : essCheck A B V W = true) :
    ∀ j ∈ V, ∃ r s, bit r (inp j) = true ∧ bit s (inp j) = false ∧
      ((bit r A = true ∧ bit s A = false) ∨ (bit r B = true ∧ bit s B = false)) ∧
      ∀ u ∈ V, u ≠ j → ¬(bit r (inp u) = true ∧ bit s (inp u) = false) := by
  intro j hj
  have h1 := List.all_eq_true.mp h j hj
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h1
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true] at hp
  obtain ⟨e, ⟨⟨i1, i2⟩, i3⟩, i4⟩ := hp
  subst e
  refine ⟨p.2, p.2 - 2 ^ p.1, i1, i2, ?_, ?_⟩
  · rcases i3 with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inl ⟨x, y⟩
    · exact Or.inr ⟨x, y⟩
  · intro u hu hne ⟨x, y⟩
    rcases i4 u hu with e | e
    · exact hne e
    · simp [x, y] at e

theorem lower_of_search {A B : Sig} {V : List Nat} {W : List (Nat × Nat)} {k : Nat}
    {rs : List (Sig × Nat)} (hA : proper A) (hB : proper B) (hV : (V.map inp).Nodup)
    (hE : essCheck A B V W = true)
    (hR : ∀ q ∈ rs, cst q.1 A = false ∧ cst q.1 B = false ∧
      ∀ steps, RunL {A, B} (V.map inp).toFinset steps → steps.length ≤ k → constCount q.1 steps < q.2)
    (hS : search A B k (V.map inp) rs = true) : LowerF (V.map inp) A B (k + 1) := by
  intro p bank hr ha hb
  by_contra hlt
  have pf : ∀ t ∈ ({A, B} : Finset Sig), proper t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hA
    · rw [Finset.mem_singleton.mp ht]; exact hB
  have Am := avail_mem ha hA
  have Bm := avail_mem hb hB
  obtain ⟨S, steps, run, len, sub⟩ := reach_run pf hr (S := {A, B}) (steps := []) rfl (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Am
    · rw [Finset.mem_singleton.mp hx]; exact Bm)
  have eq : S = (V.map inp).toFinset := by
    ext x
    constructor
    · intro hx; exact List.mem_toFinset.mpr (sub x hx)
    · intro hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨r, s, i1, i2, i3, i4⟩ := ess_sound hE j hj
      have ex : ∃ t ∈ ({A, B} : Finset Sig), bit r t = true ∧ bit s t = false := by
        rcases i3 with h | h
        · exact ⟨A, Finset.mem_insert_self _ _, h⟩
        · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
      obtain ⟨a, haS, ar, as⟩ := run_cover ex run
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (sub a haS)
      by_cases hju : u = j
      · subst hju; exact haS
      · exact absurd ⟨ar, as⟩ (i4 u hu hju)
  subst eq
  exact search_sound hA hB k _ rs steps hS hV run (by simp only [List.length_nil] at len; omega)
    (fun q hq => ⟨(hR q hq).1, (hR q hq).2.1, (hR q hq).2.2 steps run (by simp only [List.length_nil] at len; omega)⟩)

theorem savings {fin : Finset Sig} {v : Nat} (hv : v < 6) {c : Bool} {roots : List Sig} :
    ∀ {S : Finset Sig} {steps : List Step} {p : Nat} {bank : List Sig}, RunL fin S steps →
      Reach roots p bank → (∀ a ∈ S, Avail bank (restr v c a)) →
      ∃ q bank', Reach roots q bank' ∧ (∀ t ∈ fin, Avail bank' (restr v c t)) ∧
        q + constCount (mask v c) steps ≤ p + steps.length
  | S, [], p, bank, run, hr, sup =>
      ⟨p, bank, hr, fun t ht => sup t ((show S = fin from run) ▸ ht), by simp [constCount]⟩
  | S, st :: rest, p, bank, ⟨hS, _, _, _, _, tail⟩, hr, sup => by
      have sa : Avail bank (restr v c st.a) := sup _ (hS ▸ Finset.mem_insert_self _ _)
      have sb : Avail bank (restr v c st.b) :=
        sup _ (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have sU : ∀ x ∈ st.U, Avail bank (restr v c x) := fun x hx =>
        sup _ (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
      have cc : constCount (mask v c) (st :: rest) = constCount (mask v c) rest +
          (if (cst (mask v c) st.a || cst (mask v c) st.b) = true then 1 else 0) := by
        simp only [constCount, List.countP_cons]
      rw [cc]
      by_cases hc : (cst (mask v c) st.a || cst (mask v c) st.b) = true
      · have hg : Avail bank (restr v c (bin st.d st.a st.b)) := by
          rw [restr_bin]
          apply avail_degen_bin _ sa sb
          rcases Bool.or_eq_true_iff.mp hc with h | h
          · rcases restr_cst hv h with e | e
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
          · rcases restr_cst hv h with e | e
            · exact Or.inr (Or.inr (Or.inl e))
            · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        obtain ⟨q, bank', h1, h2, h3⟩ := savings hv tail hr (by
          intro x hx
          rcases Finset.mem_insert.mp hx with e | hx
          · rw [e]; exact hg
          · exact sU x hx)
        refine ⟨q, bank', h1, h2, ?_⟩
        rw [if_pos hc]
        simp only [List.length_cons]
        omega
      · have hr' : Reach roots (p + 1) (bank ++ [restr v c (bin st.d st.a st.b)]) :=
          ⟨bank, st.d, _, _, hr, sa, sb, by rw [restr_bin]⟩
        obtain ⟨q, bank', h1, h2, h3⟩ := savings hv tail hr' (by
          intro x hx
          rcases Finset.mem_insert.mp hx with e | hx
          · rw [e]; exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
          · exact avail_append _ (sU x hx))
        refine ⟨q, bank', h1, h2, ?_⟩
        rw [if_neg hc]
        simp only [List.length_cons]
        omega

theorem rule_of_lower {A B A' B' : Sig} {V V' : List Nat} {v : Nat} {c : Bool} {k m L : Nat}
    (hv : v < 6) (hV : ∀ j ∈ V, j < 6) (hVe : V.erase v = V') (eA : restr v c A = A')
    (eB : restr v c B = B') (hL : k + 1 ≤ L + m) (hsub : LowerF (V'.map inp) A' B' L) :
    ∀ steps, RunL {A, B} (V.map inp).toFinset steps → steps.length ≤ k →
      constCount (mask v c) steps < m := by
  intro steps run len
  have sup : ∀ a ∈ (V.map inp).toFinset, Avail ((V.erase v).map inp) (restr v c a) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [restr_inp v hv c j (hV j hj)]
    split
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · rename_i hne
      exact Or.inl (List.mem_map_of_mem ((List.mem_erase_of_ne hne).mpr hj))
  obtain ⟨q, bank', hr, hav, hq⟩ := savings (c := c) hv run (show Reach ((V.erase v).map inp) 0 ((V.erase v).map inp) from rfl) sup
  subst hVe
  have := hsub q bank' hr (eA ▸ hav A (Finset.mem_insert_self _ _))
    (eB ▸ hav B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  omega

def AllRules (P : Sig × Nat → Prop) : List (Sig × Nat) → Prop
  | [] => True
  | q :: l => P q ∧ AllRules P l
theorem allRules_mem {P : Sig × Nat → Prop} : ∀ {l : List (Sig × Nat)}, AllRules P l → ∀ q ∈ l, P q
  | [], _, q, h => absurd h (List.not_mem_nil)
  | x :: l, ⟨hx, hl⟩, q, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact allRules_mem hl q h

/-! Circuits as forward computations on truth tables. -/

def gv (w : List Sig) (g : Gate) : Sig :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) one
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0
def execute (gs : List Gate) (w : List Sig) : List Sig := gs.foldl (fun l g => l ++ [gv l g]) w

theorem getD_avail (w : List Sig) (i : Nat) : Avail w (w.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (Or.inl rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem gv_step (w : List Sig) (g : Gate)
    (h : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∃ d a b, Avail w a ∧ Avail w b ∧ gv w g = bin d a b := by
  obtain ⟨o, l⟩ := g
  obtain ⟨ho, hl⟩ := h
  simp only at ho hl
  have c0 : Avail w 0 := Or.inr (Or.inl rfl)
  have c1 : Avail w one := Or.inr (Or.inr rfl)
  match l, hl with
  | [], _ =>
    rcases ho with rfl | rfl
    · exact ⟨false, one, one, c1, c1, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_and, bit_one hr]⟩
    · exact ⟨true, 0, 0, c0, c0, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_or]⟩
  | [i], _ =>
    rcases ho with rfl | rfl
    · exact ⟨false, w.getD i 0, w.getD i 0, getD_avail w i, getD_avail w i, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_and, bit_one hr]⟩
    · exact ⟨true, w.getD i 0, w.getD i 0, getD_avail w i, getD_avail w i, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_or, bit_zero]⟩
  | [i, j], _ =>
    rcases ho with rfl | rfl
    · exact ⟨false, w.getD i 0, w.getD j 0, getD_avail w i, getD_avail w j, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_and, bit_one hr]⟩
    · exact ⟨true, w.getD i 0, w.getD j 0, getD_avail w i, getD_avail w j, by
        apply bit_ext; intro r hr; simp [gv, bin, bit_or, bit_zero]⟩
  | _ :: _ :: _ :: _, hl => simp at hl

theorem execute_reach {roots : List Sig} : ∀ (gs : List Gate) {p : Nat} {w : List Sig}, Reach roots p w →
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    Reach roots (p + gs.length) (execute gs w)
  | [], p, w, h, _ => by simpa [execute] using h
  | g :: gs, p, w, h, hg => by
      obtain ⟨d, a, b, ha, hb, e⟩ := gv_step w g (hg g (by simp))
      have h' : Reach roots (p + 1) (w ++ [gv w g]) := ⟨w, d, a, b, h, ha, hb, by rw [e]⟩
      have := execute_reach gs h' (fun x hx => hg x (by simp [hx]))
      have e2 : p + 1 + gs.length = p + (g :: gs).length := by simp only [List.length_cons]; omega
      rw [e2] at this
      exact this

theorem b_read (r : Nat) (w : List Sig) (j : Nat) : (w.map (bit r)).getD j false = bit r (w.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => simp [bit]
  | some a => rfl

theorem bit_foldr_and {r : Nat} (hr : r < 64) :
    ∀ xs : List Sig, bit r (xs.foldr (· &&& ·) one) = (xs.map (bit r)).all id
  | [] => by simp [bit_one hr]
  | x :: xs => by rw [List.foldr_cons, bit_and, bit_foldr_and hr xs]; simp
theorem bit_foldr_or (r : Nat) :
    ∀ xs : List Sig, bit r (xs.foldr (· ||| ·) 0) = (xs.map (bit r)).any id
  | [] => by simp [bit]
  | x :: xs => by rw [List.foldr_cons, bit_or, bit_foldr_or r xs]; simp

theorem run_bit {r : Nat} (hr : r < 64) (g : Gate) (w : List Sig)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    bit r (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit r)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [b_read]
  rcases hg with h | h <;> simp only at h <;> subst h
  · simp only [gv, GateOp.eval, bit_foldr_and hr, List.map_map]
    rfl
  · simp only [gv, GateOp.eval, bit_foldr_or, List.map_map]
    rfl

theorem execute_bits {r : Nat} (hr : r < 64) (gs : List Gate) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    (execute gs w).map (bit r) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_cons, List.map_nil,
      run_bit hr g w (hg g (by simp))]

theorem ofFn_rows : ∀ r, r < 64 →
    List.ofFn (fun j : Fin 6 => r.testBit j.val) = ([0, 1, 2, 3, 4, 5].map inp).map (bit r) := by
  decide +kernel

theorem sum_rows : ∀ r, r < 64 →
    (Finset.univ.sum fun j : Fin 6 => if r.testBit j.val = true then 2 ^ j.val else 0) = r := by
  decide +kernel

/-! Lower bounds for the target pair and its restrictions, each by the checked search. -/


theorem P2 : LowerF ([4, 5].map inp) 0xffff000000000000#64 0xffff000000000000#64 1 :=
  lower_of_search (W := [(4, 48), (5, 48)]) (k := 0) (rs := [(mask 4 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffff00000000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffff0000ffff0000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P3 : LowerF ([4, 5].map inp) 0xffff000000000000#64 0xffffffffffff0000#64 2 :=
  lower_of_search (W := [(4, 16), (5, 32)]) (k := 1) (rs := [])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by intro q hq; simp at hq)
    (by decide +kernel)

theorem P4 : LowerF ([3, 5].map inp) 0xffffffff00000000#64 0xffffffffff00ff00#64 1 :=
  lower_of_search (W := [(3, 8), (5, 32)]) (k := 0) (rs := [(mask 3 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffff00000000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P5 : LowerF ([3, 4].map inp) 0xffff0000ffff0000#64 0xffffff00ffffff00#64 1 :=
  lower_of_search (W := [(3, 8), (4, 16)]) (k := 0) (rs := [(mask 3 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffff0000ffff0000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P6 : LowerF ([3, 4, 5].map inp) 0xffff000000000000#64 0xffffff00ff000000#64 4 :=
  lower_of_search (W := [(3, 24), (4, 24), (5, 40)]) (k := 3) (rs := [(mask 3 false, 3), (mask 3 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffff000000000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P2⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffffffffff0000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P3⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [3, 5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffffff00ff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P4⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [3, 4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffffff00ffffff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P5⟩
    )
    (by decide +kernel)

theorem P8 : LowerF ([2, 5].map inp) 0xf0f0f0f000000000#64 0xf0f0f0f0f0f0f0f0#64 1 :=
  lower_of_search (W := [(2, 4), (5, 36)]) (k := 0) (rs := [(mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P9 : LowerF ([2, 4].map inp) 0xf0f00000f0f00000#64 0xf0f0f0f0f0f0f0f0#64 1 :=
  lower_of_search (W := [(2, 4), (4, 20)]) (k := 0) (rs := [(mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P10 : LowerF ([2, 4, 5].map inp) 0xf0f0000000000000#64 0xf0f0f0f0f0f00000#64 4 :=
  lower_of_search (W := [(2, 20), (4, 20), (5, 36)]) (k := 3) (rs := [(mask 2 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffffffffff0000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P3⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P8⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P9⟩
    )
    (by decide +kernel)

theorem P11 : LowerF ([2, 5].map inp) 0xf0f0f0f000000000#64 0xf0f0f0f000000000#64 1 :=
  lower_of_search (W := [(2, 36), (5, 36)]) (k := 0) (rs := [(mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffff00000000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P12 : LowerF ([2, 3, 5].map inp) 0xf0f0f0f000000000#64 0xf0f0f0f0f000f000#64 3 :=
  lower_of_search (W := [(2, 12), (3, 12), (5, 36)]) (k := 2) (rs := [(mask 2 true, 2), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [3, 5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffffff00ff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P4⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f000000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P11⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P8⟩
    )
    (by decide +kernel)

theorem P13 : LowerF ([2, 4].map inp) 0xf0f00000f0f00000#64 0xf0f00000f0f00000#64 1 :=
  lower_of_search (W := [(2, 20), (4, 20)]) (k := 0) (rs := [(mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffff0000ffff0000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P14 : LowerF ([2, 3, 4].map inp) 0xf0f00000f0f00000#64 0xf0f0f000f0f0f000#64 3 :=
  lower_of_search (W := [(2, 12), (3, 12), (4, 20)]) (k := 2) (rs := [(mask 2 true, 2), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [3, 4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffffff00ffffff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P5⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f00000f0f00000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P13⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P9⟩
    )
    (by decide +kernel)

theorem P15 : LowerF ([2, 3, 4, 5].map inp) 0xf0f0000000000000#64 0xf0f0f000f0000000#64 6 :=
  lower_of_search (W := [(2, 28), (3, 28), (4, 28), (5, 44)]) (k := 5) (rs := [(mask 2 true, 2), (mask 3 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [3, 4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffff00ff000000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P6⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [2, 4, 5]) (A' := 0xf0f0000000000000#64) (B' := 0xf0f0f0f0f0f00000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P10⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [2, 3, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f000f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P12⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [2, 3, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f000f0f0f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P14⟩
    )
    (by decide +kernel)

theorem P17 : LowerF ([1, 5].map inp) 0xffffffffcccccccc#64 0xffffffffcccccccc#64 1 :=
  lower_of_search (W := [(1, 2), (5, 32)]) (k := 0) (rs := [(mask 1 false, 1), (mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffff00000000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P18 : LowerF ([1, 4].map inp) 0xffffccccffffcccc#64 0xffffccccffffcccc#64 1 :=
  lower_of_search (W := [(1, 2), (4, 16)]) (k := 0) (rs := [(mask 1 false, 1), (mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffff0000ffff0000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P19 : LowerF ([1, 4, 5].map inp) 0xffffcccccccccccc#64 0xffffcccccccccccc#64 2 :=
  lower_of_search (W := [(1, 2), (4, 48), (5, 48)]) (k := 1) (rs := [(mask 1 false, 1), (mask 4 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffff000000000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P2⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P17⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P18⟩
    )
    (by decide +kernel)

theorem P20 : LowerF ([1, 5].map inp) 0xcccccccccccccccc#64 0xffffffffcccccccc#64 1 :=
  lower_of_search (W := [(1, 2), (5, 32)]) (k := 0) (rs := [(mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P21 : LowerF ([1, 4].map inp) 0xcccccccccccccccc#64 0xffffccccffffcccc#64 1 :=
  lower_of_search (W := [(1, 2), (4, 16)]) (k := 0) (rs := [(mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P22 : LowerF ([1, 4, 5].map inp) 0xffffcccccccccccc#64 0xffffffffffffcccc#64 4 :=
  lower_of_search (W := [(1, 2), (4, 16), (5, 32)]) (k := 3) (rs := [(mask 1 false, 2), (mask 4 false, 3), (mask 5 false, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffffffffff0000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P3⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P20⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P21⟩
    )
    (by decide +kernel)

theorem P23 : LowerF ([1, 3].map inp) 0xcccccccccccccccc#64 0xffccffccffccffcc#64 1 :=
  lower_of_search (W := [(1, 2), (3, 8)]) (k := 0) (rs := [(mask 3 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P24 : LowerF ([1, 3, 5].map inp) 0xcccccccccccccccc#64 0xffccffcccccccccc#64 2 :=
  lower_of_search (W := [(1, 2), (3, 40), (5, 40)]) (k := 1) (rs := [(mask 3 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P20⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
    )
    (by decide +kernel)

theorem P25 : LowerF ([1, 3, 5].map inp) 0xffffffffcccccccc#64 0xffffffffffccffcc#64 2 :=
  lower_of_search (W := [(1, 2), (3, 8), (5, 32)]) (k := 1) (rs := [(mask 1 false, 1), (mask 3 false, 1), (mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [3, 5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffffff00ff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P4⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P17⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
    )
    (by decide +kernel)

theorem P26 : LowerF ([1, 3, 4].map inp) 0xcccccccccccccccc#64 0xffccccccffcccccc#64 2 :=
  lower_of_search (W := [(1, 2), (3, 24), (4, 24)]) (k := 1) (rs := [(mask 3 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P21⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
    )
    (by decide +kernel)

theorem P27 : LowerF ([1, 3, 4].map inp) 0xffffccccffffcccc#64 0xffffffccffffffcc#64 2 :=
  lower_of_search (W := [(1, 2), (3, 8), (4, 16)]) (k := 1) (rs := [(mask 1 false, 1), (mask 3 false, 1), (mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [3, 4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffffff00ffffff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P5⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P18⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
    )
    (by decide +kernel)

theorem P28 : LowerF ([1, 3, 4, 5].map inp) 0xffffcccccccccccc#64 0xffffffccffcccccc#64 5 :=
  lower_of_search (W := [(1, 2), (3, 24), (4, 24), (5, 40)]) (k := 4) (rs := [(mask 1 false, 1), (mask 3 false, 3), (mask 3 true, 1), (mask 4 false, 3), (mask 4 true, 3), (mask 5 false, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [3, 4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffff00ff000000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P6⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffcccccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P19⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffffffffffcccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P22⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1, 3, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffcccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P24⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 3, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffffccffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P25⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1, 3, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccccccffcccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P26⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 3, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffffccffffffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P27⟩
    )
    (by decide +kernel)

theorem P29 : LowerF ([1, 2].map inp) 0xcccccccccccccccc#64 0xfcfcfcfcfcfcfcfc#64 1 :=
  lower_of_search (W := [(1, 2), (2, 4)]) (k := 0) (rs := [(mask 2 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P30 : LowerF ([1, 2].map inp) 0xfcfcfcfcfcfcfcfc#64 0xfcfcfcfcfcfcfcfc#64 1 :=
  lower_of_search (W := [(1, 2), (2, 4)]) (k := 0) (rs := [(mask 1 false, 1), (mask 2 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := false) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P31 : LowerF ([1, 2, 5].map inp) 0xfcfcfcfccccccccc#64 0xfcfcfcfcfcfcfcfc#64 3 :=
  lower_of_search (W := [(1, 2), (2, 4), (5, 36)]) (k := 2) (rs := [(mask 1 false, 2), (mask 5 false, 2), (mask 5 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P8⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 2]) (A' := 0xfcfcfcfcfcfcfcfc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P30⟩
    )
    (by decide +kernel)

theorem P32 : LowerF ([1, 2, 4].map inp) 0xfcfcccccfcfccccc#64 0xfcfcfcfcfcfcfcfc#64 3 :=
  lower_of_search (W := [(1, 2), (2, 4), (4, 20)]) (k := 2) (rs := [(mask 1 false, 2), (mask 4 false, 2), (mask 4 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P9⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 2]) (A' := 0xfcfcfcfcfcfcfcfc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P30⟩
    )
    (by decide +kernel)

theorem P33 : LowerF ([1, 2, 4, 5].map inp) 0xfcfccccccccccccc#64 0xfcfcfcfcfcfccccc#64 6 :=
  lower_of_search (W := [(1, 2), (2, 20), (4, 20), (5, 36)]) (k := 5) (rs := [(mask 1 false, 2), (mask 2 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 4, 5]) (A' := 0xf0f0000000000000#64) (B' := 0xf0f0f0f0f0f00000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P10⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffffffffffcccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P22⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 2, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P31⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 2, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P32⟩
    )
    (by decide +kernel)

theorem P34 : LowerF ([1, 2, 5].map inp) 0xfcfcfcfccccccccc#64 0xfcfcfcfccccccccc#64 2 :=
  lower_of_search (W := [(1, 2), (2, 36), (5, 36)]) (k := 1) (rs := [(mask 1 false, 1), (mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f000000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P11⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P17⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 2]) (A' := 0xfcfcfcfcfcfcfcfc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P30⟩
    )
    (by decide +kernel)

theorem P35 : LowerF ([1, 2, 3].map inp) 0xcccccccccccccccc#64 0xfcccfcccfcccfccc#64 2 :=
  lower_of_search (W := [(1, 2), (2, 12), (3, 12)]) (k := 1) (rs := [(mask 2 true, 1), (mask 3 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
    )
    (by decide +kernel)

theorem P36 : LowerF ([1, 2, 3, 5].map inp) 0xfcfcfcfccccccccc#64 0xfcfcfcfcfcccfccc#64 4 :=
  lower_of_search (W := [(1, 2), (2, 12), (3, 12), (5, 36)]) (k := 3) (rs := [(mask 1 false, 1), (mask 2 true, 2), (mask 3 false, 2), (mask 3 true, 1), (mask 5 false, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 3, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f000f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P12⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 3, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffffccffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P25⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1, 2, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P34⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 2, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P31⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [1, 2, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcccfcccfcccfccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P35⟩
    )
    (by decide +kernel)

theorem P37 : LowerF ([1, 2, 4].map inp) 0xfcfcccccfcfccccc#64 0xfcfcccccfcfccccc#64 2 :=
  lower_of_search (W := [(1, 2), (2, 20), (4, 20)]) (k := 1) (rs := [(mask 1 false, 1), (mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f00000f0f00000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P13⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P18⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 2]) (A' := 0xfcfcfcfcfcfcfcfc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P30⟩
    )
    (by decide +kernel)

theorem P38 : LowerF ([1, 2, 3, 4].map inp) 0xfcfcccccfcfccccc#64 0xfcfcfcccfcfcfccc#64 4 :=
  lower_of_search (W := [(1, 2), (2, 12), (3, 12), (4, 20)]) (k := 3) (rs := [(mask 1 false, 1), (mask 2 true, 2), (mask 3 false, 2), (mask 3 true, 1), (mask 4 false, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 3, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f000f0f0f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P14⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 3, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffffccffffffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P27⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [1, 2, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcccccfcfccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P37⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 2, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P32⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [1, 2, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcccfcccfcccfccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P35⟩
    )
    (by decide +kernel)

theorem P39 : LowerF ([1, 2, 3, 4, 5].map inp) 0xfcfccccccccccccc#64 0xfcfcfcccfccccccc#64 7 :=
  lower_of_search (W := [(1, 2), (2, 28), (3, 28), (4, 28), (5, 44)]) (k := 6) (rs := [(mask 1 false, 1), (mask 2 true, 2), (mask 3 true, 1), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [2, 3, 4, 5]) (A' := 0xf0f0000000000000#64) (B' := 0xf0f0f000f0000000#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P15⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 3, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffffccffcccccc#64) (L := 5)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P28⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [1, 2, 4, 5]) (A' := 0xfcfccccccccccccc#64) (B' := 0xfcfcfcfcfcfccccc#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P33⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 2, 3, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfcfcccfccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P36⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 2, 3, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcfcccfcfcfccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P38⟩
    )
    (by decide +kernel)

theorem P41 : LowerF ([0, 5].map inp) 0xaaaaaaaa00000000#64 0xaaaaaaaaaaaaaaaa#64 1 :=
  lower_of_search (W := [(0, 1), (5, 33)]) (k := 0) (rs := [(mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P42 : LowerF ([0, 4].map inp) 0xaaaa0000aaaa0000#64 0xaaaaaaaaaaaaaaaa#64 1 :=
  lower_of_search (W := [(0, 1), (4, 17)]) (k := 0) (rs := [(mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P43 : LowerF ([0, 4, 5].map inp) 0xaaaa000000000000#64 0xaaaaaaaaaaaa0000#64 4 :=
  lower_of_search (W := [(0, 17), (4, 17), (5, 33)]) (k := 3) (rs := [(mask 0 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffffffffff0000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P3⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P41⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P42⟩
    )
    (by decide +kernel)

theorem P44 : LowerF ([0, 5].map inp) 0xaaaaaaaa00000000#64 0xaaaaaaaa00000000#64 1 :=
  lower_of_search (W := [(0, 33), (5, 33)]) (k := 0) (rs := [(mask 0 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffff00000000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P45 : LowerF ([0, 3, 5].map inp) 0xaaaaaaaa00000000#64 0xaaaaaaaaaa00aa00#64 3 :=
  lower_of_search (W := [(0, 9), (3, 9), (5, 33)]) (k := 2) (rs := [(mask 0 true, 2), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [3, 5]) (A' := 0xffffffff00000000#64) (B' := 0xffffffffff00ff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P4⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaa00000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P44⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P41⟩
    )
    (by decide +kernel)

theorem P46 : LowerF ([0, 4].map inp) 0xaaaa0000aaaa0000#64 0xaaaa0000aaaa0000#64 1 :=
  lower_of_search (W := [(0, 17), (4, 17)]) (k := 0) (rs := [(mask 0 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffff0000ffff0000#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P47 : LowerF ([0, 3, 4].map inp) 0xaaaa0000aaaa0000#64 0xaaaaaa00aaaaaa00#64 3 :=
  lower_of_search (W := [(0, 9), (3, 9), (4, 17)]) (k := 2) (rs := [(mask 0 true, 2), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [3, 4]) (A' := 0xffff0000ffff0000#64) (B' := 0xffffff00ffffff00#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P5⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaa0000aaaa0000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P46⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P42⟩
    )
    (by decide +kernel)

theorem P48 : LowerF ([0, 3, 4, 5].map inp) 0xaaaa000000000000#64 0xaaaaaa00aa000000#64 6 :=
  lower_of_search (W := [(0, 25), (3, 25), (4, 25), (5, 41)]) (k := 5) (rs := [(mask 0 true, 2), (mask 3 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [3, 4, 5]) (A' := 0xffff000000000000#64) (B' := 0xffffff00ff000000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P6⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 4, 5]) (A' := 0xaaaa000000000000#64) (B' := 0xaaaaaaaaaaaa0000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P43⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 3, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaa00aa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P45⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 3, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaa00aaaaaa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P47⟩
    )
    (by decide +kernel)

theorem P49 : LowerF ([0, 2].map inp) 0xa0a0a0a0a0a0a0a0#64 0xa0a0a0a0a0a0a0a0#64 1 :=
  lower_of_search (W := [(0, 5), (2, 5)]) (k := 0) (rs := [(mask 0 true, 1), (mask 2 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2]) (A' := 0xf0f0f0f0f0f0f0f0#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P50 : LowerF ([0, 2, 5].map inp) 0xa0a0a0a000000000#64 0xa0a0a0a0a0a0a0a0#64 2 :=
  lower_of_search (W := [(0, 5), (2, 5), (5, 37)]) (k := 1) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P8⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P41⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 2]) (A' := 0xa0a0a0a0a0a0a0a0#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P49⟩
    )
    (by decide +kernel)

theorem P51 : LowerF ([0, 2, 4].map inp) 0xa0a00000a0a00000#64 0xa0a0a0a0a0a0a0a0#64 2 :=
  lower_of_search (W := [(0, 5), (2, 5), (4, 21)]) (k := 1) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f0f0f0f0f0f0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P9⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P42⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 2]) (A' := 0xa0a0a0a0a0a0a0a0#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P49⟩
    )
    (by decide +kernel)

theorem P52 : LowerF ([0, 2, 4, 5].map inp) 0xa0a0000000000000#64 0xa0a0a0a0a0a00000#64 5 :=
  lower_of_search (W := [(0, 21), (2, 21), (4, 21), (5, 37)]) (k := 4) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 4, 5]) (A' := 0xf0f0000000000000#64) (B' := 0xf0f0f0f0f0f00000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P10⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 4, 5]) (A' := 0xaaaa000000000000#64) (B' := 0xaaaaaaaaaaaa0000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P43⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 2, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P50⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 2, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P51⟩
    )
    (by decide +kernel)

theorem P53 : LowerF ([0, 2, 5].map inp) 0xa0a0a0a000000000#64 0xa0a0a0a000000000#64 2 :=
  lower_of_search (W := [(0, 37), (2, 37), (5, 37)]) (k := 1) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f000000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P11⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaa00000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P44⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 2]) (A' := 0xa0a0a0a0a0a0a0a0#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P49⟩
    )
    (by decide +kernel)

theorem P54 : LowerF ([0, 2, 3, 5].map inp) 0xa0a0a0a000000000#64 0xa0a0a0a0a000a000#64 4 :=
  lower_of_search (W := [(0, 13), (2, 13), (3, 13), (5, 37)]) (k := 3) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 3, 5]) (A' := 0xf0f0f0f000000000#64) (B' := 0xf0f0f0f0f000f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P12⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 3, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaa00aa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P45⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 2, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a000000000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P53⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 2, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P50⟩
    )
    (by decide +kernel)

theorem P55 : LowerF ([0, 2, 4].map inp) 0xa0a00000a0a00000#64 0xa0a00000a0a00000#64 2 :=
  lower_of_search (W := [(0, 21), (2, 21), (4, 21)]) (k := 1) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f00000f0f00000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P13⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaa0000aaaa0000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P46⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 2]) (A' := 0xa0a0a0a0a0a0a0a0#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P49⟩
    )
    (by decide +kernel)

theorem P56 : LowerF ([0, 2, 3, 4].map inp) 0xa0a00000a0a00000#64 0xa0a0a000a0a0a000#64 4 :=
  lower_of_search (W := [(0, 13), (2, 13), (3, 13), (4, 21)]) (k := 3) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 3, 4]) (A' := 0xf0f00000f0f00000#64) (B' := 0xf0f0f000f0f0f000#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P14⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 3, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaa00aaaaaa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P47⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 2, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a00000a0a00000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P55⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 2, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P51⟩
    )
    (by decide +kernel)

theorem P57 : LowerF ([0, 2, 3, 4, 5].map inp) 0xa0a0000000000000#64 0xa0a0a000a0000000#64 7 :=
  lower_of_search (W := [(0, 29), (2, 29), (3, 29), (4, 29), (5, 45)]) (k := 6) (rs := [(mask 0 true, 1), (mask 2 true, 1), (mask 3 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [2, 3, 4, 5]) (A' := 0xf0f0000000000000#64) (B' := 0xf0f0f000f0000000#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P15⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 3, 4, 5]) (A' := 0xaaaa000000000000#64) (B' := 0xaaaaaa00aa000000#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P48⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 2, 4, 5]) (A' := 0xa0a0000000000000#64) (B' := 0xa0a0a0a0a0a00000#64) (L := 5)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P52⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 2, 3, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a0a000a000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P54⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 2, 3, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a0a000a0a0a000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P56⟩
    )
    (by decide +kernel)

theorem P58 : LowerF ([0, 1].map inp) 0x8888888888888888#64 0x8888888888888888#64 1 :=
  lower_of_search (W := [(0, 3), (1, 3)]) (k := 0) (rs := [(mask 0 true, 1), (mask 1 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1]) (A' := 0xcccccccccccccccc#64) (B' := 0xcccccccccccccccc#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P59 : LowerF ([0, 1].map inp) 0x8888888888888888#64 0xaaaaaaaaaaaaaaaa#64 1 :=
  lower_of_search (W := [(0, 1), (1, 3)]) (k := 0) (rs := [(mask 1 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := true) (V' := [0]) (A' := 0xaaaaaaaaaaaaaaaa#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 0)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          (fun _ _ _ _ _ => Nat.zero_le _)⟩
    )
    (by decide +kernel)

theorem P60 : LowerF ([0, 1, 5].map inp) 0x8888888888888888#64 0xaaaaaaaa88888888#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (5, 33)]) (k := 2) (rs := [(mask 0 true, 2), (mask 5 false, 2), (mask 5 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P20⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P61 : LowerF ([0, 1, 4].map inp) 0x8888888888888888#64 0xaaaa8888aaaa8888#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (4, 17)]) (k := 2) (rs := [(mask 0 true, 2), (mask 4 false, 2), (mask 4 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P21⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P62 : LowerF ([0, 1, 4, 5].map inp) 0xaaaa888888888888#64 0xaaaaaaaaaaaa8888#64 6 :=
  lower_of_search (W := [(0, 3), (1, 3), (4, 17), (5, 33)]) (k := 5) (rs := [(mask 0 true, 2), (mask 1 false, 2), (mask 4 false, 3), (mask 5 false, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffffffffffcccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P22⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 4, 5]) (A' := 0xaaaa000000000000#64) (B' := 0xaaaaaaaaaaaa0000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P43⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 5]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaa88888888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P60⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 4]) (A' := 0x8888888888888888#64) (B' := 0xaaaa8888aaaa8888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P61⟩
    )
    (by decide +kernel)

theorem P63 : LowerF ([0, 1, 3].map inp) 0x8888888888888888#64 0xaa88aa88aa88aa88#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 9)]) (k := 2) (rs := [(mask 0 true, 2), (mask 3 false, 2), (mask 3 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffccffccffcc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P23⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P64 : LowerF ([0, 1, 3, 5].map inp) 0x8888888888888888#64 0xaa88aa8888888888#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 41), (5, 41)]) (k := 3) (rs := [(mask 0 true, 2), (mask 3 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccffcccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P24⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 5]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaa88888888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P60⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 3]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa88aa88aa88#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P63⟩
    )
    (by decide +kernel)

theorem P65 : LowerF ([0, 1, 5].map inp) 0xaaaaaaaa88888888#64 0xaaaaaaaa88888888#64 2 :=
  lower_of_search (W := [(0, 3), (1, 3), (5, 33)]) (k := 1) (rs := [(mask 0 true, 1), (mask 1 false, 1), (mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P17⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaa00000000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P44⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
    )
    (by decide +kernel)

theorem P66 : LowerF ([0, 1, 5].map inp) 0xaaaaaaaa88888888#64 0xaaaaaaaaaaaaaaaa#64 2 :=
  lower_of_search (W := [(0, 1), (1, 3), (5, 33)]) (k := 1) (rs := [(mask 1 false, 1), (mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P41⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P67 : LowerF ([0, 1, 3, 5].map inp) 0xaaaaaaaa88888888#64 0xaaaaaaaaaa88aa88#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 9), (5, 33)]) (k := 3) (rs := [(mask 0 true, 2), (mask 1 false, 1), (mask 3 false, 2), (mask 3 true, 2), (mask 5 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3, 5]) (A' := 0xffffffffcccccccc#64) (B' := 0xffffffffffccffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P25⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 3, 5]) (A' := 0xaaaaaaaa00000000#64) (B' := 0xaaaaaaaaaa00aa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P45⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 1, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaa88888888#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P65⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P66⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 3]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa88aa88aa88#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P63⟩
    )
    (by decide +kernel)

theorem P68 : LowerF ([0, 1, 3, 4].map inp) 0x8888888888888888#64 0xaa888888aa888888#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 25), (4, 25)]) (k := 3) (rs := [(mask 0 true, 2), (mask 3 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffccccccffcccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P26⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 4]) (A' := 0x8888888888888888#64) (B' := 0xaaaa8888aaaa8888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P61⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 3]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa88aa88aa88#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P63⟩
    )
    (by decide +kernel)

theorem P69 : LowerF ([0, 1, 4].map inp) 0xaaaa8888aaaa8888#64 0xaaaa8888aaaa8888#64 2 :=
  lower_of_search (W := [(0, 3), (1, 3), (4, 17)]) (k := 1) (rs := [(mask 0 true, 1), (mask 1 false, 1), (mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P18⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaa0000aaaa0000#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P46⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
    )
    (by decide +kernel)

theorem P70 : LowerF ([0, 1, 4].map inp) 0xaaaa8888aaaa8888#64 0xaaaaaaaaaaaaaaaa#64 2 :=
  lower_of_search (W := [(0, 1), (1, 3), (4, 17)]) (k := 1) (rs := [(mask 1 false, 1), (mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P42⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P71 : LowerF ([0, 1, 3, 4].map inp) 0xaaaa8888aaaa8888#64 0xaaaaaa88aaaaaa88#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 9), (4, 17)]) (k := 3) (rs := [(mask 0 true, 2), (mask 1 false, 1), (mask 3 false, 2), (mask 3 true, 2), (mask 4 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3, 4]) (A' := 0xffffccccffffcccc#64) (B' := 0xffffffccffffffcc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P27⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 3, 4]) (A' := 0xaaaa0000aaaa0000#64) (B' := 0xaaaaaa00aaaaaa00#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P47⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 1, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaa8888aaaa8888#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P69⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P70⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 3]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa88aa88aa88#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P63⟩
    )
    (by decide +kernel)

theorem P72 : LowerF ([0, 1, 3, 4, 5].map inp) 0xaaaa888888888888#64 0xaaaaaa88aa888888#64 7 :=
  lower_of_search (W := [(0, 3), (1, 3), (3, 25), (4, 25), (5, 41)]) (k := 6) (rs := [(mask 0 true, 2), (mask 1 false, 1), (mask 3 true, 1), (mask 4 false, 3), (mask 4 true, 3), (mask 5 false, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 3, 4, 5]) (A' := 0xffffcccccccccccc#64) (B' := 0xffffffccffcccccc#64) (L := 5)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P28⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 3, 4, 5]) (A' := 0xaaaa000000000000#64) (B' := 0xaaaaaa00aa000000#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P48⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 4, 5]) (A' := 0xaaaa888888888888#64) (B' := 0xaaaaaaaaaaaa8888#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P62⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 3, 5]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa8888888888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P64⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 3, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaaaa88aa88#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P67⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 3, 4]) (A' := 0x8888888888888888#64) (B' := 0xaa888888aa888888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P68⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 3, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaaaa88aaaaaa88#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P71⟩
    )
    (by decide +kernel)

theorem P73 : LowerF ([1, 2, 5].map inp) 0xcccccccccccccccc#64 0xfcfcfcfccccccccc#64 2 :=
  lower_of_search (W := [(1, 2), (2, 36), (5, 36)]) (k := 1) (rs := [(mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffffffcccccccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P20⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
    )
    (by decide +kernel)

theorem P74 : LowerF ([0, 1, 2].map inp) 0x8888888888888888#64 0xa8a8a8a8a8a8a8a8#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 5)]) (k := 2) (rs := [(mask 0 true, 2), (mask 2 false, 2), (mask 2 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P59⟩
    )
    (by decide +kernel)

theorem P75 : LowerF ([0, 1, 2, 5].map inp) 0x8888888888888888#64 0xa8a8a8a888888888#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 37), (5, 37)]) (k := 3) (rs := [(mask 0 true, 2), (mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 5]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P73⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 5]) (A' := 0x8888888888888888#64) (B' := 0xaaaaaaaa88888888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P60⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 2]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P74⟩
    )
    (by decide +kernel)

theorem P76 : LowerF ([0, 1, 2].map inp) 0xa8a8a8a8a8a8a8a8#64 0xa8a8a8a8a8a8a8a8#64 2 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 5)]) (k := 1) (rs := [(mask 0 true, 1), (mask 1 false, 1), (mask 2 false, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2]) (A' := 0xfcfcfcfcfcfcfcfc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P30⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2]) (A' := 0xa0a0a0a0a0a0a0a0#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P49⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := false) (V' := [0, 1]) (A' := 0x8888888888888888#64) (B' := 0x8888888888888888#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P58⟩
    )
    (by decide +kernel)

theorem P77 : LowerF ([0, 1, 2, 5].map inp) 0xa8a8a8a888888888#64 0xa8a8a8a8a8a8a8a8#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 5), (5, 37)]) (k := 3) (rs := [(mask 0 true, 1), (mask 1 false, 2), (mask 2 true, 2), (mask 5 false, 1), (mask 5 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P31⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P50⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P66⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 2]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P74⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 2]) (A' := 0xa8a8a8a8a8a8a8a8#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P76⟩
    )
    (by decide +kernel)

theorem P78 : LowerF ([1, 2, 4].map inp) 0xcccccccccccccccc#64 0xfcfcccccfcfccccc#64 2 :=
  lower_of_search (W := [(1, 2), (2, 20), (4, 20)]) (k := 1) (rs := [(mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [1, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xffffccccffffcccc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P21⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [1, 2]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 1)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P29⟩
    )
    (by decide +kernel)

theorem P79 : LowerF ([0, 1, 2, 4].map inp) 0x8888888888888888#64 0xa8a88888a8a88888#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 21), (4, 21)]) (k := 3) (rs := [(mask 0 true, 2), (mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 4]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcfcccccfcfccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P78⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 4]) (A' := 0x8888888888888888#64) (B' := 0xaaaa8888aaaa8888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P61⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 2]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P74⟩
    )
    (by decide +kernel)

theorem P80 : LowerF ([0, 1, 2, 4].map inp) 0xa8a88888a8a88888#64 0xa8a8a8a8a8a8a8a8#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 5), (4, 21)]) (k := 3) (rs := [(mask 0 true, 1), (mask 1 false, 2), (mask 2 true, 2), (mask 4 false, 1), (mask 4 true, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcfcfcfcfcfcfc#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P32⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a0a0a0a0a0a0a0#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P51⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaaaaaaaaaaaaaa#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P70⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 2]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P74⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 2]) (A' := 0xa8a8a8a8a8a8a8a8#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P76⟩
    )
    (by decide +kernel)

theorem P81 : LowerF ([0, 1, 2, 4, 5].map inp) 0xa8a8888888888888#64 0xa8a8a8a8a8a88888#64 7 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 21), (4, 21), (5, 37)]) (k := 6) (rs := [(mask 0 true, 1), (mask 1 false, 2), (mask 2 true, 1), (mask 4 false, 3), (mask 4 true, 3), (mask 5 false, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 4, 5]) (A' := 0xfcfccccccccccccc#64) (B' := 0xfcfcfcfcfcfccccc#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P33⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 4, 5]) (A' := 0xa0a0000000000000#64) (B' := 0xa0a0a0a0a0a00000#64) (L := 5)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P52⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 4, 5]) (A' := 0xaaaa888888888888#64) (B' := 0xaaaaaaaaaaaa8888#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P62⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 2, 5]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a888888888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P75⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 2, 5]) (A' := 0xa8a8a8a888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P77⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 2, 4]) (A' := 0x8888888888888888#64) (B' := 0xa8a88888a8a88888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P79⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 2, 4]) (A' := 0xa8a88888a8a88888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P80⟩
    )
    (by decide +kernel)

theorem P82 : LowerF ([0, 1, 2, 5].map inp) 0xa8a8a8a888888888#64 0xa8a8a8a888888888#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 37), (5, 37)]) (k := 2) (rs := [(mask 0 true, 1), (mask 1 false, 1), (mask 2 true, 1), (mask 5 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfccccccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P34⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a000000000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P53⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaa88888888#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P65⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 2]) (A' := 0xa8a8a8a8a8a8a8a8#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P76⟩
    )
    (by decide +kernel)

theorem P83 : LowerF ([0, 1, 2, 3].map inp) 0x8888888888888888#64 0xa888a888a888a888#64 4 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 13), (3, 13)]) (k := 3) (rs := [(mask 0 true, 2), (mask 2 true, 1), (mask 3 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 3]) (A' := 0xcccccccccccccccc#64) (B' := 0xfcccfcccfcccfccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P35⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 3]) (A' := 0x8888888888888888#64) (B' := 0xaa88aa88aa88aa88#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P63⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 2]) (A' := 0x8888888888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P74⟩
    )
    (by decide +kernel)

theorem P84 : LowerF ([0, 1, 2, 3, 5].map inp) 0xa8a8a8a888888888#64 0xa8a8a8a8a888a888#64 6 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 13), (3, 13), (5, 37)]) (k := 5) (rs := [(mask 0 true, 2), (mask 1 false, 2), (mask 2 true, 2), (mask 3 false, 3), (mask 3 true, 2), (mask 5 false, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 3, 5]) (A' := 0xfcfcfcfccccccccc#64) (B' := 0xfcfcfcfcfcccfccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P36⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 3, 5]) (A' := 0xa0a0a0a000000000#64) (B' := 0xa0a0a0a0a000a000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P54⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 3, 5]) (A' := 0xaaaaaaaa88888888#64) (B' := 0xaaaaaaaaaa88aa88#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P67⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 1, 2, 5]) (A' := 0xa8a8a8a888888888#64) (B' := 0xa8a8a8a888888888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P82⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 2, 5]) (A' := 0xa8a8a8a888888888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P77⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := false) (V' := [0, 1, 2, 3]) (A' := 0x8888888888888888#64) (B' := 0xa888a888a888a888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P83⟩
    )
    (by decide +kernel)

theorem P85 : LowerF ([0, 1, 2, 4].map inp) 0xa8a88888a8a88888#64 0xa8a88888a8a88888#64 3 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 21), (4, 21)]) (k := 2) (rs := [(mask 0 true, 1), (mask 1 false, 1), (mask 2 true, 1), (mask 4 true, 1)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcccccfcfccccc#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P37⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a00000a0a00000#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P55⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaa8888aaaa8888#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P69⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 2]) (A' := 0xa8a8a8a8a8a8a8a8#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 2)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P76⟩
    )
    (by decide +kernel)

theorem P86 : LowerF ([0, 1, 2, 3, 4].map inp) 0xa8a88888a8a88888#64 0xa8a8a888a8a8a888#64 6 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 13), (3, 13), (4, 21)]) (k := 5) (rs := [(mask 0 true, 2), (mask 1 false, 2), (mask 2 true, 2), (mask 3 false, 3), (mask 3 true, 2), (mask 4 false, 2)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 3, 4]) (A' := 0xfcfcccccfcfccccc#64) (B' := 0xfcfcfcccfcfcfccc#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P38⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 3, 4]) (A' := 0xa0a00000a0a00000#64) (B' := 0xa0a0a000a0a0a000#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P56⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 3, 4]) (A' := 0xaaaa8888aaaa8888#64) (B' := 0xaaaaaa88aaaaaa88#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P71⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := false) (V' := [0, 1, 2, 4]) (A' := 0xa8a88888a8a88888#64) (B' := 0xa8a88888a8a88888#64) (L := 3)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P85⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 2, 4]) (A' := 0xa8a88888a8a88888#64) (B' := 0xa8a8a8a8a8a8a8a8#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P80⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := false) (V' := [0, 1, 2, 3]) (A' := 0x8888888888888888#64) (B' := 0xa888a888a888a888#64) (L := 4)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P83⟩
    )
    (by decide +kernel)

theorem P87 : LowerF ([0, 1, 2, 3, 4, 5].map inp) 0xa8a8888888888888#64 0xa8a8a888a8888888#64 9 :=
  lower_of_search (W := [(0, 3), (1, 3), (2, 29), (3, 29), (4, 29), (5, 45)]) (k := 8) (rs := [(mask 0 true, 2), (mask 1 false, 2), (mask 2 true, 2), (mask 3 true, 2), (mask 4 true, 3), (mask 5 true, 3)])
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 0) (c := true) (V' := [1, 2, 3, 4, 5]) (A' := 0xfcfccccccccccccc#64) (B' := 0xfcfcfcccfccccccc#64) (L := 7)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P39⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 1) (c := false) (V' := [0, 2, 3, 4, 5]) (A' := 0xa0a0000000000000#64) (B' := 0xa0a0a000a0000000#64) (L := 7)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P57⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 2) (c := true) (V' := [0, 1, 3, 4, 5]) (A' := 0xaaaa888888888888#64) (B' := 0xaaaaaa88aa888888#64) (L := 7)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P72⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 3) (c := true) (V' := [0, 1, 2, 4, 5]) (A' := 0xa8a8888888888888#64) (B' := 0xa8a8a8a8a8a88888#64) (L := 7)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P81⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 4) (c := true) (V' := [0, 1, 2, 3, 5]) (A' := 0xa8a8a8a888888888#64) (B' := 0xa8a8a8a8a888a888#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P84⟩
      · exact ⟨by decide +kernel, by decide +kernel, rule_of_lower (v := 5) (c := true) (V' := [0, 1, 2, 3, 4]) (A' := 0xa8a88888a8a88888#64) (B' := 0xa8a8a888a8a8a888#64) (L := 6)
          (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
          P86⟩
    )
    (by decide +kernel)

theorem bit_T : ∀ r, r < 64 → Nat.testBit 12153148899355822216 r = bit r 0xa8a8a888a8888888#64 := by decide +kernel

theorem sum_target : ∀ r, r < 64 → Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 =>
    if r.testBit j.val = true ∧ j.val ≠ 3 then 2 ^ j.val else 0) = bit r 0xa8a8888888888888#64 := by
  decide +kernel

end PEqualNP.Outside.L_meta_98179

open PEqualNP.Outside.L_meta_98179 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_98179 : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) := by
  rintro ⟨C, o, hm, hs, he, -, -, hw⟩
  have legal : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨h1, h2⟩ := hm g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact ⟨h1, h2⟩
  have ops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := fun g hg => (legal g hg).1
  have reach := execute_reach (roots := [0, 1, 2, 3, 4, 5].map inp) C.gates (p := 0) rfl legal
  have wire : ∀ r, r < 64 → ∀ i, bit r ((execute C.gates ([0, 1, 2, 3, 4, 5].map inp)).getD i 0) =
      (C.wires (List.ofFn fun j : Fin 6 => r.testBit j.val)).getD i false := by
    intro r hr i
    rw [← b_read, execute_bits hr _ _ ops, ← ofFn_rows r hr]
    rfl
  have hT : (execute C.gates ([0, 1, 2, 3, 4, 5].map inp)).getD C.output 0 = 0xa8a8a888a8888888#64 := by
    apply bit_ext
    intro r hr
    have h := he (fun j => r.testBit j.val)
    beta_reduce at h
    rw [sum_rows r hr] at h
    rw [wire r hr, ← bit_T r hr, ← h]
    rfl
  have hF : (execute C.gates ([0, 1, 2, 3, 4, 5].map inp)).getD o 0 = 0xa8a8888888888888#64 := by
    apply bit_ext
    intro r hr
    have h := hw (fun j => r.testBit j.val)
    beta_reduce at h
    rw [sum_target r hr] at h
    rw [wire r hr]
    exact h
  have low := P87 _ _ reach (hF ▸ getD_avail _ _) (hT ▸ getD_avail _ _)
  simp only [Circuit.size] at hs
  omega
