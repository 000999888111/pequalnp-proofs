import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129444__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff,0x5555555555555555,0x3333333333333333,0xffccffccffccffcc,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0x8888888888888888,0xfcfcfcfcfcfcfcfc,0xfffff0f0fffff0f0,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000],[0xffffccccffffcccc,0xcccc0000cccc0000,0x3300330033003300,0xffffaaaaffffaaaa,0xa8a8a8a8a8a8a8a8,0xfcfcf0f0fcfcf0f0,0xaa00aa00aa00aa00,0xffff8888ffff8888,0xaaaa8888aaaa8888,0xff88ff88ff88ff88,0x33003300330033,0xffffff00ffffff00,0xfafafafafafafafa,0xccffccffccffccff,0xaaaa0000aaaa,0xcccc0000cccc],[0xfff0fff0fff0fff0,0xf5f5f5f5f5f5f5f5,0x5577557755775577,0xf0f00000f0f,0x7777777777777777,0xf8f8f8f8f8f8f8f8,0xf0f0fffff0f0ffff,0xf0c0f0c0f0c0f0c,0xcc00cc00cc00cc00,0xeeeeeeeeeeeeeeee,0xffff5555ffff5555,0xffffaa00ffffaa00,0xffaaffaaffaaffaa,0xffcc0000ffcc,0x303030303030303,0x5757575757575757],[0xdddddddddddddddd,0xffffaa88ffffaa88,0xff000000ff000000,0xf0c0f0c0f0c0f0c0,0x5555777755557777,0xfafaf0f0fafaf0f0,0xf3f3f3f3f3f3f3f3,0x2222222222222222,0xffff3333ffff3333,0xff000000ff00,0xffccff00ffccff00,0xffcc0000ffcc0000,0xfcfc0000fcfc0000,0xaaaaa0a0aaaaa0a0,0x333300003333,0xfcfc0000fcfc],[0xcccc8888cccc8888,0xaaaaaa00aaaaaa00,0x3030f0f03030f0f,0xff00ffccff00ffcc,0xfffffcfcfffffcfc,0xffffa8a8ffffa8a8,0xc8c8c8c8c8c8c8c8,0x777700007777,0xaaaaffffaaaaffff,0x5555ffff5555ffff,0xeecceecceecceecc,0xcc88cc88cc88cc88,0xfaf8faf8faf8faf8,0x5544554455445544,0x3333000033330000,0xaaaaa8a8aaaaa8a8],[0xfcf0fcf0fcf0fcf0,0xccccffffccccffff,0x55ff000055ff,0xfffff8f8fffff8f8,0xffffcc00ffffcc00,0xffccaa88ffccaa88,0x8888cccc8888cccc,0xcccceeeecccceeee,0xfaf0faf0faf0faf0,0xbbbbbbbbbbbbbbbb,0xf0c0ffccf0c0ffcc,0xcccc4444cccc4444,0xff003300ff003300,0xeeeecccceeeecccc,0xfafaf8f8fafaf8f8,0xf0fff0fff0fff0ff],[0xffff3300ffff3300,0x5454545454545454,0xaa880000aa880000,0xffccccccffcccccc,0xf0f0fcfcf0f0fcfc,0xfafa0000fafa0000,0xfffffafafffffafa,0x5500550055005500,0xf0f0fafaf0f0fafa,0xfcfcf4f4fcfcf4f4,0xf8f8f0f0f8f8f0f0,0x88ff88ff88ff88ff,0xaaa0aaa0aaa0aaa0,0xeeee0000eeee,0xfcfca8a8fcfca8a8,0xcccccc00cccccc00],[0xff55ff55ff55ff55,0xff33ff33ff33ff33,0xccff0000ccff,0xf5f0f5f0f5f0f5f0,0xf300f300f300f300,0xfff0f0f0fff0f0f0,0x888800008888,0xa0a0aaaaa0a0aaaa,0xfafa0000fafa,0xdddd5555dddd5555,0x3333ffff3333ffff,0xfffff5f5fffff5f5,0xaa88ffffaa88ffff,0xf000ff00f000ff00,0x77007700770077,0xff888888ff888888],[0xfac8fac8fac8fac8,0xfffffaf0fffffaf0,0xffaa0000ffaa,0xeeeeaaaaeeeeaaaa,0xaaaa2222aaaa2222,0xaa88ffccaa88ffcc,0x3377337733773377,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xaa880000aa88,0xf0f0fffcf0f0fffc,0xccff00ffccff00ff,0x7700770077007700,0xbb00bb00bb00bb00,0x707070707070707,0xf0f0f3f3f0f0f3f3],[0xfafac8c8fafac8c8,0xfc00fc00fc00fc00,0x8888aaaa8888aaaa,0xfff00000fff00000,0xaa888888aa888888,0xf3f0f3f0f3f0f3f0,0xff00ffffff00ffff,0xccccffccccccffcc,0xffff2222ffff2222,0xa2a2a2a2a2a2a2a2,0xffff00ffffff00ff,0xf0c00000f0c,0xaa00ff00aa00ff00,0xffccf0c0ffccf0c0,0xfffcf0f0fffcf0f0,0xf0f0fff0f0f0fff0],[0xccff0033ccff0033,0x3300ff003300ff,0x8888000088880000,0xfa00fa00fa00fa00,0xeeccaa00eeccaa00,0x55ff55ff55ff55ff,0xfcfcf8f8fcfcf8f8,0xff00aa00ff00aa00,0x5555444455554444,0xccc0ccc0ccc0ccc0,0xccccc0c0ccccc0c0,0x3300ffff3300ffff,0xeeee0000eeee0000,0xfffffff0fffffff0,0xb0b0b0b0b0b0b0b,0xfcfc5454fcfc5454],[0xf5f7f0f0f5f7f0f0,0xfcfff0f0fcfff0f0,0xff880000ff880000,0x8888ffff8888ffff,0xffff0303ffff0303,0xaa00aaaaaa00aaaa,0xffffc8c8ffffc8c8,0xbbaabbaabbaabbaa,0xa8a80000a8a80000,0xfffffaf8fffffaf8,0x557700005577,0x5577000055770000,0xffcc5544ffcc5544,0xffffaaa0ffffaaa0,0xf2f2f2f2f2f2f2f2,0xccff0000ccff0000],[0xaa000000aa00,0xffaaff00ffaaff00,0x5550555055505550,0x4444444444444444,0xfffafffafffafffa,0x3000f0c03000f0c,0x5555575755555757,0x3300ff003300ff00,0xaaaabbbbaaaabbbb,0xff88ffccff88ffcc,0xf080f080f080f080,0xfafafa00fafafa00,0xfffcfff0fffcfff0,0xcccceecccccceecc,0x555555ff555555ff,0xccccc8c8ccccc8c8],[0xfdfdfdfdfdfdfdfd,0x33ffff0033ffff,0x2222aaaa2222aaaa,0xfff00000fff0,0xfafafaf0fafafaf0,0xf3f30000f3f30000,0xc0c0ccccc0c0cccc,0xf3f30000f3f3,0xffccff00ffccff,0xff00ffaaff00ffaa,0x8800880088008800,0xee00ee00ee00ee00,0x33ff33ff33ff33ff,0xff00cc00ff00cc00,0xaaffaaffaaffaaff,0xa0a0a0a0a0a0a0a0],[0x505050505050505,0xf5f4f5f4f5f4f5f4,0x3030b0b03030b0b,0xaa88ff88aa88ff88,0xf080ff88f080ff88,0xabab0303abab0303,0x7777444477774444,0xfaf8f0f0faf8f0f0,0xfcccf0c0fcccf0c0,0xcccc3333cccc3333,0x5577777755777777,0xfdfdf0f0fdfdf0f0,0xfcccffccfcccffcc,0xc0f0ccffc0f0ccff,0x7777333377773333,0xffff8800ffff8800],[0xf080f080f080f08,0xff008800ff008800,0xffffff88ffffff88,0xf0f0fefef0f0fefe,0xfffffac8fffffac8,0xfffffa00fffffa00,0xfefcfaf0fefcfaf0,0xf0a0ffaaf0a0ffaa,0xf0f0fffaf0f0fffa,0x5544ffcc5544ffcc,0xbbaa3300bbaa3300,0xfffcfaf8fffcfaf8,0x33557700335577,0x575700005757,0xa8a80000a8a8,0xff00fffcff00fffc],[0xaaaa8800aaaa8800,0x507050705070507,0xfefefafafefefafa,0xffffddddffffdddd,0xaaaaaaa0aaaaaaa0,0xfffff3f0fffff3f0,0xa0a00000a0a,0xdddd0000dddd,0x5555dddd5555dddd,0xdddd0000dddd0000,0xf3f3f0f0f3f3f0f0,0xcc00cccccc00cccc,0xbbbb0000bbbb0000,0xbbbb0000bbbb,0xaaff0000aaff,0xaaaaeeeeaaaaeeee],[0xaa00ffffaa00ffff,0xffaa0000ffaa0000,0xcc000000cc00,0xfffff3f3fffff3f3,0xffffff00ffffff,0x55005500550055,0x7722772277227722,0xdd88dd88dd88dd88,0xa0f0a0f0a0f0a0f,0xfcccf4c4fcccf4c4,0xf888ff88f888ff88,0x3020f0a03020f0a,0xf7f7f0f0f7f7f0f0,0xffff5500ffff5500,0xffff5544ffff5544,0xfcfff0f3fcfff0f3],[0x33ccff0033ccff,0x5577003355770033,0xf3f00330f3f0033,0xf5f5f4f4f5f5f4f4,0xf5f5f0f0f5f5f0f0,0xb0a0b0a0b0a0b0a,0x3000f0f03000f0f,0x77003300770033,0x70700000707,0xfff8f8f8fff8f8f8,0xf8f80000f8f8,0x77ff000077ff,0xffcc8888ffcc8888,0xaaaaaa88aaaaaa88,0xf0f0f7f7f0f0f7f7,0x8888bbbb8888bbbb],[0xfff88888fff88888,0x77777700777777,0x7777770077777700,0xf0f0f8f8f0f0f8f8,0x8888ff888888ff88,0xe0e0eeeee0e0eeee,0x373700003737,0x537053705370537,0x5ff000005ff,0xeecc0000eecc,0x50f0000050f,0xf0f0f5fff0f0f5ff,0xaa00eeccaa00eecc,0xf0a00000f0a,0x303575703035757,0x303070703030707],[0x5757000057570000,0xfaf80000faf80000,0x5555000055550000,0x555f0000555f,0xff00f300ff00f300,0x7777000077770000,0x4444cccc4444cccc,0xbbaa0000bbaa0000,0x2222333322223333,0xff00ff88ff00ff88,0xf0f05050f0f0505,0xeeccffcceeccffcc,0x55ff00ff55ff00ff,0xa0a0a8a8a0a0a8a8,0xf0f03030f0f0303,0xf000f0c0f000f0c0],[0xff003300ff0033,0x7777555577775555,0x5f5f55555f5f5555,0xfff00ff0fff00ff,0x8888aa888888aa88,0x55ff555555ff5555,0xfff8fff8fff8fff8,0xcccc8800cccc8800,0xfcf0f0f0fcf0f0f0,0xfffffcf0fffffcf0,0xffeeaaaaffeeaaaa,0x30300000303,0xccccccc0ccccccc0,0xaaff0000aaff0000,0xcc00ff00cc00ff00,0xaa000000aa000000],[0xcc000000cc000000,0xff00f000ff00f000,0xffffffff00000000]]

def s0_T : Nat := 795741901218843403
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8]
def s0_QM : List Nat := [4,16,32,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 12514849900987264429
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[0,2,3,5,7],[1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,4,8,32,128]
def s1_QM : List Nat := [2,16,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_2 : List (List Nat) := decSt W_tab 356 [0x34dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 356 [0x1f4ac,0x192538,0x1f1df,0x1f4a8,0x3e3ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 1) (nx := s1_x_2) (decHints s1_P 1 [0]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 9404222468949967490
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,128]
def s2_QM : List Nat := [1,4,8,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,5,2]]
def s2_d_3 : List (List Nat) := decSt W_tab 356 [0x1f4ac,0x1f1df,0x3e3ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 5 [0x43210]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 10055284024492657547
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,128]
def s3_QM : List Nat := [4,16,32,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 9765923333140350855
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[0]],[0,1,2,7],[3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,4,128]
def s4_QM : List Nat := [8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,4,6,2,3]]
def s4_d_2 : List (List Nat) := decSt W_tab 356 [0x189,0x10ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelNA s4_T 2 s4_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := decSt W_tab 356 [0x1f4ac,0x170,0x1f4a8,0x3e3ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 3 [0x81]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 4 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 6 [0x843021]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 1953184666628070171
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,16]
def s5_QM : List Nat := [4,32,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := decSt W_tab 356 [0x2297c,0x3e490,0x1f1df,0x1f4a8,0x3e3ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 9272771649045758127
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[0,1,2,3,5,7,15],[4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,8,32,128,32768]
def s6_QM : List Nat := [16,64,256,512,1024,2048,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_4 : List (List Nat) := decSt W_tab 356 [0xd742df8,0xd742d1f,0xd761efa,0x2b455fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 4 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 8 [0x83020080]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 12167785958927542492
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,5,[2,0,3]),(17361641481138401520,5,[0,1,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,0)]),(0,[]),(1,[(2,0,0)]),(0,[(2,2,0)]),(1,[(2,2,0)]),(1,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[2,3,4,6,7,11,13,15],[0,1,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,64,128,2048,8192,32768]
def s7_QM : List Nat := [1,2,32,256,512,1024,4096,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 6 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,5,7,6,0,3,2,4,8,9,10,11]]
def s7_d_4 : List (List Nat) := decSt W_tab 356 [0x12b58ebc06,0x2b45a27]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 2 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 356 [0x12b58ebb07,0xa85721ba1c,0x12b58ebaf7,0xd742d1f,0x12b58ebafb,0x2b455fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 2) (nx := s7_x_4) (decHints s7_P 11 [0x85205264843]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 6 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 6) (nx := s7_x_5) (decHints s7_P 18 [0x83b110081b112e0881100]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 9910603678816504201
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,8,128]
def s8_QM : List Nat := [2,4,16,32,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,1,2]]
def s8_d_3 : List (List Nat) := decSt W_tab 356 [0x38179c,0x1f4a8,0x3e3ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 356 [0x1f1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x83810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9405629865308684935
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SlicePropA s9_R s9_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SlicePropA s9_R s9_T (1085102592571150095,5,[0,3,1]) := mkSliceA (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceDA := [(71777214294589695,5,[0,1,2]),(3689348814741910323,4,[0,3,2]),(18374966859414961920,5,[0,1,2]),(14757395258967641292,5,[0,2,3]),(1085102592571150095,5,[0,3,1])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(0,0,1),(2,3,0)]),(0,[(0,0,1),(2,2,0)]),(0,[]),(0,[(2,0,0)]),(1,[]),(2,[]),(3,[]),(2,[(2,0,0)]),(2,[(2,2,0)]),(4,[(0,0,2)]),(2,[(0,0,1)]),(3,[(2,0,0)]),(2,[(2,1,0)]),(3,[(1,0,2)]),(4,[(1,0,1)]),(3,[(1,1,2)]),(4,[(2,0,0)]),(4,[]),(4,[(2,2,0)]),(0,[(2,1,0)]),(3,[(2,1,0)]),(0,[(2,2,0)]),(3,[(2,2,0)]),(4,[(2,1,0)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[0,1,2,7,9,15],[3,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,128,512,32768]
def s9_QM : List Nat := [8,16,32,64,256,1024,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 25 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[7,3,18,0,6,5,11,4,8,10,12,26,28,17,27,29],[30,31,32,34,13,33,14,19,1,25,9,35,37,43,51,52],[53,20,21,22,23,71,72,73,74,36,38,39,40,41,42,44],[45,47,48,50,15,16,54,56,57,59,61,63,69,70,2,46],[49,55,60,62,64,65,66,24,58,67,68]]
def s9_d_3 : List (List Nat) := decSt W_tab 356 [0x1f5b7,0x400064,0x20083,0x37477,0xe063f7,0xe09768,0xe056cc,0xe0976b,0xe05d04,0x3e8f5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 4 [0x8333]) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 10 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 356 [0x4623b0c0,0x45ed9a47,0x45f3677a,0x793c2b80,0x212000180,0xdaa5199,0xd743be1,0x4dfef10b,0x79060a05,0x79061507,0x790be23a,0x58c0af05,0x58c0ba07,0xd745dcb,0xd7a2afe,0x2b861ff,0xdb3fcd0,0x2c7b124,0xd8979c6,0x2c7b0c7,0xad90bb3,0x79066710,0x211ca3d10,0xd748d13,0x339c54b,0x7906487b,0x79060e14,0x7907fd26,0x790bdcaa,0x59007d2c,0x2b456b3,0x58c0ed7b,0x59007d2f,0x2b45adf,0x58c0b314,0x30f3a48,0xd743b07,0x137f7a8b7,0x2b4e1c4,0x30f3e74,0xdd10716,0x30f3e17,0x137f5b6df,0xe0560f,0x2be8c58,0x56efe9a,0xd7fcfda,0x2be06db,0x56e7be3,0xad14f73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 10) (nx := s9_x_3) (decHints s9_P 36 [0x911394961d61d8493390a0a83931a333,0xd90a8d9189980b79893389776]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 50 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 356 [0x13190d4c5c,0x1300d94824,0xa84c61e2fc,0x7b6bef56fc,0x12b58ec617,0x12b843167a,0x3c2c7927b,0x13190d4f2c,0x45ed8f2c,0x1300d94aec,0xdaa5180,0x790609ec,0x58c0aeec,0xd743005,0x12b592a437,0xd743b07,0xd7a083a,0x2b83f3b,0xa897ac701c,0x1300d9a810,0xd748d10,0x2e10802081c,0x1300d9481f,0x1300d94ae8,0x12b58ebbd1,0x6c7673d2fb,0xa84c61e2f7,0x7906071f,0x790609e8,0x7907f8fa,0x7b6bef56f7,0x58c0ac1f,0x58c0aee8,0x12b5e99ee7,0x130e4b835c,0x3c2c78be4,0x12b5929d44,0x12b8430f86,0x3c2c78b87,0x12b58ebfe0,0xd746e7b,0x130e4b835f,0x2b45a84,0x12b58ebaf7,0xd743414,0xd762326,0x2b45a27,0xd7a02aa,0x2b839ab,0x568aeb3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 50) (nx := s9_x_4) (decHints s9_P 247 [0x19cb6fb68395666cb83b53186b384855,0x5819810d6819196688d9649899198793,0xb3933850d029b9308820d01bd90a8950,0xa92e30b2b30d03a61dfb191983b20d09,0xd3b5a0d3b571d090d2b471d4982b40d0,0xb17ebb91e9fba9199104b009890d7981,0x87a12a3a0bc90b6a1c9e94b0986a1093,0x91b6b095911d288f0d09594a8e0d5b2a,0xda1db1d3b1bb50db0d8a1dc9f911d2c,0xf0d29831d70dca747b5a8aa6a6b5b56,0x921d10841d17831d812d77701d8d1d3b,0x90bda2293bd1d598da02911d41d20d0,0xea101b9a9a1bda208a0bf98ea129e1d7,0x8fa1280dbb2a0b]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 50 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 356 [0x12b58ebafc,0xd742fec,0x1300d9481c,0x7906071c,0x58c0ac1c,0x12b58ebaf7,0xd742d1f,0xd742fe8,0xd761efa,0x2b455fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 50) (nx := s9_x_5) (decHints s9_P 202 [0x65a958890795490505693390848515b2,0x60d350d198820d54a6310d6338b919d9,0x881d2890d4471d120870d55a227b39b9,0x44e0dc0d8ae986a3e4e9c0d5a8e97b69,0x5442201dd0d891d4422444222d0d7b49,0x96a790d3b299b7930d411811d20002d,0x6b7297b0912d7e1d59d1d298884b1b7a,0xaa0dab4e0da751d5941d3b0abf0d093b,0xab4e2fa9aeaf96b21d0001dc9f98ac99,0xe100dbaeaaa6bb1d02aabae0d2a8aa9b,0xdf1dfaca6b31d01caf1db0d8ca9b995,0]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 10 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelNA s9_T 7 s9_d_7 := levelStepA_fast (nl := 10) (nx := s9_x_6) (decHints s9_P 23 [0xb91db2a90887942010249417b2081a]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 8 := lowSearchA s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 67273545946693871
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceDA := [(6148914691236517205,4,[1,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,2,3,5,6,7],[4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,32,64,128]
def s10_QM : List Nat := [16,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12389310145789668335
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,5,6,7,8,9,11,13,15],[4,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32,64,128,256,512,2048,8192,32768]
def s11_QM : List Nat := [16,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 15 12 4 16 18764998447377 281474976710655 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x6e0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 16918874586685893323
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (71777214294589695,5,[1,0,2]) := mkSliceA (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(3689348814741910323,4,[0,3,2]),(71777214294589695,5,[1,0,2])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(0,[(2,0,0)]),(2,[(2,0,0)]),(0,[(2,1,0)]),(2,[(2,2,0)]),(2,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,3,6,7,9,11,13,14,15],[2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 8 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,7,1,0,8,10,9,3,4,5,6,11,12]]
def s12_d_4 : List (List Nat) := decSt W_tab 356 [0x1837e7fa,0x2b4560b,0xd7a02aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 356 [0x12d5d2241c,0x1835f61c,0xd742fe8,0x12b58ebafa,0xd761efa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 17 [0x2951b040958828483833]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 5 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 5) (nx := s12_x_5) (decHints s12_P 17 [0x1188520011611423e0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 9869507705141954807
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,4,5,6,7,11,15],[3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,16,32,64,128,2048,32768]
def s13_QM : List Nat := [8,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 356 [0xd742d1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12144225739726189815
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (1229782938247303441,4,[2,3,4]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (47851476196393130,5,[1,2,4]) := mkSliceA (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (1080880403494997760,5,[1,0,4]) := mkSliceA (w := 8) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SlicePropA s14_R s14_T (2459565876494606882,4,[2,3,4]) := mkSliceA (w := 1) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SlicePropA s14_R s14_T (4222189076152335,5,[0,1,4]) := mkSliceA (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SlicePropA s14_R s14_T (16557098929935,5,[1,3,0]) := mkSliceA (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SlicePropA s14_R s14_T (3689348814741910323,6,[2,0,3,4]) := mkSliceA (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SlicePropA s14_R s14_T (18374966859414961920,7,[0,2,1,4]) := mkSliceA (w := 8) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SlicePropA s14_R s14_T (57421771435671756,5,[0,2,4]) := mkSliceA (w := 2) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SlicePropA s14_R s14_T (1085102592571150095,8,[1,0,4,3]) := mkSliceA (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SlicePropA s14_R s14_T (14699973487531969536,5,[0,2,4]) := mkSliceA (w := 10) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SlicePropA s14_R s14_T (6148914691236517205,5,[1,2,3,4]) := mkSliceA (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SlicePropA s14_R s14_T (281470681808895,6,[2,1,3,0]) := mkSliceA (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SlicePropA s14_R s14_T (361700864190383365,4,[1,3,4]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SlicePropA s14_R s14_T (12297829382473034410,7,[2,1,4,3]) := mkSliceA (w := 1) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SlicePropA s14_R s14_T (723401728380766730,5,[1,4,3]) := mkSliceA (w := 1) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SlicePropA s14_R s14_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(1229782938247303441,4,[2,3,4]),(47851476196393130,5,[1,2,4]),(1080880403494997760,5,[1,0,4]),(2459565876494606882,4,[2,3,4]),(4222189076152335,5,[0,1,4]),(16557098929935,5,[1,3,0]),(3689348814741910323,6,[2,0,3,4]),(18374966859414961920,7,[0,2,1,4]),(57421771435671756,5,[0,2,4]),(1085102592571150095,8,[1,0,4,3]),(14699973487531969536,5,[0,2,4]),(6148914691236517205,5,[1,2,3,4]),(281470681808895,6,[2,1,3,0]),(361700864190383365,4,[1,3,4]),(12297829382473034410,7,[2,1,4,3]),(723401728380766730,5,[1,4,3]),(71777214294589695,6,[0,1,2,4])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(1,0,1)]),(6,[]),(4,[(0,0,1),(2,3,0)]),(7,[(2,0,0)]),(8,[(2,2,0)]),(4,[(0,0,1),(2,2,0)]),(7,[(2,3,0)]),(9,[(1,0,3),(0,1,4),(2,5,0)]),(8,[(2,1,0)]),(8,[]),(9,[(1,0,3),(0,1,4),(2,2,0)]),(9,[(0,1,0),(1,4,3)]),(10,[]),(10,[(2,2,0)]),(9,[(0,1,0),(1,4,2)]),(11,[]),(9,[(0,1,0),(2,3,0),(1,5,0)]),(7,[]),(9,[(0,1,0),(1,0,3)]),(8,[(2,0,0)]),(9,[(0,1,0),(2,0,0)]),(9,[(0,1,0),(2,3,0)]),(6,[(2,2,0)]),(5,[(0,2,0)]),(12,[]),(5,[]),(13,[]),(9,[(0,1,0),(1,4,3),(2,2,0)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(6,[(2,3,0)]),(10,[(1,1,2)]),(10,[(2,0,0)]),(7,[(2,0,0),(2,1,0)]),(14,[(1,1,3),(2,0,0)]),(9,[(1,0,3),(2,1,0)]),(14,[(1,1,3),(2,2,0)]),(7,[(2,0,0),(2,3,0)]),(10,[(2,1,0)]),(6,[(2,0,0)]),(7,[(2,1,0),(2,3,0)]),(5,[(2,2,0)]),(5,[(2,1,0)]),(12,[(2,2,0)]),(9,[]),(15,[]),(16,[]),(9,[(0,1,0),(1,0,3),(2,2,0)]),(1,[(1,1,2)]),(9,[(0,1,0),(1,0,2),(2,4,0)]),(14,[]),(9,[(0,1,0),(2,4,0),(2,0,0)]),(9,[(0,1,0),(2,4,0),(2,3,0)]),(9,[(0,1,0),(2,4,0),(2,2,0)]),(14,[(2,2,0)]),(9,[(0,1,0),(2,0,0),(1,5,2)]),(9,[(0,1,0),(2,0,0),(2,2,0)]),(9,[(0,1,0),(2,3,0),(2,2,0)]),(9,[(0,1,0),(0,0,3),(2,2,0)]),(9,[(0,1,0),(2,0,0),(0,5,3)]),(4,[(2,2,0)]),(1,[(2,0,0)]),(9,[(0,1,0),(2,4,0),(2,3,0),(1,6,0)]),(9,[(0,1,0),(2,0,0),(0,5,3),(2,2,0)]),(9,[(0,1,0),(2,3,0),(1,5,0),(2,2,0)]),(8,[(1,1,2)]),(5,[(2,0,0)]),(12,[(1,1,2)]),(14,[(2,1,0),(2,0,0)]),(14,[(2,1,0),(2,2,0)]),(14,[(2,0,0),(2,2,0)]),(9,[(0,1,0)]),(9,[(0,1,2),(1,0,3)]),(9,[(1,0,3),(2,0,0)]),(14,[(1,1,0),(1,1,3)]),(9,[(0,1,0),(1,0,3),(2,4,0)]),(15,[(1,0,2)]),(9,[(1,0,3),(2,1,0),(2,0,0)]),(9,[(1,0,3),(2,1,0),(2,4,0)]),(9,[(1,0,3),(2,1,0),(2,2,0)]),(9,[(1,0,3),(2,0,0),(2,2,0)]),(9,[(1,0,3),(2,4,0),(2,2,0)]),(9,[(0,1,0),(2,4,0)]),(4,[(0,0,1)]),(7,[(1,0,3),(2,4,0)]),(9,[(1,0,3),(0,1,4),(2,0,0)]),(9,[(2,1,0),(2,0,0)]),(9,[(2,1,0),(2,0,0),(2,2,0)]),(9,[(1,0,3),(2,2,0)]),(14,[(1,1,3)]),(9,[(1,0,3),(1,0,2),(0,1,5)]),(6,[(0,0,2)]),(4,[(2,0,0)]),(9,[(2,1,0),(2,0,0),(0,5,3)]),(9,[(1,0,3),(2,0,0),(2,4,0)]),(9,[(2,0,0),(0,4,3),(2,2,0)]),(12,[(2,1,0)]),(9,[(2,1,0),(2,3,0)]),(9,[(2,0,0),(2,3,0)]),(9,[(2,0,0),(1,4,1)]),(9,[(2,0,0),(2,3,0),(2,2,0)]),(9,[(2,0,0),(0,4,3)]),(9,[(0,1,0),(1,0,2)]),(9,[(0,1,0),(2,2,0)]),(9,[(0,1,0),(1,4,3),(1,0,2)]),(9,[(0,1,0),(1,4,3),(2,5,0)]),(7,[(0,0,3)]),(9,[(0,1,0),(1,4,3),(2,0,0)]),(14,[(1,1,2)]),(7,[(1,0,3)]),(9,[(1,0,2),(0,1,4)]),(9,[(2,0,0)]),(9,[(0,1,0),(0,0,3)]),(9,[(0,1,0),(0,0,3),(1,5,2)]),(9,[(0,1,0),(1,0,3),(1,0,2)]),(9,[(0,1,0),(1,0,3),(2,5,0)]),(9,[(0,1,0),(1,0,2),(2,3,0)]),(9,[(0,1,0),(1,0,2),(2,5,0)]),(9,[(0,1,0),(2,0,0),(2,3,0)]),(9,[(0,1,0),(2,3,0),(1,5,4)]),(9,[(1,1,0),(1,0,3)]),(9,[(1,1,0),(2,0,0)]),(9,[(1,1,0),(2,3,0)]),(9,[(1,1,0),(2,2,0)]),(14,[(2,1,0)]),(9,[(0,1,2),(2,0,0)]),(14,[(1,1,3),(2,4,0)]),(9,[(0,1,3),(2,2,0)]),(9,[(2,0,0),(2,2,0)]),(9,[(2,3,0),(2,2,0)]),(9,[(0,1,3),(2,0,0)]),(4,[(2,1,0)]),(9,[(1,1,3),(0,0,4),(2,5,0)]),(9,[(1,1,3),(0,0,4),(2,2,0)]),(9,[(1,1,3),(2,0,0),(0,5,4)]),(9,[(1,1,3),(2,0,0)]),(9,[(1,1,3),(2,2,0)]),(14,[(1,1,3),(0,0,4)]),(9,[(1,1,2),(1,0,3)]),(9,[(1,1,2),(2,0,0)]),(9,[(1,1,2),(2,3,0)]),(9,[(1,0,3)]),(9,[(1,0,2),(2,1,0)]),(9,[(2,1,0),(2,2,0)]),(9,[(2,0,0),(1,4,2)]),(9,[(0,0,3),(2,1,0)]),(9,[(1,0,3),(1,0,2)]),(9,[(1,0,2),(0,1,4),(2,3,0)]),(9,[(1,0,2),(0,1,4),(2,0,0)]),(9,[(1,0,2),(2,0,0)]),(9,[(1,0,2),(2,3,0)]),(9,[(1,0,2),(2,4,0)]),(9,[(1,3,2),(2,1,0),(2,0,0)]),(9,[(1,3,2),(2,1,0)]),(9,[(1,3,2),(2,0,0)]),(15,[(2,1,0)]),(9,[(2,1,0),(2,0,0),(2,3,0)]),(9,[(2,1,0),(2,3,0),(2,2,0)]),(15,[(2,0,0)]),(15,[(2,2,0)]),(9,[(2,0,0),(0,4,1)]),(9,[(2,0,0),(0,4,1),(0,4,3)]),(9,[(2,0,0),(1,4,1),(2,3,0)]),(9,[(2,0,0),(1,4,1),(2,2,0)]),(2,[(2,2,0)]),(9,[(0,1,0),(1,3,2)]),(9,[(1,0,2)]),(9,[(2,3,0)]),(9,[(2,2,0)]),(9,[(2,1,0)]),(9,[(0,0,3),(2,0,0)]),(9,[(2,0,0),(1,4,3)]),(9,[(1,3,2)])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[0,1,2,4,5,6,7,10,12,13,14,15,19,23,27,29],[3,8,9,11,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,4,16,32,64,128,1024,4096,8192,16384,32768,524288,8388608,134217728,536870912]
def s14_QM : List Nat := [8,256,512,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 178 32767 16 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[14,6,1,0,30,29,22,9,50,55,51,4,2,11,17,20],[31,35,3,24,59,49,13,5,46,8,28,34,70,18,71,44],[116,27,65,47,33,66,72,101,37,48,76,94,40,42,113,114],[43,129,36,45,111,41,91,74,78,19,23,108,38,93,102,146],[26,106,133,77,73,103,173,75,148,15,79,39,25,174,53,172],[130,115,131,132,180,85,107,136,171,178,183,184,287,84,181,185],[187,204,205,286,291,293,303,143,186,32,193,244,263,302,88,368],[410,415,416,424,134,179,182,200,201,228,229,239,265,288,82,307],[309,311,313,320,326,343,365,366,370,379,396,398,405,408,412,413],[437,440,446,455,458,188,189,190,192,197,199,202,208,212,237,238],[248,266,285,289,292,296,305,308,314,327,329,339,340,341,358,367],[381,382,383,390,391,395,399,409,411,414,417,418,419,100,423,428],[429,436,439,441,442,445,451,453,454,459,460,464,467,474,475,476],[477,481,483,486,493,149,191,194,196,198,206,207,213,216,221,225],[232,247,249,250,251,256,258,259,261,267,268,271,273,276,277,278],[279,284,290,81,297,298,299,304,86,87,312,322,323,324,325,333],[335,92,338,345,348,352,359,360,361,363,364,369,371,372,373,374],[376,377,380,386,388,392,394,397,400,403,404,406,422,435,444,448],[450,456,457,461,473,480,485,1130,195,52,209,210,215,217,218,223],[226,227,230,231,233,234,240,241,242,245,246,252,254,257,262,264],[269,272,274,275,280,281,283,294,295,300,301,306,310,317,319,321],[328,331,342,344,346,347,349,355,362,375,387,389,393,401,402,407],[425,431,432,433,434,438,452,463,468,479,482,489,490,491,492,495],[496,117,519,687,778,1131,203,211,219,235,243,270,282,318,330,334],[336,337,350,351,354,356,378,385,97,421,426,427,430,443,447,449],[462,465,466,469,470,484,487,105,494,142,806,966,981,147,1133,1219],[1434,12,21,214,220,236,253,255,260,83,315,316,90,353,357,384],[420,471,472,478,104,488,497,498,499,500,501,505,506,507,578,579],[600,673,675,676,677,679,682,683,709,710,749,753,769,773,774,782],[788,791,801,856,858,861,878,880,892,893,894,896,1025,1033,1034,1053],[1075,1088,1090,1100,1103,1124,1125,1126,1128,1129,1132,1202,1210,1211,1213,1218],[1221,1295,1318,1320,1360,1389,1408,1409,1412,1413,1414,1415,1430,1437,1438,1439],[1440,1441,1448,1522,1527,1535,1588,1635]]
def s14_d_4 : List (List Nat) := decSt W_tab 356 [0x25b7c484,0x82a9008,0x82bb4fb,0x2f43be2,0x8154a82,0x8551138,0x5a4cb56,0x286661e6,0x824467f,0x822c8ef,0x8de5d37,0x19010aa2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 12 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := decSt W_tab 356 [0x349bed5db8,0x3c478c076,0x346373fe7b,0x34a13511e6,0xb7e216704,0x615e9aa012,0xb7e15d21a,0x613e60e0d6,0x61411155de,0x614674296e,0xb3c87f15c,0x62538f7f6,0xc57e04ba7,0x59c3cfa46c,0x12b58eff1a,0x349bcc7da8,0x59c399bea3,0x12b58f0be0,0xb45920d34,0xb3b072f85,0xb3b072a1a,0xb633b1636,0x3e87d5432,0xb88e9083a,0x40e2b4636,0xb4606d4ff,0xb5b8a66db,0xb3d9a9a48,0x3c3c2f896,0xb4590f0fb,0xb3b076f64,0xb88d1f63e,0x40e14343a,0x3c3ef95ca,0xf15e5ab1e,0x703bf769ae,0x4225a9710f6,0xb50a1e5b3,0x21e3d0f8b6,0xb461fedc3,0x12ee9545c6,0xa499c4cb33,0x12ee081a83,0xb3daa0bd4,0x785ac3d16,0x12bea14d5e,0xb4592c30c,0x12bea33c6e,0x12bdac650a,0xb506a163d,0xbc958b7df,0xb506a1637,0xb506a162f,0xb50b91a5f,0xb5b7ae34b,0xb3d9c8d84,0xb45addb0f,0x4ad37edde4,0xc1f66e858,0xb506a5ff1,0x3463531e94,0x34737d934a,0xb5069e868,0xb5052d972,0x21cb4de816,0xb5052b3c4,0x21ab2f0028,0x3468a684d4,0xc57e05f1f,0x3463530f48,0x3473684d9a,0xb5054a2b8,0x21ab0a7c26,0x21ab2f0008,0x34634b92d8,0x346345c5ab,0x3468a6aa26,0xb4592ff44,0x3468cb30b6,0xb45b785d4,0x3460b9de22,0xb3da63340,0xb47b60608,0x12b5e7b566,0x3c31ca7d2,0xb5069e9af,0x34e1b05bf3,0x34634b6247,0x3468bbc1f2,0xb45a81710,0x12d5d25202,0x34e1b81828,0xb506b0dbf,0x34e1b81833,0x3463531e87,0x34737d8af2,0xb5069e010,0xb5b14904a,0x21cb4dd602,0xb5b14745a,0x30a09ee9b6,0xb5058b9e7,0xb5b1a82d3,0x34737dcaeb,0xb5182453b,0x3463531ec6,0x3463531eb2,0x346353163b,0x34635ad267,0x34737d7fd2,0xb5069d4f0,0x34736c4fe2,0xb5058a500,0x347e2dfd12,0xb5b1a5230,0x34737d7be0,0xb5069d13c,0xb50c69fd6,0xce3c5126b,0xb50926d1f,0xb5b54360b,0x21cb8d7bf6,0xb51a503a8,0xb5092714b,0xb5b543a37,0x21cb8d8022,0x21cb4e2d9e,0x21cb4e11ce,0xb51a503ab,0x21ab142612,0x30a08f8e42,0xb734a5c67,0x12b58fca22,0x12b5a85232,0xbb049b4cbf,0xb4592d17f,0x12ee082982,0xb46e52b27,0x42d9812a6bb,0x3c3040556,0xb46e52b3b,0x813768f,0xb45d2989a,0x12b5ce9196,0x12b87f069e,0x3c3037d42,0x1346c4f4b2,0xb3aea31a2,0x2cd8ea2,0x12db409d2e,0x7a327d2f2,0x12b58f63be,0x3c478c4a2,0x2565e010542,0xb4592c2b6,0xbc1474dc4,0xb505ae5ff,0xb459c72f8,0x12b8490a96,0x12bdabde26,0xb3d857494,0xb3d9a9354,0xb42fb7938,0x7859cc496,0x21ab23d632,0x3c3c2fcc2,0xb3d9b1344,0xbb049d3be4,0xbaff3c576a,0xb50549a7f,0x21e383ad82,0xb3da06ba4,0xb3ad108d8,0xb51a6f427,0xb3d9aba44,0xd97e3717b,0x431557187bb,0xb3dc1a332,0x3c303e12e,0xb51a6f43b,0xb5094619a,0x21ab4a1596,0x81565b4,0x21adfa8a9e,0xb3ad1243a,0x3c3037d36,0x223c4078b2,0x82e63f8,0x21d0bc212e,0xb3aea227e,0x3e5c513c6,0xb3d9ac116,0x57e1e16,0xb3d9a9786,0x7a327d2e6,0xb3b7d12c7,0xcadec9da7,0x21ab0ae7be,0x3c3b1955a,0x4b21b70c2,0x207d5389042,0x3f9b6fcdef,0xb52133f9f,0xb50548f5f,0xb734a5c77,0x21e383a262,0xb50548bb6,0xb3d85a107,0x524b901c52,0xb3c04711f,0xce91860fa,0xe3fd486dc,0x56e5a9ef6,0xb5054cf1e,0x21ab0a831a,0x21ade733fe,0xb50b5b677,0x22343ab296,0xbc3f7c00a,0xc27cb42a76,0xbc3fb9f8e,0xc28216fe06,0xbd97b5204,0xbd97f3188,0x21abb09282,0xb50e7894a,0x21ab9d3d46,0x21ae4db24e,0xb511da54b,0x82351bf,0xb51029ac6,0xb3b7f08d7,0x21abb84ec2,0xbcc0727a7,0x223c406d92,0x3d04193b2,0xb505e3bf8,0xb4aff4943,0x21bb388f2e,0x3d0419ed2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelNA s14_T 5 s14_d_5_0 := levelStepA_fast (nl := 12) (nx := s14_x_4) (decHints s14_P 76 [0xda98d4d0b32b30b3a913d13d313d8833,0x3d8b28763d700c63d4b285b31a9f9813,0x1a97f63d700c1b8d4d49e4da00ca00c6,0x3ba00c73d0b23d4981ba00c33d823d49,0x8d6d8883d104d0ea92be4da9833d7b49]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decSt W_tab 356 [0x21adc48e96,0x78da45df2,0xb3b7d12bf,0x4b21b65a2,0xcdb21aab12,0x21b3276226,0xf0b129232,0xb3b7d1588,0x3c923d786,0x4b21f4526,0x229504f92e,0x3c8c90e02,0x3c2c913aa,0x3c2c9150e,0x3c2c91672,0xb734a5cfe,0xb7455340f,0xb459c7313,0xb7354091b,0x12ee11cb16,0xb3d8b6e27,0xb73807b2f,0x524b95d342,0xb42ee41b7,0x5250f8a6d2,0xb88cdea73,0x5296d89d36,0xbd6d48c5a,0xdca79be1d6,0xb459212bf,0xb47c38f7d,0xb47c57e8d,0xb45f567ba,0x12b5f160b6,0xb3de413c3,0x12b8a1d5be,0x3c3265322,0x12f62513ae,0x7be0c5032,0x12b58ffc32,0xb4b14ceda,0x3d0570cd6,0xdb2c9dde7,0xb4592c6ff,0xc552fd967,0x13cfed9b62,0x21ab13efd6,0x78db5adde,0xb88d79b1a,0x40e19d916,0xfe4ff1cad6,0xb9baaca26,0x420ed0822,0xcb35924da,0x5389b62d6,0x1b58f1adbd6,0x1a4340851e,0xc3243b8da,0x15bce35c3d6,0x1a432f1ef2,0x3d0428f66,0x51044b116,0x70368cd9de,0xfe52a23fde,0x376538aa722,0x703befad6e,0xfe5805136e,0xf2900582e,0x21315721d6e,0xb42eed7e7,0x12bdac99e2,0xb42ee0012,0x15bd6490c6e,0x14cf739fae,0xb88cdeb57,0x299fca9b936,0xb3ad23e5c,0x3c48c0bf6,0x3c9eee942,0x2f36fab7732,0x3c8ca8416]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelNA s14_T 5 s14_d_5_1 := levelStepA_fast (nl := 12) (nx := s14_x_4) (decHints s14_P 3 [0xb0b73d]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ s14_d_5_1)
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := (LevelNA_append s14_l_5_0 s14_l_5_1)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 321 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := decSt W_tab 356 [0x58745550df48,0x48da4d7e34ac,0x1b4e45914ff5c,0x1028269c686f,0x87c50d40e3f6,0x49289dcd4a6c,0x1028269c685c,0x102826d28dbc,0xfbc165b7c68,0xfad20e00bd8,0x1028269c78ab,0xfbc165b7c67,0x587427994908,0x48da1fc69e6c,0x1b4e42b5d691c,0xfbc165b7c5f,0xfbbb2dceb7f,0x1028269c680b,0x2f5c3641bff6,0x48da1504d56f,0x48da1504d838,0x48da14bf3a7f,0x48da6d7df43b,0x48e1e83bb636,0xfad20e1ea54,0x1b4e4209ba068,0x1b4e4209ba01f,0x1b4e4209ba2e8,0x1b4e415dbc8fb,0x1b4eb90998af6,0xfacbd616819,0x11100e9e4908,0x11535f4a1c6c,0x13f485b8c31c,0xfad20dfff54,0x1028269c6c27,0x1a8ed67e3422,0xfacbd654b2f,0x102826a04bab,0x1a8ed68213a6,0xf9dca9af4a7,0x1a047a7cbca2,0x102826d28aec,0xc5a2d0896912,0x1a047a7bff43,0x4e03527647af6,0xfacbd61681c,0x7cdb84263027,0x7f6db560e01c,0x873ab16378a6,0x1a047a914c26,0xffc9bb097dc,0xfacc015c361,0x7cdbbc9f8f67,0x7cdbbc9f8f68,0x7cdbbc9f8f71,0x7cdbbcb6c2b8,0x7cdbbe2631fc,0x4928d5ff1c5c,0x7d335b9a0e9c,0x7cdbbc9f8f5f,0x7cdbbca1813a,0x7cdb7966596f,0x7d317cec8ff6,0xffb4629dc38,0x873ab1540026,0x5874550966dc,0xf9dcab173af,0x873ab155ef36,0x48da4d4ddeec,0x87678f00d436,0x587455096147,0x5874550f2e7a,0x58ca155a3d36,0x8a2e1e1c4476,0xf9dcaa9b07b,0x873ab14e2c02,0xffb48de3861,0xfa18d697a27,0x873e740df5ae,0x53add885462,0xffb4629dca4,0x873ab13fa416,0x873ab1c429c6,0x873ab13ec006,0x346373fe78,0xb7e2162bb,0xffb666d47e6,0x615e9a9be6,0x48da4d36a75f,0x48da4d36aa28,0x49300d83a7f6,0xffb4629dc14,0xb7e0a3654,0xb7e0c2566,0xffb4629e022,0x613e573422,0xb7e1004ea,0xffb462dbfa6,0x613e5b13a6,0xffb48de34ae,0x61410b88ae,0xffbac58df9c,0x873ab13eb237,0x87c8ca9fc4f6,0xb465dccbf,0xfadda70b57b,0xc57e0477b,0xf9dcbcdb277,0x7cdb84263031,0x58c2a5587c9c,0x7cd40174273b,0x1a047a933b78,0x1a047aa4a2c6,0x49289d9cf4ac,0x587b8c91c836,0x7cdb7966595c,0x7cdb799c7ebc,0x7cd4015cf80b,0x1a047a7c0c48,0x7cdb8ee7f928,0x7cdb84264398,0x7cdb796669ab,0xfacbd6177e8,0x1a047a7c188a,0x7cdb8ee7f931,0x49289d85bd31,0x1b4e4209ba031,0x7cdb8426304d,0x7cdb8426501c,0x7cdb84283f2e,0x7cdb7966762f,0x7ce2f424382a,0xfacbd61846c,0xb4590d04d,0x12b58ed82a,0x7cdb8eff2c78,0x49289d9cf1dc,0x7ce3957cf01c,0x7db0ae46491c,0x7cdb8ee7f927,0x7cdb8f4a994c,0x4928a847861c,0x7cf2884801dc,0xfbed9a0dc1c,0x7cdb8ee7f91f,0x7cdb8ee9eafa,0x7cdb7966590b,0x7cf1e99f9ef6,0xfbbb2dceb38,0x59ce594556,0x49289d85bd1f,0x49289d85bfe8,0x492892c5e5fb,0x48e184bb3338,0x7ce2f4241b14,0x7cdb84263068,0x7cdb8426305a,0x4efca3c93015c,0x7cdb84263146,0x7cdb84263714,0x7cdb84282626,0x7cdb79665d27,0x7ce2f4241f22,0xfacbd616b64,0x7cdb842c05aa,0x7cdb796a3cab,0x7ce2f427fea6,0xfacbd654ae8,0x7cdb7c1ab1b3,0x7ce2f6d873ae,0xfacc015bff0,0x15cc375b733554,0x7cdb799c7bec,0x7cd4015cf112,0xf9dca9a3d54,0x7ce35a531e9c,0x1a047a7bfe60,0xfacbd61c72c,0xfafe9863c9c,0x1a9dcebd852e,0x1a053ecc9ab6,0xaba218f9b4a6,0x91a8d92a0381,0x91a8dc0302aa,0x91a1614540a6,0x1a047aa0e76a,0x1a087063bc6e,0x1a04b304d5f8,0x1a0571e51576,0xf9dcac2e05b,0xf9ec21a823b,0xfbbd320679c,0xfacbd7c851f,0xfcaa8738cfb,0xfad94833c9c,0x1ba17788c979c,0xfad290e5efa,0x1a04e374a2f6,0x58742751d09c,0xfbc3c03be6c,0xfbbb5a87b3a,0xf9dcab1734b,0x2ed1da56cb36,0x58741c9007b5,0x587411eb3afb,0xfacbd7c852f,0xf9dcab195ff,0x1a047a935dfa,0xf9dcaaa0d33,0xb3aec1703,0xface5cb74ea,0xf9df04ff0eb,0x1a04a031b8e6,0xfa1adaed4b3,0xf9dcab1f8bc,0xf9e15e2e4ec,0xb3b072f6c,0x53afdcd0e12,0x48da1f9648ac,0xfbbd3206207,0x2efeb801b036,0xb45a85854,0x48e1a572a6ac,0x48da14d47fc5,0x48da14d48ac7,0x48da14c3235f,0x48da2a46b53b,0x48e1a5047736,0xfacddaaab54,0x166e1f97e4705,0x166e1f97e5207,0x166e969801836,0xfacbd657323,0xfcaa85c7aff,0x1a31583e42fa,0xfacbd74c1eb,0xfcaa86bc9c7,0x1a31584d91c2,0x3ad5872e206ec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelNA s14_T 6 s14_d_6_0 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 357 [0x1497b060005b011885a8691b01490b0,0x720700100cb002a88881d13b9b77008b,0x89113d7966913d060894905959625944,0x14d9913a7ca398922214d313d8eb2869,0xd3863d49a0dc2d491a0d0b349010cd4d,0xa14d14d63d4923d00d4b8912c2dfb000,0xd33d1200d083388c2d5a5a14d23d11e5,0xd23d704d41d33d82832de95b8973d00,0xd33d4918bca880d850d873d8b28d0dd,0x49f90ebbcb5a0b73d3b10e5a999983d8,0x6d19a0af6d89313e6d5ad6db0d804d7b,0x30379fba90ead01313d5a8f6d28ba9af,0x1d9124d311d24d072a707d0707db989,0x13098fad8937989339b78e90124d3606,0xd7b495929720db2b78e94b0000f39fad,0x7d338330832817da97022e900bd02ab0,0x17da7f2ead00028e905d7f4d8e927d82,0x2a8e4f3362d33310f8324d737d805d28,0xa92a8630ce4d2a63d48e4fa0dc2d346b,0x2c30c23dc9200d8930c69830c]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decSt W_tab 356 [0x1a047fec9422,0x439f3f738212,0xfacbd655070,0x1a047fec5b58,0x48da1557ffec,0x1b2fa571e436,0x1ba1778925f3a,0x1ba1ee88e5836,0x1a9a16bf88ae,0xfacc015c298,0xfbbb5a68c2a,0x2ed1da54dc26,0x58742751cb07,0x58742757983a,0x588a820d4c36,0xfbc3c03b8d7,0x2f9094266976,0xfbbb5a0b806,0xf9dcaa9b017,0x2ed1da4f0802,0xfbbb5914698,0xfa18d6979c3,0x2ed59d0ed1ae,0x53add87c952,0x2ed1dac505c6,0x58741c901439,0x58741c900235,0x58741cbe6b8a,0x587b8cba6486,0x58741c8ff7c7,0x58741c9024cb,0x58741c95f1fe,0x587411d428ff,0x587b8c91eafa,0xfacbd657333,0x58741ca540c6,0x587411e377c7,0x587b8ca139c2,0xfacbd74c1fb,0x587419f4d2b3,0x587b94b294ae,0xfacc5861ce7,0x586c9f371212,0x1a047fec5b57,0xfacbd66e64c,0xfae3def49ac,0x1a047b471406,0x1016c948bedc,0x140eb350ea1c,0xf9dcb0a681b,0x48da0a015a43,0x48da0a3396bc,0x91aa2eb0a4dc,0x1178c4b94afa,0xfacbd616822,0x299beae00baf6,0x11100e56c005,0x11100e5c983a,0x208210fabb436,0x1a047af3ec56,0xfacbd616823,0xf9dca9af1da,0x3c2c845da,0xf9dcada0897,0x1a047abbd092,0xfa18d99d243,0x1a083d7b9a3e,0xb3b071ed5,0x53addb80ba2,0xfacbd616738,0x1a047b01988a,0xfacdb00009a,0xf9de5847c9b,0x1a0495664496,0xfa1a2e36063,0x1a0852c5285e,0x53af30199c2,0x1a047a81cbbf,0x1a04956641e8,0xb42f5bb36,0xf9dd00aa532,0x3c837f932,0xfa91da31173,0x1a0fcd84d96e,0x5426dc14ad2,0x1a05397b2926,0xfa18e23227a,0x100a3e59bb7a,0xb88d1d37a,0xa75c5b60cf2,0x1a083d475e6f,0x1a0fcd88b218,0x53ade415a76,0xf9dca9ac3f6,0x3c2c817f6,0x5a38e77f376,0xf9e15e6bd76,0x40e141176,0x53add85bd7f,0x53b97167e52,0x5426dc71128,0x7ce2f4241af6,0x1e80908f7df6,0x1a0561c267f6,0x3c3ef7306,0x1b7a70db7836,0x1a047b5c59b6,0x70a920c5376,0x1a047a7da37a,0x1a047bd43f96,0xfbbeb548ffc,0xb507b6d0c,0xfbc213e283a,0x2ed245ec7836,0x2f6b2e719cae,0x2ed1da3f8e86,0xfad2ba3b373,0x1a536ed26c36,0x1a9dd416ad6e,0x1a047fe49f46,0xda73f31858f2,0xfacc015c016,0x1a083d475e66,0xf9dca9a3d7a,0x53add85bd76,0xfaf4adbe7dc,0x1d9138d73df6,0x1a07b6c19236,0xf9dcb1bd53b,0xfbd0b141928,0xfbbfe278b98,0x10067e468fbb,0x10067e619773,0x10067e61976b,0x3b7bf22c3cc31,0x3b7bf1803f4fb,0x3b7c692c1b6f6,0xfacbd616827,0x58741c905425,0x587412558c4b,0x587b8d134e46,0xfacbde6d67f,0x53b91a62152,0xfad08ac0634,0x1a6d2e285642,0x4fa2e6f1b041c,0xfae159897e8,0x1be327382af6,0xfbcc2780c67,0xfbbfe27783b,0xfbbfe278a34,0x2f3a8debe642,0xfbbfe277831,0xfbd361b3d1c,0x4fa2e79dccd1c,0xfbd0b141be8,0xfbbb2dcec28,0x30b086fbbaf6,0xfbcc2780f28,0x11177e54a80b,0x10067e4a62bb,0x2f3a8defbaa6,0x96d4b9117b52,0xfbbb2dceb69,0x2ed1da3f8e91,0xfec9bfad6fb,0xfad08ac141c,0x10067e469c2f,0x1a6d2e28642a,0xfae409fbbe8,0x11b84d4472fb,0x1c1efd263af6,0x4ff693709d2f6,0xfacbd616829,0x9402f1d569f6,0x11177e588bb3,0x11177e588bab,0xfad08ac4d20,0x1a6d2e289d2e,0xfaedf4a10a8,0x1cfba20415f6,0x96d4be7a10f2,0x96d4be7a05d2,0xfacbd654b19,0x1a047fe49f51,0xf9dca9a3d85,0x53add85bd81,0x1620fd27062f6,0xfacf5d939e0,0xb45b9d1f0,0xfad84815e7a,0x1a053ee7a276,0xfad846271a6,0x1a053ec8b5a2,0x1b1937e90dae,0x1a047a7bff52,0x2a41df8a6611c,0xfbc9f823f1f,0x301af02892f6,0xfacf68301dc,0xfaf52ed3e9c,0x2a41dede4981f,0x2a41dede49ae8,0x2a4255de282f6,0xfacbd61682b,0xfadaa06c214,0x1b4d90650722,0x1b4d9068e6a6,0x1a047a7c0c53,0x497373b11a1c,0xe4de6db9c91f,0xe4de6dbbbafa,0xe4f4c8716ef6,0xfbbb2dceb43,0xe4de63209c6c,0xe4e60b6d585c,0xa499eb756c,0xe4e5d5c54e3a,0x1a047a970e83,0x497368ef511f,0x497368ef53e8,0x48e184bb3343,0xe4e5d2f5eb14,0xe4de62f80714,0xe4de62f9f626,0xe4e5d2f5ef22,0xfacbd616b6f,0xe4de62fdd5aa,0xe4e5d2f9cea6,0xfacbd654af3,0xe4e5d5aa43ae,0xfacc015bffb,0xe4d6e02ec112,0xf9dca9a3d5f,0xe4e63924ee9c,0x1a047a7bfe6b,0xfb00c7c09dc,0xfbbb5b5fdb6,0x2ed1da644db2,0xb3d8563e4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelNA s14_T 6 s14_d_6_1 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 277 [0x2a3d9b49b0df30c32a42a098d30c5ac9,0x9209a9a93bd1982bd10f3a8cacaa3d22,0xda7f3040c8bfad047d008b219697b09c,0x93ada1aaa83a713b15929592a49fb047,0x30f59820f1da217d8dadabb09aaa20f4,0x6b3a3a04dcaca73d3ada33dcaf4fa30c,0x83a3af4d257dca9bca127dca9bcacafb,0xa7d30c3a7783d57de957d3a83a1440c7,0x29592b4b0d4bdaa4bd9bca20f205d1ec,0x3a74bd83a30f2540c73a37d27aa73a99,0x2a2a77f4f192a77d4d8b5a2a3a3ae30c,0xbd5bd4a40f334a1b31b3a955999b7f58,0x60265943b1002d9623a719cb02840f75,0x3330b3a26aa97cb009a7f90259590026,0xa10b7f92b840d60f60f4a50f33a0da0d,0xb497b096bd29009c7fc7f4a05f333294,0xed0ce96bd3967b399]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := decSt W_tab 356 [0x2ed59d24175e,0xf9dca9a4dea,0x53add9cf1f6,0x101574fd375c,0x91a8da651d5c,0xfae766a97fa,0x1a0630d0dbf6,0x1015ac3b6247,0xfaf5315daec,0x1298e7fa8e47,0x91a911a34847,0xfacc015d1ff,0x1a5303448ac2,0x101573eaa374,0xaba218f9adb2,0xaba21e5a9396,0x91a16121589e,0x91a8d9528974,0x91a8dc02fbb6,0x91a1614539b2,0x91a8e163e19a,0x91a166a61f96,0x91a52405035e,0xfacbd616743,0xfacf894e95a,0x1a04b2fb2d56,0x1a08705a111e,0x1a0feb19c22e,0xfacbeebe7b6,0xe4e5d2f5eaf6,0x12b7193bb6,0x1a047a7dae9a,0x1a08fedbeb2e,0x48da14bd4b67,0x48e1854a4d96,0xfacbdf081b4,0xb45975646,0xfacbd65fb42,0x12b5934f42,0xfad8716c62e,0x137f441a2e,0xfad2390d184,0x1a92946c2b96,0x10425ef65833,0xea1963602e36,0xfacc030cab9,0x48da14bd4b68,0xfacbd61682e,0xb459757aa,0xfacbd65fca6,0x12b59350a6,0xb4596a629,0xea193303c86e,0xfacbd654b23,0x1a047fe49f5b,0xfacc016704a,0x12b843c44a,0xfacc015c02b,0x1a083d475e7b,0xfacbf3d1d8c,0xfaf584e231c,0x1a071005e6b6,0x1da3ebb1a2f6,0xfadb77aec66,0x1a0571e13062,0xfacde0b4e7d,0xb45f74e7d,0xfbbd386d26c,0xfbbbdb43f2c,0xb506a162c,0xfacde0b4e6f,0xfacde0b5138,0xfad4be90e5f,0xfcb36e0163b,0xfad94e9a76c,0xfbc4162a067,0xfbc4162a05f,0xfbc4162a328,0x1063fc8a780b,0xfad4be72354,0x1063fc8a7c27,0x1063fc8a7803,0x1063fc8e5bb3,0x1063fc8e5bab,0x1063fcc09aec,0x10dbb3266f28,0xfbc9770e868,0x680e2f247c98,0x680e19a2d9bb,0xf9dcb103adb,0x680e19bde173,0x680e19bde16b,0xfbbd32067a5,0xf9dcab17fbf,0xfbbd320679f,0xfbbd3206797,0xfbbb2e0d9ef,0xfcaa85c5ddb,0xfacbd62a13c,0x10412729d5828,0x1a047a933f62,0xfacbd6167ea,0xfacc015c828,0xfbc7f3ce428,0x104127d5f2128,0xfbbb5a87f66,0x2ed1da56cf62,0xfbc3c03be67,0xfbc3c079c88,0xfbbb2dcebea,0xf9dca9a94c3,0xfbbb5a87446,0xf9dcab16c57,0x2ed1da56c442,0xfbbbb095a2a,0xf9dd012523b,0x2ed1dfb7aa26,0xfbbb5914c28,0xfa18d713603,0x53add8f8592,0xf9dca9a3d2b,0xf9dcb2195e7,0xf9dd0827bcb,0xf9e15e2d47a,0xdfab004755ab,0x10193120f4ab,0xface5c1c99a,0xf9df046459b,0x1a04a0280d96,0xfa1ada52963,0x53afdc362c2,0xfa18d714276,0x53add8f7a72,0xf9e15e6c308,0xfadacd437aa,0xf9eb758b3ab,0x1a05673a7ba6,0xfacbf42ed88,0xfa068395933,0xf9fb422a733,0xfa92864e6f6,0x54278831ef2,0xfa92864da73,0x542788313d2,0x100a3e59c10a,0x5a38e77f906,0x680e2f3b9c89,0xfacdda527c9,0xfade5308cad,0x680e2f24692d,0x4919a2b110ed,0x680e2462a048,0x680e2462ba8c,0x680e19a2e09f,0x68159460a29a,0xfbcdaac109c,0x680e2479d383,0x10dbb33da278,0x680e2f3b9c83,0x4919a2b8dc68,0xfbbd3f50b98,0xfbc97881bb8,0x680e2f246c0f,0x680e39e634fb,0x6824aa1f7ae6,0x48da14d4d478,0x166e1f97e9bb8,0xfacbddb3c0f,0xfcaa8d243eb,0x1a3158b40be6,0x48da159200fc,0x680e2462a068,0xfade5308f68,0xfacbd61682f,0x113926aa90fb,0x1b9fd68c58f6,0x680e2462a03b,0x680e2462b234,0x680e2464a146,0x681594609a42,0x13487eac551c,0x10dbb32671e8,0x10dbb32860fa,0xfacbd6167ed,0x1bf52407b52f6,0x680e24649218,0x680e2f24693b,0x680e2f247b34,0x680e2f266a46,0x682489dc1e42,0x680e2f246931,0x680e2f870c18,0x68251302d1b6,0x1348896e1e1c,0xfbc9770eb28,0xfbc9772da3a,0xfbbb2dcebed,0x300fb80beff6,0x680e2f2a3eaa,0x680e19a6acbb,0x682489dff2a6,0x680e2f265b18,0x680e1c5721c3,0x68248c9067ae,0x6806a1997752,0x2ed1da3f8e37,0x91e8775f4d6c,0x680e521c283b,0x58741c904bcd,0x680e2462a04d,0x680e2462c01c,0x680e2464af2e,0x680e19a2e62f,0x68159460a82a,0x58741d0bbaea,0x58741249f1eb,0x587b8d07b3e6,0xfacbddb3c1f,0x7cdb796658fb,0xfae7bc98aad,0x48da15fe4c7c,0xfacbd616830,0x120a936bc8fb,0x1c71434d90f6,0xfa231653a73,0x1a08e147026e,0x53b818373d2,0x680e2462a0e7,0x680e2462f920,0x680e2464e832,0x68159460e12e,0x9411e750edf6,0x680e21bfcef6,0x6806a7020cf2,0x680e21bfc273,0x68159c7d846e,0x6806a70201d2,0x1a047fe49ef7,0x680a6464c0f2,0x53add85bd27]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelNA s14_T 6 s14_d_6_2 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 220 [0xaa73a29760f50b50f0e5b549eaa9ed0c,0xd3b15a9970f80dc1d09180dab14d0b7,0xe0c3a2b0d70ff1d593bb0db0d5a70ff,0xf0d590777bde9c1d098e99b49094997a,0xf1d7bd80f80f80dc1d0969c1d80d77bd,0xd37990f554290b2bb0d80ff1d593bb0d,0xb1d49f910b90f30989132a15d8937920,0xf625d19a15db0f1379a0ff98b0ff9a0f,0x290bd1988a0f3025d015d0090f020ba0,0x1bdc0ff93b301a597b4949c0f3965959,0x90390491b491049006921d805d1d0f88,0x494910262cb0020d869190b31b4901d3,0x20d01937815f7b49d7f02615f239597b,0x7e93a7abca39cb01]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := decSt W_tab 356 [0x69012eb9e9f6,0x16c155c482478,0x16c1d62c5e81c,0x48da1f9648b5,0xfbbd3205710,0xfbbd3206e8b,0x2efeb801bcba,0x16c15516f2868,0x16c155c30f11c,0x16c15516f281f,0x16c15516f2ae8,0x16c1546af50fb,0x16c1cc16d12f6,0xfacbd6167ee,0x48da1f810305,0x2ed1da3fa2fa,0x217dcc5370eed,0x48da14bf3a20,0x48da14bf519b,0x48da14c32fbc,0x48da0cb1d8ff,0x48e1876f9afa,0xfacc015cf18,0xf9dca9a708b,0x1a047a7c3886,0xf9dcabb1797,0x1a047a9cdf92,0x1a047ffdc576,0x53add991aa2,0x1a047a7bff17,0x1a047a9cde47,0xfacde71cccd,0xfbbd3206f3d,0x16c155c482489,0x16c1d62c5e82d,0x3463531e79,0xfbbd3206eb4,0xb5069cca4,0xfbbd3206e8a,0x21cb4dc28a,0xfacdda4e688,0xb45b96c7d,0x48da14d47d08,0x48e1a500a59a,0xfacdda6d9b8,0xfad5eba3c48,0xfacbd61a482,0x1a31583a7426,0xfacbd617ed4,0x1a047a9cde68,0xb465dcccd,0xf9dcabc0f1f,0x16c155c30f12d,0x49d49f3902ed,0x16c15516f2848,0x16c15516f428c,0x16c1546af689f,0x16c1cc16d2a9a,0xfacbd617f92,0x3463530f2d,0xb50529948,0xfbbb2dd029a,0x21ab0a569a,0x1b50d3e5622ed,0x48da14bf51c4,0x34634b5308,0x34634b6d4c,0x346345a01f,0x3468a6849a,0xb4592d9b8,0xf9dcabb509b,0x1a047a9d1896,0xfacbd61a561,0xb45911018,0xb3ad1362b,0xfacbd61a426,0x12b58ef826,0xfacbd862ab6,0x12b5b37eb6,0xf9dcabb1d22,0x3c2e87122,0x1a047a9cdf27,0x1a047a9cde48,0xb5069e9ac,0xfbbd3206a5f,0x48da1f9645df,0x48f09a7c11f6,0xfbbd3224614,0xfbc5435c01f,0x2efeb7fdcb22,0xfbbb2dceb30,0x2efeb801a7f8,0x2ed1da3f8e58,0x48da14d47faf,0x1a31583e2462,0x1041272b48b83,0x34634b6233,0xb45a80397,0xfacdda4e232,0x12d5d23632,0xfbbbdb3f9de,0x48da1f86dcab,0x48f0850dc5a6,0xfbbbdb3f9c4,0xfbbbdb4235c,0xfbbbdb4235f,0x2ee0ed4a2f12,0x104127d765478,0x48da1f9648af,0xfbbd3205703,0xfbbd3206633,0x2efeb801b462,0xfbbd320668f,0x104127d765483,0x3463531e73,0xfbbd320664f,0xb5069cc97,0xfbbd3206632,0x21cb4dba32,0xb5069d0de,0x217dcc53eda68,0x34737dcae8,0xb51824538,0x48da1f9648a7,0x3463531e6b,0x346353120f,0x34635ace3b,0x34737d7ba6,0xb5069d0c4,0xfbbd3945a7b,0xce3c51268,0xfbc519c813b,0xb5069fa5c,0xdfab15e01878,0xfbbb2e0cd6b,0xfcaa85c5157,0x2efeb801a942,0xb5069fa5f,0xb5069ccd6,0xb5069ccc2,0xdfab15e0187b,0xb5052a03b,0xb5b146927,0xfbbd3205b12,0x21cb4daf12,0xfbbb2e104e2,0x21ab0e58e2,0xfcaa85c6d12,0x30a089c112,0xfbbd32056ff,0xfbbd3205720,0xfbbd320570e,0x2efeb801a7f7,0x2efeb801a818,0x2efeb801a806,0xfacddcd6c6f,0x1076cfa848e7,0xbd6e01cfb,0xfacdda4e6ba,0xfacbd805c4b,0xfcaa8776427,0xfacc0160827,0xfcaab0d1003,0x48da14d59b54,0x48e30aabe936,0xfae43521d54,0x48e1a572a3df,0xb45b96c6f,0xb734a583b,0x48da14d4be3b,0x48da14d47d3a,0x48da164f851f,0x48da14d483d4,0x48da14bf3e4b,0x48da2a42d027,0x48e1a5009222,0xfacdda6c640,0x48e1a50471a6,0xfacddaaa5c4,0x48e1876fbf22,0xfacc015f340,0x48ff72669512,0xfcaab0cc930,0x48e1a5008e30,0xfad5eba3c7a,0xfad5eba4314,0x107e2a22a327,0x1a047a7c6506,0xb4590d0df,0x12b58f24a6,0x166e1f9be152c,0x166e1f9be152f,0x166e9697c3322,0xfad1620215f,0xfcb0117293b,0x1a31b0f8f136,0xfae93fd8edc,0x1a3158951f12,0xfad1620258b,0xfcb01172d67,0x1a31b0f8f562,0x1a31583ab9ae,0x1d0e54de7f22,0xfacdda54d47,0xfae93fd8edf,0x1a315843e7d6,0x3ad5872e2041f,0x1a047a820452,0x439f3a08f242,0xfacbd616b5c,0x1a047a81cb88,0xfacbd654ae0,0x1a047fe49f18,0x3ad5fe2dfeef6,0xf9dca9a3d4c,0x53add85bd48,0x135769680230,0x5335bb3ab8a58,0x48da1557fd1f,0x48e25bdee6f6,0xfad94851b14,0x1b2fa56dff22,0x1a047a7d5b2a,0x1ba17788e7a26,0x1ba1ee88a7322,0x1ba1eeb3ec7ae,0xfbbb5d8ccd6,0x2ed1da871cd2,0x2ed6007fdc6e,0xfad28fcf1da,0x1a04e36335d6,0x1a08a0c2199e,0xf9dca9a4832,0x3c2c79c32,0x1a9a16b7cc6e,0xf9e15e2d436,0x40e102836,0x3c7592a96781c,0xfad89c162e8,0x1b20aff276f6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelNA s14_T 6 s14_d_6_3 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 736 [0x67d5594749cb00010f3b322d33133390,0x22d3835d4a4a77d2e4a21d37b021d67d,0xf21d01fb9b9050c0b9b977d0eb9f0f33,0xd300d7710f01f077710f34d10f735d25,0xd3893e0f2a35d11f377d2a4a2a3320,0x20d334d5a2a2a0b25f69090901fc9f0f,0x7d4a4a9bd0e4a21d7b021f2a21f89379,0x1b87d721d3bbdb9050c309bd0eb98388,0xf4b4a88831f20d9bd710f7bbd01e710f,0xf20d87d092a8ebd4ae7f4b4a8dbd4a31,0x8fb92a0b0bf7f20dabd092a2a0b0b41,0x30c8b079e7fb90cdb9830c07931f300d,0x2d61fa30c0cd6b79bbda30c41f8961f9,0xb07e30cebdfb7d30c0cdcb07d30cdbd4,0xa4a494a4aa94a3cbd5a5a2ae30c761fc,0xd3b9abd19987d344da9f94a4af944d4,0x71f4920ddb4971f12d5a3490b7cbd60d,0xd8989093897d494a45d49494a4a490b3,0x4b712d5a97d0492cdb9b9fb0bbb9da45,0x9341cd497d090937712d2cd0775a5abb,0x49835f8b3b322d2e381f3981f03a090,0x2d384cd494a91f0e494a4a490b33cd7b,0x495cdb9ab97f00eb991f0eb9b1fb9332,0x30b337712d5cd02e712d7cd4b74cd6cd,0x34af94a4af9d1f4a4af988cd33b1d3b3,0xd1f40d38e1f331b49f94a45f0e494a0b,0xd494a8cd4a7a4a394a888a7d4945f44d,0x8c3d4ab3d494a4ac1f4a0e498b7d4aa7,0x9f1f13f90b0b43d491ef94cd35d39f98,0x1f44d02ff90b0b55d49f9f9a1fe0f39f,0x1e339d7df91b494ad7d494910b3494ad,0xcd18fdcd65dccd12f388ccd0b383bcd1,0xf2e1f0eb922d8822f33830b1e22d53de,0xb9b9bcd029cdb9b922dfcdb9b9bcd002,0xdb965d0b9a7db9b922f83b9b932f3e7d,0x3d40df7db918f0b9b3db954ddab9b975,0xdb7d01d875d53d7b953d53d88e3d53d4,0x7770ddc3d497d2d75d7077d2d79977d2,0xf96cd39d3d25f03903970ddf7d7070dd,0xa17b00d33344da9f97cdf934d7f97f9,0x13d1f444993d8cde4f00d00d7b00d00d,0x7d1dd3a9a9e1f8ba9a85d19a0a85d0a3,0xdebdacd4b7d51f99dbd55d0a43d85da,0x2f0742fb98930385d3a90bd3d11ffbd1,0x3d222fc9112f99ecd2ccd2b191972a74,0x1aeb3a75da30c2f0d332f1900dfcdc9e,0xaa83a3b1990b75286b77029786950d0a,0x5906aa997ab63a]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := decSt W_tab 356 [0x4989d928971c,0x10412729d581f,0x10412729d5ae8,0x10412729f49fa,0x10419e29b42f6,0xfacbd6167ab,0x1a047a7c2672,0x1a047a914532,0xfacc58be71a,0x1a047ff22b16,0x1a083d510ede,0x1a047a7bfea2,0x1a047a9143e7,0x1a047b0179f2,0x53add8d7982,0x3c7592a967827,0xfad89c17234,0x1b20aff28642,0x10412729d587b,0x1a047a91c522,0x4989d9289727,0x10412729d583b,0x10412729d6a34,0x10412729f5946,0x10419e29b5242,0xfacbd6176f7,0xfacf5d8d467,0xb45b96c77,0xfacc030d986,0x1a047a971d82,0x48da14bd483b,0x48da14bd5a34,0x48e184bb4242,0xfacbd617660,0xfacbd6176f8,0x1a047a916c22,0xb3ad12474,0xfacbd6192c8,0xb4590fe04,0xb4592ed16,0xfacbd619212,0x12b58ee612,0xb45f93c23,0x8135abf,0xb45abeb5a,0xfacbd7a9056,0x12b5a7e456,0xfacc02b055e,0x12b858595e,0xfacbd620f43,0xfad23906aa7,0xf9dcaaf7c02,0x1a047a914452,0x1a047b660932,0x1a047a9143e8,0x1a9293dd2042,0x3c2dcd002,0xfbbbdc55e6f,0xfbbbd9eb433,0x2ee105801e36,0xfacc030ca58,0xfacbd61678c,0x115369c4581f,0xfbc39533fa6,0x2f8cd4133122,0xbc1474998,0x107a77839c14,0x125ce452f61c,0xfacc015bba4,0xfbbbd9d3f47,0x125ce452f61f,0xfbbbe052e1b,0xfbbbda864da,0x2ee0cd106fd6,0xb4592c644,0x2ee0cfc0e4de,0xfacbd616b4a,0x2ed1da455b82,0x1a047a81cb76,0x2ee15e3ce966,0xfbbb2e0ddf2,0x21ab0e31f2,0xb4596a5c8,0x2ee0d523b86e,0xfacbd654ace,0x1a047fe49f06,0xfacc015e966,0x12b8433d66,0xfacc015bfd6,0x2ed59d0aee32,0x1a083d475e26,0xfacbe0d80bc,0xfae307d0b9c,0x2ee0cd0b1082,0x1a047a7cb01e,0x1a0569cfd576,0x31247578f9f6,0x1c088cecf4f6,0x3c7593558411c,0xfbc7f3ce41f,0xfbc7f3ce6e8,0xfbbb2dcebf2,0x2fee0fb606f6,0x4989e3ea601c,0x104127d5f211f,0x104127d5f23e8,0x104127d6112fa,0x10428d816c6f6,0xfbbb2dcebab,0xfbbb5916676,0x2ed1da3fb672,0xfbbb5a68536,0x2ed1da54d532,0xfbbbb076b1a,0x2ed1dfb5bb16,0xb3d8558c4,0x2ed59d149ede,0xf9dca9a42ca,0x2ed1da3f8ea2,0x2ed1da54d3e7,0x2ed1dac509f2,0x53add8d7976,0xfbc7f3ce47b,0xfbf121a3b67,0x3c75935584127,0xfbc7f3ce43b,0xfbc7f3cf634,0xfbbb2dcfb3e,0x2fee0fb61642,0xfbe201210e7,0x104127d5f217b,0xfbbb5a70526,0x2ed1da555522,0x4989e3ea6027,0x104127d5f213b,0x104127d5f3334,0x104127d612246,0x10428d816d642,0xfbbb2dcfaf7,0xfbbeb545867,0xb507b3577,0xfbbb5ac5d86,0x2ed1da5aad82,0x48da1f7f113b,0x48da1f7f2334,0x48f07a36c642,0xfbbb2dcfa60,0xfbbb2dcfaf8,0xfbbb5a6ac26,0x2ed1da54fc22,0xb3ad1245a,0xfbbb2dd16c8,0xb5052c704,0xb5054b616,0xfbbb2dd1612,0x21ab0a6a12,0xb50bb0523,0xb506db45a,0xfbbb2f61456,0x21ab236856,0x81549e4,0xfbbb5a6895e,0x21add3dd5e,0xfbbb2dd9343,0xfbc190beea7,0xf9dcaaf7bf6,0xb3ad1086a,0x2ed1da54d452,0x2ed1db299932,0x2ed1da54d3e8,0x2f5ff3a0b042,0x3c2dccff6,0xfbbeb54585f,0xfec50ae580b,0x3f9b6fcdec,0xb52133f9c,0xb507b356f,0xb50548b33,0xb734a584b,0x21e3839e36,0x58742751d35f,0xfbc3c03c12f,0xfbbb5ac5266,0xf9dcab54a77,0x2ed1da5aa262,0xfbbb5ac4e58,0xfa1b30040c3,0xb3c04711c,0x53b031e9052,0xfbcafa4ec9c,0xfbbb591588e,0x2ed1da3fa88a,0xfbcafa4ecb1,0x48da1f7f1131,0xb5052994d,0xb5054a82e,0xfbbb2dd082a,0x21ab0a5c2a,0x58742753b326,0x588a82096722,0x588a84bdbbae,0xdfab162b854c,0xfbc3c079004,0x2f9094266282,0xdfab162b854f,0xb50b54044,0xfbc3c03b1e2,0x22343105e2,0xfbc3c079166,0x223434e566,0xfbc3c03adcf,0xbc3f7bbde,0x2f9094266137,0x2f9094266138,0xc27cae5d46,0xf9dca9a8413,0x48da1f7f1168,0xfbd59110a5f,0xfbd59110d28,0x48da1fbee22c,0x48da1fbee22f,0x48da1f7f1166,0x48da1f7f1814,0x48da09fd7537,0x48f07a36bb22,0xfbbb2dcef40,0x48da0a0154bb,0x48f07a3a9aa6,0xfbbb2e0cec4,0x48d291f41f52,0xf9dca9a5370,0xfbbb2dceb8c,0x11ecbdf6611f,0x11ecbdf663e8,0xfbc518554d4,0xfbc518743e6,0xfbbb2dcefee,0x2fae7c691a22,0xfbc51edb9d8,0xfbc518b236a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelNA s14_T 6 s14_d_6_4 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 750 [0x95d5750b714d83a9bcad0d77b490d979,0x9692dd4b4971f7b59596964d6d0d712d,0x33a0da0d4a334a3336a0d04a950c27b4,0x5997d6964d1a45d5908d494908d4aa5d,0xb952f89321a8938f89350d7628f01cd2,0x72fb9b5d07900d00d362fda33ab1a55f,0x52f4dd50db93dd41db5d49790e5b0e89,0x8f3eb2201b06950d872f59790e50d2cd,0x36264d64d2dd364d32264d1e25dd0494,0xd49080d80d64dca0ee986dd64d64d62f,0x72f5905a5ac5d775dd75a6dd018de9b5,0xd3b3dd7b490eb0d12d12d82fb0d2b74b,0xf765f70b712d95d28d28d0b78b2282b0,0x96493948a5dc41c0aa982f74dd20b792,0x975f6bd4963839e97dd67b0b497ddb9f,0xdd0b41d40d9ddf0d3ac1dca8dd2e0d31,0x76a5dd50d0a3f1d85f85f41d8dd391a7,0xdd3980ee980d7aa3a3b17c5d73aaa6dd,0x1ded0c51df91b4999118daa95f95fe98,0x59495d2960bd9f982f49b0d885f5b395,0xadd7b4903981f359065492f595459585,0xd60bc0fe9a3df99b1e498ca48d0b32d8,0x4d1a66ead5d12da2fea70b7258d888ad,0xc2f49bdd02dd4b493cd3b2f635f8b206,0xf49cdd4ad2f332e4a3364a04a950c259,0xdd6b5f0a1fa5f594cd064d1a91fcdde2,0x331a68fb98f2f321ab1f2858f30b32dd,0x41d97f97feddb968d030eb91b362fb93,0xf1ed50d80ed41d68d0b341d32df2ffdd,0x64d030050d0bedd9b350d50d5cdd0dd5,0x98e964de9e9e5de948fe92ed04948f30,0xdd59077c5d772ed74d76dd8f5de968d4,0xde96bddd649e92b8b2fe9a3d4e4975be,0xd7b4906db0d12d12d5edb0d3ed882be5,0xdc2f6597ed030d596ed30d0b3b0d3b0e,0xedd5d12da2f813f13f7592b3b03f676c,0xab944d2b3b1ed59597cd78ede5f7d5d9,0x4aaed3e4a0b4af916d1e4aa94aa94a04,0xf40f78f7a8888d31816d44d1b3f94af9,0xf9a98d11e4a9a4a4af9f5f7a88d8f9d2,0x816da9bedf999a8d8f9f9cdd5bd998f5,0xed1023f33f0649cede2f49898d23f40d,0x9f50cdedb9c8d30b9b924a0bedb8d0bc,0xf0b32d743f7ded077743fe9e9c8d8e9e,0xd50d8d8db965d01a1eb965deed060c43,0x7d2de8d736d50d53dd8d1b1a53d50dfe,0xf90b26d6f97f964bf9007d2dd8d59077,0x1a45f4ac1ff90bfed594bf9f97f9774b,0x80fdd7df9f1fa5f81b880b9cd220]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := decSt W_tab 356 [0xfbbb2e0cf72,0x2fae7c6cf9a6,0xbd97b4dd8,0x10193120e40b,0x2f4d40c63bf6,0xfbdac6ee01c,0xdfab15cad6fa,0xdfab0047450b,0xdfc170808af6,0xfbbbaf7f29a,0xf9dd000eaab,0x2ed1dfa64296,0xfbbb5913fa4,0xfa18d5fce73,0x2ed59d05265e,0x53add7e1e02,0x2ed1da455b67,0xfbc33f25b26,0x2ed258a0ab22,0x10193120e837,0x2f4d40c64022,0xb505302d0,0xb5054f1e2,0xfbbb2dd51de,0x21ab0aa5de,0xb50531647,0xfbdac6ee01f,0xdfab15cadb26,0xdfab00474937,0xdfc170808f22,0xfbbb5970e1a,0x2ed1da455e16,0xb50bb051b,0xb3adaa9e3,0xb505e3bda,0xb3adaa9eb,0xfbbb2e69bd6,0x21ab13efd6,0xb50548f44,0xb3d8b1ef3,0xfbbb59710de,0x21adc464de,0xf9dcaa02082,0x3c2cd7482,0xfbc190bee9f,0xfbbb2dcef4a,0x2ed1dac6ede2,0x2ed1da455b68,0x2ed2b15f6562,0x2f5ff3a0a522,0x2ed1da455b76,0xfbbb2dcef22,0x2ed59d07156e,0xbcc07237b,0xfbc44131566,0x223c406966,0xf9dd002e8f2,0x3c8303cf2,0xb50586ec8,0xb42edf283,0xfbbbaf9e46e,0x21b327386e,0xf9dd002f412,0x3c8304812,0xfbc190bf168,0xfbbb2e0cece,0x2ed1dfa82ef7,0x2ed2992f40a6,0x2f5ff3a484a6,0x2ed1dfa82f06,0xfbbb2e0cea6,0xfbbb5916d66,0x21adbec166,0xfa18d65b332,0x785930732,0xfbbb59143c7,0xfbbb59143d6,0x2ed59d0aee17,0x2ed59d0aee18,0x2ed59d0aee26,0xf9dca9a536b,0x102be3fb490b,0x53adda4ae27,0x53b97071c12,0x53adda4ae28,0xcad6287a6352,0xfbbb3833a56,0xfbcca89631c,0xfbbb38904bc,0xb3b7d12bc,0xfbd25f88f9c,0x2ed2c185efb7,0x21abb08e56,0x3056c616a2f6,0x21ab0e9082,0x2ed1da40401e,0x3c2c83c1e,0x3047d09b1ef6,0x2ed1da405232,0x2ed1da402ca6,0x2ed2c9936576,0x4b21b6176,0x30d5ecb084f6,0xfedb0f8cebb,0xf9f28305a52,0x1076ba4d506f,0xbd6f185ef,0xb734a58d2,0xfec537dbf67,0xb7455340c,0x10157eaa766f,0xfacf5d8db54,0xfec50ae5c27,0xfec50b23bab,0xfec50e47aec,0x1362d9fe043b,0xb45b96c81,0x58741cb8906f,0x1298ba69a26f,0x91a8e4125c6f,0xfacc015bbbf,0xfec5362ac87,0x1a5303447482,0xb45b97364,0xb4592c65f,0xfacf5daca67,0xb734a5c67,0x12ee081e62,0xb4596a5e3,0xb734e3beb,0x12ee0bfde6,0xfacc0160ef7,0xb3d85a0f7,0x1a5303447a12,0xb73807b2c,0x524b900612,0xf9dcab54afe,0x1076b2193186,0x132d9074c1782,0xbd6c8f094,0xbd6cadfa6,0xdca7923522,0xbd6cebf2a,0xdca79614a6,0x587b8f5d4666,0x58741c900a8d,0x58741c909afc,0x58741c909aff,0x58741c900b01,0x587411ef1227,0xfacbd805c5b,0xb459212bc,0xf9f0d4be33b,0x1a05bd2dab36,0xf9f0d4be767,0x1a05bd2daf62,0xf9dcaa0a607,0xfaceb22ae1a,0xf9df5a72a1b,0x1a04a588f216,0xfa1b3060de3,0xf9f3db3ff2f,0xf9e15e2e7af,0x53b03244742,0xf9dca9b5337,0xfdd634fcd73,0x576b36e06d2,0x100a3e74c33a,0x535e13fb6,0x5a38e92fb36,0xfadba296b68,0x10fd50bc80fb,0x1b64009e48f6,0xf9dca9a777f,0x1a047a7c3f7a,0xf9dcac2d3d7,0x1a047aa49bd2,0xfacc59f3dba,0x1a04800581b6,0xfa18d829d83,0x1a083d64657e,0x53adda0d6e2,0x1a047aa49a87,0xfacbd61abbd,0x58741c922a1e,0x587b8c8e231a,0x587b8f6ad3fe,0x1a047aa49a88,0xfadba29889c,0x10fd50bc9e2f,0x1b64009e662a,0x48da14bd484d,0x48da14bd681c,0x48da09fd8e2f,0xf9dcac313cf,0x1a047aa4dbca,0xfacbd61ac57,0xb4591170c,0xb4593061e,0xb3ad13d1f,0xfacbd61ab1a,0x12b58eff1a,0xb45bf41fa,0xfacbd8de6f6,0x12b5bb3af6,0xb3dadee03,0x12b86baffe,0xf9dcac2d962,0x3c2f02d62,0x1a047aa49adf,0x48da15d1d20c,0x58741cecce16,0x587b8ce8c712,0x58741c907147,0x58741c92cb6e,0x587b8c8ec46a,0x5483806364f22,0x58741c9b96da,0x587b8c978fd6,0x5874148a42e3,0x587b8f4804de,0xfacc01b8d17,0x586c99cc8242,0x1a047a81cb68,0x1a047a81cb87,0xfae3def46df,0x587b94aad86e,0x58705c9214f2,0x1a083d475e37,0x53add85bd28,0x1c1b3fc759f6,0x3dc268a5a081f,0x3dc268a5a0ae8,0x3dc2dfa57f2f6,0xfacbd616834,0x1a047b470d12,0x1a0480a7f2f6,0x1a047bbd03e2,0x1015fa366894,0x11c39020f414]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelNA s14_T 6 s14_d_6_5 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 562 [0x96b9a7a138dcdf9f980fd6e96b1b0e49,0xdbcd2fdb91fd02b92a9a9854d63f38d4,0x9a950d82fd8b250de7d46d41d1fd8241,0x365da98ca8856d328856d31eed83fd3a,0xc19d65d76d260c12da3809d365d106f,0xb94d06b309db9b9894d2b40d31fdca26,0x41d41d40d8a4d99d0d3d8d2fd3a866d0,0x91a40d18fca0e41d39d41d19d491a0fd,0x50d50d1ba4df9840d46d39d53d2b94d4,0xaafed16f26d80b29d59d0d1af7d6b3a,0x9d2d66d1aa99d2d2ed4fd49360c09d10,0x53fe5de948d397b3959d76d997174fd9,0xd69dd2d7b94d4907a0ee969de919d490,0xb29d599904fd776ba4df9997af5daa59,0x9f93ed49e8d74d826fd2d79936d78d85,0xddaa1eb0d3b39d7b4906db0d58d51df,0xdd89d0b7605ed79d4ede93b49d4b1b49,0xea1b493b88feaf9f929f966ed05946f0,0xf94b998f9a2ff97779d763f01e7ea7ed,0x2f9f92bdf97ead5deaf9d5df9995989d,0x6feaf9f97eaf9599ed777f926fd0d93f,0xd7b9a0ab3f0a310a30aeae5ff93b4b1,0x4a2a1e328ba19ac3f9ac3f8ba9ab3f1a,0xa3a9d0a1b5fd4388d885fd13316da92a,0x6a4b5fd417a96d0a86d53a8d0b0b99d9,0x1bd3f9a48c9d6a86d519983b99d9a19a,0x3b3f2ba0b96d59a6fd856f19aa9d9aba,0xd0a6b41dd9d0b340d0aa6d00dd9d133,0x6d5199996a80dd9d4918850d0aa6d53d,0x9ddad9de0d61d1afa06a166f66f5a6aa,0x5b39c9d7d1de996d3a3bc3f61dca7b89,0x4b5a7bbb00d7fdb98cb006fdaa573a29,0x980b8fd9b79c8de9db98fd079300d76f,0x8fdfb8e980be9d6b79ded0be3f8b079b,0x943f9fde9e3f0892b72be9dcb07b6de9,0x8cb7b8d9395a9fd70adcb0780bf9d2a8,0xa77f1d8b6d207d6b1b89f1dca]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := decSt W_tab 356 [0xabb10ba5cfd6,0x1a047a81cc1c,0x1a047fe49fac,0xf9dcb0a6127,0xf9dd06b470b,0xf9e15e2d46e,0x217b3a77c8c68,0x166e1f97f6294,0x217b3a77c8d1d,0xf9dcbdd2af7,0x48da14bd48df,0x48da14bdb498,0x48da09fddaab,0x48da14fd1bf8,0x48da62bc2b3b,0x48e1dd79ed36,0xfad16202154,0x284e9d37f68fb,0x284f14e3d2af6,0x48da14fd2024,0x48da62bc2f67,0x48e1dd79f162,0xfad16202580,0x284e9d37f6d27,0x284f14e3d2f22,0x48da09fd752f,0x48da0a0721e3,0x48da0a0721db,0x48e184c4e3d6,0xfacbd6b17f4,0x48da0a3393ef,0x48d291f9d642,0xf9dcaa00a60,0x48d291f41432,0xf9dca9a4850,0x48da0a3396b8,0x48da0a016424,0x48da0b0c2db8,0x55297461a2ae8,0x552973b5e34b3,0x48d2975cb4f2,0xf9dd002e910,0x48db016490e8,0x48dd714c1ae8,0x48d2975ca9d2,0xf9dd002ddf0,0x48e2843598b6,0xfadbcdbccd4,0x48d2dd3ca036,0xf9e15e2d454,0x4a35d8298812,0x110110cfbc30,0xf9dca9a3e13,0x1a047a7cc4fa,0x7cdb842630ad,0xb4590d103,0xb45938b9e,0x12b58f849a,0x11100e58b326,0x208210fa7cf22,0x11535f029614,0x91a95f9e4e94,0xfad43e1685a,0x1abf74594dd6,0xfaef77e14e8,0x1d1d4a59fef6,0x1a047a7d15a2,0x1a047af3e562,0xfacc5ee874a,0x1a048054cb46,0x1a083db3af0e,0x1a047af3e417,0xfacc0e69646,0x1a047b4cda42,0x1a095fabfc2e,0x91a8e3f562da,0x91b053f15bd6,0x91b056a1d0de,0x91b05c04a46e,0x1ab7fc4633ae,0x1a04f8e0f7f8,0x1a047a7bff20,0x10193124c7ab,0x1a7fe1068fa6,0xb0d570c5d912,0xdfab0b0cf1aa,0xdfab004b28ab,0xdfb27b08eaa6,0xdfab02fb9db3,0xdfb27db95fae,0xdfa3883ddd12,0x1a047a8210d6,0xb3adab954,0xfaccd8ff72a,0x1a0487f63b26,0xfa91030e2b6,0x542604f1ab2,0xfa91030d633,0x1a0fc0129e2e,0x542604f0f92,0x1a0487f5f5b7,0xa75b843d1b2,0x1a084558b4d7,0xf9dcaa00a5b,0x53ae59713e7,0x1a0561be82e2,0x1b8966531722,0x1a047a7d664a,0x161a71ec41b82,0x1a047b908972,0x1a047b5c52c2,0x1a047bd438a2,0xb475743cf,0xfa0908c2b67,0xfad3e8083da,0x1a04f8e6c7d6,0x10514c6a38e3,0x1ab7fc4c00de,0x5ea9c887242,0x1a04f8e6c528,0x1a047a81cc50,0x1019312a94db,0x1a7fe10c5cd6,0xb0d570cba642,0x1140ac33ccda,0x24bbc86ed0fd6,0x24bbc899d84de,0xfadd7be515f,0xb465bddaf,0xfacc0bfe906,0xf9dcb446507,0x1a047b262d02,0xdfab0b12beda,0xdfab0050f5db,0xdfb27b0eb7d6,0xdfab03016ae3,0xdfb27dbf2cde,0xdfa38843aa42,0x1067b9e95d27,0x1ace69cb2522,0xb5052a014,0xfa1957320b6,0x53ae59158b2,0xb3d8b2b66,0xf9dcaa01562,0x3c2cd6962,0x12879da358a26,0x12879cf73c127,0x128814a318322,0xfa195731433,0x1a084554dc2e,0xb3b0722e4,0x53ae5914d92,0x1a0487f5f5b8,0x1a0551a58216,0xb3b14ac5f,0xb3bddcad4,0xfacbfd3fb64,0xfad1e3b28da,0xf9e28bfa4db,0x1a04d8a16cd6,0xfad4e9795db,0xc72c2d314,0xfaefa2e8b54,0x1067b9f309db,0x1ace69d4d1d6,0xfae4e11fb54,0x1f87f97d73b14,0xfaccd8fc3b6,0x1a0487f607b2,0x11cb002888e3,0x1f87f8d210de3,0xb4aff55b6,0xf9dd8143fb2,0x3d04193b2,0x11446992adda,0x250efdeddf3d6,0xfaf88b63294,0x12879da339b5b,0xfaccd901726,0x1a0487f65b22,0xc32381d14,0x12879da3f36da,0x12879cf7d6ddb,0x128814a3b2fd6,0x1a047a81ce16,0xfaccd8fb733,0xb4aff4933,0xfaccd8fb72e,0x12c5bd0b2e,0x1a0487f5fc92,0xf9dd8143492,0x3d0418892,0xfad23907194,0x1a0487f5f5d7,0x1a0488d45c96,0x1a053c21f016,0x1a9293e6c1d6,0x1a0487f5f5d2,0x3115b94aee7d6,0xfacbd6b17d6,0x1a084558bbb2,0xb88cdee66,0xfa19576f3b2,0x78da447b2,0xfacc01b8cf8,0x1a084558b4d8,0x1a084558b4f2,0xf9e15e2d862,0x40e102c62,0xf9dcaa00a5c,0x102be3fb4d27,0x53b99bd4542,0x53ae59713e8,0x66605c37342,0xcad628801a42,0xf9dcaa00a42,0x109857baca22,0x587b8c8de322,0xfadca4c161f,0x1a047a8389b2,0x1a047c74bad2,0x1b7a70d79322,0x161a71ec9e768,0xfe4fe81e22,0x1a05519bd57c,0x1a047c1409b2,0x5103b0462,0x1a060ddb12e2,0x1c5715b56e22,0x1a047c7a8802,0x1ccb0432a8f6,0x31bbad48b05fa,0x31bc24486fef6,0x1a083da0586e,0x1a04804171f8,0xf9dca9b03f3,0x1a047a7ccbee,0x114f96e3d6f6,0x1b58f112af6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelNA s14_T 6 s14_d_6_6 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 287 [0x9b1b4b595951c92a952a985d247d5a0a,0xe9e9892dbe90b0e89afdb989324b8933,0xb5d0dc940d0972a7afd22a778b5a2adb,0xf1ad99c6d7a8c6d8c6d1da8331a940af,0xb33fd198ca8ca2ad220a2ad0aa95a963,0xd886f256d41d0988bfd3173f75f3a91,0xd65d3adb965d12b90b8333a66d1a84d5,0x6d83a23a5b3a96f260c39ca2ca5bca3a,0x6f3021ab9daa4d96fa6f2b3a1aca96f7,0xf3898fda1838b6f21da0ea984ad50d8a,0xd09dcfdda260c183330bc6f00d0bb6,0x5ad83a4ad3c6f5ad9bcaa6f3b6f33cfd,0xe0d94d3ad3a7ad00d6ad7adda6ad1833,0x6bda29d8ad6a0af0de0d5ad8ade9cada,0xdcaa6f1b2ca9dd8b8f9dde9dda8ad73a,0x3a4ad8b23a9ad41d8adaa3abbcadfddf,0xd50dbb04f9b38d0d50dfb6b3a5b2dfd,0xa83a1759996b3ad0dab3a14f5224f2b5,0x7a]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := decSt W_tab 356 [0x11e0ba7888d12,0x1a047a7bfef0,0x21ab0e22a6,0xa75bb05aa1e,0x1f88707d51ef6,0xfacbd616763,0x1f878150e0032,0xf9dca9a489f,0xfa18d77031e,0x785a4571e,0xf9dca9b1d03,0x102be3fb4903,0x53adebd2832,0x53add9535a7,0xcad6287a5832,0xf9dca9ae6bf,0x1a047a7caeba,0x10f5d5febef6,0x15bce2c12f6,0x12879d22815b3,0x128814ce5d7ae,0x12872576a5512,0xb88d1cdea,0xa75baf443f2,0x1a0fc2c6e918,0xf9e15e6b7e6,0x40e140be6,0x54263054828,0x109857bea9a6,0x1b7a70db72a6,0xfe4febfda6,0x1a0480f16f56,0x1ccb04368ca6,0x31bbad48ee9aa,0x31bc2448ae2a6,0x1ace69cf4766,0xb4303781a,0xf9dd0186216,0x3c845b616,0x12879da39ac6a,0x128814a35a566,0x1a0fc31fe36e,0xcb603c9ea,0xf9f4318b3e6,0x53b4607e6,0xfa098a161ab,0xb4596a64f,0x10eaa5ff1573,0x1b5155e0dd6e,0x683f61d4ed2,0xfacbd654bae,0x1a047fe49fe6,0xf9dd11d30cb,0x1a0480fef8c6,0x114f96e7baa6,0x1b58f150ea6,0x12ba57dafbab,0x11e0bacf12dd2,0xfacbd654b78,0x1a047fe49fb0,0x1c31b00483a6,0x1f87f97dd09aa,0x1f88707d902a6,0xfacbd654b13,0x1a0fc2d8561e,0xfa1374bb673,0x124a2ed5bff6,0x7e37ef3f7f2,0x30c194f55d4f2,0x1f87f953462f6,0x1f8781a76a0f2,0xf9dd002e95f,0xfa912f68e1e,0xf0b23e21e,0xf9dd003bdc3,0x102be3ff2cb3,0x542643cb332,0x5426314c0a7,0x64462d068f2,0xcad62de2f8f2,0x250efe6f13c6e,0xfacc670187a,0xf9dd0f4947b,0x1a0480d65c76,0xc323debaa,0x10f5d602a2a6,0x15bce2ff6a6,0x12879d790b673,0x12881524e786e,0x128725cd2f5d2,0x1a0fc2c6eff2,0xfa912e527f2,0xf0b127bf2,0xfacc57e6087,0x1a0fc2c6e937,0x1a0fc2c6e917,0x1a0fc2c6e932,0xf9dd002ddeb,0x102be3ff2cab,0x5439842d492,0x54263054827,0x64462d05dd2,0xcad62de2edd2,0xf9dd002ddd2,0xfacbee241f6,0xfadd50de1e8,0x12b70f95f6,0x1c1b3fcb3da6,0x1a047fe5bbf2,0x3c83138a6,0x1b896656f6a6,0x12b5945d0a,0x3c95051f6,0x1a0480bd38a6,0x5103ee3e6,0x1c5715b94da6,0x1a0481351e86,0x100a3e59b8ae,0x7036870cae,0xfa18d659d0b,0xfa18d659d0c,0xa75c05710a7,0xa75c05710a8,0x1b49d5ba7aae,0x161aae18f7a18,0xfe529c72ae,0x1c392d72baae,0x1a047a7bfe8b,0xf9dca9a3e1b,0x53add85be17,0xd16cff73b,0xf9dca9a3d7f,0x53add85bd7b,0x123405ebd04c,0xd17061a2c,0xf9e15e2d4dc,0x5a58d68d5b6,0xf9e15e2d44f,0xf9e15e2d4a3,0x102be4316bec,0x5a38e77eb37,0x5a38e77eb38,0x5a38e77eb8b,0xcad673c2e436,0x1122b6714afb,0xf9dca9b5b8a,0x1113c0f5c6fb,0xf9dca9ad4ab,0x22212d4951512,0x53ade18bcc2,0x3c8c8f7c2,0x53adf141c08,0x3c2c8af8a,0x20d4574d18512,0x53ade8cc482,0x53ade588dd2,0x53d14e66552,0xfacbe837a70,0x6b4331f4d7237,0x1a0561c2600f,0x1a0561c25fb8,0x1a047a7dc212,0x1a069f170937,0x46dbca5e9b2d9,0x161a71ec41a37,0x41a9619a6f482,0x2f36f963182,0x12b593dfe2,0x73a36efb6,0x3c2c950da,0x161a720ca5c16,0x1631d151faaf6,0x1a047a7dc63e,0x1a047a7dc7a2,0x1668bedec8938,0x53adffc2b88,0x1a060ddeefb8,0x1a047a7dcbce,0x1a047a7dcd32,0x376538aa2f6,0x3c2c95a96,0x1a047a7dcffa,0x1a047a7dd15e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelNA s14_T 6 s14_d_6_7 := levelStepA_fast (nl := 321) (nx := s14_x_5) (decHints s14_P 323 [0x7df9aa99d2d7d2d3ad3b17779999c959,0x97aa83a159997cb293959d96faa99395,0xb778aadb0daad7aa6f39049e90b59aa4,0xe92b75aeb04f3b15a997aad994ad5900,0x7ae9efd7e9efd1ad77177efdc6de9ca1,0x7ac1dc8fbad7f0d991997bade9c1d091,0xd70f6f5abad8e6f80d8e6fc1d091d0f,0xb99f0d99a915a4fd759dcfd99199997f,0x1d5adaaaad997aefd59d77e9e934f997,0x99199744fe96ad3917a2b759d7759d09,0x869cb8adaa76ae9b4d5a44f80d7cb7ad,0x571997754fdbc907f0d775af6f75af6f,0x4f507fa6af0d7507776af0d50776ab8f,0x9f9b0d79daa39aa1bdfd5b394bd76a71,0x62d71b8bafb62d53939f9b0d1b9ad7b4,0x3a84f523a3a788cad39864f39fb62d39,0x8f9e8ff9495d3e7b7aa73a99fb3a59bb,0x977d0d291e784f6af0d5199f8ff94b99,0xaa7f9724f291e7eaea799aa73b52977f,0xb7aa73b5297]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := (((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3)) ++ ((s14_d_6_4 ++ s14_d_6_5) ++ (s14_d_6_6 ++ s14_d_6_7)))
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s14_l_6_0 s14_l_6_1) (LevelNA_append s14_l_6_2 s14_l_6_3)) (LevelNA_append (LevelNA_append s14_l_6_4 s14_l_6_5) (LevelNA_append s14_l_6_6 s14_l_6_7)))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1863 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := decSt W_tab 356 [0x16397ce87ba45c,0xffba9a86d5c,0xada1442899785c,0x7b01781bae0b2c,0x654f453ab8ca3c,0x25f8d3d586aa6fc,0x1677d5b1809a7b,0x24eea2477aba76,0xfad20dff868,0x15e114117c805c,0xfbc165b7c5c,0x7b01781bae085c,0x48da1504d56c,0x1caa10cdc5f85c,0x25f8d3dbbe9385c,0x1b4e4209ba01c,0x15ccf2b8c55e5c,0xca8edd548db85c,0xfad20dff85f,0xfad20dffb28,0xfacbd61677f,0x15ccc1b7755ffb,0x1028269c67fb,0x15ccc1b7755ff6,0x1a8ed67e2ff6,0x4e02db766901c,0x15cc375b745652,0x1a047a7d2652,0xada19258a3331c,0xffb4629f668,0xfacbd617648,0x16397c84fd23ac,0x163a288c0980fc,0x19552c13f556fc,0x16397c84fd1e17,0x16397c87b16e7a,0xbc2268182fa676,0x7cdbbc9f8f5c,0xffb4629eb48,0xffb4629ecac,0xffb666d47ec,0x58745509562c,0xffd6564027c,0x654f936000bbfc,0x163c073b7a00fc,0xffb4629e717,0xffb48de377a,0xf9dca9a3eef,0x16396d9235ea76,0x873ab13eba76,0xffb4629dc00,0xb7e2162b8,0x48da4d36a75c,0xb7e0a2f5f,0xb7e0a3228,0xb7e0c213a,0xffb4629dbf6,0x613e572ff6,0xb465dccbc,0xfacbd624413,0x15cc375b740877,0xf9dca9b1077,0xada143c51b0168,0xada143c51af7ac,0x7ce2f4242bac,0xada143c51b0430,0xfacbd618430,0xada143e55e52ec,0x7b6ea67ef442ec,0x58741c8ff6ec,0x65bc7b0dfafafc,0xada143c51af217,0xada143c7cf427a,0xada134d253be7b,0xadab9b82358676,0x15cc375b7336b8,0xada143c51ae707,0xada143c51ae700,0x7ce2f4241b00,0x7cdb84263028,0xada143c51ae709,0xfacbd616709,0x7cdb84263031,0xb4590d031,0xada143e55e501c,0xada152c556421c,0x7cdb8ee7f91c,0x7b6ea67ef4401c,0xada1ac863b5a1c,0x65bc739dfd101c,0x49289d85bd1c,0x25ffa6c1f2f701c,0xada1444b8f459c,0xcafc0bb7d3f01c,0xada1464d34835c,0x6dddef4b25c601c,0x7cdb8426301f,0x7cdb842632e8,0x7cdb842821fa,0xada143c51ae6fb,0x7cdb796658fb,0xada143c51ae6f6,0x7ce2f4241af6,0xada143c51ae738,0xfacbd616738,0xfacbeac13e4,0x654f44d7859eb4,0xfad2ba3be5a,0x15cc37c7013256,0x1a04e60a0256,0xfacbdee928c,0x13e4541a0e026fc,0xca8ecdfe480dc8,0x242e3a548e4a26,0x101573c21d68,0x654f44d7386168,0x91a8d92a0368,0xfacbd618181,0xfacc03a80aa,0x15cc375b97f4a6,0x1a047aa0c4a6,0xfacbe1350bc,0x7b0177b83365cc,0x15b76dbe86a0bb,0x242e3a5480c0b6,0xfacbd618434,0xfacbe13616c,0x19a32e3b12c3ac,0x15cc64393177ac,0xfacdda4e39c,0xfacbdace31c,0x15e113adfdffac,0xfbbb2dcfbac,0x7b0177b82f87ac,0x58741c90079c,0x165de3ec935fac,0xca8edcf10f37ac,0xfacbd6177c5,0xfacbd61725a,0xfacbd7c84f8,0xfacc02cf73a,0x15cc375b8a6b3b,0xf9dcab1733b,0x1a047a933b36,0xfbbd32056ec,0x654f44f77da1fc,0x15cd17bafb96fc,0x15cc6439317217,0x246c9eb0f47676,0x48da14d47fac,0x15cc64da8a3eec,0x166e1f97e46ec,0xfacdda4d305,0xfacdda4de07,0xfacbd65505f,0xfcaa85c583b,0x15cc6439355036,0x1a31583e2036,0xfad94832bec,0x1ba17788c86ec,0x654f44d783b26c,0xfad28f72a3a,0x15cc37c4549e36,0x1a04e35d6e36,0x16ea4e32fb5afc,0x15e113adfdfa17,0x15e113b0b24a7a,0x41309d1d619676,0xfbbb2dcfa48,0x58742751bfec,0xfbc3c03adbc,0x654f53ccb3cafc,0x15e1e15d6045fc,0xfbbb2dcf617,0xfbbb591467a,0xf9dca9a3e8b,0x15e104bb36c676,0x2ed1da3f9676,0x7b0177b82f8217,0x7b0177bae3d27a,0x7b0bcf754a1676,0x7b0177b8337250,0x58741c901420,0x65980c3666d6ec,0x58741c8ff705,0x58741c900207,0x58741c95cf3a,0x587411d4063b,0x7b0177b8336036,0x587b8c91c836,0xfacbd65506f,0xfacbd61f900,0x165e8ff39fbcfc,0x18b3f46dc9bafc,0x165de3ec934f15,0x165de3ec935a17,0xeec234251b1676,0x25fc66aafc6881c,0xfacbd61b7a4,0x1f34b6c4af29aec,0x654f44d7384715,0x654f44d7385217,0x654f44d73c3038,0x654f35e4711e7b,0x65599c9452e676,0x15cc375b733694,0x184bf18ef7eafc,0x1178c4b7591c,0x11100e56bfec,0x1817f01f8f02fc,0xca8f88f81b94fc,0x15ccf25546cd15,0x15ccf257fb287a,0x25323dbeb64e76,0xfacbd61bd34,0xca8edcf10f2715,0xca8edcf10f3217,0xca8edcf3c3827a,0xca9934ae29c676,0xb3ad0f97d,0xfacbd6194db,0xfacc015e53e,0x15cc375b73593f,0xf9dca9a613f,0x15cc375b73593a,0x1a047a7c293a,0xfacbd74c1c4,0xfacc0253406,0xf9dcaa9b007,0x15cc375b82a802,0x1a047a8b7802,0xb3ad4e243,0xfacc58619ea,0xf9dd00a95eb,0x15cc3760e38de6,0x1a047fec5de6,0x15cc3b1e4271b3,0xfa18d6979b3,0x15cc3b1e4271ae,0x1a083d4b41ae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelNA s14_T 7 s14_d_7_0 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 3089 [0x918989269cb699b797b6096209110fb0,0x8989189c2d7b689d4d8913d116989118,0xd4d00e2d13d11d09890923dab11d863d,0x81d81d833d0011dc2d120d7920d12b,0x983d1b2a2a04d1930e89090e31de4d99,0xd207b021d322d60968090fb02ad6d898,0x807dea621dead21df6d0fb11fb104de6,0x96b792a0e20d00909f6d1fb088fadfb1,0xb11d891cb698888817d151589391eadd,0xd11d893d62901907d190e4f07b11d89a,0x93b0909689291fb06f4f29820f0882b,0x184bd890957d193d895b22b24d093b1e,0x42d57d1a3dfa1b09b83da909b042d31e,0x913bfad2e0b5629189d94bd9fb08840f,0xab081d81d296c7f6290296860f8940f8,0xb60f81d1b4bd12bd10df4d0281dd6d20,0x31d5ed0c31d2a3bd505d2a2a58909091,0xb05f31d1bb7f10b70bd4993b40e31d2a,0x551870f2939126292939d9391e119220,0x80f62bb107bd7aa83a99199aa859970f,0x894990f69fb001b0e1b001b2e0666962,0x791b691b00201b693b09007bd7966eb2,0x27980f2161b025d1891934b0015d0fb0,0xd9999890f994bbb0e89a0f0919221901,0x2d49815f2e1d0f269c0f698bd79b0f31,0x4b069b0f79894988835d177d625d67dc,0xcb691b6925f69cb69791b1e1b0696979,0x811f89379798934d339b794b0798bd79,0x9169699bd69cbeb28010c893d0f18911,0xd10eeb26934d69d60c113d87d6969898,0xe69cb69cb696915f89894969cbd698ab,0xbd2b010cc2d1d7fd4d31f69cb6989cb2,0x77d799bfba90a90201b69796b25d1699,0x89f7f898949898e7f893cb189abd3389,0x698dbdbb89891bbd21dbb8989bb8935d,0x11fe60c6969e0f9a63d49eb226969292,0xb3bf0f991a9fbd10bdbd69e7f9a16969,0xf99993b25f14d99d0de4d9999808f993,0xd2799b79679894901851f9941f99131,0xe1b069db0e4961fc0d89379798933893,0xfcb691b01b0696944d49490e6922dcb0,0x4944d49a0d2794949845d0e1b0494971,0x24b02792792881f494981cd61e490149,0x1a1cd891a1a8900d30e30d371f00d379,0xb1b311124e184cd1a1a91f893cd3621a,0xf070c3cd36169692cd070c0ecb1b30ec,0x7a1e496b890e49ab897e4985cd6969b1,0x90127987cd4949b1f7a91f7b60e4980d,0xf14d595a99595945dd0d61f59659c1f4,0x5945fcb5a99d0dd1f590b1b4cd595981,0xa1fd0d65e5997d5a990e597bcb5a9959,0xe5444e155a979441159598cd14d6cd99,0x792e1f9b790979795589cd4411e1f791,0x2966299cd2960ab3d893cb10a3891a1a,0x7bd8ba9ab3d9a18baa7dba9a399a299a,0x93797955d339b1e792a55d8bd43d1b02,0x90043d1b1b01b09b4b07979c0f8b7d8,0x9c7d0ab11dd0fc3d0fb0794b1e0192,0xf23d0d3d0e2d60d120190cb02a11055d,0x1fe2d0e8935d60d7977d191c7d8bb1d7,0xacd9901f191950bc3df0f1100b7d9a8f,0x8d7d89379793190e7989119796070d29,0x1960d797922f2a12f2aecd2a2a891938,0xfb0794b060d4b009b4b0011962989d95,0x888832f1b0e7d89fcd033e3d6b7954d0,0xfb002dd4b002afb6e043d4b009b4b008,0x7bd00938fd928f108d011da5dcb0092d,0x2f11108d20e3d0dcd355f6252f6293b0,0x39290143d08885dd14dd6872f07d3986,0xb28f82f6b79fcd11d11dd9d911d2a4b6,0x75fe7d8892f11d828dd9d9111dd9bb13,0x60d85fbb195f6985f0612918dd06011d,0xdd15b293d0928d60d1934dd7960d1979,0xd11b0a3d8a65fa9075d0ecd31e18888a,0x5dd0992df7d1b2a89d911d11d8883bad,0x968a5f6290296882b2b38d1493944b7a,0x1b2b48d12bd3992f029a2085d02bd7d2,0x5d51b6b54d199c5f16b792a2a160d83b,0xf095d160d1b2b1b2b58d10b73bd8599c,0xc41c9918d2bccd1bb62968fd951919d5,0xcb02a30320900203fb30b1b81b2ba2f1,0xa2a1968de94b7a7a19dbe90e7a09320d,0x21901b692989768dc999991972a0e5b2,0x6970d17970dedd2fb021b691b001902,0x1b000900696669c9edd59599926966,0xe06966691b04a220d49fdd69fb00cb1b,0x79379679197961b69803f000ed1b01b3,0x90e89092edb989379190ed5bb9339b79,0xe9e989891903fe9e90b89e9894989494,0x990f595915d7f5d2a1ed7fb8b832ae5d,0xb07919056b7e5d772ed19fdd7772a775,0x51950d7d09a2260d178d0fb079cb1204,0x797936b7989191b09b4b07978d61f54d,0x92a3ed89379792a2fb00e4b02a74d893,0xe1b2a2cb00e890989893006d34b031b6,0x8ed213f83386ed8383331902a84ed0,0x8816d33385b06d3303dcd304d0309b4b,0x78f2aa8d2a2a98d2cb02a55d34d09ed0,0x1998d339b797932e79190e7930034b00,0x1b6b797989197920904b0798f5f89379,0xd0303ced833301932a23f89379192a33,0x98992d0e8909898833f331903ecd3383,0x222a1b33f8989192a2b13f89e91b2a8,0xedab03ed9bb7dd6d074d08eed2243f22,0xa5d2ac3d2a190e2a2b0b1b0bf5f199b5,0x26d2ac8d2abed193b8ed0e2a72a21f2a,0xd36d100fed006d02021d21d308d1fb11,0x938f6909111fed320d128fa0de8d0021,0xde8d9931d31d5a436dbb00d091901097,0x53f62d0fd2a32a4a20d41c7d444d499b,0xe2d2ae2d46953f11b9b9b18888863f1,0x8934110911d901084d0e2d856d2190cb,0x98809d8989156dda63f8989a9891dd,0x91f8d21fd8971f4b891e093b093b0909,0x1b0698a42d29d210191900908819d098,0xd200039d042d1b09d12fd4ed00e42d6a,0x9d081d1b66d1046d5ed200e81dba3981,0x916f31d2a42b3fd2a2a445d88f090944,0x1b76d13a7c931d31d2a31d97d5a87d49,0xb24fd26ed2196994f94f22111839d31d,0x21226919697ed2670c1169d26994f21e,0x9490994f94f694fd394f096983f2b4d,0x3b1226fca9bca7a1b4d13fca7a09497a,0x169d7f30c99c9599959599983a83f8ed,0x36f0930d2190127952f2163a26f83a99,0x330055f3e6d4931d15d7592b899b4939,0xf11e0209ed0770c1f6d89d079d0332e0,0x60c000e5f07b0062ff921d390a3f0846,0xdd10fed321d07d1b5deadc3f07b0b3f0,0x11b46f36d4dd324d30ea9020300372f3,0xd3b32d5dd7ad3f21d21d3921d885fd33,0xf49022002208a9d7a5fd7a193f16d79,0xea10ba9d099d9a100aed870c006dd9a0,0x9d0d0bd9999c9dea99a3f88dc5d991a9,0x6f00d190896d9986d991c3fe8d89dfb9,0x56f00cb02a9b69a3fc3dab193f8980d4,0x6f98db9630c66f1510102a2a10a6d088,0x60d1960d060d060d88887fd1da56da95,0xbe94bbde2d2a8883b7fd12f8d0aabd19,0xa8d970c10d200882b2b76f1ca09d9dd,0x2acbd15b2a82a5160d501b1b2b8fd102,0xf1919086f080b1b2be9d13a84dc9a6d7,0x660bfd01b2be3f178f0a70cfa9b102f3,0x69cb697979269eb2697919190696697b,0xab1a191797b63929079a6f161b0683ad,0x9799b4b04b02a2a993adfdd59999b31a,0x9379791b2a330fd8931921907982f6b7,0x7d194b63f791dd18539d92a2a42a4ad8,0xd165f2cd1bd104f4b1fd93d7928d1cd1,0x46d4ad81d2bd9a92ff4db6f2b342da3,0xd35f37d119412b3fd2a2a3bd481f05d5,0x996f29190202a19002212025d73f2a7d,0x92920f8a8f298f0216c6f625d629f4fd,0xf7ad026ad25ad11b020692a19022a56,0x395ad79291291b06c6f00792af4f1493,0x8dd6697b6607adfb59cfd56ad894998f,0xf298ad69cb69791b69eb269193b09069,0x9bb8903f49890b31aab1a191790ed6b8,0x1e11e2111e2961129eb998ad1ed59995,0x19fb0ea97979814f3939112229293939,0x989ad8931917fd339b790a7922797909,0xf7abb8989bb898449393989092e89d98,0x2963b61b0b629daa9168aadbb8909176,0x930c9ada9a10d9a1b2bb09aefd9adab9,0x4b514f1a9181baad9a9ad218fd66df5f,0x9dfd7993b4999979999d8f5f2fe9dbed,0xbd6f9924f991999976d2eda30c99f0d5,0x33cd00d3357d3a90a903328331931900,0x5b898909098909892e098834f3119add,0x6e281b34f890919f9d5fdca38d8991f,0xb7b9ad2190ad94d48db3d4bd61d2202,0x84f0a74f2ab6d58d0a4cd2a30a79790b,0xd3aa4da1f50d41f3ab7f0ac92a7c97c9,0xed22040c21e14e212180b7b24f991986,0x8a42d42d88e8f040c22112204f040c2c,0x5d7ab1f80d0e7ae8fca7a4b7a4b7a42d,0x5bd0e9a2023e02089b34f7a09133fe9d,0xf8fa9fa100b8b44f9a21b8db70cb2f9a,0x9f3a3e997f1cfa99bfdc8dbdd995cd99,0x988b54f999917d30c6cd5a999950f990,0x39fca7b398f1c0b49ca9b4939ca090b4,0xad209afddede9cad2fba81d81d3981d8,0xa4cf1cc6d2acdd47cd7a094895b6b7ba,0xb68df1d8cdb0d51faa31d2a431ddf1c2,0x4b6b7bd6f9909cb26f5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decSt W_tab 356 [0x242e3a54790312,0xf9dca9ac3fc,0xb3ad0f95c,0xf9e15e2d43c,0xb3b071ebc,0x15b76dbe7ee312,0x53add87b312,0x15cc375b732e8f,0x15cc375b74201c,0x15cc3760e38b38,0x15ccc574d440fc,0x1a047a7bfe8f,0x242e3a55bde6f6,0x242e3a5478fc37,0x1a047b0175c6,0x1a047fec5b38,0x242f657caef776,0x24f3d59f6b9e76,0x242e3a5478fc52,0x444235ab5c07676,0x15cc375b733676,0xfbbb32a58ec,0xfbbb42797dc,0x654f53cd0122ac,0xfbc211f373a,0x15e10526c4b736,0x2ed245cd8736,0x15cc85e1d4a7ac,0xfacf6281dec,0x15ccd0afc0473a,0x242ecfe5f6d736,0x15cc39a5b097b6,0x1a06c4b967b6,0xfacbeac16a8,0xf9f9672a5fb,0x654f44d785a178,0x654f364fff0f3b,0x65599cffe0d736,0x15cc37c7012754,0xfad2ba796ea,0x15cc37c7050ae6,0x1a04e60ddae6,0x10371ecc44b3,0x15ccd0afa53cae,0x1a9dceae0cae,0x15b8034fe1ae12,0x5d06eea7e12,0x15cc375b732e86,0xfacbd61675e,0x15ccc5752198ac,0x242ecfe5dbc738,0x1a047a7bfe86,0x24f3d60af98f36,0xfacbd61c42c,0x15e113f9487c28,0xfbbfe277828,0x15cca00f1f87a8,0xfad08ac0798,0x10067e468fab,0x3b7bf22c3cc1c,0x58741c905410,0xca8edcf10f8420,0xf9dcb1bc48b,0x15cc375bf4bc86,0x1a047afd8c86,0xfad08abf427,0xfae1598951c,0x15e114bd99105c,0x15e113f9487ee8,0x413105d10dd6f6,0xfbbfe277827,0x7b0186f8f5881c,0xfbd0b14191c,0xfbcc2780c5c,0x15e1e1a8aad31c,0xfbbfe277ae8,0x10067e467f0b,0x15e16d6ee306f6,0x2f3a8debd6f6,0xfacf60efa1c,0x1076faaf6a1c,0x1649079a239e3b,0x7b0178037a0431,0xfad08abf431,0x7b01793b6dc91c,0xfae409fb91c,0x7b0178037a06e8,0x7b01d179148efb,0x7b0c3828f656f6,0x15cca00f1f772f,0x4ff61c70be81c,0x91aa8f80b5dc,0x15ce98ec281df6,0x1c660b30edf6,0x15cdb10f2d9ff8,0xfadccfc8b28,0x11177e54a7fb,0xfad08abf45a,0xfaedf4a0ddc,0xca8edd3c59b6e8,0xca999d61d606f6,0x1649079a0890eb,0x24bfd43002b0e6,0x10067e4a62b3,0x15cca00f235aef,0x10067e4a62ab,0x15cca00f235aa6,0x1a6d2e2c2aa6,0x1649079a089512,0x96d4b9116512,0xfacbd616769,0x24bfd43002ae38,0x1a047a7bfe91,0xfacbdeea5fc,0x654f44d7c56fbc,0xfacbdee8fbf,0xfad84626d7a,0x15cc381fbfe176,0x1a053ec8b176,0xfbc9f823f1c,0x15cd80715c466c,0x2a41dede4981c,0xfadaa06bb1f,0xfadaa06bde8,0x15cd80715c32f6,0x1b4d906502f6,0xcb640e8be5e907,0x13e4f995dfad5c2,0x15cc375b73460f,0x13e4541a0e02700,0xe4e5d2f5eb00,0x13e4541a0e02732,0xe4de6db9c91c,0x13e4541a0e03a6c,0xe4e5d2f5fe6c,0x13e4541a0e1ffc4,0x6624767ccee01c,0x497368ef511c,0x3ad0ed0777a201c,0xe4de62f8001f,0xe4de62f802e8,0xe4de62f9f1fa,0xe4de583828fb,0x13e4541a0e026f6,0xe4e5d2f5eaf6,0x13e4541a0e02743,0xfacbd616743,0xca8ecdfe480417,0x242e3a5480d002,0x654f53ccb3cb07,0xfbbb2dd0563,0xfbbb59155c6,0x15e104bb36d5c2,0x2ed1da3fa5c2,0xfacbe9c9b5c,0x15cc85e1875007,0xfacf5dac647,0x165dd4f9e72e47,0xca8ecdfe630647,0x15cc3b43d94ac6,0x242e3a7a0fdac2,0x101573c21d63,0x101573c5fb84,0x165dd4f9cc35c2,0xaba218d505c2,0x3ac72cc293f681c,0xcac80a3dab3107,0x4eaa86101fe5107,0x654f44d7386163,0x654f44d73c3f84,0x65599c9452f5c2,0x15cc375b7345e0,0x91a8d929e996,0x91a8d92a0363,0x91a8d92de184,0x91a8dbde53c6,0xca8ecdfe480dc2,0x91a1612091c2,0x15cc375b740c9e,0x1a047a7cdc9e,0xfacbd8a0774,0xfacc03a79b6,0x15cc375b97edb2,0x1a047aa0bdb2,0xfacc59b5f9a,0x15cc3760f8d396,0x1a048001a396,0x15cc3b1e57b75e,0x1a083d60875e,0x15b76dbe9428c2,0x53add9cf8c2,0x15cc375b732ed9,0x15cc375b74a17b,0x15ccc574d44107,0x15b76dbe942202,0x1a047a7bfed9,0x242e3a5671cf12,0x242e3a548e41e7,0x242e3a548e41e8,0x24f3d59f6badc2,0x53add9cf202,0x15cc375b7345c2,0x654f44d738ab14,0xfacc0a0f3da,0x15cc375bfe67d6,0x1a047b0737d6,0x48da14bdaf04,0xb4590d367,0xb4621dc9a,0xfacbdf08196,0x12b61dd596,0x169c4c44556c5c,0x10425f1d026c,0x169c4c0ead623a,0x1458affa912de36,0x654fda78cb48e8,0x6629b144bdaef6,0x169c4c0bddff14,0x139ac4d3ade8,0xb4590d368,0x10425efa3baa,0x169c4c0be1e2a6,0xea192aeab2a6,0xb4592c279,0x169c4c0e9257ae,0xea192d9b27ae,0x169c4c720d029c,0x15cc375b732e9b,0xfacbd616773,0x1458affa8f7ce38,0x1458b8dc258e0f6,0x1a047a7bfe9b,0x15b8c5c727690b,0xfacbe134def,0xfadb77ae83a,0x1a0571e12c36,0xfacde0b4e6c,0x15ccfd8d63a368,0x15e1143c83a45c,0xfbc4162a05c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelNA s14_T 7 s14_d_7_1 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 2732 [0x3fc70c3e2f1f9a33d393a70b73ac9759,0x9391e03e21e2961e294b8f1c021bb004,0x7f1e2b5f9ac7f398ff1c393900221293,0xe202f9a73d9a6b39f102bb0bb09aeeda,0x49fdb1222efd9ab6fa7f2e2d8d22a7f1,0x2c2ad26dddd10d1bff1c9a210d9a86b,0x6bdaa0b102c3a70bef1c7598502c10d4,0xd2aa9a4f593b6b6bbad99249de30c73a,0x42179c5fc1f512a5a95d3d82a19195fb,0x996bcf1c9974f1995bfb59599999802c,0xd1e2a0cd0e2ad1f5902c5995b2a08f99,0x2c2a7f1c2ad8f19c9d4b2aa02c72a31,0x199f5d2a5b2a4b59999b02cc94b54b55,0x99d02c99c02c45f54b88b5a7bbb84f99,0x3b1195131d99f02c5990b75999c9e02c,0x312c0212c0131e08012c101d3d2aa4f5,0xc834914aea03b303060839000120130,0x2d16b1b49e9212ce93b32d7b39d70cd7,0x7799d0d7512c77ea312c830412c0ee93,0xa111194a94012c7412c77d0d170b77f9,0x80d09712c4a612c313a951b3a94112c4,0xc90b7c97575a5a529529312c5a3b212c,0x6a3313001007aa772b195a5a47759c9,0x10d026bba3900022202962fa06a33190,0xe9bb898ae70c4193c9442ba39038a8ba,0x12c7fa03812ce9e9c1d091e96a0ee989,0xc0b49ca7812c7dbc917776a77799779,0xf1d4098a12ccae9ca2fbcabae9ca39f7,0xceb7b3bb0daa412c68df1d4080c4c12c,0x7aa73a70b77e12c710d21ba12cf1d812,0xe3193629f12cd901195c9a12c773ac92,0xb7022c475c95fb2193c90bb12c33191,0x890933751b0b1b912cc93c9512cc97c9,0x3b1d839890942a222c893332a321b2a3,0xc3219f9522cfbb1d422cf930d322cb1d,0xc1b26a722c90d82deb19bb8a622c3422,0x11911190822c02aba2ba722cba192222,0x119c22c2a2a188922cbb160d62911dd9,0x3e22922961616388d22ce2d160d2e2d1,0x81d9a9a219d22c81d922c8ab0222c81d,0xc94994b55b2a2ba22c5592a15119032c,0x31d99992b19999931d5959999931d42a,0x132c89827b62249828349449d949032c,0x949d982291949892d9649682232c2249,0x532c28949432c249332c56649194949d,0xc0b74232c0432c1b08a132c265680989,0x32c4930d632c620e49034980b4959532,0x2c28264964982b32c18932c4930d4987,0xc49d32c30d49c32cea0e496496014932,0xd6ea0eb1d3901b1d2632c83f32c49e32,0x1d32a9100b2eaf9ea142ceab1d042c30,0xfa901d0b2a9042c0d32c01d422c832c0,0xd2a2d142c09a49522c0e496824949869,0x42cf9d0dea2b2542c2442ca2d4969fa2,0xfd0d259f32c51d79951d932cf951dea6,0xa985a94a4114a9a91444442cd0d51d79,0x449849a9a985682014940e494742c40e,0xdcb1b0a32c034bd9089c22c29a742c2,0x1989d90fb0891fb08942c8989842c896,0xc08c42c8989b42c8911962989d9b32c5,0x9d42ce22ca42c2c42cd22c942c01b842,0x29390262b2939d90101962f22c19019c,0x952949052c293902293960019628e42c,0xb19b2db2d47799c9459c97570be42c52,0xdcb8aa91b3152c10042c0121577b2d72,0xa3909a2222962fa252cfa890d191b082,0x49352c89260b34b810d8ba252c26bbab,0x49552c2291961949d94901d962452c22,0x49594b052c452c69552c0352c652c289,0xc91d310a90a9a9079f783a99709a20da,0x6969fa90752ca991d0b2daa9152c622,0x989fdad1dda2a9da252c722cd1ddabb0,0xa1d752c997faa52c6af0dfa6aa9952ca,0xa3a8ba2b52c289ff0da1df0d4a97b76a,0xac4d89f2b427032caa3a7593a3ac52c3,0xc89194542c844197b6294d901d9d9853,0xb78573b448599d52cc999c94b52c4952,0xe52c31b079c52c4a52cc94c9642c1e40,0x9d934a49162c0062c033691b1e069298,0xbb9330d8319b909332b922219221b044,0xb49e98939d93939362c2262c33cb00db,0x6b80de944939e909062c7b3980d09499,0x77b7559162c5929530462c39e9e9262c,0xb590b7c9747775ac90b70b7edd75562c,0x8662c39600010026397462c77362c295,0x3901662c19639049a62c18862c039390,0x9762cb93093b098d62c39398b62c619,0x9fb3010072c28909f62c29b62c89093b,0x2c5539172c08780cf62c29c62cfa000a,0xb2d8072c294c97862c73b459b2d5aad6,0x289327932b299b79197195592929aaaa,0x472c600662c39372c00100263022272c,0x31e03298972c34b0070d88672c0572c0,0x372c4aeb3939d9d90070dc72c0b72c03,0x2398f72c39398d72cd9d9292939d92b3,0x8182c292192b62c09d72cb933472c219,0x2c29000c62c8ae72ca9fb310008382c2,0xe97a4b572c094989d939398682c02b18,0x26229629298882c391b282c29390939,0x929729c82c379298a82c3902290e3900,0x91b0b0b1b382c295c9d62c4799672c55,0xc2971b3b3b272c297619e82cd9011962,0x662c29372c495959552290b0b0b1b482,0x3260e1ab9472c2762c8321921926264a,0xe9572c397b39192c491e39092c1af82c,0x2c7392cea29292c49e9f82c396490949,0xc76590b7590b7862c7799492cea75967,0x566319a62cd9002913196059292c7092,0x2c29962c4e52c892c0792c3038592c29,0xa330b872c35a92c4f52c3316992cdba6,0xc6992c69592ce92c4ad92c3338b92c34,0x92c5549b72c062c792c3909c92c69692,0x2c261a5b2bb00d3b0960959e92c162c8,0x99f69780cf92c06691b2e00a2c1a09f9,0x59b2d80a2caa65959fdd45aaa4594394,0x62c0e72c8a1ab62c2d72c090b4962949,0x2953929629082c42942959d62c48569c,0x1a5b2200d192621a2a2c39026390201a,0xd39396981ba9f06691b2e01a88a9f26,0x5a29755295490b0bb9f396490903f398,0x2c7529299a2c5980b1b2a2c60e591ed4,0x3a5929aa773a7c97747990b775d82c2a,0x30192bf92c182c3f62c3fb3fb2e37aa7,0x282c89262c89490909491e09f9fdae9f,0x9f382c3a20a2ca2ccae9f890919b9fbb,0x92c072c3a362c3a59c9c959c93aab3ac,0x82c0ee97ae9e98ae93a8f9f3a5919eb0,0x82c70fa0da2ce9e9fe90906a2ce9c1d5,0xf9f759099f7f0d172c7779977fa7d9f6,0xcaab2d4b2daa4aa8a2c882c43943970b,0xd296aa8ca2caa5909292caaf1de5d462,0x75967aa2e7c959c95910d759a82c7710,0x74b5559529c82c5293b0958ea2caa73a,0x4b55957c9b2d777aa73a2977aa40b2c7,0x29774775aa7c975c957575f5d5591b2c,0x901a0d9b149a0d59b4f529529aa73a7,0xa7a09ab80d7a0e49bb40e490b493e8d9,0x9c9fb5a4b5fb5afb5a55901512b2c497,0x2b2c99992b190e595a991e595a459c99,0x93b2c09620e099b149a0d3b09490959,0x3b2c980c69cb1b30ecb1b36e184b2c49,0x498e0987b2c69696b2c6b90d31916969,0x96b2c7a09093b09494980d7a0e490e09,0x9959c9c95962bb2c099b119389b2c494,0x5a99c9c9590b7b2cc959594b2ca80c5a,0x193e595a990e590ec9995959cb2ca80c,0x4a3194a9415959ab2ca80c8b2c99c92b,0xeb2ca9a0ddb2c0ea95a94a94a91a91a9,0xa8a0c2c49959559eb2c7a09449fb2c09,0x8aa903106945b2c191c2c59444b2c696,0xd000a990d6e0fafa696a90d19691b06a,0x2c2c8b90da9190000c2cb80c00a990,0xd7a2c2c80de980d8a0af80dc80c83c2c,0xa3c2c6981af80d80dc1d09080d6ae9c1,0x1d5a6a7f0d994c2c7b75a5a8c2c5afa6,0xdfb2c494939ce095a5a1aff0d5905aa,0xc09889c2c49390af80d09093b0949398,0xaaf1d4ac2cb0dd80c4cc2cdb49b2c9c2,0xdb0d1aff1d593bb0dab2cb0d2b2cb0d,0x59629ec2cd9011955919dc2c294bb2cb,0xc49959990e592b7c2c2b195959c92b19,0x9c959c95950d2c4799c955fc2c2b4cb2,0x337931979374d3ed10d592b8c2cc90e5,0xe989d942d2cb91d2c33560d195b2b909,0x55540ee91d2c540949394e90992de989,0x948974772d2c50b7447c9a5d754d778d,0xd2c488d2c52bd91154885d2c4183d2c7,0xdd2c833646809b1d6d2ccb9b1cd2c48a,0x8ed2c4930d6f9b1db1d017d2cb1d5d2c,0xf90e2cf9b1d]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decSt W_tab 356 [0xfad4be71c5f,0x15ccfd8d636ff8,0xfad4be71f28,0x15ccfd8d636ffb,0x1063fc8a77fb,0x19a32e3b12c3a7,0x19a32e3b16a1c8,0x90b3b999620228,0x680e2f246928,0xfacbd61bbd4,0x90b3aa9926b7a8,0x680e2462b398,0x680e19a2d9ab,0x15cc64393177b5,0xfacbd6177b5,0x15e13198f4f700,0x15e113ce415af0,0xfbbd32056f0,0x15cc64393177a7,0x15cc64393555c8,0x15cc375b733c2f,0x15f5d21afa5c0b,0x15cd6286652b00,0x266c8a3a367b700,0x15cc3b81b384ca,0x242e3ab7ea14c6,0xfacbd6177af,0x15e113adfdef3a,0x15e113adfdffa7,0x15e113ae01ddc8,0x15e113b0b2500a,0x41309d1d619c06,0xfbbb2dceb53,0xfbbb2dcfbaf,0x7b0186adaafb00,0xfbc3c03adc0,0xfbbb2dceb3a,0xfbbb2dcfba7,0xfbbb2e0d9c8,0xfbbb5914c0a,0xf9dca9a441b,0x2ed1da3f9c06,0x7b0177b82f9434,0x7b0177b82f87a7,0x7b0177b83365c8,0x7b0168c568540b,0x15cc375b733c3f,0x165de3ec935fa7,0x165de3ec973dc8,0xca8edcf10f37a7,0xca8edcf11315c8,0xfacbd61670f,0xfacbd61c84f,0xfacbd65a670,0x15cc375b738cb3,0xf9dca9a94b3,0xdfab0b071c28,0xfad161e2f68,0xfacbd7c7e04,0xfacc02cf046,0xf9dcab16c47,0x1a047a933442,0xf9dca9a4413,0x15cc3b1e4a2b2a,0x15b76dbe869b2b,0x242e3a5480bb26,0xfacbe0ba528,0x15cc3760eb4a33,0xf9dd0125233,0xfacc58dd62a,0x15cc3760eb4a2b,0xf9dd012522b,0x1a047ff41a26,0x15cc3b1e4a2df3,0xfa18d7135f3,0x242e3a5480bf52,0xf9e15e2d440,0x53add8f6f52,0x90b3aab96a102d,0x680e2462a02d,0x90b3b9aee5941c,0x90b3b999793578,0x680e2f3b9c78,0xfacdda527b8,0x65a7a63e50b4dc,0x1f36aa05a97f01c,0x15cc6561008c9c,0xfade5308c9c,0x90b3aab96a12e8,0x90b3aa9926a71f,0x90b3c8841daefb,0x90be2f33ff76f6,0x680e2462a027,0x10dbb3266f1c,0x90b3b9996204e8,0x90b3b99963f3fa,0x90d2dea8cbfef6,0x680e2f246927,0x7b59d929f2791c,0x680e2f87094c,0x65a7a648fb491c,0x90b3ba2d4a8ddc,0xfbc9770e85c,0x680e2f246be8,0x680e2f265afa,0x680e19a2c90b,0x90b3b98ea22af6,0x682489dc0ef6,0x680e248b3c6c,0x680eb59ab99c,0xcae745c80e5e6c,0x90b39ba67a863b,0x7b59d91f30b031,0x680e2462a031,0x58741c904bb8,0x65984bc9b3c51c,0x7cdb8426301c,0x7b59d91f30b2e8,0x7b59d91f32a1fa,0x7b59d91470d8fb,0x7b59e08f2e9af6,0x90b3aa9926a72f,0xfae7bc98a9c,0x165de3ec93a3c8,0x654f44d7389bc8,0xca8edcf10f7bc8,0xfacc08bae2a,0xf9dcb102a2b,0x15cc375be92226,0x1a047af1f226,0x90b4135a471ce8,0x914faee7615ef6,0xcac849dbb7f91c,0x65a7a63e3982e8,0x65a7a63379a8fb,0x680e2462a05a,0x91aa9a427edc,0xe4de62f8001c,0xcae73e581062e8,0xcae73e581251fa,0xcae745c80e4af6,0x15cea7e1a3a1f6,0x1c7500ac71f6,0x90b3aa9bdafcea,0x90b39ba65f78eb,0x90be02564140e6,0x680e19a6acb3,0x90b3aa992a8aef,0x680e246875aa,0x680e19a6acab,0x90b3aa992a8aa6,0x681594646ea6,0x680e1c5721b3,0x68159714e3ae,0x90b39ba65f7d12,0x6806a1996112,0x90be0256413e38,0x1a047a7bfe37,0x1fa4da55ed7301c,0xfbbd32056f5,0x15cc6439505805,0x654f44f77da205,0x15cd17bafb9705,0x15cc6439316720,0x15cc6439317e9b,0x246c9eb0f482fa,0x1fa4da53e93c705,0x16c15516f281c,0xfbbb2dceb05,0x48da14bf3a05,0xfacbd616720,0xfacbd617e9b,0xfacbd655cbc,0xf9dca9a4aff,0x15cc375b7342fa,0x1a047a7c12fa,0x15cc6439317f4d,0x1fa4da55ed7302d,0xb5069cc89,0xfacdda4e66d,0x48da14d47ced,0xfad5eba3c2d,0x15cc6439317ec4,0xfacdda4d048,0x15cc6439317e9a,0x1a31583a4e9a,0xfacbd617f4d,0x16c15516f282d,0xb5052992d,0xfacbd617a7d,0x34634b52ed,0xfacbd617ec4,0xb4590d048,0xb4590ea8c,0xb3ad1109f,0xfacbd617e9a,0x12b58ed29a,0xfbbd3206a5c,0x48da1f9645dc,0xfbc5435c01c,0x15e13198f4f6f7,0xfbbd320541f,0x15e13198f4f6f6,0x2efeb7fdc6f6,0xfacdda4d2ef,0xb45a80383,0x48da1f86dca8,0x15e113ce415ae7,0xfbbbdb3f57b,0x15e113ce415ae6,0x2ee0ed4a2ae6,0xfbbd32056ef,0xb5069cc83,0x3463531e68,0xfbbd3945a78,0xfbc519c8138,0xfbbd32056e7,0xb5069cc7b,0xb50529c0f,0xb5b1464fb,0xfbbd32056e6,0x21cb4daae6,0xfacddcd6c6c,0x15cc6439317a6f,0xbd6e01cf8,0x15cc64395057f7,0xfacdda4e65f,0xfacbd80581f,0xfcaa8775ffb,0xfacdda6c22e,0x2e92f0240a5ecdc,0x48da15d5b02c,0x48e1a572a3dc,0xb45b96c6c,0x654f44f77da1f7,0x48da14d47cdf,0x48da14d47fa8,0x48da14bf3a1f,0x48da2a42cbfb,0x48e1a5008df6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelNA s14_T 7 s14_d_7_2 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 3275 [0xe2c509195b20909ed2cb938d2c093b09,0x82dfd2c019d2c3e2c102b0a2e2c89091,0x82d1e2c58a90d1b082d82d1b334e2c10,0xaba29662d6e2c62bba29662d6a5e2c6a,0xc095320eba1b2e2c51b210d09abd2c2b,0xdeaae2cf99e2cea8e2c30d3b3f9ea7e2,0xe2c1922abe2c2a3332a322a2a32a3330,0x192be2c290dfa2af6afa1990d3ce2c39,0x4b079ee2c0793d2c89fb028ba2af10d,0x379792a31b04d2c9b79090796b798919,0x909841b06d2c306d035d2c012afe2c89,0x1df922d0bee2cb1d30f90f97d2cb1d83,0x798d2c89193f982f2cb1d3aff9b1df9b,0xf2c4edad2ceb194f2c53039d2c03af2b,0xd3986ed695cd2cfe2c5ed010dbd2cba2,0x795f2c797989196796798ed5a513f80,0x6f2cc0d8937979c0d89327b667928949,0x82d3031b02091aab5b21947967f2c629,0x3b38390146f2c5950b78949449398f2c,0x2c39f2c36363eac0d3b3330ec0df9ea3,0xdbf2c3330ec0d0f2c6633dd2c4903af,0xb1de5f66c0dc0db1d3903b39ed1cf2cc,0x133f9c0db1d8df2cf9c0db1df917fc0d,0xa003c3b333f9f9ea333b3836ff2c3390,0x884af333ab3af6b3ed2c1e3230d1e3e,0x3c333ef2c9e2c33422c03fd2c383331,0xf2c16d49f9e97a703cb1db1d39b1d884,0x909ac0d20ec0d6f92b1b4af3b3f932db,0x1b1b0b003c37bae2ca2d522caed0e2c4,0x3f9f9cf2cf988d59eaf9ea7992ea2ea8,0x4da8d10d350a192a2a903cf91b303cea,0x9796294d90102fb301a79278ffa19a97,0x7979279097930e7935c4f43791937951,0x36a1b31b038a1e310c9b03c893195319,0xc4f10dd03c296629296fac03c6a335fa,0x338ba8b03c25cb3aba23f23a10d3909a,0x92b0a0930937909790950a7af8937979,0x13c331900d31e2c7e30af03c09093797,0x9194af5b891d2c89890909891e09880,0x1db9b3d7af2f03c27af1e20a1b013c89,0xabb0a2b192b19c980b4bb03c2192e2c6,0xaf0a213cc9519303c6b3a0a0a2d2c0a0,0x48513c3831e2ced323e2c39013222298,0x9a2bb09afc0d403c33fe97a513c4bcb,0x33191e303306afc8d799613cc94b5b8d,0x4e2c333108c13c01b090db13c088813c,0xc7ae9cb8a82d8e13c3329afce2c3622c,0x696aeb013c6a0936ac1d80de94b813,0x32afda722c5e2cd1d913cbb00695af1b,0x76afa3ba13c997a9faa9fa8db3bc03c8,0x23c0b4949390b49aaf6a213cfa536a7b,0x5babb313cba21bcbcadede9baba39ba2,0x9af2d03c1e28eed26e2c392920eb0b77,0xa26dbaaa710d323c78b210d23a8223c2,0x3723c50927f20d8423cbabb8af10d52b,0x1723c098b23c098923c0900909823c09,0xab423cf3df23c1b00939e23c2d23c490,0x333c0233c2f3d49f3d39133cf3df922d,0xb1d912a19523c09122d88433cf3d22d0,0x33c4823c88933c09109833c2733c1699,0x9233c127f01911d4833cd33cd953b4b1,0x11d5629c33c1d9d23cd9192a19027f8d,0xc190190e33c8aa23c088f33c09e33c09,0x43c43b8bc23c2043c39dbb23c8a3b433,0x43c26270d24970d8330d2e23c530dc91,0x91930d2f23c7e2c19670d622543c2882,0xc28743c270d670d630d619643cd970d2,0x939443cb43c0743c1b0090c343c28943,0x70d03033cea59a43c0b74543c09843c4,0x30df43c70d88c43c2670d70d30d4970d,0x3d39f3d0060cf3df917f70d211a9053c,0x3cf917f253c70df3d153c17f670d70df,0xc3901333c8e2c270d2670d6ea2494913,0x753c70d88453c30d70d70d670d70d353,0xb20453ca901d153c9e2c3d43c102a9a9,0x97af932de43c39f3db53cf3da988baf0,0xd670d2da70d32d82bbaf32d249553ce,0xd0b1b953ca2d2a2d4909a533cae2cfb7,0xdf9253c799633cf43c3f53cea3ea32a2,0x4a91a9a9554d0d81bcafd0d259753cd0,0xd44901285570da95163c40ea94a063c4,0xc19043d8163c20063ca9570d4a9a9670,0x9263c2a160d8888363c1b060dfb03053,0x6b7909411d44888863c160d2833c111,0xfc63cbb160d62911dd9bb1191119043d,0x21b1b663c0911d1b563c01463c0e6fa4,0xa190d63c0909b63c19019c9a4f1b763c,0x161688f63c0910911d5629eaf1d91912,0x392a1e8d909161638733cbb1fb49eaf3,0x68273c7a7a0919863c7a7a11d449497a,0x19963ca33cc63c0faf39be2c3e229229,0x5b2aa63ca4f5592a151190b273c9a9a2,0xb199999b33c59599999173c4c95994b5,0x6a0939394459aaaa69f2d08373c99992,0x873c288573c68370d1923939baa98a8a,0x100196270d973c29390263929001962,0x1b00673c9a2cb4f29390262b2939d939,0x73cb4f52962959b4f8873c093939773c,0x9e9ca77aa72b19aaaa47799c950b7579,0xda799caf9973a09a20da70de97abaf0,0xca98a73c0b2daa991dce2c310a90a9a9,0xbfc1d09a980de96ac1d7ae9a73c8a090,0xbfda2a9dad1d2afdabb0069953cc1d80,0x7b71b6a997b73c3f73cfa3fa3a9da0b0,0x73ccbca39190c0b49caf0d81bff0d5a9,0xf1d373cdaf4484489ca2b0bfca2fbca2,0x3c3a3a10dc4f2f1d1b1bff1d53bb0daa,0xcc93a0b2bf3b523aaa7473c7593a3a18,0xf73cc95c9f53c550b74479999c999283,0x21d492b3009483cd91383c011d183c4,0xc00583c0423cee2c1e00e21d3383cf90,0x83c34a20d420dfb3841883c0021d8683,0x30683c2b79389191d930979483c09535,0x907979883c731d31d431d783c0909009,0xb83c62911dd9019a83c190983c06b790,0x21d3000a83c360139000188d83c11d8,0x20d8539d9193c07b033093c000723c30,0x79888881b093c293c2a823c2aa0d4a4a,0x3923c79fb799b793797956291d9d9190,0x7909690e090090098993c8937909393c,0x93c0937909493c3b83cab5b2093b0919,0x9593ca23c30042d3c83c30013000108b,0xd83c10d81d202000296d93c042d330,0xe93cab00b993c09693cb23cfe2c81dab,0xa0a3c56b793cc23c2ae83c5090979579,0x9193c7b731d2a731d0b731d449931d2,0xd523c82a3c891a3c89e93c31d80ba93c,0x3c21d7b00082a3c0000e7b027f4a3c20,0x92a0938988a3c1e021d21d86a3c5e05a,0x5a3c4a4a320dcb002a2aaa3c009b1b06,0xc0e4aca3c4aba3c2a4a4a2a0e4a2a32a,0x2a2aba3c2a2a091e04a3c27f798da3,0xb3c3896a3c38909309cb02acb0fa3c0,0x8b0b9fa3cb9b90b1b7a3cb9b98933b09,0x2ada3c2a8a3c02b3c20d01b3cb9b91dd,0x1b3c0779a3c772a0e31d2a3b3c31d2a7,0xa36b799b1b1b04b3c9b790909b7731d7,0x1d097b3c036b3c6b792a5b3c89379792,0xb3c300021d300088ab3c11d88b3c1b01,0xb3c0021d7b00eb3c300db3c21d7b6e06,0xcb033cb2e01b01b0ba3c2a30903798f,0xb3c4a4a1c3c2a7b3c2aa0d4a20d20dcb,0x3c4a4c3c4a82c3c6b2a6b2a4a2a4a2ad,0xb79379799b1b0790e097c3c2a37f2a5c,0xb799b79388c3c8932c3c38b3c79fb799,0xdd891dd5bb93eb3cb931dd379ac3c792,0xe088cc3cb91dd89bc3c3079bbb93c3c1,0xdbc3c31e04c3c42d9b009b3c30042d36,0xdab1e03b5b3c81dab8e08fc3c0042d42,0x36b7981d3c81dab002b8c3c005c3c81,0x2a37f0e2a72a2bbb3c9b1b02a20d09cb,0x72a31d2a2a4d3c2a0b1d3c2a0bdc3c5a,0x31d2a0c3c7731d8b7b731d2a31d31d2a,0x322d12d3c731d2a0d3c73b9c3c02a,0x93c4afedf900f916d3c00f9047ff911,0xc4a8f910b4a71d4af914a3b34adb3c4a,0xeaf901ea1392e010083088d3c0e4a7d3,0x922d833b936d08301ea0eaf90ad3c060,0xc1ab97d3cb9b96d3c40d3b9330db983b,0x9fb3c0cd3c4901bd3cb9b9ebb91b9ad3,0x93c51d7e8d7ed3c51d7dd3c7ea8d3c7f,0x8d9497751d7bd3c10b77f999770c3c71,0x1b02fd3c69e23cfb01b0001e4941b069,0x91b001e3ccb1b2e00e490e3c004989cb,0x84e3c1e049493e3ccb1b3e0202e3c494,0x4ad949d949394a2b2e3c49fd3c494a4a,0x1b0888e3c49494a7e3c4494494a490e,0x9bbbbb95bb9bbb9b9be3c0989bbb940d,0xe3c0eb940d07bbbb909209b92b97e3cb,0x7b7751d47b751d47b742b4e3c01b039c,0x4977751dce3c04741e747b75e3c70e3c,0xc00033c0f2c1e01e49de3cf90049490b,0x82f3c0000e491f3c00498fe3c000ee3,0x3c87f3c1e0494985f3c6e04f3c49491e,0x71d89f3cf9133c1b494bee3c4a5a3c58,0x49cf3c1b49f94a47ff94abf3c1b4971d,0xf9f9204cf94bff9004c49ff3c4a8df3c,0xf9304c3e0bf3cf9f9047ff983900022d,0x3e0f900404c1b4939022df9049f900f9,0xf9022d022d604c40d339f90f9049504c,0xc40d22d3afb90f3cb9783c0e40d3704c,0xb9c04c22db04c40d40d88804c40d2df3,0xf3c40debb940d40de04c22db9d04c22d,0x4cb940d40d0ebb9504cb9304cb9ebb9e,0x2f2c0000e01d00029012e088014cb9f0,0x1d01d5b804c1e0ff3c01d01d000433c,0x4c4949533c3f2c0000e498e08314c00,0xc1b4939f9f988514c0049495b5bf1e00,0x4bf1ef9633cf97f3c8a3cf90914c0814,0xcf951df9f93b0b314cf9114c7f97f9f9,0x5b1f3c79a3c883c51d51df97c14c7b14,0xc7414c751df96b6bf0f9751d7751df97,0xf854a4ad9147f4a111a9ba3c4a341614,0x1b069db0e496d3c00d7bfa944a4a417b,0x49498e14c691b01b0694494969694469,0xd0a0a09024c389e14c38938440e1b0,0x8a0e6a106a000a8124c0a0a10a0af14c,0xba390baba006a06a6a124c16a1b0696a,0x6e3c3430fd33d9414ba0baba224c10ba,0xaf4524caf3c293c48324c33462d49f3c,0xfba0da0d3954a394ad939d962d3962de,0xa824c54bf3c4a4a44a53f8624c3939fb,0x411924c31e5444e1551b3441144a4a44,0x8b24c3df3c3493c1fd34a4a55a24c4a4,0x4c0a7bf0a824c5b0a30aef3ceb7d3c38,0xc4a593c144494ad98a4a8888e24cd992,0x4a4a88bf4a8ae24cd916a1fa4a4a34c3,0xa7a6aff3c4a4a324c2fddb54a539d98a,0xc4a693c46d394a498534c4a8af24cd96,0x34cd9a24cba4a10d4aba9aba424c5c3,0x37fda3c793c3fdd985934c48734c4a4a,0x40b0b0b134cd9554624c444bfeb8d3c4]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decSt W_tab 356 [0xfacdda6c214,0x15ce559b7c4bf6,0x1c22ba851bf6,0x15cc64da8a3c1f,0x15cd17bafb96f7,0xfad5eba3c1f,0xfad5eba3ee8,0x107e2a229efb,0xfacbd616740,0xb4590d068,0x1f3123ef396b6f7,0x166e1f97e441f,0x166e9697c2ef6,0xfacdde4a12c,0x13709db7626801c,0x15cc6439354944,0x15cc375b732fab,0x15f5d21afa4f87,0x246c9eb0f46f82,0xfacdda5117b,0xfacdde4a12f,0xfacdda4d07a,0xfaeecbc491f,0x13709db7626801f,0xfacdda4d714,0xfacbd616b4b,0xfcaa8587327,0x15cc6439316b22,0x1a31583a3b22,0x15cc6439354aa6,0x1a31583e1aa6,0x3ad5872e2041c,0x15cc375b736722,0x1a047a7c3722,0x15f5d21afa5512,0x439f3a032512,0x15cc643931670f,0x15cc6439316730,0xfacbd616730,0x246c9eb0f46e37,0x246c9eb0f46e38,0x246c9eb0f46e58,0x1a047a7bfe58,0x48da1557fd1c,0xfad9483291f,0x15cd6286652af6,0x1b2fa56dfaf6,0xb482a0d9c,0xfacbd6167f1,0x66f9af9263641c,0x1ba17788c841f,0x1ba17788e75fa,0x266c8a3a367b6f6,0x1ba1ee88a6ef6,0x654f53ccb3fe68,0xfbbb2dd1e6b,0xfbbb5d8c8aa,0x15e104bb7e48a6,0x2ed1da8718a6,0x9c6911b6ec4e81c,0x654f44d7387a6b,0x654f44d783b268,0x65599c949a68a6,0x15cc375bbab8c4,0xfacbdacd694,0xfacc05d48d6,0x15cc375bbabcd2,0x1a047ac38cd2,0xb3ad0f903,0x15cc375b74591a,0x1a047a7d291a,0xfad28f724aa,0x15cc37c45498a6,0x1a04e35d68a6,0x15cc3b81b37c6e,0x1a08a0bc4c6e,0xb3b071bec,0x15b76e21efedd2,0x53b40f8bdd2,0x15cc375b732f2b,0x15ccc574d47468,0x242e3ab7ea06f7,0x1a047a7bff2b,0x24f3d59fb320a6,0x15cc375bbab8a6,0xfad89c1601c,0x169a9a762ce86ff,0x10412729d581c,0x654f44d73846ff,0xfacbd616713,0xfacbd617643,0xfacbd655464,0xfacc015c6a6,0x15cc375b733aa2,0x1a047a7c0aa2,0xfad89c16027,0xfacbd61769f,0x10412729d5827,0xfacbd617a77,0x48da14bd4827,0xfacbd61765f,0xb4590d03b,0xb4590e234,0xb4592d146,0xfacbd617642,0x12b58eca42,0x15e113e6755c5c,0xfbbbdc55e6c,0x15e113adfe026f,0x15e113b0cd523a,0x41309d1d7c9e36,0x15e113adfdef2e,0x654f53d773a21f,0x654f53d773a4e8,0x656e78e6dd9ef6,0x15e113adfdef14,0x115369c4581c,0xfbc3951499f,0xfbc39533b7a,0x2f8cd4132cf6,0x16ea4e32fb5af7,0x107a7783951f,0x107a778397e8,0x15e11406bab75c,0x13709ea561e721c,0x15e113ae01d144,0x15e113b0b24386,0x41309d1d618f82,0x15e11406bab75f,0x13709ea561e721f,0xfbbbd9cc914,0xfbbbd9eb826,0x15e113adfdf322,0x2ee0cd06c322,0xfbbbe052e18,0xb50529bf3,0xfbbbda297aa,0x15e113ae01d2a6,0x2ee0cd0aa2a6,0xb4592c218,0x15e113b0b247ae,0x2ee0cfbb17ae,0x15e113adfdef0f,0x15e114142cf29c,0x15e104bb36be52,0x15cc375b732e46,0xfacbd61671e,0x41309d1d618e37,0x41309d1de6faa6,0x41309d1d618e38,0x41312b36c2a0f6,0x2ed1da3f8e52,0x1a047a7bfe46,0x15e220f0ad36ff,0xfbc7f3ce41c,0x169a9b6584a0aff,0x104127d5f211c,0x654f53ccb3caff,0xfbbb2dceb13,0xfbbb2dcfa43,0xfbbb2e0d864,0xfbbb5914aa6,0x15e104bb36caa2,0x2ed1da3f9aa2,0xfbc7f3ce427,0xfbbb2dcfa9f,0x104127d5f2127,0xfbbb2dcfe77,0x48da1f7f1127,0xfbbb2dcfa5f,0xb5052993b,0xb5052ab34,0xb50549a46,0xfbbb2dcfa42,0x21ab0a4e42,0xfbbeb54585c,0xb507b356c,0x58742751d35c,0xfbc3c03c12c,0xfbbb2dcfe6f,0xfbbb5ac4e3a,0xf9dcab5464b,0x2ed1da5a9e36,0xfbbb2dceb09,0xb50529931,0x65980c41289d1c,0x7b0186adaafaf7,0x58742751bd1f,0x58742753aefa,0x7b0186adaafaf6,0x588a820962f6,0xfbc3c03adb7,0xb50b5394f,0xb50b53c18,0xfbc3c03adb6,0x22343101b6,0xfbbb2dceb2e,0x2e92f024b50811c,0x1f34b6c55b4611c,0xfbd59110a5c,0x654f53ccb3caf7,0x48da1f7f111f,0x654f53ccb3caf8,0x48da1f7f13e8,0x48da09fd710b,0x48f07a36b6f6,0xfbbb2dceb14,0x1cbeed5e2edddc,0x11ecbdf6611c,0x15e1e15d6045f7,0xfbc51854ddf,0xfbc518550a8,0xfbc51873fba,0xfbbb2dcebc2,0x2fae7c6915f6,0xfbc0b99b35c,0xdfab15c8e51c,0xfbbb2e0cd44,0xfbbb5913f86,0xf9dca9a3797,0x15e104bb36bf82,0x2ed1da3f8f82,0xfbbb337cc1f,0xfbc0b99b35f,0xb50529966,0xdfab15c8e51f,0xfbbb2dcef24,0xb5052a014,0xb50548f26,0xb3ad0fd37,0xfbbb2dcef22,0x21ab0a4322,0xfbbb59140ea,0x15e104bb36c0e6,0x2ed1da3f90e6,0xb50bb0518,0xb3ad4dcb3,0xb50586eaa,0xb3ad4dcbb,0xfbbb2e0cea6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelNA s14_T 7 s14_d_7_3 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 4015 [0x4ceb9d3c7c3cea3c893c73fd9441413,0x24c4295293940b0b0b234cd944724c42,0x95a5a4774740b7c973a3a757aa5a5a56,0x9797919b99b7bf304c0aa34c77aa73a2,0x5b20a0a924c0a0a09b9ad3c093791931,0xa1fa18a1b300100ac34c0a0ab34c500d,0x39000210d02960fa0fa6ab34c5000fa6,0x62989d905b10d8ba0c34c58baa24c8ba,0xd34c0fb0794b0d33c4b009b4b0011d19,0xb00e34c4b002afb6e0983c4b009b4b00,0xcb9197957ff8d0199bf0f34ccb0092df,0x4b9abfb957f8b05b20a2b7919b919144,0x9097747abf00b77c9f34c7d34c484d74,0x3099bf83191193604cae3c309131938d,0x1b3301b38910644c31704c7988344cd9,0x4d02444c0804ce0d19d344c019797919,0x6bfc9c93c02da4d7c9544c72b93c61d9,0x9098909b92b24cdb893b093b0e093b09,0x33b09193b04cbe3c31e093b09744cb9b,0x24cc04cb9b92e0988844c09309144c8,0x92d24c3b44cb9b909b909b9a34cb92ab,0xe44c3d44ce04c19bbf2b7909309790a7,0xb9dae24c390db91b30eb909b93099b79,0x9b91dd79b919cbfb9b9e0d109b9b34c,0xcf04cb9b9e0db9844cb9054ceb5b83b9,0x944cb921ab9b9154cb9e0d8b009cb124,0xcb961d8b009b9abcb224c61db9b92b92,0xaabf0a134c0a114cc9b9354c09b9254,0xc0a02dbbfc9b44cc91b744c0a454c02d,0x4c8a18154c02dcbf46b6b3a214cfbbd3,0xd77473b477654ca1d47fa8bffc3c4055,0x79dad29d77a1dcbf417770d3c7d93ca1,0xdad0054c62902901d9dadd96a106a019,0xd757534c6a314c754c5c98a0504754c0,0x414c776a7a1d39d0b799747c9c977a1,0x710d734cba1d3c0854c3907a1d7154c4,0xa772d3c7e93cc4d49d70b777954cc4d7,0x3c69d9d9714c4b079d907c4d7254c40a,0x766a54c2910ed941199b7934c814c2b,0xf93c474854c40b354c05a474cd3c488f,0xb14c3b3c445a447b4d3c5a4a14c0a3c7,0xed3c416f1e45959b54c7854485c9f93c,0x39139a0dd93394fd954c40b454c4754c,0x933219228d54c3939a0dc54c29151539,0x4c200d690c00d100d0a092c54c2200d0,0x5999c9aaaa69d5aaaa5a5d54c53939f5,0x155292922115a5aaa5af54c14775a5a4,0x89d9515529293939112229295529294e,0x269d9d9064c2cbeb21beb2229b119629,0x264c2164c00d122200d0960d3300d219,0xd164c10e39449880d0989b4dd93900d,0x85595ac9064c83f199291180d364c398,0xd1e24a9b1a0d5a5a364c5a264c1575a,0x980d0b490e39ebf1adbf3261ab900d20,0xfb5afb5a999b1fbf497a39dbf680d0b4,0xd2c54c59fbf9999ebf60b75a99595a,0x1200d300d5e3e54c9b15a4d54c9b1a0d,0xb2ca1b164cca0b8909fbca0cfda764c3,0xc0e3abbab3a264c3a0a21cfca764cca1,0x111e29629129fb3a80cf3a8b23a4bf54,0xffd1698ffd3939112262939391e11e21,0xa3b179999d4f7993b45999fb5a55a4b5,0xc39180d880d7a497a497ae98a7a7aa83,0x995999599975afb5a999b12cfe97a764,0x4aa4aa364c443972cf990cf3b15afb5a,0x929222aa2cfaa1cf5b39aafbf26f8baa,0x29867f3939129002239391e291e01e22,0x5967b7eb7b7759e64c7597b77b767f69,0xa83a10e99aa4c9fb5a9929515aaa773a,0x56194901989d9649649495a55175997a,0x79626797970d174c498949074c89f64c,0xc619f64cd9274c019370d19670d65f2c,0xc27949f64c4274c49d98674c70d88374,0x799b793797956197979d929196796fd3,0x62874c1a8937961a893389243cab1a79,0x74c7930d279198909219792602279202,0x74c322030010974c28937961a8932893,0x3366969343c301b0132c3474c3111b00,0x574c40e490939091e49d949b74c0a74c,0x74c49a74c897b60e49443c890e49e989,0x4c5d74c59543c6f2c674c58b2279579c,0x3c0e59232c4b715d1e59174c479988e7,0x20e490349890e495980b8874c60e590e,0x49079384c498949284c8949184c7b668,0x7979c0d893389484c79799b796679289,0x3370d70d1e3c484c7970d584cc0d893,0xc70d88784c670d6270d184c49684c70d,0x3691b2e066eb28c84c30b31b03798a84,0xe3c494a184c79684c4949f84c0e84c03,0x228294c49498094c649622e490349492,0xcab1a1a79799b7937979494c60279798,0x94c1a799b793594c1a8931a893389784,0x891a1a5bb930e6b33e3cb9379794c796,0x8a94c1a1a994c89894c36ab0e1a094c,0x884c31b00284c3000d94c200c94c1e,0x94c00e94c48f894c3601b00194c48f1b,0x49e9e84c1e49984c890e49e9897e498f,0x33a4c7981a4c4949e94ce9994c7b61e,0xb7f84c59594e3c3b584c5960284a4c49,0x4c4b7886a4c590b3ba94c1e59294c2b0,0x95e3c72b0e59384c4b715d59aa4c599a,0x4ac84c59592a4c12d0a4c74b594c65e5,0x114aa9d84c4a31b34a646294a4a0d4a0,0x4aca4c1ba4c4a5a0d4a4a44a4a0d4a4a,0xc4939e84cea4c390a5b2ba4ca9da4c4a,0x3c0909b1d6e3c796462945999da4cf84,0x4c06a1b08a4a194c391a0a5b28b40d7e,0x99e3c394c6fa4c6295940b74f98e3c29,0x83903900b4c49660390010002390394f,0x393cf5b21b4c0b60e1a0b4c2b92b9222,0x4939e91b4c6497b0b4932d393b4c491e,0xbf973cf6594bf97799759d0d7ea64b1b,0xb20a091ab9831a0a7919319797919594,0x6a8acb1b301006a0a0a1a0a4b4c62e5,0x968092ae3c79fafa06a4b4c61b019b1,0xb4ce0d1b31b30a91b0265b4c68091796,0xd092c59c90b7098932df82c490949396,0x7b4c19790932092be3c1902dc9974cd0,0x90db91b30b2da322b99b4c798b4c3209,0xb94cf12b94b4cbbb9b9e0db9e0dbbb93,0xab41dab41d32d09cb4c41d1e40d5cfb9,0xf41d41d4cf1b241d6b41d1b4ccadbf89,0xdfb4c50d2b50d3cf0ac91aeb4c5b26c,0x3d3aebfce3c50dfb50dfb8d0d0a0c4c5,0x1b050d50d0b5cf8b250d02d50d2b50d5,0x9b4c6a1b0011292918a08a1b00c94c03,0x222d94c01e22929391e291c4c00101d,0x1d80de9e987cf00391b2262900393900,0xe9a74c80d7b39e97a3939e98a4c4ce90,0xc1b08cfe9e94cf391e96a80de9e9e94c,0x71c4c77c4c7b77fa7b76af94c7cf06c4,0x17a1d76a7b770a4c7b74c7b7779977f7,0x49192c39e936f1e490b1e49778b5cf3b,0xc649493b4c39e9ea4c494939b43c8f2c,0x4c49ac4c493988c4c49394c4ce94b6b4,0x951d51d4cc4cf9bc4cdb4b0df91a4c8c,0xd2a4cb0dc74cb0d292c49c4cb0d51df,0xc4796796290b0db0d6b6cf5b39aafbfb,0x11979ea0e59545a4c5596dc4c62944a4,0xc659eaf9759392c659665929ec4cd929,0x4cf74c4e74c59d74c0b7759592b6beb4,0xc0b749a4c48a4c593b850d4c0b751dfc,0x45947aa4c59084c52d4c7799d0d751d4,0xe5953d4c475c9d74c59bc4c7fb4c2959,0x4949593b5b0c4c594bf959492c590b70,0xd4cea6494901499f2c82649649496496,0xd6af2c370d630d6338d4c497d4c49884,0xc630d70d4d4c399d4c70d013de3c2670,0x3c30d3494d4c39d4c498dd4c70d88ad4,0xcc43c36b33732c1e3ea83339291636ee,0xd30d834903630e4c1afd4c3360e1afe3,0xe4c3360e1a0f3cad4c35d4c1e330d630,0x832c3bd4c36d4c3220300102e4c1a1,0x5e4c2e490b494e4c03e4c336000d43c3,0xc649e43cbf2c4949e979dcd4cf9e921d,0x2cdd4cea7e4c30d3ea36e4c490b0bfd4,0x89d8d4cf9799889e4cea8e4c59f43ccf,0x590b0b0b0e4c659591f3c5959932c4b7,0x498fe4c498de4c661e490349ce4c4949,0x2f3c4f4c3ce4c33f4c49032f4c491f4c,0xd0333f3c4f4c36f4cc0d5f4c3330ec0d,0xd888f4c670d60e70dee4c497f4c70d70,0x5c0ff4c0333e08df4c30b30338bf4c70,0xc64963e49034f3c494aee4c37f4c4900,0x1e3505c30d30d3349038305c49498105,0xab33705c1a605c30e1a5f3c8f4c3fe4c,0xc2b1e1ab936f3cb933905c30d805c6b3,0xe08c05c1a1ab05c97fa05c3630e1a105,0x5c48f1e09f4c30f4c300d94c000e05c1,0x215c5e498015c009cf48fa05c361e020,0xe93b605c61e49e93b3b5f4ce979d0e49,0x815c598615c4903515c38315c49499cf,0x5c1e59305c2b590b7005c7f3c3b6f4c6,0x89d59d15c59c15c4b788915c591b2bc0,0xd115c74b705c62e598f3c712d2f4c4b7,0x1147ff911df4c831b3012c5959415c12,0xf15cf9f91e15c4906f9f90b4af9f90f9,0x25c1147f111b3a9ef4c31b3112c18f9,0xc4a325cf911225c34aeaf90b4a125cf9,0xf91acf1e0025cf9100a901525cea425,0xf90f9725c1e0125cf98390017ff90ea,0x88bcf3318acf36d3c2be15c331b332f9,0x8f97aff4c212c32d7ab25c7a497a397a,0x490a2dbb000d25cbb00f9c25c7a7abcf,0x99099070bc25c09a925c10003bf15c9a,0x999a25c8f9f9525cf99999005c312c4b,0x53c300a32c3001360f25c3901e25cf99,0x5e0e3d3000235c300135c0035c033000,0x8635c00535cf50c00435c300335cf50c,0xb9330db92b9b98346f020014914a335c,0x90cb9935cb9835cb911a0eb9ebb9acf3,0x6bf97ae9535ce9035ce993f39790ce97,0x99771ea635c18e9a35ce9e9835c149e9,0x35c7935c10b77f9777735c7135c7a3f1,0x40debb9b3fb35cf961a40d390060c77a,0x17fd35c1a40dc35c1a40d17fdf2c1a1a,0xbb9725cebb940de35c17f0e1a40debb9,0xe08045c1a1a40d40df35c0b61e1a40de,0xe001d01d153cef2c00001d01d2e001d1,0x8390060cf988245c0001d01d1bc35c61,0x5c1e4bf9f97f9f9253cf9596545c4bf9,0xf59845c4bf9f97745cf9645c4bf90b04,0x345c72bd35c65951d7f90e5951df97c3,0xb1d33b3b1d30b363b1d3901595951df9,0x94aa45caf3cf9f9945cb1d333b1d9f3c,0x45c494961e49649601cf3c494a88349f,0x328e45cdf3c8340d32d45c1b491b498b,0x40dccf491ab45c0eebb93ef3c40d7d3c,0x5c01d103991d6b4a014a100b4988155c,0x94988455c01dccf490c45c0e01d1b320,0xe4909a004c494aa2d945c49496490b4,0xcd0df9305c839f9ea398755c491b155c,0x9755cf91b255c494bf9f97994bff98d3,0x4cf99d3c405c839f96955ceaf90183f,0x94a834949eaf9855cf91b355c490ef92,0x8332f91b49498a55c49660e4901404c4,0x1a88c55c61e1aa55cebb9b93504c6b32,0x83bc55c61e0b55c01d01b3000108f55c,0xe9e97a4932df9465c49490b4949365c0,0x5959eaea39291831b49f92bd55c64949,0xea6ea6590594bf92be55c61e0b7f9596,0x3594bf92bf55c6594bf9ea799f959d0d,0xd333ea6bcdd45c40d01604c40d1e31b8,0x65c339b35c0131704c338338565c4940,0x1b31b33a901b30b81e310388865c3367,0xe97ae65c0e40d3940d88b65c2c35c1b3,0xc232d4af32d1e4c32d5fd865c1b4932d,0x9d965ca2d565c4909a5b21e1a682bb65,0x83320b1bc65c25bfa2d203ca2d18fb99,0x5cf9799d0d275cead0dd0d303ca65cea,0x35c6bfd0d2e4cd0d53dd0d86d59d0d66,0x5c330b931b31b3a9b9b91b3281bdcf2d,0xde45c40d33b04c40d30e30d2475cb937,0x9a930d230d20b28575c340d333bcd3bc,0x775ca9621a1af45cbcd0e1ab9a9d04cb,0x75c33e04c30d230d8975c1a1a875cbcd,0x2833b938388d75c333c75c340de35c3b,0x85c3b933fcfb9ecf1b9b93b931b333b9,0x9f35c65d31b3775c1b31b3b92385cb92,0xd881dfb90df65d1330d3b9abccf65db,0x5c841d875c32d375c32d0e40d885c3e4,0x41d2becf4940d30d0b41dd55cebbcfd7,0x5ca2d575ca2db9a2d2e5b22e1a88985c,0x61a30d1a155c18fb9925c014cb918fe7,0x75c1a8e85cebb933281b985c18f1df0b,0x50dbb255c53d5bdba25c114cf75cd0d9,0xd0d50d8395c53d88095cd0d0b2b2df59,0x214cbd3c53d50da75cd0d675cd0d475c,0x5c53d4bfcf59d0d30d595c50d145c53d,0xa7a7b39397a7a0ee97a39e9d85c50db8,0x7799997ffd01104dfe9ecf1e97ae9e97,0x4dffcf177997799d4f79999799779999,0x391101d01d001d01d1b30e05c3111b37,0x13e088795c01101d01d285c30065c11,0x7f91d91d385c3110091d91d1b31b32e1,0xe97ae901d01de9c95c0e01d7a01de988,0xde9165cbaf403ce99cf3e4c7a7b3991d,0xc00795c9e0885dfe90dfb65c497a101,0xc1dfc65c6010455c360c953c5af69f36,0x7cf0b895c082a5c01d1b31081b5df360,0x2df0b7cb555cd2d245ccaf6af015c997,0xb6df]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := decSt W_tab 356 [0x21ab0e22a6,0xb50548b18,0xb3d8551c3,0xfbbb59143ae,0x21adbe97ae,0xf9dca9a5352,0x3c2c7a752,0x15e104bb36be37,0xfbbb2dceb0f,0x15e104bb36be38,0xfbc190bee9c,0x15e104bb36be46,0xfbbb2dceb1e,0x2ed1da3f8e37,0x2ed1dac4faa6,0x2ed1da3f8e38,0x2ed2b15f6136,0x2f5ff3a0a0f6,0x2ed1da3f8e46,0xfbbb2dceaf6,0xfacf6d6298c,0x16e51adc05da4c,0x1076b060404c,0x15b953e357d13b,0x1076ba4d506c,0xbd6f185ec,0xfacf5dad9af,0x15cc85e456b33b,0xfec537dbb3b,0x10157eaa766c,0x15cc85e1874ff7,0xfacf5d8d45f,0xfacf5d8d728,0x15cc85e1874ffb,0xfec50ae57fb,0xfaf735b35ec,0x58741cb8906c,0x1298ba69a26c,0x91a8e4125c6c,0xfacf5dac637,0xb45b96c6f,0xb45b96f38,0xb4592c233,0xfacf5dac63b,0xb734a583b,0x12ee081a36,0x16e51adb0a8a6f,0x1076af64f06f,0xf9dcab546d2,0x1076af64dcf7,0xbd6c8e99f,0xbd6c8ec68,0xbd6cadb7a,0xdca79230f6,0xfacbd617a81,0x7b0177b82f8a6f,0x587b8c8df26f,0x587b8f5d423a,0x7b0177b84e6809,0x58741c900a71,0x7b0177b84e67f7,0x58741c900a5f,0x587411ef0dfb,0xfacbd80582f,0x165de3ec93626f,0xca8edcf10f3a6f,0xfacbe4973ac,0x15cc3b43d93486,0x15b76de415a487,0x242e3a7a0fc482,0xfacbe4973af,0xfacbd616b97,0xfacbd805c24,0xfacc030ce66,0x15cc375b8e4267,0xf9dcab54a67,0x1a047a971262,0xfacbd6167c3,0xb3ad0f9b8,0x15cc375b73d0d7,0xf9dca9ad8d7,0xfaceb1ce0ea,0xf9df5a15ceb,0x1a04a58324e6,0x15cc3b43d938b3,0xfa1b30040b3,0x242e3a7a0fca12,0xf9f3db3ff2c,0xb3bdbd4cc,0xf9e15e2e7ac,0x53b031e7a12,0x7b0178b4f7789c,0x7b0177b82f7725,0x7b0177b82f942b,0x7b0177bae3e48e,0x7b0bcf754a288a,0xfadba29689c,0x654f44d7384709,0xfacbd616725,0xfacbd61842b,0xfacbd65624c,0xfacc015d48e,0xf9dca9a508f,0x15cc375b73488a,0x1a047a7c188a,0x7b0178b4f778b1,0x7b6ea67ef44031,0x65980c3666d431,0x7b0177b82f9459,0x58741c8ff44d,0x58741c92032e,0x7b0177b82f942a,0x587b8c8dfc2a,0xfadba2968b1,0x48da14bd4831,0xfacbd618459,0xb4590d04d,0xb4590f01c,0xb4592df2e,0xb3ad1162f,0xfacbd61842a,0x12b58ed82a,0x65980c3666d41f,0x65980c3666d6e8,0x65980c2ba6fcfb,0x654f44d738472f,0x15cf71d3a717f6,0x1d3ef2afe7f6,0x7b017810ec3f5c,0x7bd17605d52c1c,0x7b0177b8335944,0x7b0177bae3cb86,0x7b0168c5684787,0x7b0bcf754a0f82,0x15cc375b732fbb,0x58741c90357b,0x7b017810ec3f5f,0x7bd17605d52c1f,0x58741c8ff4c1,0x548309638601f,0x58741c8ffb14,0x58741c91ea26,0x587411d02127,0x7b0177b82f7b22,0x587b8c8de322,0xfacbd616b5b,0x58741c95c9aa,0x7b0177b8335aa6,0x587b8c91c2a6,0x5874148475b3,0x587b8f4237ae,0xfacc015bfe7,0x7b0168c5684d12,0x586c99c6b512,0x7b0177b82f770f,0x15cc375b732e57,0x7b0bcf754a0e37,0x7b0bcf754a0e38,0x1a047a7bfe38,0x1a047a7bfe57,0xfae3def46dc,0x3dc268a5a081c,0xfacbd61f8fb,0xfacbd65d71c,0x15cc375b73bd5a,0x1a047a7c8d5a,0xfacbd624dcf,0x15cc375cb42fb6,0x1a047bbcffb6,0x1015fa36619f,0x1015fa366468,0x18b3f46dc9baf7,0x11c39020ed1f,0x11c39020efe8,0x1370a4417038a1c,0x165de3ec973144,0xeec234251b0f82,0x1370a4417038a1f,0x10157e81e114,0x165de3ec935322,0xabb10b9c2322,0x165de3ec9732a6,0xabb10ba002a6,0x165de3ec934f0f,0x165de3ec934f10,0xeec234251b0e37,0xeec234251b0e38,0x1a047a7bfeec,0xfacbd61b79f,0xfacbd6595c0,0x15cc375b737c03,0xf9dca9a8403,0x1f51a45ddb1dc1c,0x654f44d73962a4,0x4ec773a9f7d6c1c,0x2e92f02408ebae8,0x2e92f0235cee0fb,0xfacbd624f33,0x15cc375cb61ecb,0xf9dcbdd26cb,0x654f44d7384740,0x1f34b6c4af29868,0x48da14bd4868,0x1f34b6c4af2981f,0x1f34b6c4af29ae8,0x1f34b6c4032c0fb,0x654f44d738484c,0x654f44d7384732,0x654f44d738dd24,0xcac80a486b081f,0xcac80a486b0ae8,0x654f44d73847f5,0x654f44d73a26b8,0x4eaa8610cbe281f,0x4eaa8610cbe2ae8,0x654f44d793281c,0x48da14fd192c,0x661f4324ddfc1c,0x3810e666751081c,0x284e9de3f401c,0x654f44d73c2944,0x654f35e4711787,0x65599c9452df82,0x15cc375b732fa0,0x654f44d793281f,0x48da14fd192f,0x6550d8c5ff0a1f,0x661f4324ddfc1f,0x3810e666751081f,0x284e9de3f401f,0x654f44d7384b24,0x48da14bd4f14,0x654f44d7384b27,0x48da09fd7527,0x48e184bb3722,0xfacbd616b40,0x654f44d7384728,0x654f35e47118f3,0x48da09fd7103,0x666811f40a741c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelNA s14_T 7 s14_d_7_4 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 3186 [0xb95c7995c997997786a5cd2d84a5c997,0x991adf7345cd2d7115c4e4c79fd2d77f,0xe4c49e9d3f4e499df77dfd2d3dfdcf59,0x949465c49e9b25cb53c703c49215c495,0x90b5e4989a5c4949c95ce9885ce65c64,0xcf65c60e49e9c25cc53c803ce9a9d6e4,0xb49ea5ce97af9da5c39f98cb5dfe9985,0xc59b0df9a35cf9daff9315cf9f99a5c1,0x1df91b5cf90b5cf9fa5cf9f9bb6dfa85,0xc6e4c412c96df9aa5c51df951d51df95,0xa5cb0d7b9bb85c075c4b1b49f9b0d415,0xc0e5967f59593b5c4909aa2d2b5c596c,0x8dfc85c59755c0dd7e25c514ce53c903,0xe59e64c2e597b5c0dd7884b5c59599b,0x5c175c5959659614c70dd442c0dd7b9d,0x9b5c390031eaead0dabca5c0dd9df7d8,0x9ea7f53c3bda5c333445c714c3338363,0xce85c39ea68ab5c0eeaf908f9615c839,0xc390183eaf9715c5959ea3b5c49f92a5,0x9ea545c4bf97914c815c597e4c659cb5,0xb5cf9eb5c7db5c9959599b3a5cf85c65,0x75c3a65c645ca14c9e4cd0dea598e4cf,0x70c5c99eaae4cf9c9dd0dea3b9b4a5c2,0x5a5cead0d2f9f95981c5ceaea51df9ea,0x5cdd3cb15c9999ea3c5c994b995b5cf9,0xf97774c5c7799ea4b0b5c99195c19974,0x9f9c15cea5c5cf9ea7f977295c070b77,0xc7b5ceaf96a5c395cea5986c5ceaf979,0x4cd15c59be4c590b78c5cf9799d0d8e4,0x390183598b7a5c495c5959845c4bf9c1,0xf595c594bf9ea0b799f9d0dea59659ea,0x60359c5c4313551b3441e15414bf9ad,0x9c5c9a25ac5c43135563449141153119,0x4115a0d4b41bc5c1e51e851e141b31b3,0xc5c4b4411cc5c31e54852e1411551b34,0xa4a10aec5c0a3310a330a8bc5c1e355d,0xc5c110d9aba9c5c9a9afc5c9a4a9a7b9,0x854412912944a1a0d1b3992c8ba9a9ae,0x193a919fb1b37919344a0d4b4a0d0d5c,0xc12b0a5b20a0a0d5c0ae15c0937bf379,0x6afaa0d4a1b31b32e10a2d5c0a0a1d5,0xba0d4a2964a46a3d5c6a6a1d5c18a01b,0xd09a4a9a2ba742cba2964aa0d4d5c6d,0xa985a94aa9a914440eba82d5c1390ba1,0x11025c4a11a96d5c4a3a9145d5ca94a9,0x44a1a0d1b3b92c4a54a417d5c4a4a485,0xa0d1b3063cc92c4a0d4b4a0d8d5c8544,0xe3531b34315b54b4a0d9d5c5548544a1,0x7bf331b31b31b3388ad5c331b31b31b1,0xc3139d5c0e0a8d5c0a7d5c3225cba4c3,0xd4a1b31b31b36e11e5c0a88ed5c0add5,0xfa3e5c4a2e5c6add5c311a0d4a6afaa0,0x25cca4ccb44db2cd92c612ccb5e44e5c,0x54a44a11b34481b2e5c7a2bad5c12e43,0xb5e5c4afd5ca0d4aa0d4a4a9aa0d4a4a,0x5cba4a9a4aa0d4aa0d8e5c4a9a4aa0d0,0xa3bbd5c14aba10d4a9a4a9a163c10d5d,0x92c44712c4b5e59e5c10d6e5cba3e5c9,0xe5c993bcd5c1544525cda4c3b44eb2ce,0xa3310a330acc5c0a2e3bc5c0b7e5c444,0xe69dc5cba9a49ac5cbb0290690aae5c0,0xb31b31b1e3561b349018ba699aae5c10,0xd331b31b31b33ce5c1abe5c32e14c1,0xe5c3631a1a0a0a1a1a00d330d6b3f14c,0xcb1b369cb1b37e1fe5c0a1a1aee5c0ad,0xf5cfa69690f5c6ade5c36169696afa69,0xbbe5c60e49440e4944494980d7a6e491,0xe594445959445a4b5e54449490f5c7a1,0x2a333037b5959441f5c991bce5c65440,0xcf00d7d5ca9cb0cb0332e01b01b06d5c,0x9e9cb4bdf1cb4e94b9b9bdf331333a9a,0x5f5c0a4f5c0cb02a2a3f5c00690e2a1e,0xcdf1010d010d08f5c0acdf0a0a10e0a8,0xfa8f5c169fafa106a9f5cfa0008ba10d,0x8919179cb1ab1a9d5c6b31a0d5cfa06a,0x8909098af5c89137919562979d94f5c3,0xcbb0abf5c5bd5c2b3daf5c22be5c0989,0x37919a979279095f5c3891931b3ebcd5,0x330ab9332833090933379198cf5c9b79,0x3de5c00d33ab1d5c7e30aef5c0a3130a,0xee5c41dbb0b892b0a2b0a2b0a88ddf31,0xc21a5b2fd5c830a1bddfeb430abdfbcf,0xdfb9224ccb2bec5c61dcf5c2406c2306,0xc0e0adf5cc9b90ab90a1b0b0bef5c03c,0x6c0a106cfb53a25c0afe5c50dab3a1e5,0x295606c417979518511956294d919150,0x393911222929551e15522111e2961129,0x9a39390e9a2606c9a2963b6629391655,0xa8a7a8a7a6a8ba9aef5c0110d9aba09a,0xe06a706c7addf410f5c80d7a7ac1d3e7,0x6c9a006c01eb3d5c9a9ada9abb09abb3,0xc5a99994e5c6a9999f0d2e99070fa870,0x9ba0b49490e0b49806c6a99106c511f5,0xcba206c04bae9cababa39ba39ba906c3,0x6c1e0fc5cba9a1b2eb0b77e5c75ba706,0x391e291e0629291e22929228ba109a30,0xd5c9a399a29aa06c10d3939129002239,0xd759010d070b906c109a406c0008e5c4,0xd506c50ba9e5cba10daa3a10d8a06c10,0x60d02b796fd195089891fb0ba806c10,0x1989d90fb09b9b7a6dd3de9d9de2d60d,0x1dd98d06c8989c06cab11d19629f25c0,0x3cb11962979d951907960d797b11d091,0xb030798f06c8934b03363c79fb799b79,0x934b0360d195b289093197960d1b079f,0x463c300842c31300c06c3000108116c8,0x11d0949394098989d989416c0316c330,0x9680b316c89fb0035c563c89ab89e9ab,0x3c74d942c890c00c63c2d06c39020002,0x3c2aa4f560d791910b516c00bf06c066,0xa42c2a7c3d0b7e06c855b2a816c59976,0x263c08989c22c80b0b0b016c0135c7b7,0x893f5c3b91960d916cb96fd60d000e2a,0xbe9e9d9d8992db9b16cb9a16c8b00eb9,0x3d16c2a32a38e9c16ce9e9a16c8e9e9d,0x35c03899b9b77c16c7b16c07772a7a6d,0xd79fcd2a8f16c8989e16c89e7dcb1b02,0x2a326c2a8126c1b02a1bcb03335c4ae7,0x32f79fb799b793797960d1b079fb032a,0xb93b9379626c792b799b7938426c8933,0xc89726c3079bbb9126c894b5bb93435c,0xc990c0075d300e16c36e088926cb9826,0x2d89898d26c00c26c990c726c31e0226,0x535ce9e9f7d89ab89e9891b2a89e9899,0xc2af26ce9c26ce9826cfb089dbdbe92a,0x326c890c1e085d74df16c890c8e0036,0x2afb0360d7980bf26c890c003b426c0,0x136c2a1ba26c5a0e2a72a635c42f9b1b,0x778b7b7026c2a7c3d2a70e2ad16c2a0b,0x6c7036c2ae26c74b526c08b5a2a735c7,0x3939ba326c018a226c0b9092b0a0923,0x7559c973a75fb5a5a529616a1d9edf09,0x9b9101914b0099bf9b77aa73a295a5a4,0xc972116c0ad0200989f9d89098b1b30a,0xb0aa960d199fd019797919c9216cb6d7,0x9144c19b9636cb9536c8b02b91960d7,0xb9096f5ca9b90e60d7919736c1960d79,0xb9893079279093b9936cb9836c8b0b92,0xab9e0d390db9a9b9b93b9b97fd79a36c,0x6c09536c0957fb9c36cb9b36c160db9d,0x9880bb36c460d3bca0abdf835c890983,0xd36c8b060db961dcdfb9b92b92b921ab,0xcc9936cc9636c3146c0a30ac93b9b91b,0x190b0b0bc36c560d6b3aabf0a935ca36,0xd8f5c0eb93eb5b2346c09b9b92dd79b9,0xc4e9cb4e9e98aa90c246cb9f36c8b060,0x6c511e9446ce9b36c410ee9c26ce9316,0xc36c517776a7e26c7416c577719915d2,0x9caf26ce9516cafd39b90c0b492b776b,0x616cc6d44cb447ae9546ce9d36c04bae,0xd9e9884be36c54b0daaa35cf1d036c4b,0x6c046ae9e91ad7a9b49394e90909e989,0xb79a746c79a10d136cbb0646ce9e9f3,0x9107546c7046c507aa7236c7716c2ad7,0x4c999d16c55a816c5c9997fa099c9791,0x9c977746c499146c10e4b555959993b4,0x3f7646c7246c057bfd7990b7846c857c,0xc0346c1d9629290edf06a05d901979f,0x8946c61939d9390170d19679846c04c9,0x6c79093b0919379609096098b46c3939,0xa46c31b003699b10d46c209379609394,0x5aab46c5539e46c69780c3366969780c,0x9b2d8d46caa60e59b2d3ad459b2d474b,0xc3361a6b300d00d3090932209379195,0x4459595a499c94b5fb5a5851f46c1a69,0x6c61a091a00d259aa9999f46c60e595a,0x7979196a1b06a056c61b1e00a5b20a05,0xa1a0a156c61a0920a209b931a791919,0xfafa696a156c6691b06a08a1b310690a,0xd46c0a2c59c96b1b3f92ccba96963929,0xd8056cdae0d3a900d3b9fb7906f2c9,0x2b50d0a0a1a06f1a256c00d00de0d0bb,0xc4eb3a2b50df46c50d50dfb50d0a356c,0xa456c5a5afa6a69f2d6950d50d02d256,0x65a5aa1d256c4076a5ae46c99f9975a5,0xa3e8585799c9aa59995959aa59616639,0x1937979090979095948356c39594459a,0xd1e3100a556c0937909093309195b209,0xb2966a656c82d330982d6acb8a31b082,0xbaba4ad1b2ba209a62d756c296ba6290,0x9eaf31911d8856cbaba8556cba09424c,0xa309796bbaeb1939398956c524cbb14,0xab56c0a3310a0a30a30931a6b32924c,0xcbabb029a4a9a299a2964a6294a4a296,0xb11d80bbaba9a9ab56c1baba9a390a24,0xb02a1bcb03a45c4ae4f792a2a856c797,0xdf1bba8d56c00a092a2ae56c2a8c56c1,0x22b0a0a0d9b15a0d2390939d96a1dade,0xa0d9b149a0da56c398d91b008a6a1a09,0xd45cdb7b0a0a8d9044a04a6a6a0a0a69,0xd97988066cd9f56c09219519509099bf,0x56c48fdf0930968090133790979798d9,0xc4166c2556c61dfdf2066c1b3e0d3a9f,0xd24cb9b24c0a266c1979419bb0a0a466,0x3b093b0e09144ce45cd24c093b09fba9,0xe093b09197921a0988666c09566c092,0xc3b9b66c09798966c093097920979333,0xa0ee0d3a9566c3b9c66ce0db93ccfe24,0x76c5b261d21a62d88d66ce0d8abb00dd,0x61d61db9b56c034c966c2666c21a62d0,0x6cc9766c2b0a0a098176c61dd66c3909,0x6c0ae66c56b6b3a0aabf0a255c134ca6,0x5c234c866c2b0a5b20a0ab93797b0a17,0x1d04aa901b0a276c0af66c42b0e0a35,0xe39014a833904f39290b4939014a1039,0x1d939d918376c3991db66c0]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := decSt W_tab 356 [0x7cc5322ed92881c,0x654f35e47118eb,0x65599c9452e0e6,0x15cc375b733104,0x654f44d73c2ad8,0x654f44d7e27478,0x654f44d73c2ab3,0x48da0a0154b3,0x6550dc835dede8,0x666811f40a76e8,0x7cc5322ed928ae8,0x654f44d73c2aab,0x48da0a0154ab,0x48e184bf16a6,0xfacbd654ac4,0x48da1574ff0c,0x65599c9452e512,0x15cc375b733530,0x48da0a3393ec,0x48db0977d6bb,0x48d291f40912,0xf9dca9a3d30,0xfacbd6167f7,0xfacbd616785,0xb4590d0ad,0x11100e56bd1f,0x11100e58aefa,0x208210fa7caf6,0x11535f028f1f,0x11535f0291e8,0x91a95f9e479f,0x91a95f9e4a68,0xfad43d5cc94,0xfad43d7bba6,0x1abf744fa122,0xfad43db9b2a,0x1abf745380a6,0x1093e47c4fd12,0xfaef77e121c,0xfacbd6167bf,0xfacbd61bd2f,0xfacbd659b50,0xfacc0160d92,0x15cc375b73818e,0x1a047a7c518e,0xfacbd61fd27,0xfacc0e6921a,0x15cc375c440616,0x1a047b4cd616,0xca8edd49cbef5c,0xcb5edb3eb4dc1c,0xca8edcf1130944,0xca8edcf3c37b86,0xca9934ae29bf82,0xca8edd49cbef5f,0xcb5edb3eb4dc1f,0x91a8e3e9c714,0x91a8e3ebb626,0xca8edcf10f2b22,0x91b053e7af22,0x91a8e3ef95aa,0xca8edcf1130aa6,0x91b053eb8ea6,0x91b0569c03ae,0xca8edcf10f270f,0xca8edcf10f2710,0xca9934ae29be37,0xca9934ae29be38,0x1a047a7bfe52,0xfad3e76d2fa,0x15cc37d9d446f6,0x1a04f8dd16f6,0xfad161e3228,0x10193120e3fb,0x15ccb2c1f9dbf6,0x1a7fe102abf6,0xdfab0b071ee8,0xdfab0b090dfa,0xdfab004744fb,0x13709db55e316f6,0xdfb27b0506f6,0xfacbd616b54,0x15cc375b732fcb,0x15cc3b1e38c39a,0x15b76dbe75339b,0x242e3a546f5396,0xfacbd6b1808,0xf9dd000eaa3,0x15cc3760d9e2df,0xfacc57c6e9a,0xf9dd000ea9b,0x15cc3760d9e296,0x1a047fe2b296,0xfa18d5fce63,0x15cc3b1e38c65e,0x1a083d41965e,0x15b76dbe7537c2,0x53add7e07c2,0x15cc375b78fb67,0xfacbd616b3b,0x15cc3832930137,0x15ccc574d440f7,0x1a047a81cb67,0x242e3a546f50e8,0x242f657caef082,0x24f3d59f6b9782,0x444235ab5c06f82,0xfacbf5fecaf,0xfacbdbc4f14,0xfad3e76d726,0xf9e48fb5327,0x15cc37d9d44b22,0x1a04f8dd1b22,0xfad161e3654,0x10193120e827,0x15ccb2c1f9e022,0x1a7fe102b022,0x1140ac283114,0x1140ac2a2026,0x17fdef67da9322,0x24bbc86e36322,0xfacbd61e157,0xdfab0b072314,0xdfab0b091226,0xdfab00474927,0x13709db55e31b22,0xdfb27b050b22,0xfad4e978e9f,0xf9dcaa00623,0xb3ad0fd2f,0xfacbd616b6b,0x12879da33941f,0xfacc01b8a1a,0xf9dcaa0061b,0x15cc375b78fe16,0x1a047a81ce16,0xfacbda51a54,0xfad4e979594,0xfacbd6b17e3,0xb3adaa9e3,0x114469871214,0xfacbd6b181f,0x12879da339b14,0xfacbd616b24,0xb459c72da,0xfacbd6b17db,0xb3adaa9db,0xfacbd6b17d6,0x12b5986bd6,0xfacc01b8ce3,0xb3d8b1ee3,0xfacc01b8cde,0x12b848e0de,0x15cc375b790242,0x1a047a81d242,0xb3b071bef,0xf9dcaa00a42,0x3c2cd5e42,0x15cc375b78fb68,0xfacbd616b3c,0xfacbdfc192f,0xfad23906a9f,0x15cc375b78fb82,0x1a047b035de2,0x1a047a81cb68,0x1a05519bd562,0x1a9293dd1522,0x1a047a81cb82,0x3115b94a53b22,0xfacbd616b22,0xfaebc54409c,0x31bbad489141c,0xfacc015ffaa,0x15cc375b7373a6,0x1a047a7c43a6,0xfacbd61678a,0xc72c2cc1c,0x1067b9e958fb,0x15cd014ac250f6,0x1ace69cb20f6,0xb50529be8,0xfa18d61c9f6,0x15b76dbe7731f2,0x53add8001f2,0x1f87f97d7341c,0x15cc375b734032,0x1a047a7c1032,0x1f87f8d175d03,0xb3d855e36,0xf9dca9a4832,0x3c2c79c32,0xfacbd616775,0xc3238161c,0x12879da3585fa,0x12879cf73bcfb,0x19c49736fb9f6f6,0x128814a317ef6,0xfa18d61bd73,0x15cc3b1e3ab56e,0x1a083d43856e,0xb3b071eb8,0x15b76dbe7726d2,0x53add7ff6d2,0x15cc3760dbcef8,0x15ccc574d440f8,0x242e3a54713ff7,0x242e3b0df851a6,0x1a047fe49ef8,0x1a05519fb4e6,0x24f3d59f6b98e6,0x15cc375b7330e6,0xfaebc544368,0x31bbad48916e8,0xfad4e979198,0xb3ad4ec24,0x12879da339718,0xfacc57ea06a,0x15cc3760dc1466,0x1a047fe4e466,0xb3bdfb5b8,0xfacbf65bca8,0xfadacbd02ea,0xf9eb7417eeb,0x15cc38481a76e6,0x1a05672346e6,0xfad4e9791af,0xfacbd6615b0,0xc72c2cee8,0xfaefa2e8728,0x1067b9ed3cab,0x15cd014ac634a6,0x1ace69cf04a6,0xfae4e11f728,0x1f87f97d736e8,0xfacc57e6cf6,0x15cc3760dbe0f2,0x1a047fe4b0f2,0xf9fb40b7273,0x11cb0022bbb3,0x1f87f8d1b40b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelNA s14_T 7 s14_d_7_5 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 3786 [0x5c8bf3b4376c409a4abb039576c49391,0x1676ca908a655c434c476c4011079955,0x976c04a1b04a876c08a16a776c8a3c8f,0x1dc66c39576c91d91d1b391d104a676c,0x4a0694ad76c6a10c76c8a0108a8a76c9,0xd1dd1dda656cd1dbb04a0694a455c1b0,0x97a76c6a8a6afa8a8e76cd1dd66c39bb,0x1b3106ae76c6ae66c58a7b76a1b6a6a9,0x6c6af66c48a1e6ab76c6a8a6a1b0fa6a,0x63939656539d9394a493962d0b496af7,0xc6292960b7ba74086c8086c39d9fb62d,0x6c393929393909a4a2756c39b6fba186,0x94a3962d49496490b498286c39393b07,0x6c39fb10d398486c39fb62d396496493,0xababb176c5397ba734c3ababa7590b28,0xa834cba0b386c39fb8ba09a2686c296b,0x4334097962944b01bababb276c439baa,0x279201566692989d929194686c437909,0xb029b4b00786c2fb021b691b02027922,0x86c1b1b022acb1b021e022000886c1b1,0xd0ab92b92192192b86ccb02a86cfb009,0xb92c86cb92960d1a00d30db922b9bb00,0x393947b3909a86ce9896add90e39d86c,0x7786c7ad1e547b39e9c86c294494497b,0x21927747d86c290b70b7444774c9b86c,0xa0a20ae86c8091a0920a2b930b4cb9,0xd26a6a06ae86c298a1b00fa01b36a100,0x6af86c61b1e01a0a20af86c65b21a00,0x6c02f86cda056ce86cda3a9da3da69fa,0xca1b4cc86c0b89fbcafbca196cdada09,0x86c3a3ac91a3a1a0abbcaca096c1b2bb,0x7ae9e98ae93a3a0a196c520aab3a3cfd,0x76b7695a6ae9e9096c3906ae9c1de9e9,0xb7765960b776a196c506a6a7f0d7799,0x619494901d964959aa73b56aa7773a77,0x61979d901679396c498949296c893919,0x79262496c1a8937963573c1a9b792919,0x9b10596c289379632192198909379796,0xc69696c336673c69352c031b0296c369,0x649773c498939094909e98949d949796,0x6c57873cb4f5792b29896c49696c897b,0xb8496c65959452c8ad559396c479999,0x3600d6b300d831a6b3200d0937919598,0x3940e49397a098949d949b96c1aa96c3,0xb5a5a55151c96c497a7aa96c680d4949,0x99b96c659595a5559595a499c9994b5f,0x9fcba96962b297960980927b59c96c99,0xc9596cc9f59c9590989b9f4909491b3a,0x90c3a900d3b900d21921927909209219,0xc7b00de96c00dd96c02f86cda00de0dd,0xd96c1b2bbca41da96c5b89ab41d09e90,0x50d50dfb50d23a0a20a21a41df96c41d,0xf90c850d50d8e96c5250d0a2b50db96c,0xdd96c3906ae980d696c6a2c7ae980d8a,0xa796cd9f9972b072b0fa06980d0a6c80,0x8a2c4443944395a5a0be96c505a6a6a5,0x6b0db0d8f96c539b0dc96cb0db0d896c,0x9c9799599959996c50b73b1616792b29,0x90989d9090959473a295940b7554479,0x51b31a6ce989e90919844939e9e90b89,0x1a6c772b190b7741e799c97582a6c757,0x284a6c3e0d3193fa1b0f56cda3e31037,0xdf10d066c09a444cf03c61d2261d2962,0xc5166cfb50909196a6c3961d4a6c219f,0x73a665c799544ceb4bbfb5ab02dc9466,0x191b038a1e31036a6c402d5a6c2b190b,0x4939897a865c89090989d9093887a6c3,0xfdf3909a7af227af2962481b7a6c0919,0xcfb5192b19bb0a1919c4f0b0b8a6c219,0x979cb1580b9a6c2b190b7466c4799a65,0xa6cb9893119b933891fba9fb0b2a9091,0x65cc1d34fe99bca0989890919797919d,0x83ac9da6c99c9da44f09a2b99a2da1ab,0x3ea6cda33131b31b31b331dcff0d54f7,0x1b3ea6c3313101b3300b6cb9fa6c1793,0xde0d8ae0d1b33081b6c2da1b31b331b3,0xde9f7a6c6a80de91b6cc1dfa6c7ae9e0,0x9bb0dada069c65c83b6c093c1d013cc1,0xb6c83da113cda1a0c8a6cda4a6cdadab,0xd6b6cfaf0df0d213c9a6cfa1b33a90b3,0xff0d9dd7b75a6c6a2b6cf0d0b6c997f0,0xe9caca61d391eca0b4984b6cc93f0df9,0x984092b3b6c2fbca313cca64faa6cca,0xf1d0a02d402d0a8b6c4f1df1d0aba6c4,0x6c7b09075cf1dca2cf1dcadb0daa1a6c,0xab6ccb3a3a8afca6c3a29b6c10d21b4b,0x6cc923a2a0c3a07f6a6c3a71e3a7593a,0x519357919ab5b2890937979555c90b5b,0x6c74fc95219795191979519c99b6c893,0xb0b6b6c579c9275c5fb6b3acb6c0abb,0x9c9fb6c5c984f2a6ceb6cc974fdb6c99,0x93797919a902dc91c6c5c93ac90c6c5c,0xd1a3b0b22c6c0aa92b0aa9a90a19a91,0xb31b31b3283319337b0a3c6c0aa9a950,0xca536c375cca2e095c6cb94c6c301931,0x961db9b94e286c6c894c6c091989db89,0xc0a636cfb1b30b6c6cb9b9219b93c6cb,0xb3abbf0a475c3a744cc9bb0a89c6ca36,0x66cda90d90d2e387c6cda6c5c6c2bbb6,0x4a0c944c4e28bc6c3e0d31933a0c3da5,0x9dc6c61d61dbc6c219966c4a0c666cb9,0xc9bb0aab02d0aa66c0a766cc97909097,0x2dcc6c2bbb6b3a3a675cbbf0a0ca44c,0xc6c69193da00d3da00d90d1e3dc6c02d,0xc6c091989ca5b89ca41d2e09fc6c3dae,0xdc9bbab3a3a6b3a50d79220d6c89cae,0x97979193a3a8fc6c59bb6b3a50d6b3a5,0xcb75c7b4c3d44c1931a6b3281d6c309a,0x6d6c3193da3e0d90d1e3883d6c331736,0x81b6d6c0919890b893d6cd75c1e09388,0xb6c0b0b7d6c219966c61db94d6c2e289,0x66c0aa36c5d6cf75c19bb0a192b19799,0xb4c33093379193c980b8d6c2bbb6b3aa,0x6c3b98cd6c09e0d3130a3283b93285c9,0x230d1e28fd6c1b9b93b91e3b93b932ed,0x81e6c06f385c31222b66c06fb93b938e,0x90ab91b9b93b9eb5b20a0960d2b79198,0x9e0d3884e6c3138383092e3791930ab,0xc1d4e6c6b41d1e6ccafd6c8909e0de0d,0x87e6c8a3b36cddf0df4cfecf764c4c6c,0xe6cb9cd6cb99ad29e6cb9dab921aeb1a,0xcb933b91b7e6c03b9006cb91a0cb9da5,0xfc98be6c0a4bc36c106c2df6e6c0a2e6,0xcbf9dd5c6cf0d50d3e6c3a1bdd6c0a24,0xb3de6cda1e30b8e6c9933df5cffcf0cf,0x33880f6c31793fe6c3ee6cda33e0d0e1,0x3e0d1335f6c34f6cda3b9333f6c33e0d,0xdda3a9da3da9f6cda8f6cda3a986f6c,0xcdacf6cda3a9bf6cdaaf6c12da00dda0,0xcdac66c260c31b31b3b93b9de6c33df6,0xc133b93b933da3388ef6c260c13839e6,0x7c3b93f6cb9da307cb93a9207c3b9107,0xda3e0d33407c333607cb9507c1b9b940,0x91e3b932833097919388807c133707c3,0x6cc1d5ee0db07cb9e0d1b93ed6cb933b,0xbb096c6d6cc1dec6cc1d1b2b1b2b8b0f,0xd31b3b9888c07c8ae0d09e0d90de0d,0x92bc07c0200dda00d0edab9dada00dda,0xb96f6cb91f6cdada00dda00d0eda1dfb,0x2b990ddad66c1a0c7d6cdabc6cda907c,0xdda317ce0d31b3b982bd07c1a0c0da,0xfac9bb196ce66c9dd8d6cf0d2b5bff6c,0x2f6cf0d88717c9dd617cf0d81b1be07c,0x6c9ddfc6cf0dcc6cf0d0b3b2b7f6c9dd,0x1d0b8f07c9dda1ddbc9b07c90da17c25,0xb23bca3b0eca61dcacabbca5b8909096,0x61dcaca41dc17cca3b0eca61ddbc07c1,0xca261dfbcad36c206c9d6cca6c6cca2e,0xebbca0af17c89092b0a8ebd07c7e6c39,0xadbe07c4c9f96c0ae36c0aa85cad6c1,0x2d0a02d0a02d0a127c0a027c0af1d0a,0xa2b0ab85c6cf1cf0d6cf1d7c6cf1d0a,0x6b3a3a0a5b221a1babf07c8e6c402dbb,0x8b26b3a6b1e3aab3a6b3afb6b3a3a50d,0x62076c06f1e2b9406cb906f6e29b017c,0xb9427cb03c221a84bc17c06f229e6c0b,0xc046c506cbd6c3a3a50d227c527c61d,0xa0c88627c3a3a50dab117c59c9176c2a,0x6c3a8c6c3a3a50d327c3a6b3a3a927c2,0xc217cae6c593ac93a2a27c254c2a0cdc,0xd31a6b32d27c09797b0a0a8bbe17c2a0,0x5b2b9091e2b7919146c3bf17c312e360,0xb220e0ae85cb93797b0ab90ab9b953eb,0xa0ec93a2b50d0a527c2b0a317c52b0a5,0x627c0a617cc9579095cab3a0e0ae27c0,0xc337c0a237c50d137c3a037c0af27cc9,0xac9337c0a5b027cbe6c536e6c195c9c6,0xa827c0a0ace6c5b9ab3a0a0a295c0a0,0x17c50a0a537c3a0a395c0a437c0abb0a,0xc3a3a0a737c3a637c3a3ac9927c0a0a7,0x837c50d0ac93aab3a7b817c523a3afb4,0x9b93797b2b50d0a917c51a0a02d1e0a,0xa17c56b3a0a0ac27c0a595cc9c95b20a,0x9fb0a9a95629004bd90d9179a27c0a,0x7c0a37c0a96290a9d91910019179937c,0x10ee98989a37c44939098989d989a9b3,0xc4c97d37c577b37c5150c37ce9e98909,0x90d94bd97c37c7da6cc911e7990b7937,0x929221118e37c89179098911a91a9562,0x939391122292939392929112961e1222,0x9abb009a2e37c9a2966960008047c292,0x99895c1c90c0247c39d1d0cd6c19a10d,0xc4c993b40e99f37c4b5347c6a4b5047c,0xe1247c4a1d99dd6c159147c7997995c1,0xed6c3610001d01d0001b30001b311294,0xe901d7ae9e97a39e9447cadf0001d01d,0xadf0110547cfd6c5b1e97ae97a7ae97a,0x1799799997997447c997799997799997,0x292939d9392961001922292547c0e6c7,0x77cf647c569295298647c29390261291,0x17b777f77fb7b73aaa40b7c977b7577b,0x902290e390101e20e29029297aa73a3b,0x99bca513ccae8f7a390b499e398847c3,0x83c47c298a47c91d7a1e6cca3939139e,0xcaa783a613cf8f847c7597cfd47c3901,0x57caa783a8e47c7a47c87f2e6c67f376,0x4c71ffd783aaa709f99aa75977f73a70,0x19629a9d9191b47caab95c993e6c3ae6,0xe1222929221118157c89179cb1a9a910,0x357c2929393911222929393929291161,0x4e6c149397a39cb40e7a09897ad9dad8,0x9a39bb009a2157c9a296696048557c7a,0x57c99070fa357c99009a0b557c05e6c1,0x8657c996e6c159457c9973b44b599992,0xe9cae9e9d1d39e9857c0e7b0b499b495,0x9cb4e9957c7e6c08ae9706ce919f557c,0x4a1d6aa57c40b446c6a6df657c4a47ce,0x812c29fb0db47caa547cf1dc37c6aa1d,0xd3e062e0957c8e6c998a7df8cf4df2cf,0xf2d109e6cda60576cf2d1e0da9afdaf2,0xd77806c757c7b57c5909abb081b857c,0xf76f1c247c73a7c57c1e70b70b7d57c1,0x2a5c01d47c105173b957cae6c9907f6,0xc7a1d7997f1c3b57c94a5cf47c799997,0x7c599067c5a9999f57c99f0d994b55a5,0xa7167c76a779971ba57cbe6c519999d3,0x11076a5c799057c5776a7ce6c507776,0xca90a9fa000a9130100799adf4b5ffd,0xc0367ca91e0a98aa9131000267c0a95a,0x1b3be0567c015a0c30100101000a9467,0x1088667c6a0cea6c30020676c6a0c1b3,0x1d7a367c1ee98a5b1a67c0967c300101,0xc70a90b67ce9fa6c895b11b667ce9e9c,0x67c77567cf0d9977267c77fa71b1b467,0xf2d1e01b31b3005e1017b67c0b6c7718,0xa8aa9031e188c67cf2d0090d3191776c,0x8a077c7ac8f1bfaf67c6afa90d191b06,0x1d0917a6a7ac67ce97a813ce97ac1d7a,0xdd1d9a913c7a0c000691b0008177c7ac,0x13c1477ca90b177c9ada219af67c9ad1,0x78a0c99f0d9999577cf0d99fad67c6aa,0x8277c99f0d99199e67c79999a1d6a99,0x5a0ca91b31b0032e16a016a3f6c0111e,0x1d91d001b3001b36e1018677c5a0c331,0x8a1b31e18877c0091d91d4f6c311009,0x691b00795c00faa77cfa6a5f6c11b06a,0xc1b77c9ad1d6f6c019aa77c9a677c2e0,0x996a99567c99d77c9999fa877c6a1c77,0x7c99a1d7f6c99199977c799799777c99,0x1d8f6c290876cfa0111e01b3001000b7,0x100876c8af2d01b3da011e0e77c0f2d9,0x1de980de98ae98087c0f77c9f6c29010,0xaf6c395b180de980de9e97ae9f77ce9c,0xc7f0d77b7fa77b7087c71b0fa0287ce9,0xf2d15e07287cbf6c7717b77b77997e77,0x8487ca9a9290a9387ca991d91da9d13c,0x687cf2d91dcf6c290976cf2d1b314e0,0x88787cdf6c290976c91df2d1b3da14e]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := decSt W_tab 356 [0xb42edfef6,0xf9dd002e8f2,0x3c8303cf2,0x1144698ce0aa,0x180322bfcf56a6,0x250efded826a6,0xfaf88b62e68,0x12879da33972f,0xfacc57ec066,0x1a047fe50462,0xfacbd65f87c,0xc323818e8,0x12879da3969aa,0x12879cf77a0ab,0x19c49736fbddaa6,0x128814a3562a6,0x1a047a7c00e6,0xfacc57e6073,0xb42edf273,0xfacc57e606e,0x12bdabb46e,0x15cc3760dbd5d2,0x1a047fe4a5d2,0xf9dd002ddd2,0x3c83031d2,0x15cc3760dbcf17,0x15cc3760dbcef7,0xfacbd654abf,0xfad23906d68,0x15cc3760dbcf12,0x1a047fe49f17,0x1a0480c305d6,0x1a047fe49ef7,0x1a05396bb0a6,0x1a9293e0f4a6,0x1a047fe49f12,0x3115b94a91aa6,0xfacbd654aa6,0x15cc3b1e3e94f2,0x1a083d4764f2,0xb88cdea3a,0xfa18d659cf2,0x78592f0f2,0xfacc015bfc7,0xfacc015bfc8,0x1a083d475e17,0x1a083d475e18,0x1a083d475e32,0x15cc37a6bbcc36,0x1a04c5c49c36,0x15cd9a9ef459f6,0x1b67bdfd29f6,0x461069c249a16f6,0x32628f468c6f6,0x15cc375b73352b,0x15cc375b73352c,0x15ccc574d440fb,0x15b76dbe7ced42,0x242e3a54770d27,0x242e3a54770d28,0x24f3d59f6b9d12,0x53add85bd42,0xf9dcd374efb,0x15b7700b612752,0x53d2a69f752,0xf9fc98b20bb,0x15b7d66f6f2212,0x5a38e77f212,0xf9e17523f4c,0xf9e15e2d436,0x40e102836,0x17a5779e144112,0x1f344bd1d1112,0x461068d31d2ed12,0x3261a01a19d12,0x15b76dbe7ced27,0xf9dca9a3d2b,0x15b76dbe7ced28,0xf9dca9a3d2c,0x102be3fb48fb,0x53adf882aa2,0x53add85bd27,0x53b970705d2,0x53add85bd28,0x66605bda612,0xcad6287a4d12,0xf9dca9a3d12,0x15cc3842b5aeb6,0x15cc375b737687,0xfadd50ddf1c,0x1a1ffe79a8130f,0x1713d9ffbb4a38,0x109857bac5f6,0x587b8c8ddef6,0x15cc375b737688,0xfadca4c161c,0xfacbd616783,0xfacbd616768,0xb3bc0c1ec,0x15cc38eed23eb6,0x242e3a546d84f3,0x242f7bece83537,0x1a0561be7eb6,0x264b124b865e37,0x1b89665312f6,0x242e3a546d853d,0x628af2055fb9e37,0x242e3a546d85ff,0x242e3a546daa27,0x137143312fdae37,0x1a047a7c6ec2,0x12b5930c82,0x1a047a7cd01a,0x3c2c85c1a,0x242e3d25211eb8,0x263644ebc2ce38,0x1b7a70d78ef6,0x1ebe13065b43e38,0x161a71ec41a38,0xfe4fe819f6,0x1a05519bd150,0x242e3a546daa28,0x1a047a7cc232,0x1a047d1b0606,0x1a047a7c9ca6,0x1a047c140586,0x1a05c7ef7436,0x5103b0036,0x1a060ddb0eb6,0x1c5715b569f6,0x1a047a7cf2de,0x1a047c7a83d6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelNA s14_T 7 s14_d_7_6 := levelStepA_fast (nl := 1863) (nx := s14_x_6) (decHints s14_P 1969 [0x667ce9787ce9487ce91e91d7ae991de9,0x1b6c397a857c5b191da73ce13c7ae97a,0xc887c7d87c91d1b310c87c08a87cef6c,0xff6cffdb57ca76c59db73cf13c997767,0x7c7587c7197c59d8f87c997e87c7a87c,0x4f99c57c7187f752c59d99799867c768,0xe97ae9e97a8ae9e9b87c59d007c2b6cd,0x799770e99799710297c7ae9107c4917a,0xa100fa01b36a0100997297c207c3b199,0x98a5b1fa06a407c01106a06a6a307c58,0x7171996ae9507c45b16a7a0ee9c1de9e,0x31b01b31e176a607c57176a776a7f0d,0xcf2d001b3001b35e10188397c331a9a9,0xc8adad8797c00697cf2d707c31100c76,0x807c7a17a697c7ae97a397c6a7a7a967,0x7c019ad1d9a497c1e0691b007a8997c,0x597c99a67c07990797cfa019a0b997c9,0xb57998a97ca07c99199897c997996a99,0x1447c7999979979959d4f7993b499774,0x80de9e980de980d7ae98a80d7a1db07c,0xdfe9e980dc97cc07c39080de980d0ee9,0x997ce9177ce92ed1de9e980de980de95,0x8d97cd07c3b6c39e90d1d8ae90bf023c,0x97c6aa87c6a6a80de96af97c7ae98a6a,0xa0a7c6a6ad97ce07c4fa0a6c6a1bf6aa,0xb67c6aa1d6aa1d6aa1d6a2a7c6a1a7c6,0x4b6c4a1da1d6a8a6a1afda2c5b7beb5b,0x5a9977b775a7b7781b00690bc97cf07c,0x3a7cbb0069c97c017c5907b77b1e77b7,0x76cf6f2bfaafb97c775a8df4a7cd1dda,0xf78a7cf6f885a7c775ad97c117c59fae,0xd709a7c89ff6fb77c7377c777b77b79d,0xfaf0d7fa99abe97cf6f217c5b6c0b7a1,0x10f73c2bf97c351e31b31b0ba7c310fa,0x4a7c8a6a317c5dbfa1b000efa1b3d87c,0x7077799fa77da7c7ca7cf0d777fa5afa,0x9999a1d6a9999ea7c0e99fa70a7c417c,0xb70b7c6a9975a7c6a517c4b5199fa7c7,0xdf0dfa3b1a7c6b6c539a6cf87cf0dfa7,0xb7c7fafaa1d6afa6a097c991b7cfa7f0,0x3b7c197c9976afa7a7c6afaf0d5a95a2,0xd79978a7cfa6a717c5fa5a4b7c7fafa,0x7c9977b7fa72a7c817c502e7fa5b7c7f,0xb3105a5a6a917c5695aa1d5a6a5a5a6b,0xaa17c57b76afaf0dfa99787f1b0fa8a1,0x4aabaaa4b0db0daaaa449390b499a7c6,0x9c97cb17c5b39b0daab0d1eaab0daadb,0x9b60e39e9906cca223c3939ca839f5e3,0xa9b7c39ba0b4987b7c3939857ce9c17c,0x94546cba3bfbaaabaaaba7b7ce9ab7cc,0xaabacb7cbabb7caabaaab0dd97cd17c5,0x12c59faac4daac4d8b7caab0daab0daa,0x9d94e97c957ce17c7b6c59aa4aa39baa,0x449b7cf97c0b509da5c8409894939e98,0xaf17c17acb47acb47a49497a390989d9,0x4ba6cfa5c44b0daadb7ccf1c444ab7c7,0xcb0deb7caaf1dcf1c44bb7c1a7c8b6c5,0x4cb7ca57c027c54657c0b5cdf1c44fb7,0xa7c127c539aabc4caa4440c7caa8baa4,0x93a3a0b751c7c0b7755962929747caa2,0x29493959aa77ab60b70b7740e0b70b7c,0xb70b79977c93a3a5959a0caa775086c6,0x779959c93a765960b766594aa7ab6470,0x9629296629296629296559aa7ab67574,0xa7773a75950b75590b77590b77595295,0x9390020620e296aa73b529594759559a,0x590b73c7c710d292c7c10d39010d2193,0xd390602223e29629aa773a5967aa1e7,0x59295c7c29610d3910d0229394c7c391,0x5967aa73a3a70e0b70b76c7c70b710d7,0x2390e298c7c397c7c390601e2aa773a,0x2cdc7c3929cc7c09a28ac7c39299c7c,0xdb57c227c286caa7ac7c7b06c3a323c2,0x102c1d7caa70d7c7fc7c3aec7c7b7cff,0x7c57c7327cab667f7aa7aa3aaa73a70b,0xcaa7710d486c59294939298b7caad4f,0x6596297aa73a5961e73a3a590b70b79a,0xdcb3a59aa73a5967aa7773a0b75960b7,0x9b6c523a10dbc7c23a2d7c3909a29610,0x9a29293b610d10d73d7c183c9b7c3a7c,0x7c746cab7c9a427c101ebb09a4d7c1b2,0xc527c539fb10daa09a25d7c29610d6dc,0x73a595297aa7773a77595910d39ba4a7,0xc4fca6cec7c3a10d6d7caa7402c759aa,0xa502c3a7593a593a10dbb7c6a7cab6c5,0x59ba7a7c3a3b523ac4daa3a787d7c3a3,0x2cfc7c710dbd7caa3a402cad7c79d7c,0xcd7c70b7710dcb7cd57c727c59a757c6,0x7c75910d591d7cfb8ba77827c507aa77,0xa2c4f2968ba8a7c927c510d7ed7c3add,0xca27c5baaa7cb3a10d595967f10d3909,0xc014d954c9595929c9578b5c533ba9a7,0xea5a47942d7c094ba7c894bd962949b5,0x9ea595a9959283cea659ea499b11b399,0xc9a5d77bd3d15514bf9e57cb27c594bf,0x11197941fd7c593b17747c27c10b7447,0x94d901944d7cdad41d27c0d9629411d9,0x4bd96294d90150407979500504019162,0x2929552229292255d7c437909535479,0x559fd7c553939292900225551e295500,0x2c5c92e7cdb5c1e7c80e7c75950b769,0x51e47db7c77bb6c00b774eb5c777c959,0xb6d7c3e7c40b7ccb6c40b7fb5c73b858,0xe5c9c9590b76e7cc92e7cc93b45e7c8c,0xc5cfc4c993b44c9995959993b44c94b2,0x4487e7c3b44c94b5e57d7c499c999190,0x591e58d7c2b44c9c99e7c9919544c9c9,0x7c9c95e5747c97194477c9c9744799c9,0xc7c9c9be7c71951e4c9a02cc944ae7c7,0xee7c4b02c5444de7c8599ce7c3b442b7,0x99bd7cfe7c4f57c037c10b73c5c854c9,0x99137c1990f7c0e99eade7c99ce7c3b4,0xf95a995959eaf95a99ea6e7c1f7ceb7c,0x9067c99237ceb6c64e595a995959d52c,0xf7c59599974199337c099995959fb7cf,0x67cfb6c3f7c54c5c47470b74474b1e52,0xb1e574773a29474470b7c97555cd7c41,0x7c43b7c0c6c4f7c55c5c4c02c0b74474,0x999437c13b45959993b4499c94b555dd,0xe574773a291e477783a7c972e5ed7c49,0x7c7537c3a2951e45f7c77443a77d02c6,0x75741e7c97f7c75a5592f7c446f7c74b,0xc7994bc9aa854470c7c77637c297590b,0x4474b1e5aaaa45b7c737c298554442d4,0x5555946b7c1c6c8f7c645959f02c5959,0x5949999837c63e594499c94b]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((s14_d_7_0 ++ (s14_d_7_1 ++ s14_d_7_2)) ++ ((s14_d_7_3 ++ s14_d_7_4) ++ (s14_d_7_5 ++ s14_d_7_6)))
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := (LevelNA_append (LevelNA_append s14_l_7_0 (LevelNA_append s14_l_7_1 s14_l_7_2)) (LevelNA_append (LevelNA_append s14_l_7_3 s14_l_7_4) (LevelNA_append s14_l_7_5 s14_l_7_6)))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 1572 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := decSt W_tab 356 [0x15ccc1b7755ffc,0xfad20dff85c,0xfacbd6167cb,0x16397c84fd12fc,0xffb4629dbfc,0xb7e0a2f5c,0xfacbd616793,0xada143c51ae6fc,0x7cdb8426301c,0xfacbdaebeb4,0x15cc375b7345c8,0xfacbd618168,0x15cc375b733c0c,0xfacbd6177ac,0x15cc64393166fc,0xfacdda4d2ec,0xfacbdacd26c,0x15e113adfdeefc,0xfbbb2dceafc,0x7b0177b82f76fc,0x58741c8ff6ec,0x165de3ec934efc,0x654f44d73846fc,0x15ccf25546ccfc,0xca8edcf10f26fc,0xfacbd616715,0xfacbd617217,0xfacbd655038,0xfacc015c27a,0x15cc375b73367b,0xf9dca9a3e7b,0x15cc375b733676,0x1a047a7c0676,0xfbbb32a42ac,0x15cc37c7013aac,0xfacbf06f7cc,0xfacbeac13dc,0x654f44d7859eac,0xfacbdaec178,0xfad2ba3b33a,0xf9e36282f3b,0x15cc37c7012736,0x1a04e609f736,0xfad08abf428,0xfacbd61c420,0x15e113f9487c1c,0xfbbfe27781c,0x15cca00f1f8a6c,0x7b0178037a041c,0xfae73b833dc,0xfadccfc885c,0xca8edd3c59b41c,0x15cca00f1f76f8,0xfad08abf6e8,0x10067e467efb,0x15cca00f1f76f6,0x1a6d2e2846f6,0xfacbdee8fbc,0xfadaa06bb1c,0xfacbd616850,0x13e4541a0e02707,0xe4de62f8001c,0x15cc375b733c17,0xfbbb2dceb07,0x15cc375b8e3e47,0x101573c20307,0x654f44d7384707,0x91a8d929e907,0xfacbd616796,0xfacbd618163,0xfacbd655f84,0xfacc015d1c6,0xf9dca9a4dc7,0x15cc375b7345c2,0x1a047a7c15c2,0xfacbd61cb14,0xb45913704,0x169c4c0bde126c,0x654fda78cb461c,0x139ac4d3ab1c,0x10425ef468e8,0x10425ef657fa,0x169c4c0bddfef6,0xea192ae6cef6,0x15cc3852d85c40,0xfacbe134dec,0xfad4be71c5c,0x19a32e3b12b300,0x680e2462a028,0x15cc6439316700,0x15cc375bbab8b0,0x15e113adfdef00,0xfbbb2dceb00,0x7b0177b82f7700,0x165de3ec934f00,0xca8edcf10f2700,0xfacbd61673a,0xfacbd6177a7,0x15cc375b733c08,0xfacbd6555c8,0xfacc015c80a,0x15cc375b733c0b,0xf9dca9a440b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelNA s14_T 8 s14_d_8_0 := levelStepA_fast (nl := 1572) (nx := s14_x_7) (decHints s14_P 4390 [0x891920d9b7920d9bcb109c2d1813d2e1,0x9189123dcbeb2863d1120d8911989189,0x9d9090e20d890920d20d09091833d898,0xe6d1883d1d920d19120d110904d89098,0x988807d57b6ead2989f6d20d0920d09,0x4f111391d9188881bd8920d0917d10bd,0x1122112929393929294e12229292211e,0x3bd02b8b122bd1e113d1893d29293939,0x969cb9b1191191e16920f1947d691b69,0x7f69694bd157d169f4f6930f6920d690,0x95bdfba9010ccb130d140f111d4d111b,0x86bdcb69c7f8905f3e160f11a950f1b6,0x30d499b1887bd690e0c891170fcb1169,0xd66a0f496669b11e625d9b130d15d666,0x1e1d7f411d918d0f66c0f498bd1b0f30,0x167dcb111e54852e141155a979441166,0xe0fbb160d1117b2bd11c2d155877d441,0x98821f11921f11111f19825f798f0f79,0xd41f60d11d60d1888bbd1abd1eb223d0,0x11844d161f11960d888ebd60d88f7f60,0x4d81fd911d81cd11d97d3b045d19145d,0x88885cd11db1f1a1f60d64cd298835f2,0x9cd0900919e1f19190191920d19ce188,0x890966cb12918b3d02a7d0919191e102,0x9790e19b7d2890955d02141f79667929,0x7d02c3d2fb019279acdfb002019790e1,0x222e020020002e0f7963bd029b79664,0x2d7dfb000202f79f1f02d3d89c7d022e,0xf79515dc0d7928909fbd79cb1518ccd0,0x90e197919791919eb28909ecd0cb18f7,0xcde3d34d7979822f89319797912f328,0xd4b0fcd379db8f0f796b20f7904d9b79,0x9a5d89895d388f7d3832f3e7d0798920,0xf2a8855f8952f338f7928f7908d2a2a8,0x7920d20d310961f11b01120dd9d9172,0x16dd105dd024dd013dd02e132f01920d,0x911f4125d6960f9b189d911c5d0020d,0x969090975d8909003b0920d89090e20d,0xd0992f0965f11b028d082f02018d20d0,0xf21191e162e11961911887dd0c41c020,0x21122add94f2295f1185f112f7d2e294,0xfb1244d1661e183d1848d2238d94f112,0xb0020d0091b0011085d1947d01b1b000,0xd171f111d6d111bdd00b2f1d5d10a2f1,0x1dd2f113dd11a942f30c2f3a921d3130,0x18858f0dddfb11b5f31108e2f7b0cdd2,0x1011934d07995d0e2d1045d11b011e6d,0x9b163d1068d068f1d5f10200911d2f01,0x8edd60dab12f1b004be2de2d21f5105f,0x60d03f10201b028d0e2d0ede2d1b0190,0xb166692920dd974d088e5d02ede2d1ed,0xd193ed6979c7d08920d00997d4669b19,0x20d6985ed69806d2091b019b1eb269a5,0x87d5a0f496bd39f6d20de4dd97ed6969,0x92ad3d0e20d9cd0924d13f23d14181cd,0xd28d9ed01ab9b9b18d20d4dd198ed6b7,0x1291fad398888d20d88e5feb220d0920,0x102a2190222a2235f56630f29f5f278f,0x9c8d22b8d028ced206d23f09002bed20,0xacdaa0c02669b19b13cd566692900f3,0x9aa0c019b169eb26919ded697908df1f,0xd9119110116926d69d8d6983bced2690,0x902ffba91ddcb190d1e15161fed291e1,0xb9be5f895ed8903f3e165f11a928ffba,0x1900e19019198888e8d891136d791912,0x1fab67d79b0f1a9b57d220bd8909096e,0x216d096ed095bd5f36bd5d224b6dd09a,0x11911883fd246d092fd336d791919eed,0x3b1f1118bd9b1e117d4e1f8d22e11911,0x3111911b0aed6b1b0a952f31b00a942d,0xe20d098d90920d898809d084d42d2fd,0xbbd489c0f499b4bd39890920d0920d09,0xb3b38d7a0955f8909d7d89a7d09095cd,0x84d7a46d09e8d893b093bb8d5b68f7a6,0xd1b2eb2092221191922292296168882b,0x22062f202281d226cd77d66692929227,0x22849d2926692b19d020fdeb2eb2002,0xcdab35d9aeb33d3981d2eb269816f220,0x1de5d09a7dd081d2b5d22f281dab0227,0x11886b94d81d09d03fd253f9a19288d8,0xb05d4eb279d0901136f19196b79526f5,0x3bccd2ab3dc988cd31f5599d0f5980f1,0x3b7b98d31d86b68d99cb4b75fc972f2a,0xd8b3f99a3fc993f5889d995b2b3b3b4b,0x9c915f59bb7ba3d99fb73d499885fd31,0xb58d997bc5d99c95bc3dc931d31d43dc,0x31d76d9956dc91fd9919d3f7ed31d8b2,0x24900a9d10018320083130d14b829d,0xd70c020130d200b9dd70c1e0296d0620,0x1a9d0101b0118d9d1e1191856f00c9d,0x296299e19019197fd066f0113050004,0x9692929690e29690bd9290002929009,0x19876f29293909292900191969292939,0x6529585d9505596d0200905159e19e1f,0x99cd0955e3f240955e9d019191e56909,0x19440909509398d9d90901b9ddb3b090,0x1e01100880ad0909f9d09eb20e093b09,0x9de70c1e0e9d4e08a01b3001b3101001,0x8d94e098c6d00afde70c0090d319100f,0x90940e093909e93bc9de9ca1e09a7d3e,0x3e2882adca0909afde909093b5b8bca0,0xadf70c22e3f2221b21e01e203e22926,0x5a6f396f0119381b2adf70c220022192,0x6fc9473b56fc9c9b3dc9eb24ad091919,0xbbfdc9c6dc97b7b6d080c0ec955c9597,0xdc9c97b7c6f080c5c9b6fc9704fc9c90,0xb759c98fd0ec94c96fd777080c1ec943,0x9443ad786f080cc9c91ad7c92b19c97,0x2e19409409448a8f21998f19409424d9,0xd1e4bd90e19447ad2191940985ad4442,0xd118ad111661e120d1d911998f1e1920,0xd091e1191914f220d0920d09b8f3e120,0xd981e2149a8f19aad82221b288dfd220,0x494822efd19619d6f82662029249d949,0xd30d2d8f30d4971d82a9e6f82249bad2,0x71d494971d4934fa9021a971d71d82cf,0xcada930d24964f30d254f30d6244f30d,0x141e8f44d94441948807f4930d271d49,0x94a94a9851b04a9a9014f8f494219194,0x934f0b8f60d119819f84403d60d409fa,0xc60d821901986f1c8960d51b003dd94a,0x291290092e4bd95e198839f60d03d8f1,0x1c0e293909392929390bd92900029290,0xe198ef1c1e293909001919df1c2929cf,0x5540985d95554befd205154092e4bd94,0x1b255202c2554098002c191955652958,0x56df1c29249d924988214f19302c8242,0x19849602c2249502c22219619402c822,0xaa95ad8a30ea94822a9191910a90a9d9,0x9002c1b08f1ca95bbada9a90a901a918,0x9902cda1a90a9a98aa9a98a4fa98aa9a,0xa90bb1e8aa96ad90da9bb0e8aa9a02ca,0xa8a90da9d9a9502cda90da9102c90dcb,0xb27ad21b3e229265e288b02cda90da98,0x22d9222202c272d394b09f22dfd272d1,0x844d94a919194898e02c2272d392ba4f,0x1c4449f474fc99adc92e48219195012c,0xc9e02cc94c02cc9602c4c94c955459ef,0x9c94e1d4c9c943b54212cc9444112c44,0x9ff1cc9e1d47be6f3ac9c924fc9e1d4c,0xd0f02c3ac9c9e1d43b802cc98bd9459c,0xc000292900083eb22923919260602055,0x412c391b029005066002b2900d900312,0x909898712c029612c391e0512c21b029,0xc029001390090989090bd90963909390,0xb12c39539d9392b29390939292908912,0x298e12c39290e3909d12c0c12c093929,0x55029290055292922202390bd9290291,0x95529293939002229295292955392929,0xc29390939391e0196229200e29392902,0x921b2b7d8122c293902296022c619022,0x22c088622c0290391926522c28322c22,0xd2929b12cc22cd9398a22c3939290019,0x32c29f22c39e22c0d22c2670d2b2970,0x9090798322c258909326796295298888,0x32c289319792532c8932e19796679298,0x966621b200622c0029912c0029001296,0x2c3900832c2029666732c391e62e0831,0x5a12c0312c001c32c3011298a32c6693,0x32c1e0663298d32c30903019798722c0,0x939392939d9291b02969f0142c03308f,0x639090f32c666009098919660e09c7d8,0x12c398542c663909442c079f09392966,0x12c742c392939298a22c39539d9d9394,0x2c3909393903732cdb19eb390939d3db,0x91b0298c42c39398a42c396942c62984,0x3919662532c21b22bacd022c5290b492,0x2c0f42c2e42c29666842c396660042c0,0x2b1e0bd90e29129629296688152c3905,0x29000292900222922929222022929529,0x2c2929393900222b29e42c29290e3929,0x12c20909512c222191965e1961919845,0x42c0979f209b93832c22b909d22c222c,0x889f22752c09652c3221919f42c22a,0xc0090d3090d090d3e22c000d12cae010,0xc780c652c300190052c00b42c780c442,0x90939390939098d90939398b52c00a52,0x89390e09d7d89f22c0e39612c0e39093,0x939393b09152c3939e96b932c393909,0x29661966619668d52c3939a52ce9752c,0xe02e202032c0e29390e2901e29662966,0xc5292988f52c39390022292919639391,0x2c4712c93d629298362c090319795262,0x76ba32cc9632c59c9ccd8eb122c557e1,0x62c70b0b1b2b88252c0b7c42cb2d542c,0xa3d759a62c7962cb2d7862cc9762c585,0xd59c959c9b2dc95bc3df12caa47812c7,0x2cc9552c719b62c642c0b7b32c0b77b2,0xd910e1968e19062c59e52cb2dc52c795,0xc62c09669b1112e69b1119b1113e69b1,0x10e1962e198e62c66d62c091e1191966,0x72c09172c1191966072c09669b16669b,0x9b16669298572ca9090319a98372c662,0xa9a96956946941b0019b1696919199b1,0x62c49a0d3b09390909872c6969772ccb,0x94409095680e8d98d9090a909072c09c,0x666909ae198a72c094909972c093b091,0x409c72c6919194e65585d95665505156,0x90d1b0169d72c1b0001b01b01b01e566,0xcc80c69698a698a691b0a990d090d0a9,0xb0e72c9b90da91906969c72c691b0972,0x9390909393e8d909182c6e098f72c0e1,0x9493980d772c0909272c09d62c09494,0x98282c09094939e72c80d09093b0e094,0x2b19195682c59582c629482c090a919c,0x5945945a872c59372c59e62c59c9c959,0xc959591bf72cc90e59550e59a72cd80c,0x91ec9559982c0e59882cd80c5a782cc9,0x5942e59472c59f62c1e595ad80c59c95,0x51e59382cd80c082c5ac92b190e59e1d,0xc0d24095353419e3d379fcd31b69581e,0xd41900cd0fbd000ecd05a82c43335519,0x851e01956029000d900552e060d50060,0x4094090989d82c500c82c41e0b82c305,0x98588f82c0414e82c4090950989d9094,0x4440988292c0985d9419564294855440,0xd3c0d521979794e7d55585695858592c,0x2c24094e5c0dc0d48792c551954094c0,0x2c551919550e195540919b92c1955899,0x585e82c44d90414191955e92c24098c9,0x99f094409198f92c7944832fcb1b0008,0x901eb83115486a2c48b9f485c0d24488,0x839a2c58a2c09222f7d32192629f82c3,0xc0d566c0d0293092c3901f9f2e9f3283,0x992c219ca2cc0d7930d3a8f85d66c0d5,0xda2cc0d5c0deac0d4c0d09c0db1d837b,0xd2b2c3192c1b0b303131b2cc0dc0d888,0x9f3a92c0e30d3b2c3cfd30d3342f36c0,0xb2c3c0deaf9b1dc0d5b2cb1d4b2c30b9,0x5bb2ceaab2cc0d9b2cb1d8b2c37b2c36,0x2c19e3dcb2c79560d489b12f69585051,0x4d9040c2c5fb2c48db2c5c0d2409554b,0xc0d3c0d409197984a5d6685395639294,0x8d6529585054c0dc0d481c2c4854209,0xd483c2c5554094c0d3c0d197952532c4,0xf7919556529555d9555150af55c0d5c0,0x92e548557bda2c3485c955c979444338,0x2e19ac2c19195588c2c447c2c31af791,0x292c890909b82c367d79ac2c2e19bc2c,0x91c2c09db2c37bea2c2b9f091a792c22,0xc2c2dc2c09cc2c31af7919193c2c20a0,0x3530d2c8330919193cb131550fc2c0ae,0xc9f3c92c35ad352f331b0392c3003113,0x2d4d2c331303881d2c33eb2c37bb4f33,0x90d369892c03492c6a8a33fa385d2c38,0x34c2cfa6a82d2c2c82dd92c0e90d36ad,0x90944ad2cfa887d2c82dcc2c37c2c319,0x55f89494394c82c4440940940940948d,0xbdc2c09443b091e47b4be9f40e098909,0x39077d2520983192292296564482b4b2,0xcc0d2c0d2c0d3e262f66c0d29292592c,0xc0ded2c2c0d222926c0d0b1b8d2c28c2,0x5d22f692cba3910d0a82c35d10d2c0d2,0x2ba10dfb2c10dd9fbae92c227ad2ba2b,0xfd2c10dcd2cba5b2bec2c29c2c10d19]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := decSt W_tab 356 [0x1a047a7c0c06,0x90b3aab96a101c,0x90b3b99962021c,0x680e2f24691c,0x90b3aa9926ba6c,0x7b59d91f30b01c,0xfacbd61bbc8,0x90b4135a471a1c,0x65a7a63e39801c,0xcae73e5810601c,0xfae7e79fcdc,0x90b3aa9926a6f8,0x680e2462a2e8,0x680e246491fa,0x680e19a2c8fb,0x90b3aa9926a6f6,0x681594608af6,0x15cc6439316705,0xfacbd616705,0xfacdda4d02d,0xb4590d02d,0xfbbd320541c,0xfbbbdb3f578,0xb5069cc78,0x15cc6439317a6c,0xfacdda4e65c,0x48da14d47cdc,0xfae43502b5c,0x15cc64da8a3c1c,0xfad5eba3c1c,0x166e1f97e441c,0x15cc64393166f7,0xfacdda4d01f,0xfacdda4d2e8,0xfacbd61671f,0xfcaa8586efb,0x15cc64393166f6,0x1a31583a36f6,0xfad9483291c,0xfacbd634c48,0x1ba17788c841c,0xfbbb2dd1e68,0x654f44d7387a68,0xfacbd619a6b,0xfacbd6167cd,0xfacbdacd268,0xfacc05d44aa,0xf9dcae1c0ab,0x15cc375bbab8a6,0x1a047ac388a6,0xfacbd6166ff,0xb4590d027,0x15e113adfe026c,0x654f53d773a21c,0xfbc3951499c,0x107a7783951c,0x15e113adfdeef7,0xfbbbd9cc21f,0xfbbbd9cc4e8,0xfbbbd9eb3fa,0x15e113adfdeef6,0x2ee0cd06bef6,0xfbbb2dceaff,0xb50529927,0xfbbb2dcfe6c,0x58742751bd1c,0xb50b5394c,0x48da1f7f111c,0xfbc51854ddc,0xfbbb2dceaf7,0xb5052991f,0xfbbb2dceaf8,0xb50529be8,0xb50548afa,0xb3ad0f90b,0xfbbb2dceaf6,0x21ab0a3ef6,0x15cc38b909652c,0xfacf5dad9ac,0xfacf5d8d45c,0xb45b96c6c,0x16e51adb0a8a6c,0x1076af64f06c,0xbd6c8e99c,0x7b0177b82f8a6c,0x587b8c8df26c,0x58741c900a5c,0x165de3ec93626c,0xca8edcf10f3a6c,0x15cc375b8e3e37,0xfacbd617a6f,0xfacbd61676b,0xfacbd8057f8,0xfacc030ca3a,0x15cc375b8e3e3b,0xf9dcab5463b,0x1a047a970e36,0x7b0177b82f7709,0xfacbd616709,0x58741c8ff431,0xb4590d031,0x65980c3666d41c,0xfaf0fb2165c,0x7b0177b82f76f7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelNA s14_T 8 s14_d_8_1 := levelStepA_fast (nl := 1572) (nx := s14_x_7) (decHints s14_P 4351 [0x972f54d595558555d82c6e5195551955,0xfc2cc955195448b4bf9f44c9632c444c,0x2c09094091980e2c0e090bdd2c445b2b,0xe2c570d28d98d96e2c095e2c0914882e,0x988be2c09ae2c09090193b099e2c0987,0x970d221223e2c992c219ee2c70d2220,0x2c270d70d5626022970d223970d0970d,0x30d230d20b22f2c70d280f2c219196fe,0x1a94f2ca90b2e2ca9a92c30d30d23f2c,0x7f2c30d24930d6f2cf3d70d5f2cf3d02,0x70daf2cf3d9f2ca930d2628f2c30d70d,0x94ff2c70d55ef2c81e519530d288bf2c,0xd60da954af4a95a91b0003c44015a9a,0x45af0403c60d15a94f2c198203c60d56,0xd190196af45d60d70d21b07e2c0960d,0x3c1d9119b92c9e19b03c60d888703c6,0x9d03c09403c3e15e2c116af111661e1c,0x90988113c2013c091e11919f03c27af0,0x39092928d90e09d03c70da970d4093b0,0x9513c70d2098af091919639093970d56,0x509097e2c4097bdbeb6e2c19440950e0,0x93b094bd9d90970d20939613c8d98d9,0x3c70d19913c70d25224094813c099af,0x6a13c2295270d09239613c270d0b2db0,0xae1970d2e13c28c13c219619b13c70d2,0x9392929390bd9290002929029129009,0xe293909001919a13c2929b13c2962939,0x191910a90a950b22a9a90919a98f13c1,0x1703ca97b0f2ca9a9ae2ca9c92c3a9a9,0xaa9090c0ea988aafa91b0a98a0a901a9,0x90da990da990d1a90a9a9523ca9423cd,0xcda90da98a90d9af090c8afdad92c90d,0x8723cda27fdb90da919a9cba9090dc13,0x3c09803c47b3af1b43e8d98e0990da98,0xca3baaf09093b0e093909d13c4090901,0xc190ce92c3e229267e20909b23c4a23c,0x2192221b2813c190c22113c26b4afce2,0x95a919195c92280ba23c190c3b223c2,0x13c54485c96bc4f5cf2c5550afc95525,0x953b585e23c550ec9c23c4823cc9598e,0x313cc99b2f2c3a2af40ec940ec9f23cc,0x3cc92b19559c9023c0ec944513c4c9c9,0xd9d93d920d189c9c9d23c3ab23c44b32,0xf92c1e0090e20d3020d089033c40020d,0x20d08533c0433c0088133c000900e2c,0x33c57966929020d89d98d901979733c0,0xa2c1b69090020d0920d0900920d7988,0xb0b33c20d09690903a33c000091e2c09,0xd088f33c020d09e33c0d33c09c33c1b1,0x543c0443c1e020d008243c000e20d020,0xd008843c1e0743c2e0643c20d20d000,0xd8c43c1b020d20d020d8a43c1e020d2,0x8153c1b0053c20d20d1b008e43c0002,0x71d71d49003dd188453c020d20d353c,0x92e0753c149112e2c99f2e0e43c0a33c,0xe071d49018caf1e0953c06000baf71d4,0x2a2c0f53c0e53c01b3e04949398c53c1,0xd90002900063c493900d901b0003e2c,0x71d498363c3e049398163c0401b3e0d9,0x9071d494e2ca9f08563c0443c133c71d,0x1d498a63c0963c0863c071d0763c71d4,0xaf41d90f43c0340109188d63c0c63c07,0x1400411173c0500401753c01e11b011f,0x273c6949b144d91441b00543c233c2e4,0x73c0573c044418373c1b0404004441b0,0x6e2c4a0d4a4a8b9b6b333c4a2b4dd446,0x973c4a4a4144a445b6bbaf4a4a8773c4,0xa80bf4b44b44ab73c4faf44a5a73c44a,0xe293e2283c4183c43bf4af73c4a2bf4,0x900290290bd90bd9296290002229292b,0x92929690e29973c3939692929690bd92,0x3c0433c094482f8383c1e29393900226,0xa73c44faf44d904863c00d944140074,0x1508551b0195554405dd400440583c5e,0x29558551b0b73c585d95055953c00d95,0x28d055983c05544883c08683c695565,0x43e0190b83c0a83c07e2c40003d03d4,0x100e83c40003d4008c83c60290004400,0x93c09690900093b0919f83c098d90009,0x93b09195b633c090952d0e094b6dd090,0x3b4b683c5b27b7b7b5bcaf0e09b9f09b,0x793c3b09693c0909593cb90988293c09,0x3cb9b90952d09993cbb00d09893cb919,0x1ab92b91bf52d0952d09b91b4b7b5bb5,0x952d09a93cb9d9bbbbb9d83cb90b583c,0x1000100d90011d9010088c93cb9b93cb,0xbf8a8a00ae2cc9f1e0353c0e33c00e8a,0x8f93c1e08a8a7b193cd911e0883c2e02,0xc41c01a3c05060290100d90019191e0,0x573c0c63c2e08a00be2c6a2c000e8a,0x2a3c008a8a007b293cd9000f73c8a8a0,0x53c0f33c072d72d3907dd00029066e08,0x83c03bf72d390673c03900ce2cd9f204,0x4109884a3c0072d39007b393cd90009,0x99b8b043c475f1b050587a3c44d9d940,0x54590b183c44474449b5bc53c442af4c,0x44aa3c43b0b2a3c40bd93c5a4e83c475,0xb733ce1de1d477bc5d47548ba3c4e1d4,0x3c7e1d49b5bdaf774e1d47b7c979b8b8,0xa3c73a3c7e1d40a3c78b493cd940b748,0x6101128a2c22919239eb2391b285f15,0xd9692929da3c393969292901691b01d9,0xc692969bb39399b1ea3c269296969569,0xe11b3c3911d915529292211191118fa3,0xb295f155292939391e12229295529294,0x610111b01011922b3ceb29a2c22921,0x266929296929296969d9693b3c396929,0x19b111696986b3c69295b3c399b14b3c,0xb3c39666110119b1119b111836662391,0x9add09398bb3c66ab3c391e19b3c2668,0x4a69db3c9b13913b3c5da3c3939d9833,0xc3c3939fb3c39eb3c6290e3901398b3c,0x329b3c2b934b3c222ea3c2099e219280,0x23c3c690c2c3c3226222eb3c690c22b9,0x222e15137f291e1d916111912184c3c2,0x911226129293939292911292e1222929,0x1b39b2e162e161110187c3c2929393,0x2c3c36100fb3cfa0c009b1119b1111b3,0xd7a096e39d92e398ac3c009c3cfa0c11,0x97a39ab3c395b3c0e39cae9f3939ca38,0x68cc3c39399c3c7a39393c3c9b60e39e,0xe29690e295e20e291e629666ec3c291e,0xc838fc3c3939002929226639391e0690,0xaf9f48dc993d6292d3c39015695111d3,0xb70c3caa799592b86b3c5a5599fa3c43,0x7faa74b55a4d3c83a2b1b0b1b1b4c3c0,0xc5a4990b73aaa758d99c95aa3d990b74,0x3c995c3cab66d3c0b759cb3c0b7990b3,0x89d9490019790d3c59dc3caabc3c998c,0xad249490247d7988d3c5791e61967d3c,0x49666031e6e53c049ee2c2ca2c792e6a,0xc66ed3c49dd3c0cd3c2bd3c79666ad3c,0x1e6f53c04982e3c6661e3c49047d8fd3,0xe3c498e3c086e3c6665e3c4966604e3c,0x61e18ce3c1104e3c031b00218ae3c669,0x3c00fe3c11ee3c051b004041b0011106,0xc494a21f3c095e3c49ad3c49732c490f,0x490b49d949d94971d494901398b3c063,0xe4982f3c6496444949564960f929491b,0xe01290002ea66630d202921b2084f3c0,0x98f3c39007f3c26668391e66f3c00291,0x6640495519555664490a2f9f3cea6602,0x9cf3c08af3c7e65585d9566605505156,0x3c2662192196620292df3c2011e56644,0x9219cd3c5b230d22832c22240d2d5def,0x1aaf3c5b21a091a095b222163c2ea2c1,0x91a1925b230d2204c2b924bf5b28ff3c,0x2b9ee3c29b3c2263cb940d304c21a1a1,0x1a7f3c22f3c40d1a1a52d1a090e1a40d,0x4c0e5b2504c40d404c0b621a1abf3c0e,0xbad01d102900115bf2900804c1010860,0x8a01b0000f2cb4f008e3c0dd3c01b000,0x3bff3c6100cf3c01b0003f3c01d008a0,0x490b49390b49490b498b04c1e06bf01d,0xd3c0e49932c39e9b2f0b49d939d04c1e,0xe9fe3c39ab3c393af0b2c09499e3c49e,0x9396bfe93b004c60b494940e498f3c39,0x59314c66590298114c3901288e04c0e4,0xf2c1b2c59ae3c59fd3c59a32c665414c,0xf3c51d5945944bf970f3c59bb3c363c2,0xc59591b3b604c0e59551e599f3cea594,0xdd559a14c0e59914c59814c51d788514,0x5959be3c590e3c0e59b32c59e6f51d7b,0x9e1d5940e5951d5959cb3c59463c751d,0x94900131e59f04c51dc04c74b4bf60e5,0x6d8f30d494900c2f387bf2b2c38b14c4,0xf14c491e603563c0493f2c30d3b2c366,0xf8424c66324c49224c0124c3024c3666,0xa24c491e60924c663c04988624c490c2,0x30d1118f24c66e24c49d24c08b24c666,0x1753c118134c1e11b30924c31b3a9d11,0x634cf91e1534c30eaf9ea0434cf98bf1,0x2c4b2c00034f790c0d2f1834cea734c0,0x34c790c0008bf1100100a34c0934c04f,0x8f34c00e34c790c018c34c65e0490b,0x90434c71d0495f2c5b2c66671d490cdd,0xe2f8444c6671d49344c08144c66671d4,0x8644cf96f2c1b499bf14c71d71d49b9d,0x844c8f9b34cf9763c71dbaf71d4930d,0x888a44c649944c1b49f971d0e4971d49,0xa64f490a5f054cf9cbff9e44c4971d49,0x1ea963c0497f2cea66630d154c2b2ce,0xc08354c6661b491e6254c1b494900ea0,0x4c3820312854cea66754cea654c49554,0xd240d330d2b5f3a54c330d26330d295,0xdc34c3ebcaf330d27b2c330d2124c33,0x1ac54c40db54c31a7ba44c40d1a144c4,0x30d1a264c30d164c30d064c30d88d54c,0x4c40d1aabf40d6b534cebb53c40d364c,0x110188764c1afbf40d8dbf630d1a7bb4,0x11101111b30001b302e10137f01e101,0x7f10108d4f00ffd01ddbf300bbf01d1e,0x9f2c8b2c09b224ccad01d105bfe64c06,0x64c01d8bb54c6106bd44c01d0344c01d,0x71d49374c494971d71d4971d88074c0f,0x4c6b634caf2c9b2c499b324cc9dddd49,0xec3c2e688474c493b2b8bc54c6494965,0x734cd63c049bf2cab2c07f49058f2e6,0xea8881b474c49074c08bd54c66e44c49,0x56fc5f65988c74cea49f90ea1b74c30d,0xafc53cf98cf2cbb2cea599b424c74ff9,0x4ceacbff951dea59444cf985b834ceae,0x886b774c59574cf94b1b8be54c595985,0xd599b524c84f51d6fdf2f598384c51d8,0xb1b8bf54c6584c59544c51df63cdaf51,0x8784c11684c41151e1874c59674c51d4,0x11684c1115984c43113551b048511411,0xc84c31e54852e14118a84c1e1551b344,0xcd32c19444e8f444d9d1558d84c441e1,0x84c1e41134cce3c1d9411faf41185572,0x4c1e4294c18094c85d9855642944855f,0x1faf1ef2c5672ce32c594c4a6d185839,0xb94c188894c585794c4694c1234cde3c,0x11a84c411fb3fb3784c1f94c588c94c4,0xc111569694110a4c1e569469852e19b1,0xe569852e1411b84c41e155fb34411884,0x2c566f8f499b1552a4c69441e11a4c31,0x95a4c183a4c6685669b1666273c9b1ff,0xc41108a4c03a950160d17a4c5666a4c4,0x4119a4c000504858bf011011b011694,0xe0ba4c41e1aa4c33e08e12e0a941e105,0x5408551b055155108ca4c551b0485511,0x3f32c0941b4c0550b4c048518ea4c005,0xb0016969669b19b1666929f84c44d9fb,0xfb3003c042c254696946943cf6954041,0x53b4c55698540150696966529894c855,0x379351b034014b4c3791911969569469,0x6b327b094c3091b31b31b3331931967d,0x338b4c3193885b4c33ea4c33373c3a4c,0xc1a80a4c837b3bc84c0a09331b31b31b,0xa3cf0a3b89a4c534cee3c31b173c34a4,0x1eb4c0a885cf0a4cf39b4c3133b4c0e0,0x4411511610c4c291e1d9d92e1191fb4c,0x1c4c44119b4c3111e54853e1411551b3,0x1e17b294c1e11b31b01b390d00fe1558,0x4c077f6a114cf3111b06afa1b05a4c9b,0x72c142c66f7a097e4d94d92e48cffa4c,0x1e4ba4c4634cfe3c7a6a4c4944394447,0x1290296160694481b77fcb444b5b4c1,0x6669292908b4bd84c391b0277d0501b,0xc4c29061b0690b6c4c03bcb4c1b01b3e,0x9fba09a2984c35dbb01b069bc4c0089,0xb4c00673c09a8b4be84cba399a4af10d,0xd7c4cba4c4c07cf9a5b6b4c10ba10d0,0xf94c81e5872c69f447fd99c9de5cc4c1,0x5b7b4c1544834c0f3c3b4447a4c591e5,0xd500dc4c409bd1edd2b8c4c448cf4b55,0xa4c2e0203ccb2c0019f92d0fdd0edd45,0xd94b00194b01d4c00d4c08ec4c00089c,0xd4b0034d796afebd19796692902d4c89,0x34c0003303c60de3d1b691b0029f8992,0x6d4c05d4c794d4c1b1b03d4ccb1b0039,0xccb2c00bd4c92d0fdd0888d4c07d4c89,0x8ed4c5e092d0dd4c92d00da4c4e0cd4,0xd1b03e4c92d034d0081e4c000e4c92d0,0xb04e4c92d1b008a4ca34c00092d08fe3,0x5af40ed889e4c08e4c92d7e4c085e4c1,0x4d9544044154b34c4a60d4095b8b3d4c,0xe4c4ee4c48ce4c040d9d941b049394d9,0x2929029629002229292b0e292e24f,0x269292969296293939692929690bd929,0xc51b02f4c40060d180f4c1e293939002,0x960d57f60d5bd5f60d00791960d193f4,0xc3c34c1960d194bfc4c7960ddb2c60db,0x88884f4c5b2c83c09ea4]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := decSt W_tab 356 [0x58741c8ff41f,0x58741c8ff6e8,0x58741c91e5fa,0x587411d01cfb,0x7b0177b82f76f6,0x587b8c8ddef6,0xfacbd61672f,0xfacbd61675d,0xfacbd624dcc,0x1015fa36619c,0x11c39020ed1c,0x165de3ec934ef7,0x10157e81da1f,0x10157e81dce8,0x165de3ec934ef6,0xabb10b9c1ef6,0xfacbd61672e,0x2e92f02408eb81c,0xfacbd624f30,0x1f34b6c4af2981c,0xcac80a486b081c,0xfb072acff5c,0x4eaa8610cbe281c,0x654f44d73846f7,0x48da14bd481f,0x654f44d73846f8,0x48da14bd4ae8,0x654f44d73846fb,0x48da09fd70fb,0x48e184bb32f6,0xfacbd616714,0x11100e56bd1c,0x11535f028f1c,0x91a95f9e479c,0xfad43d5c59f,0xfad43d5c868,0xfad43d7b77a,0xfacbd616805,0x1058c46dd4fb,0x1abf744f9cf6,0xfacbd616732,0xfacbd61fd24,0xca8edcf10f26f7,0x91a8e3e9c01f,0x91a8e3e9c2e8,0x91a8e3ebb1fa,0xca8edcf10f26f6,0x91b053e7aaf6,0xfacbdbc481c,0xfad161e2f5c,0xdfab0b071c1c,0x15cc375b732f84,0xfacbd654944,0xfacc015bb86,0xf9dca9a3787,0x15cc375b732f82,0x1a047a7bff82,0xfacbdbc481f,0xfad161e2f5f,0x1140ac282a1f,0xdfab0b071c1f,0xfacbd616b24,0xb4590d714,0xb4592c626,0xfacbd616b27,0xb3ad0fd27,0xfacbd616b22,0x12b58ebf22,0xfacbd616728,0xfad4e978e9c,0xf9dca9a38f3,0xfacbd616703,0xb3ad0f903,0xfacbd61673f,0x12879da33941c,0xfacc015bcea,0xf9dca9a38eb,0x15cc375b7330e6,0x1a047a7c00e6,0xfacbd654ad8,0xfacbe0b9478,0xfad4e979168,0xfacbd654ab3,0xb3ad4dcb3,0x114469870de8,0xfacbd654aef,0x12879da3396e8,0xfacbd6166f8,0xb4596a5aa,0xfacbd654aab,0xb3ad4dcab,0xfacbd654aa6,0x12b5929ea6,0xfacc015bfb3,0xb3d8551b3,0xfacc015bfae,0x12b84313ae,0xfacbd9789ec,0xfadbcd9dadc,0x32621846adc1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelNA s14_T 8 s14_d_8_2 := levelStepA_fast (nl := 1572) (nx := s14_x_7) (decHints s14_P 4347 [0x60dbf4c60d00d60daf4c60d9f4cb960d,0x3b89a4cd34c0eb957fdf4cb919cf4c19,0xab92b9bbb9d83cb90957fce4c57fbbb9,0x305cb988005cb9ff4c57fef4c8b060d1,0x3ceb2c008f1ca90c500115010010100,0x4c015e08a0de4ca90c1e07e4c06d4c07,0x3d403d403d008505c00405ca90c8b4f,0xd4c803c480de9e95b68fd9403d03d444,0x39e9bb44ba4c4e34ce9e909e96b7b5b0,0xce9805c4705ce9405ce98b5f4c04497b,0xc0903cfb2c39fb90c0e5d029067e0905,0xc1e0390ee4cb90c0b4c1e0209e4c08d4,0x5855515c05c0081b705cb90c008b6f4,0x54481e5f34cc97b6b9d4cc4f5f5d1155,0x7585519cf581ba05c42b105c590f4c5a,0xc977b6b7b1d4c7b749f477b68d189cf5,0xb7f4c050b71f4c7e83c7445a49bf7774,0x50019191e0115c7b05c7805c4605c79,0xc2c0059fc90c074d010060290215c0d9,0x9b8f4c1e0fe4cc90c0001b4c4e0b03c0,0x3939d90909b1392bd05c00905cc90c00,0x979666390e093ed79315c39539d96196,0x69415c093939663909666fb366669090,0x1b3663939111191118615c663909515c,0x39666111e69b119b111d9d91e69b1d91,0x2921b206d8915c6639391e1815c36639,0x26660e39d929046661b02901b2466239,0x663939694ed446639293939c15c0b15c,0x3955395d9566550515666bb395519555,0x90091e5663939f15c698d15c666d9666,0xf21e096ed025c0966093b0919660988d,0x9096b31a091c2c3b0919415c1a090979,0xb20ebb00d09225c5b209125c1ad15c20,0xa1a815c0e5b252d09325c091a1a3b095,0x1ae15c1a1ab15c252d09209bb00d3cf1,0x1b08525c0e5b252d09425c00dd9091a,0x9515c6969442c08a8a1b011b0001b01b,0x9f15c6969c15c08a8a08a08af2c2c696,0x25c0988725c0e1b08a8a1b125cd90696,0x13c459615c542c66539394664294d90a,0x40b525c59459554594e45a459915c595,0xa7ed54d25c594459444c25c4b25c5959,0xc1e59e1d45959715c5959642c59e1d45,0x59e1d4bcf5a2b225cd94e1d445959a15,0xe098ed79d941946429444d90904141e,0x9440944644c1f3c3773c409409409794,0x4409409448035c409f25c3e25c092e40,0x35c090939435c21e098235c4744c873c,0xc411d91441b34411191110944635c095,0x41e1735c35e42e14111d9111661e1b73,0x4e4844c4a09886b235c449ed448835c4,0x13c842c49045c44f35c48d35c49391b0,0x49d953940e49245c0449a0d09145c246,0x449498345c6649d949d96442950b49d9,0x2929029129002229292b0e292e2494,0x224290bd9296290e392929390bd9290,0x449a0d09fb435c4942c49441e2939390,0x94449498745c44394493940e49645c69,0x93b0919b45c54909a45c098d9945c094,0xa092b0a09a42c0952d0e0916d8c45c0,0x45c5b20e09c83c3a44c0bf3b0919e25c,0xc09455c09355c0909255c0988f45c09e,0xb44c2f3ceb3c1bf52d098655c3b09555,0x2d090952d52d09d83c4b735c0ace4c0a,0x5c52d098855cd9091a745c20a345c0a5,0x39f55c8ad9d98a098d55c0ac55c0a8a5,0xa1b38af9daed1265c1040165c549065c,0x6a1de4c6ad44c3f3cbbffb3c2bf8a4a8,0xe8a8888365c8a855c1b00e8a0e35c01,0x972cb42c0e8a1c65c06ab65c6a88865c,0x45c06a445c6a3e8a90d4bf25c6a9af6a,0x75c6af65c6a8dcf8a8a9be45cd98a698,0x2939296496395175c3939d90b4909490,0xe3972d39390835c49394a2035c493939,0x90b498275c39dcfa55c6496293929491,0xad88d29396490b49575c3939475c0b4,0xa3bf72d1b23b135cba813cba72d72d39,0xbabf45cd93972d393904b935cbaee4cb,0x85855d985854775cba675cba72d399b6,0xc183c44c9444a72cc42c444b6d98dd94,0x6babccfd95593e4e83c444cbf4f3c0c3,0x642985440414194875c4442b275c449b,0x1c3c283c1e4b72cd42c4449fda8dd944,0x42b375c449b6bab155cd99e4054c5f3c,0x2900025192a75c0975c022921b2bed04,0x1b029606029298500d901b0290550029,0xb223fd75c500029c75c3900b75c20065,0x1396f3c029001b25192391b2292391,0xc2d93965390bd9392929395539292905,0x1e52921b2ced850e39293939f75c0e75,0x9fcf0ecf26661e529666556952903966,0x3c22b75c222b90a3e2192e2665552943,0xb62ecf220a0ab15c22e75c2092b90a7f,0xda6a2e014e00df0a1e2385c0a285c0,0xfcf006afac15c00f75c000dafa0090d0,0xd2e39d94e392dffa1e01df6a285cda60,0x8f3c3939c75c0e39443939090e39cab8,0x29229441e391dfe9385c9b6394393944,0x2929005529291e264e0bd90e291292b,0x5529293939002262950e295539292955,0x29002220e291e22966629662966291e6,0xdf10d292939390022660e390e290000e,0xd75c555440b7c9555447c8d655565e53,0xdf5955442df70dfab651e85559f3c0b7,0x3c522c197966196885c89d94909b1793,0x3666db49913c279666302c282ded79b1,0xc49b85c69a85c2985c7966145c4966fb,0x9b1d911b366849111191118d85c66c85,0x5c366245c49669b111e69b119b1113e6,0xc566229395c2028195c66095c491e1f8,0x23c2c2f42c222e90c2eed66219219495,0x5c28595c221a0926b31a19219a85c5b2,0x90c1a1a192995c25b22895c200d21a79,0xae90c21a1af85c1a00d3b4c1a5b200de,0x90c87fdb62ecf221a1a091a345ce90c1,0x1b001b01b01b01a1a8c95c5b2b95ce,0xb85c69c13c4c2c69052c0502cf90c11b,0xfcf0069698a69445cf90c69f90c06969,0x490b49696987df1b06dff90c3b595c60,0x49152c3980dd8dd90b49490b49490e0b,0x49095c49bb44949390949c85c49d13c4,0x9499df449396df80d3b4df6394390b49,0x13c5252c292956652953953a5c52a5c4,0x1bc95c5554485459195c5a55959d85ce,0xd296a5c595529595855a5c54a5c59594,0x595a45959e85c5959352c59602c45a26,0xdf5a4b795c6559594459445959295c1e,0x92e02200093e1901e190191e599df48,0x91e0191902945c0900900506029200d9,0xbc2c0e3b8d90e3b090e198adf027a5c0,0x92f4c3954cdf3c2009109f83c090919,0xc31919395c2d45c09509609809a45c2e,0xac2c1e19ac2c4e1988ba5c2d90e09aa5,0x9025c090cb133f4c3a54cef3c2093c09,0xc31919679292495c2d45c79d909b45c0,0x931cb1191900af79880b5c2fa5c09ea5,0x3a900311334b5c3283309191933b5c7,0xc33193c31b31b31b390d332fd333a91b,0xd90d38b5c31303885b5c4f4c3b54cff3,0xa9fb30a9aa5c38a1b3ab5c39b5cda3e0,0xcc2c390da9652c390da9e0d3ea5c390d,0x5ce0d193595cdae45ce0d125cda90da9,0xe09490e097a5cae8d90e0988cb5cdabb,0xca0909dc2c0e09752c0e0946d09fa5c0,0xa4b5b5c3b094dfca5f4c5b4cc54c004c,0xd20b5c222ba5c2220be22926288fb5cc,0x6f4c6b4c393c61d22ec2c22261d2223f,0x1919c981bfb5c61d4b6b5c192f45c61d,0x27c5c096c5c31919c95c5c794c5c5795,0xc973f81b5cc955c959c9ca5c4adfc95b,0xf4c7b4ce54c0ec9fc2c0ac9c989fbb0a,0x8c5cc950ec90b1bdb5c795c3accf02d7,0xc99a5c0ec9cc5c3abc5c02d89c5cc9c9,0x52c0ec902d0ec956dc9590ec9da5cc94,0xc19c9225c3af54c4bf3a493c02dc9c99,0x22593cb9096e193c5c3a1c5c02d5b7b5,0xca91a7922893c7909099f4cb93064cb9,0xc5c3191900d2255cbb00d09df4c79dc5,0x693c09097e19880d5c2fc5c093b5c79e,0x9355c2e09af4c3164c204c2893c0e09,0xc21e093d5c31919895c2755c0e091a0e,0x5b2bb00d35b2225b2200d096e19884d5,0x97d5c319195b2225b22455c095b20909,0x364c304c2993c096e1989d5c1e28d5c0,0x909555c09325c09df4c79bd5c3bf4c3,0xdd5c09cd5c319191a7922995c2755c79,0xcb91e5c309b936d31935c5c7988ed5c2,0x9ec5c390d35e5c34e5ceb6b33e5c22e5,0x404cdbfb92c3c3a93cb9e0d331b31b3a,0xd13bbb9855ce0dbbb9ef4cb94cf3ebf,0x88888be5ce0dae5c90d887e5cb96e5ce,0xce0d425ce0dcd5c90d7d5c90d3d5c90d,0x98888bdfe0d8a90d191f5c87f285c955,0x98d5c09fc5c090952d0952d0952d090,0x9b95c385cff4c5cffbf504c3c3cdd5c,0x22092225b2221928883bab6e5cd9093b,0x5c61d5b222b9cb4c5b222b961d9e25b2,0xf5c25b2282bcdf61d3f5c0b625b222a5,0x6cfc93c61ded5c24d5c20d5c225b21ad,0x84b8f5c61dbb7e5c62192b55c61d005c,0x28306c0a2b0a206c0a8006c1af0a19c9,0xa8fd5cc9c99d5cc95d5cc91d5cc91a0a,0x25c0a8105ceb4c0a0cf604c4c3cd93c0,0xabb8e5c5c98c95c0df0ac55c0a02d0a5,0x2d5cc988806c02d88506cc91b0b9f5c0,0x2d1cf704c5c3ce93c02dad5cc96d5cc9,0x1b0baf5c02dbb9e5ce1d2b19b06cacf0,0xa94b0011d06c05060290c06c0d901900,0x5c7919000e55cfb1e010001001a94b00,0x191116c11b31118f06c00e06cfb013b,0x18a8a1b0011167f804c1e1d92e11b31b,0xc0d918a8a111e5c31b0115161216c291,0x302e101110111011e0616c1010088316,0x6c91d2e5c300f55c91d011101111b31b,0x1a16c0e29390bd929629292b0e298871,0x39690e29015bf2902911012220e291e2,0x2298b16c292939390122629690e2939,0x9010120d2c21b2f8d1d16c29392965bf,0x55588e16c39e64c13e5c2ec3c29065c3,0x511001001550044016529585d9505519,0x31b01b3111550044014e5c4b5c3e5005,0x11b011d91165cdad1b09e1191126c11b,0x1188426c0326cdad115e5c361226c129,0xe16c39716ce94b7ae06ce97e8ad90e8a,0x1d2c80de9afde984d7a326ccb49b497a,0x405ce977f7af64c6bfffde99c3c7aaaf,0x290606088726ce96e5c5b5c18a80de9,0x1d0009d0426c000316c00024e0a26c4e,0x365cd1d004c4c000d1d0223c2d2ca4fd,0x1b311500d05c82b726cd1d7e5c6b5c10,0x2b416c4c9f06c1b0e26c8a00fa11d26c,0x6a323c3d2cc6d66d8526c4b557592b1b,0x8505c78cffa99174cb04cd4fac3cf93c,0xf26c599115c71b826c8e5c7b7465ca1d,0x7c999016c77b7336ca1d236c7136c998,0xa1d1ad776d9959992b1b916c7516c3b4,0xcc04c2cf7bc3c990a3c7a1dfb7b7802c,0xc26c7926ca1d9e5c7b5c1edf7b7274,0x1836c000736c1090d11636c4e0536c0,0xb5c3011e0665c5a0c001b3001b3936c1,0xa9c8f34e190d118b36c00a36c5a0c8,0x11e36c111d36c01e18a8a11a94d2c31b,0x6c0f36cc8f1190d31911b0765cc8f1b0,0x11446c11b31346c2e18a111736c18804,0xb011646c111546c0118a8a1b001b31b0,0x6c00090d00088746c0118a8abe5c3111,0xd2c1b000da91d1001110100b46c000a4,0xdce5cdb291001b000865c91d1b000da5,0x36c0156c0056c0f46c08d46c00c46c91,0x26c0965c91d423c6d2c902c91d101018,0x1b31104e188256c91dde5c9b5c37f1a,0xc361110100a65c0b0c1101001b311010,0x56c00090d0008656c1100556c0b0cee5,0x3cfa00a02c6a956c11100346c1012e08,0xcfa00a56c6afe5cab5c511e06afa0052,0x11c56c11b31b01b3956c5e1936c1b56,0xf5c31e1d56c1011b0118a1b65cdad1b,0x37f291e1d91191011188f56c0e56cdad,0x111616c01e101111b3001b302e15161,0x6c5e8a266cedf008a8a1f5c3008a8a00,0x1df27f7d2ce72ca52c2b3b1b4bbb3ba3,0x1b01000888fdfbdfbb5cd90e8a6df,0xd1b000da8d2c1b000dad1d9e01b0001b,0x74c082bfdfd1d3f5cda601b000dcfd1,0xb02cd1df56c0746c0046c001b01b01b0,0xcd1d4f5ccb5c608a0e65cd1d723c9d2c,0x8e66cfa8a6a90dfa8c66c1fa0883b466,0x83bb56cfa1b4b3b846c6a4bb36c69fa0,0xa725c6a8823cad2cfaf72cb52cc02c6a,0xa5f5cdb5c5edf87df2dffaf65c6aa1df,0xa1d4bc36c88476ca1d8885b0b0b566c6,0xcbcfa1d082cc52cd02ca1d1b4b3b946c,0x90b0b666ca1d6f5ceb5ce1d266c8a776,0xca19d9e0b490e0b4939090b4939d90e3,0xb490e39e96c4c490e39cabd2c490e39,0xa76c0b490b4939398876cfdfe9cdf9b6,0x23ccd2c2ad94d3972d3972d3972d0b49,0x466c726c8f5cfb5c639d939705c7c4ca,0x449439444e76c4094d76c4d94448b76c,0xce04ccc3cb23c444282cd52cbfda4d7e,0x6c826c9f5c0c5c549df444805c444574,0xe1d4e1d4186c4086c4f76c441b876c56,0x4674cf04cdc3c382ce52c86f29d4e1d4,0x92221b976c666c926caf5c1c5ce1d4d9,0x90bd929001e6296002266296222b2922,0x29002266296393966296292952962962,0x2262962b292292e28286c66393929,0xbd9296175c393966296006662929129,0x61e28486c66d92939390022629629295,0x396296292912900666002b2922922629,0x686c6639390022291e6296290bd92939,0x29298]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_3 : List (List Nat) := decSt W_tab 356 [0x15cc375b733512,0x1a047a7c0512,0xf9dcc41b60b,0xf9e15e2d43b,0xb3b071bec,0x11010e1b61fb,0x3262179ab04fb,0xf9dca9a3d12,0x3c2c79112,0x15cc375b732e37,0xfacbd61670f,0x15cc375b732e38,0xfacbd616710,0xfacbdfc192c,0xfad23906a9c,0x15cc375b732e52,0xfacbd61672a,0x1a047a7bfe37,0x1a047b016aa6,0x1a047a7bfe38,0x1a05519bd136,0x1a9293dd10f6,0x1a047a7bfe52,0x3115b94a536f6,0xfacbd6166f6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_3 : LevelNA s14_T 8 s14_d_8_3 := levelStepA_fast (nl := 1572) (nx := s14_x_7) (decHints s14_P 1060 [0x5929298a86c390986c2886c292956659,0xf52c8686c595559486c4286c59c95966,0xd59275caa59ba78c4c59fc3c3add2c59,0x6c3ac86c50e59fb766cbf5c0e593df10,0x459386c0e59c92e59f86c59e86caa7d8,0xd3c0b7aa5959062c593aaa739d586c59,0xe6976caa866c7cf5cab60e59c4d0e590,0x2929096c0e29390e290292e2021e6292,0x296668196c39390029292219639391e0,0x2939291e01e2292922922229666293e6,0x496c3939292900226639392929396c0e,0x96c29390bc4c01b2ed2c2392922816f8,0x6ca76c3937f29a26c0df5c2475c39296,0x9290290002229292292e23e6292e6879,0x929393900226629294929575c3939002,0x290291e029292293e23e6292e68996c2,0x9298b96c393900226629293929393929,0xd39ba010d8f96c210d8d96c1b10d6592,0x6c5959996c591b496c59196c591a6c10,0xa3cba8c23cfd2c10de02cbaf3f69d8b9,0x2c5c559675cbac4d10d8a05ccc4c10d4,0xcc4d88882a6c59b76cba966cb26cef5c,0xc4d3adb4da96c591b596c59296c597a6,0xc26cddf3c5ce1d5968a6c5a3cc4df02c,0x5c95c959162c449a6c83fc76cc4da66c,0xb4a5c585e05c5974cc91e5aa6c585355,0x2979ba6c89d9403179d96c4c66c4c5cb,0x36a3c4c9c955c9798437919c9c96ca6c,0xc7919792a5c585925c4c05c5a74c014c,0xc44c983ff23c5e96c9bd76c4d66c35c5,0x50b6c581e53fa6c59cfea6c59da6c1d3,0x6c526c5a5c5859cf555b74ce23c536f,0x1011661e11b6c1d9119111f96c4d26c0,0x6c3113a5c585a25c46e1a951b3a9411,0x441952b6c500015c50a6c9be76c4111,0x6c6c5c1e5001556529555d92e53e0550,0x362c1953b6c5444ad79d550048550020,0x93e54855c74c114c2d3c55154855482c,0x544e66ce26c306c7c5c55d955654b6c2,0x9559445b6c1d3cc9162c551a6ca86cd9,0x85475214c3b5462c1e53950b6c5aa6c5,0x91292b0e29b86c4f66c406c686c59555,0x50292900250e291e262929390bd92902,0x6c6a5c529293939002262e293950e290,0xc95559cb6c562c889b6c4487b6c89d6b,0xc9a3c4c9762cc94c993f5eb6c585db6c,0x5cc90af52b5cfb6cb25c4f74c514c3d3,0x3fc93e5c9553a6cbbf76c4276cf26c8c,0x82c6c1e5e1d81e580c6c55c9c9444c9a,0x76c036c55c92b19544084c614c2b4855,0xd3c9985c6c44c94c6c89d994a6c2b443,0x4b5bc6c54ac6c555db6c9c6c5987c6c4,0x4c714c99aa3c4782c862c112c404fb3f,0x6c4136c99606c9c5c15626c99c25c418,0x74855cc6c57c3f1e5ac6c1e55a6cbb08,0x6cac5c554855dc6c55585284c774447b,0xc544c6f5fd5583e56a6c74855236c770,0x84c814c47f55fc6c544882c962c55ec6,0x544476c336c806cbc5c1e580d6c55443,0xaa442d6c74d3c7c93a562c77a6ce86c5,0xa62c72b4799d5955585bc6c5eb6c3d6c,0x6c7906c3a295786c75944914c0b77459,0x6c55959445a86d595e5f86c59186c457,0x5c6555e1d585448555d6c50e5948554d,0x555151950af555595944676c5aa06ccc,0xd3c44c955559b62c44c9d3f6529555d9,0xfb06cc959555855544fa6c555584c596,0x8a6c5944776ced]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := ((s14_d_8_0 ++ s14_d_8_1) ++ (s14_d_8_2 ++ s14_d_8_3))
theorem s14_l_8 : LevelNA s14_T 8 s14_d_8 := (LevelNA_append (LevelNA_append s14_l_8_0 s14_l_8_1) (LevelNA_append s14_l_8_2 s14_l_8_3))
def s14_x_8 := toC16 s14_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_8 : 332 = s14_d_8.length := by decide +kernel
def s14_d_9 : List (List Nat) := decSt W_tab 356 [0xfacbd6166fc,0xfacbdaebeac,0xfad08abf41c,0xfacbd616707,0x10425ef4661c,0xfacbd616700,0x680e2462a01c,0xfacdda4d01c,0xfacbd619a68,0xfbbbd9cc21c,0xb5052991c,0xfacbd617a6c,0x58741c8ff41c,0x10157e81da1c,0x48da14bd481c,0xfad43d5c59c,0x91a8e3e9c01c,0xfacbd6166f7,0xb4590d01f,0xfacbd6166f8,0xb4590d2e8,0xb4592c1fa,0xfacbd6166fb,0xb3ad0f8fb,0xfacbd6166f6,0x12b58ebaf6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelNA s14_T 9 s14_d_9 := levelStepA_fast (nl := 332) (nx := s14_x_8) (decHints s14_P 1129 [0xd83d19198833d123d688c2d1813dd91,0x7d188fad1807d1198f6d198d6d1920d2,0x20da3d193d19e4f188f4d20d27d20d81,0xd91908f4f020093e1983d191988882bd,0x19eb240f0969091919b7f0e194bd0e4b,0xe4b0ed919198860f250f0919195bd019,0xb1ed988870f21919ed0c4bd9d9196bd0,0xbd9d98a0f191925d2191915d0e1990f4,0x67d29d7f39d92915f0c2d29888bd2194,0x908f0f62903919e0f60e1939198d6d88,0x3987d09bd1921f2911f62934d3925f62,0x19e7f196666909191963e1988bbd6abd,0x6dbd09194bd94bd9196669f7f191941f,0xd5808f191966fbd09ebd691e1951f196,0xbd194198f6d645d67d571f4d95861f33,0x4cd58591f43cd58881cd497d0e19e0f6,0x5f0997d5e19d1f5887cd488b1f19a1f5,0xbd919b7d0955d09191943d19888e1f24,0x98802f2f1f098c7d1e19c3d19acd2194,0xed9db1cd1b0190888dcd0ed90807d191,0x95d0885d60f7d075d1ed90888854d000,0x192c2d18838f028f0d9d908d082dd1b0,0x72f69b5d162f69d9122cd62921b2fad1,0xc5d16dd15dd26294dd396290163dd601,0xc692f666f0f670f49000f8882f618d39,0x6671d607dd63dd6e3d049cb81f196c41,0x8d0895f6685f6668dd675f4966d96d96,0x5f68d5d0e0c71ddb0bd858d1e648d493,0x5f68cdd71d6d2f71d8bdd0b54d71dcb3,0xbd457d11968d33d188f2f6c5f71d888a,0xd12ed6803fb5d188edd4d91a7d5bbfb7,0xd15ed1883ed58574d488e5dab7dd18e7,0xfdb3cd1b080f03d0817d9ed5887ed46e,0xd98d03d1b088e5dc2f00003d190888e5,0x23f03dbed0878f60a8d01b095d0d903,0x1f196ded6625f6d9d96927dc8d088ced,0x8d66eed62ed96974d6643f1e6d9d9eb9,0xed9dbf4d8e8d1e6d9d936d69826d66d,0x8d4cb9beb75dd9d919853f4b7d4ab34d,0x9d988856d683fd446d43ed995d81fd49,0x562919267d2921b205d94d419d4866dd,0x2929d39d929058dd629a4d0b5d2901b2,0x9d64fd2916f3988f049d239d6685eed6,0x19683f6fb4cd611f625d496937db4d56,0xd9646d4961b0c66626f6693ed666db49,0xf0e1966893f6646f4989d6987b39d1e6,0xe1993d195fd0e1960e19c3f4bd919b3,0xbb95f22dd091919b1f0e199bd0e1952d,0x8a9d2d3f0987b36f256d0926d09cb06d,0xbcb9ba5d52dd9d196fd1956f19c9d198,0x2d8a6dd9197b8bf8d52dfed52dcb4edb,0xd06188b6d00ad1d90191f9d088887fd5,0xd08a1eb5cd1b0a0f8a5bd0a3d11ad1c6,0x84d8a1b0bed06ed1cb38dddd0c5d108,0x8a88888a6f8a8888bfd02ad8a8b99d1b,0xdd9a8f7b7b09d8a36d8aeb6cd8bfbb0f,0xeb7cd8babd9b2bd5ed98888cfd8a8b86,0x3bbbab8bd3fd9d97b16fbb7edcbbb18d,0xb23bdd6f666aad6d9624f66619666888,0x96672d6013f6682f601b28cd66bbd621,0xf6e6f685bb8f395ad076f26669d666d3,0x8f72ddbc1f8bd72d8b47d54f644f68d8,0xbb14f72dcb9b9ba9dd9676d72dab8ed3,0xf48b20f658809f5d94f8f5884f195888,0x48ab9ed5dbabab52f48dbd1f57bcbdc0,0x3bdfd4cb9b9b6b85bb4d519d4e1d5e8d,0xd7b31fd0fe1d8b30f8849fe1d8888b5b,0xcb9b9bb9dd9df1c0fde1ddbabab55fe1,0x5b3b9ade1d]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
def s14_x_9 := toC16 s14_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_9 : 26 = s14_d_9.length := by decide +kernel
def s14_d_10 : List (List Nat) := decSt W_tab 356 [0xb4590d01c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelNA s14_T 10 s14_d_10 := levelStepA_fast (nl := 26) (nx := s14_x_9) (decHints s14_P 31 [0x7dd9eadd98888873dd98888c2dd9813d,0x888827dd98888880]) s14_cfg s14_l_9 s14_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 11 := lowSearchA s14_B s14_l_10 (by decide +kernel)

def s15_T : Nat := 17560660844920146655
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,2,18),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (18446462603027742720,11,[2,0,5,3,1]) := mkSliceA (w := 16) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(18446462603027742720,11,[2,0,5,3,1])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[0,2,9,15,37,38,40,43,45,52,55,57,62,63],[5,8,13,18,30,51,54,58,59])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,4,512,32768,137438953472,274877906944,1099511627776,8796093022208,35184372088832,4503599627370496,36028797018963968,144115188075855872,4611686018427387904,9223372036854775808]
def s15_QM : List Nat := [32,256,8192,262144,1073741824,2251799813685248,18014398509481984,288230376151711744,576460752303423488]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_11 : List (List Nat) := decSt W_tab 356 [0x7363e389cfc1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_11 : LevelNA s15_T 11 s15_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1afe0]) s15_cfg (LevelNA_nil s15_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 12 := lowSearchA s15_B s15_l_11 (by decide +kernel)

def T_raw : Nat := 17560660844920146655
def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 13]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s15_B (by change LowNA s15_R s15_T 12; exact s15_L) h hlt

end PEqualNP.Outside.V_meta_129444__k12

theorem PEqualNP.Outside.V_meta_129444__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17560660844920146655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17560660844920146655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129444__k12.upper, PEqualNP.Outside.V_meta_129444__k12.lower⟩
