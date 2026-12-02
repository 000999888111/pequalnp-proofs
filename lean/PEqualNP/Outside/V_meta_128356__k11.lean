import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128356__k11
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0x5555555555555555,0xa0a0a0a0a0a0a0a0,0x3333333333333333,0xf0f00000f0f00000,0x8888888888888888,0xffff0000ffff,0xcc00cc00cc00cc00,0xfff0fff0fff0fff0],[0xffccffccffccffcc,0xaaaa0000aaaa0000,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xffffff00ffffff00,0xfff0ff00fff0ff00,0xcccc0000cccc0000,0xf000f000f000f,0xaaa0aaa0aaa0aaa0,0xf0fffff0f0fffff,0xfff00000fff00000,0xa0a0a0a0a0a0a0a,0xfafafafafafafafa,0xfcfcf0f0fcfcf0f0,0xf000f000f000f000],[0xf5f5f5f5f5f5f5f5,0xa0a00000a0a00000,0xf0f0f000f0f0f000,0xffaaffaaffaaffaa,0xc0c0c0c0c0c0c0c,0xdddddddddddddddd,0x33003300330033,0xfffff0f0fffff0f0,0xa0aaaaa0a0aaaaa,0xf5f55555f5f55555,0xa8a8a8a8a8a8a8a8,0xfaf0faf0faf0faf0,0x8080808080808080,0x5f5f5f5f5f5f5f5f,0xf000f000f000f0,0x3030f0f03030f0f],[0xf3f0f3f0f3f0f3f0,0xccccc0c0ccccc0c0,0x8800880088008800,0xc000c000c000c000,0x33ff33ff33ff33ff,0xff0fff0fff0fff0f,0xff000000ff0000,0xffcc0000ffcc0000,0x3300330033003300,0xffff3333ffff3333,0xfcf0fcf0fcf0fcf0,0xcf0fcf0fcf0fcf0f,0xf00ff000f00ff,0x3f3f3f3f3f3f3f3f,0xffffcc00ffffcc00,0xafafafafafafafaf],[0xffff0f0fffff0f0f,0xaaa0aa00aaa0aa00,0xf8f8f8f8f8f8f8f8,0xfcfcccccfcfccccc,0xf5f50000f5f50000,0xfffcf0f0fffcf0f0,0xfffcfff0fffcfff0,0xb3b3b3b3b3b3b3b3,0xfffcfffcfffcfffc,0xaa88aa88aa88aa88,0xf3f3f3f3f3f3f3f3,0x7777777777777777,0xffa0ff00ffa0ff00,0x30f030f030f030f0,0xfaf0aa00faf0aa00,0xaa00aa00aa00aa],[0xffffaaaaffffaaaa,0xaaa00000aaa00000,0x555f555f555f555f,0x5d5d5d5d5d5d5d5d,0xd0d0d0d0d0d0d0d,0xf0a0f0a0f0a0f0a,0x808080808080808,0xff0aff0aff0aff0a,0xeeeeeeeeeeeeeeee,0xfa00fa00fa00fa00,0x505050505050505,0x55ff55ff55ff55ff,0xa0b3a0b3a0b3a0b3,0xb3a0b3a0b3a0b3a0,0xa2a0a2a0a2a0a2a0,0xc0f0c0f0c0f0c0f],[0xffccf0c0ffccf0c0,0xf0f3f0f3f0f3f0f3,0xffccffc0ffccffc0,0x33333f3f33333f3f,0x55ff555555ff5555,0x8000800080008000,0x7f7f7f7f7f7f7f7f,0xa0a0a000a0a0a000,0x2a2a2a2a2a2a2a2a,0xa8a0a8a0a8a0a8a0,0x22aa22aa22aa22aa,0xccc0cc00ccc0cc00,0xc0c0c000c0c0c000,0xf0f0fff0f0f0fff,0xcc0ccc0ccc0ccc0c,0xa000a000a000a000],[0xccc0ccc0ccc0ccc0,0x303030303030303,0x8888aaaa8888aaaa,0xaaaaaa00aaaaaa00,0xccccffffccccffff,0xff000000ff000000,0xf0affaa0f0affaa,0x808888808088888,0xf8f88888f8f88888,0x5f005f005f005f,0xfaf00000faf00000,0x50f050f050f050f,0xa000a000a000a,0xa8a88888a8a88888,0xffa0ffa0ffa0ffa0,0xfafa0000fafa0000],[0xffaa0000ffaa0000,0x5555ffff5555ffff,0xfafaaaaafafaaaaa,0xf000f000f000f00]]

def s0_T : Nat := 9476562641788044163
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,128]
def s0_QM : List Nat := [4,8,16,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,5,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 133 [0x473a,0x4736,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 795741901218843403
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8]
def s1_QM : List Nat := [4,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10055284024492657547
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,128]
def s2_QM : List Nat := [4,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 11212726789901884315
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,16,128]
def s3_QM : List Nat := [4,32,64]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_2 : List (List Nat) := decSt W_tab 133 [0x23f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelNA s3_T 2 s3_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := decSt W_tab 133 [0x11578,0x5ad23,0x4736,0x462e,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 1) (nx := s3_x_2) (decHints s3_P 1 [0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 5 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 5 [0x88880]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 9479940393048966031
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[0,1,2,3,7,8,9,15],[4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [1,2,4,8,128,256,512,32768]
def s4_QM : List Nat := [16,32,64,1024,2048,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x5e0]) s4_cfg (LevelNA_nil s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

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
def s5_d_3 : List (List Nat) := decSt W_tab 133 [0x7358,0x11578,0x4736,0x462e,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 9910603678816504201
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,8,128]
def s6_QM : List Nat := [2,4,16,32,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,4,1,2]]
def s6_d_3 : List (List Nat) := decSt W_tab 133 [0x81b04,0x462e,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 5 [0x83810]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9920173974055782827
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(18374966859414961920,5,[0,1,2]),(1085102592571150095,5,[0,1,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(0,0,2)]),(2,[(0,0,2)]),(2,[]),(1,[]),(2,[(2,0,0)]),(1,[(2,0,0)]),(0,[(2,0,0)]),(0,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,1,3,5,7,8,11,15],[2,4,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,8,32,128,256,2048,32768]
def s7_QM : List Nat := [4,16,64,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[9,4,5,10,0,12,2,7,11,13,16,6,8,1,14,15],[3]]
def s7_d_4 : List (List Nat) := decSt W_tab 133 [0x4360927,0x44d4086,0x73cd02,0x6cc7c0,0x62c9cfd,0x24fbc7,0x250449]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 7 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 133 [0x73ccfb,0x24fb7e,0x381870c7,0x6bf92d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 7) (nx := s7_x_4) (decHints s7_P 28 [0x788392b588868bb63ab859bb489b443,0x83949]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 4 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 4) (nx := s7_x_5) (decHints s7_P 20 [0x28110085113e024b231100]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 7599940337074203
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (71777214294589695,5,[0,1,2]) := mkSliceA (w := 0) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceDA := [(71777214294589695,5,[0,1,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[0,1,3,4],[2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [1,2,8,16]
def s8_QM : List Nat := [4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x6e0]) s8_cfg (LevelNA_nil s8_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 6 := lowSearchA s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9262356915991249034
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,128,32768]
def s9_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_4 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9260386561089044611
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,7,15],[2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,128,32768]
def s10_QM : List Nat := [4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x5e0]) s10_cfg (LevelNA_nil s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 6 := lowSearchA s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9849241197576423599
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[0,1,2,3,5,7,11,15],[4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,32,128,2048,32768]
def s11_QM : List Nat := [16,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,0,2,3,4,5]]
def s11_d_3 : List (List Nat) := decSt W_tab 133 [0x9025d1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelNA s11_T 3 s11_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := by decide +kernel
def s11_d_4 : List (List Nat) := decSt W_tab 133 [0x73ccfb,0x23f3131,0x6bf92d,0x6cc76c,0x24fb73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 1) (nx := s11_x_3) (decHints s11_P 2 [0]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 5 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 5) (nx := s11_x_4) (decHints s11_P 8 [0x84182181]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 9260399806768188559
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (93823560602965,4,[1,3,2]) := mkSliceA (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SlicePropA s12_R s12_T (361700864190383365,5,[1,3,4]) := mkSliceA (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SlicePropA s12_R s12_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SlicePropA s12_R s12_T (47851476196393130,5,[1,2,4]) := mkSliceA (w := 1) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SlicePropA s12_R s12_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SlicePropA s12_R s12_T (6148914691236517205,6,[1,3,4,2]) := mkSliceA (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SlicePropA s12_R s12_T (18374966859414961920,5,[1,0,2,4]) := mkSliceA (w := 8) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SlicePropA s12_R s12_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SlicePropA s12_R s12_T (281470681808895,6,[1,0,3,2]) := mkSliceA (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SlicePropA s12_R s12_T (723401728380766730,5,[1,3,4]) := mkSliceA (w := 1) s12_B s5_B s5_L (by decide +kernel)
def s12_Z : List SliceDA := [(71776119077928960,5,[0,1,2]),(93823560602965,4,[1,3,2]),(57421771435671756,4,[0,2,4]),(71777214294589695,6,[0,1,2,4]),(12297829382473034410,7,[1,2,3,4]),(361700864190383365,5,[1,3,4]),(14699973487531969536,4,[0,2,4]),(47851476196393130,5,[1,2,4]),(12297641735351828480,5,[1,2,3]),(6148914691236517205,6,[1,3,4,2]),(18374966859414961920,5,[1,0,2,4]),(18446462603027742720,6,[0,1,2,3]),(281470681808895,6,[1,0,3,2]),(723401728380766730,5,[1,3,4])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_13
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(0,[]),(0,[(2,1,0)]),(2,[]),(3,[]),(4,[(2,0,0),(0,4,2),(1,5,1)]),(5,[(1,0,1)]),(5,[(0,0,2)]),(6,[]),(4,[]),(5,[(2,0,0)]),(4,[(2,0,0)]),(7,[]),(5,[(2,1,0)]),(8,[]),(5,[(2,2,0)]),(9,[]),(0,[(0,0,2)]),(10,[]),(11,[]),(5,[]),(12,[(2,3,0)]),(4,[(1,0,2),(0,0,3)]),(12,[(1,0,2)]),(4,[(1,0,2),(0,4,3)]),(4,[(1,0,2),(2,0,0)]),(4,[(1,0,2),(2,4,0)]),(4,[(1,0,2),(2,3,0)]),(12,[(1,3,2)]),(12,[]),(4,[(0,0,3),(2,0,0)]),(12,[(2,0,0)]),(4,[(0,0,3),(2,2,0)]),(12,[(2,2,0)]),(13,[]),(4,[(1,1,3),(2,0,0)]),(11,[(2,1,0)]),(3,[(2,2,0)]),(11,[(2,2,0)]),(4,[(2,0,0),(0,4,2)]),(4,[(2,0,0),(1,4,3)]),(4,[(2,0,0),(2,1,0)]),(4,[(2,0,0),(2,2,0)]),(4,[(2,0,0),(2,3,0)]),(0,[(2,2,0)]),(4,[(1,0,2)]),(4,[(0,0,3)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,2,3,7,10,11,15,16,17,31],[4,5,6,8,9,14,18,19,20,24,25,26,27,29,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,4,8,128,1024,2048,32768,65536,131072,2147483648]
def s12_QM : List Nat := [16,32,64,256,512,16384,262144,524288,1048576,16777216,33554432,67108864,134217728,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 48 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[4,21,2,5,7,30,9,1,11,17,8,13,19,10,20,15],[14,16,48,3,12,52,54,49,56,57,37,50,51,53,55,60],[64,58,59,61,62,22,24,67,70,74,75,32,84,38,39,46],[63,65,68,73,76,77,81,83,29,85,86,90,0,66,71,72],[78,79,80,87,88,89,91,92,95,96,18,69,82,35,93,94],[44,45,6,23,25,26,27,28,31,33,34,36,40,41,42,43],[47]]
def s12_d_3 : List (List Nat) := decSt W_tab 133 [0x9263e6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 133 [0x26aa5f2,0x9d57bf5,0xb3c57b,0x9fd2950,0x74153b,0x6ccbbd,0x459f341,0xb3f3eb,0xc0bcf7,0x1336b78f,0xc0e920,0xb40e3a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 2 [0xea9]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 12 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 133 [0x13d3344b1,0x381ae35a,0x13d334a64,0x144e8da10,0x5fa2fe58,0x5d656def,0x13d334322,0x74121c,0x381ddae5,0x133c93f7,0x5dac67a1,0x5dac8ab8,0x5d670d1c,0x43a242de7,0x5d670ceb,0x381a140f,0x5519e77b2,0x13d336462,0x141676453,0x13da456de,0x13d3357de,0x14aa8af8d,0x2ec65fda3,0x2ea286d3a,0x51be893e2,0x144e9a84e,0x5fa343f2,0x13d32b975,0x5dd09425,0x13d9e6958,0x6afec03e,0x1336b2e8,0x53085a429,0x3c4c9524,0x381870ee,0x2424e0d22,0x3b5194fb,0x4df80f59,0x12a8c3d04,0x1336aba2,0x736873410,0x38187122,0x3824db47,0x641fb9d0,0xc0b8cf,0x5d8b4fe6,0x43a247381,0x5d8b35ed,0x383e3d11]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 12) (nx := s12_x_4) (decHints s12_P 35 [0xb880b8a9880bd988d971ba97788a941d,0xb9aa83b99a08b90a21be92]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 49 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 133 [0x5fa2fb3c,0x38187c39,0x5dac6c11,0x5d656f5f,0x38187683,0x31aff37e38,0x5fa2fb39,0x38187c36,0x30aa91b67a,0x5dac6a82,0x5d656dd0,0x381874f4,0x677d4a89,0x1e994924dd,0x31aff44c76,0x5fa2fb79,0x13d334a5c,0x2ec65fea4,0x144e8da08,0x5fa2fa30,0x5fa3c977,0x5d6569c7,0x13d333efa,0x3c4c9625,0x12a8ccdeb,0x381dd6bd,0x388988b0,0x133c8fcf,0x5f7f1433,0x5d6569b9,0x12a8cc289,0x381889b0,0x183cbe27d11,0x2ea6f69cd,0x30b4f15f2a,0x30aafcdec0,0x1d24b2987b,0x30b4f15e29,0x5d64e454,0x43a2429bf,0x5dacb01c,0x5d64e423,0x3817eb47,0x5dd09406,0x38839b2a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 49) (nx := s12_x_5) (decHints s12_P 457 [0x84b002b077600075b77a90404041e04,0x8b02b598b0080e39f90090b590b665b0,0x3a1e47fb41d99f975999a9db777db41d,0x81a290a77293a76a5b1e785a4d944a44,0x980e398ca098591e09881b2bd9090b39,0x980d75999e9777cb72b89ca2b59891a8,0xb040818a799698aab404ab400ab400b9,0x24440fa08b2d051d03a090dab404ab4d,0xd04b4971d0494a0261d400d432d4a0d,0xa2e420d010dd2d8000d00d9080049eab,0xe2d361d05a04981d3494980b10d434bf,0x7290b0b20df2d38a9b4ba92ea21bc0d0,0x296842d29e0d29a1d2951dab29296a5b,0xd88566e0d0a0eb00829601d2b0668298,0x1b5f0d1a0222840dcb295facb1e2b040,0x3b63db04921d6094b30b60b606611d08,0xd9921d9b38a1e9901d2b1d3b67b33b66,0x9252d2298d1d5b29a0d229c1d50e29b1,0xb092ab9090950e092ab933d31d00d096,0x60920df92795b58b10d0981bdbdb364,0x2a6ba08b962d43d88b97a0008e1d002a,0x802d0910862d63d0e092a072d53deb0,0x21d80db9ab30d30db902d73d88b9ca1e,0xd92d02d7b3111d0e8950d9bb912dcb50,0x92d12d9951d0d0e9960d60]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 45 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := decSt W_tab 133 [0x5dac6766,0x5dac6763,0x30ad5edbcc,0x31aff37e30,0x5fa2fb31,0x38187c2e,0x319d4d01bf,0x5f7f1534,0x2ea6f6ace,0x30aa91b252,0x5dac665a,0x5dad35a1,0x5d6569a8,0x381870cc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := levelStepA_fast (nl := 45) (nx := s12_x_6) (decHints s12_P 394 [0x13a0190b0b393e179f97a90391115e19,0xb393e1796a785a39116e19d9794a391,0x1001159191191e1aa799a391180a190b,0x9190b2b6b35a0ba00108695507adb031,0xb70d2cb3ca0396955fb232491cb80335,0xab428aea043970d39fb70d396b70d390,0xd232d49a0d4fa070d9b251dea90d247a,0x8a0202955561d55bb2796a779f975500,0x119131120d210d29b0d05583d7971d62,0xb6be12cb31686952313368b6cb315919,0x1d2d0d4911c0d61126b111271d01d7a8,0xd1869691186991d6990d22180e695e18,0x9eb05cb38042d1594b019696922118a1,0xdc9a1d60b0d30d0fa1e0090a03a0c96,0xc91ac9b1d2a0021d011d0c96b040d0f,0xc1d09c90b4b060e0d2a09c0d60c91b6,0x850d60d10dda4bcafb00fe131d30dd1d,0x39394a6b7e3f1ddae1d50d3bf0d11591,0x2e1d89d1d0391b3b31e220d2080e399a,0x200d22ba80e79aa7979d9793e5695552,0x22f1d994b40d793b59581d2]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 14 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := levelStepA_fast (nl := 14) (nx := s12_x_7) (decHints s12_P 33 [0x958e93695a584a33a12e59f95959a959,0xba57a3aa181a5959db30a6]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 9 := lowSearchA s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 3399988123389603631
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceDA := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,32]
def s13_QM : List Nat := [16,64,128]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 4 := lowSearchA s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 13229525771943983
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,2,3,5],[4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [1,2,4,8,32]
def s14_QM : List Nat := [16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_4 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9478814475961992075
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s15_B s13_B s13_L (by decide +kernel)
def s15_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(71777214294589695,4,[0,1,2]),(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[0,3,1])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(0,0,2)]),(2,[]),(0,[]),(2,[(2,0,0)]),(0,[(2,1,0)]),(3,[]),(2,[(2,1,0)]),(0,[(2,2,0)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[0,1,3,7,8,9,15],[2,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,8,128,256,512,32768]
def s15_QM : List Nat := [4,16,32,64,1024,2048,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,4,11,12,14,15,1,5,6,7,10,0,13,18,19,20],[8,16,17,2,9]]
def s15_d_4 : List (List Nat) := decSt W_tab 133 [0x250155,0x715d96,0x250239,0x6bf970,0x6bfddc,0x6ccd23,0x6bf94f,0x846487e,0x27f389,0x93a57c,0x6c41e7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 11 = s15_d_4.length := by decide +kernel
def s15_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf931,0x3ae59a43,0x25022e,0x381870c9,0x6bf825,0x6cc76c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 11) (nx := s15_x_4) (decHints s15_P 38 [0x72b4808fb6b93b3663b23988bb398829,0xc9ab3b09b895809db70878]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 6 = s15_d_5.length := by decide +kernel
def s15_d_6 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := levelStepA_fast (nl := 6) (nx := s15_x_5) (decHints s15_P 18 [0x1151988b001e13122b3e05b0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 7 := lowSearchA s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9227734965566799887
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,1,2,3,15],[4,5,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,2,4,8,32768]
def s16_QM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x8e0]) s16_cfg (LevelNA_nil s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9272771649045758127
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[0,1,2,3,5,7,15],[4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1,2,4,8,32,128,32768]
def s17_QM : List Nat := [16,64,256,512,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4]]
def s17_d_4 : List (List Nat) := decSt W_tab 133 [0x6bf92e,0x6bf92d,0x6cc76c,0x24fb73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 4 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := levelStepA_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 8 [0x83020080]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 6 := lowSearchA s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 9227735652761567407
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (56294136361779,4,[0,2,3]) := mkSliceA (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SlicePropA s18_R s18_T (9838263505978427528,5,[2,3,4]) := mkSliceA (w := 3) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SlicePropA s18_R s18_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SlicePropA s18_R s18_T (14355442858917939,4,[0,4,2]) := mkSliceA (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SlicePropA s18_R s18_T (3689348814741910323,5,[0,4,2,3]) := mkSliceA (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SlicePropA s18_R s18_T (11574427654092267680,4,[1,3,4]) := mkSliceA (w := 5) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SlicePropA s18_R s18_T (14757395258967641292,7,[0,2,3,4]) := mkSliceA (w := 2) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SlicePropA s18_R s18_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SlicePropA s18_R s18_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SlicePropA s18_R s18_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SlicePropA s18_R s18_T (281470681808895,6,[0,1,2,3]) := mkSliceA (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SlicePropA s18_R s18_T (14757170082422194176,5,[0,2,3]) := mkSliceA (w := 18) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SlicePropA s18_R s18_T (57421771435671756,4,[0,4,2]) := mkSliceA (w := 2) s18_B s13_B s13_L (by decide +kernel)
def s18_Z : List SliceDA := [(56294136361779,4,[0,2,3]),(9838263505978427528,5,[2,3,4]),(12297641735351828480,5,[1,2,3]),(14355442858917939,4,[0,4,2]),(3689348814741910323,5,[0,4,2,3]),(11574427654092267680,4,[1,3,4]),(14757395258967641292,7,[0,2,3,4]),(12297829382473034410,6,[1,2,3,4]),(17361641481138401520,5,[0,1,3,4]),(18446462603027742720,6,[0,1,2,3]),(281470681808895,6,[0,1,2,3]),(14757170082422194176,5,[0,2,3]),(57421771435671756,4,[0,4,2])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(2,[]),(4,[]),(5,[]),(6,[]),(2,[(2,1,0)]),(1,[(2,0,0)]),(7,[(2,2,0)]),(2,[(2,2,0)]),(8,[]),(9,[]),(10,[(2,3,0)]),(10,[(0,0,2)]),(6,[(0,0,1),(0,4,3)]),(6,[(0,0,1),(1,1,2)]),(6,[(0,0,1),(0,1,3)]),(6,[(0,0,1),(1,2,3)]),(7,[]),(6,[(0,0,1),(2,4,0)]),(6,[(0,0,1),(2,1,0)]),(6,[(0,0,1),(2,2,0)]),(6,[(0,0,1),(2,3,0)]),(9,[(2,2,0)]),(2,[(0,0,2)]),(10,[(2,2,0)]),(10,[]),(6,[(0,0,3),(2,2,0)]),(11,[]),(6,[(2,1,0)]),(6,[(1,1,2),(0,0,4)]),(6,[(0,1,3),(1,4,2)]),(6,[(0,1,3),(2,0,0)]),(10,[(2,0,0)]),(6,[(0,1,3),(2,1,0)]),(6,[(0,1,3),(2,2,0)]),(6,[(1,2,3),(2,1,0)]),(9,[(2,3,0)]),(6,[(2,0,0),(2,2,0)]),(12,[]),(6,[(2,1,0),(1,4,3)]),(6,[(2,1,0),(2,2,0)]),(6,[(2,1,0),(2,3,0)]),(6,[(2,2,0),(2,3,0)]),(6,[(0,0,1)]),(6,[(1,1,2)]),(6,[(0,1,3)]),(6,[(2,2,0)])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[]],[0,2,5,7,15,16,17,31],[4,6,8,9,10,11,12,13,20,21,23,24,25,27,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1,4,32,128,32768,65536,131072,2147483648]
def s18_QM : List Nat := [16,64,256,512,1024,2048,4096,8192,1048576,2097152,8388608,16777216,33554432,134217728,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 50 65535 8 16 65536 (ofL [281479271743489,4503668347895824]) (ofL [1152921504606846975,1152921504606846975,255]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[6,3,4,12,0,1,20,28,7,30,5,13,14,8,31,10],[51,25,50,52,55,56,27,54,57,11,26,39,2,53,58,15],[66,41,82,59,64,65,67,70,73,74,75,78,79,80,81,83],[85,89,90,94,95,99,102,103,104,105,106,107,108,110,112,114],[117,118,119,130,46,9,61,62,63,68,69,71,72,76,77,84],[88,93,96,98,101,109,113,121,122,123,124,125,126,127,128,129],[131,132,133,138,60,86,87,91,92,97,100,111,115,116,120,134],[136,141,142,143,155,156,161,162,43,168,23,29,135,137,140,144],[145,146,147,148,151,152,153,35,37,159,160,38,40,163,164,166],[167,44,45,49,16,17,18,19,21,22,24,139,32,149,150,33],[154,34,36,157,158,165,42,47,48]]
def s18_d_4 : List (List Nat) := decSt W_tab 133 [0xacc7a07,0x31a1d23,0x339f6a9,0xb452bc,0xb46c72,0x339f6a8,0x33db743,0x27f3bb,0x252ee2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelNA s18_T 4 s18_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelNA_nil s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 9 = s18_d_4.length := by decide +kernel
def s18_d_5 : List (List Nat) := decSt W_tab 133 [0x5dac6aaa,0x5dacc4e4,0x5d670df5,0x1ad61264e,0x1455d548,0x5d8bc01f,0x381b712b,0x133af561,0x5dac6add,0x19abaae25,0x5dac6ade,0x5d671e95,0x381a25b9,0x59c7f672b,0x381b6d1b,0x1338d911,0x5dac8053,0x19abab334,0x5dac6ab5,0x5d69bf60,0x381cc684,0x5dbc14c4,0x497649eb4,0x5f7fa525,0x381aa051,0x19abab09b,0x5dac6d3e,0x5dac6aac,0x5db031dc,0x5d6865e3,0x381b6d07,0x19c8de2ef,0x5f7fe7a3,0x12ad492ab,0x1ad612755,0x14565deb,0x3818754e,0x3820cfd9,0x19abaab08,0x19abb7d4a,0x19a73b151,0x5d658084,0x381887a8,0x64d3c2fc,0x5dd2bcce,0x3885c3f2,0x5dad39f1,0x5dd2bd7a,0x1338cbbe,0x1338cb95,0x4307b595,0x1ad1a29a5,0x157507c9,0x3a0e82b9,0x14c189d8,0x4ae69d2b,0x5dac8052,0x5dba2a51,0x12ad8e013,0x1ad612f9d,0x145aab53,0x3820d821,0x19abfcab2,0x5dac6a30,0x5d69bedb,0x5dac66b8,0x64d3cb44,0x600ef3d6,0x3ac1fafa,0x1575029d,0x5dac6d7a,0x497685f4e,0x5dac6d2a,0x19c8d5e6c,0x1ad612d04,0x339f6a1,0x381aa050,0x39a64ab7,0x145951d6,0x3820d588,0x19abe7135,0x5dac6a27,0x5db03157,0x5d68655e,0x5dac66ba,0x5dac669d,0x5dacc5ee,0x5dac8473,0x5db04dea,0x5dbc5319,0x4bcb55830,0x5f5b75e5,0x3a0e7d09,0x14c184ac,0x1ad21b95a,0x19abaaaf4,0x5d657620,0x38187d44,0x12adced88,0x38187100,0x1ad615d55,0x1ad612754,0x1ad61f593,0x1ad1a299a,0x381870fb,0x14565d66,0xe05dfb1d,0x3821065e,0x3818712c,0x3cdcfc5f,0x1790037e,0x19aded787,0x5dd277b5,0x133886a5,0x5de15014,0x5dca1714,0x4bcd5be82,0x4ae3a5cc,0x4ae3a5a3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 9) (nx := s18_x_4) (decHints s18_P 36 [0xd94c94b9441894488980b8988a9a9884,0x6a288c94485a48c98]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 119 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := decSt W_tab 133 [0x5dac667c,0x5dac6682,0x5dac6a84,0x381a9993,0x5dacb126,0x5d64e52d,0x30aa91bb26,0x38187918,0x30aa94aa64,0x3085afe55a,0x5dac6aa4,0x30aa91b6df,0x38187508,0x5dac6fb3,0x5dac6d1a,0x30aa994217,0x5f7f9f6e,0x381a9a9a,0x19abaaae4,0x5dac6787,0x5dad39c9,0x30aa91b677,0x5d656dd0,0x381874f4,0x1d25d24ded,0x30aafce2e8,0x381cc260,0x381b68e3,0x1d28a045b0,0x3883a0da,0x1d24b29c18,0x1336a7f9,0x5dac804b,0x5f7fa7b6,0x381aa2e2,0x19abab32c,0x5dac6fb2,0x5dac668d,0x5db18731,0x5d69bb38,0x381cc25c,0x30b2b30511,0x497649eac,0x319d4d0776,0x381aa049,0x19abab093,0x5dac6d19,0x5dac6684,0x30aa94aa61,0x5db02db4,0x5d6861bb,0x381b68df,0x1d25d9dda2,0x30aa994216,0x30aeea8bf1,0x1d28a045ac,0x5dac6773,0x5dac9ffc,0xd655b613c4,0x319d06040c,0x9b4002dc1c,0x1ad61274d,0x381a9a99,0x39a352a4,0x1d25d24de2,0x145659c3,0x3820cfd1,0xd562fac453,0x19abb7922,0x19a73ad29,0x5dad3944,0x30aa91b5f2,0x5d656d4b,0x3462037a85,0x3085afe3cb,0x1d24b29667,0x5dad55d7,0x34620448cb,0x4bcb2601d,0x30aafcdcad,0x5dd09406,0x38839b2a,0x30aa91b297,0x30aa91b276,0x1d24b296ec,0x3085afe498,0x3085afe477,0x1336a2f6,0x1336a2cd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 119) (nx := s18_x_5) (decHints s18_P 813 [0x18950b14555a9293b41050b100555829,0x904245a2022402b9005200200a950804,0x9f97979b91e159c900b090b00089000f,0x90a05200d9022005b0023a981ac95b10,0x2d026a8e1d008ba2e083bb99b14ba942,0xa822d312d0ea338a00da08b07b0ca000,0x360d300d000328a8888888883b0b4b6,0xad3dba80d37aab038b10d30070d3aa9b,0x682d0052d006002890df6d84b60d26be,0xa2d58b0deb069b30d00392d3638f3d08,0x25df3d6eb2b2be1d814d25d6b1b40d7a,0xd42bc0d27d04d61b8b6bf1d9b223bb0d,0x4844d952a44e0d048404054a09989824,0x901d8b5711d1b05b6f0d00b000428f0d,0x413b48a2911d35d79496e0d0a7949db4,0x2d4330041d311031103004131d2921d1,0x5519161d84a34d11984aea151d34403d,0x1412d10b2944d4a71d0e2d3b4a0021d5,0xd690093b31d00354d09334169e2d2b14,0xa4419190b81d171d096be0d22d1e1881,0x43b442d3b42964d32d891d44a0941d4f,0xd44410d44413d103d00d191f2d292a19,0x5191b1d12a4b13d12a20d1853d448823,0xd290b29874d2a8883d092a43d2a21d55,0x89b53d31d30d1955d8413b83d2b14462,0x1d40d112b183b2b93d097bf2df0d898,0x42a5b450d44194190b94d1a3d0963d11,0x85d303d3060479931d221d75dbb48a4d,0xd185d60d413290130980329895d347d0,0xd5a441da5d70d399b1195daa7b5d1113,0xd5d77dc5d3975d67d823d4d2d57dfb72,0xd5d53d008333c4d084b7c5d43d022288,0xd80d49f94906de5d63d719d4de9a7d07,0x5d773d34db7d2e3d22d4d4906dc4d751,0x599936d5916d61d90d3919288c7d192b,0x26d111aa0d171199e4d36d59799b1d59,0xdf5d559f4dd1d365993d2e03ae4d11a7,0x2d1af4d46d16c4d71d0e7956d46d1aa3,0xc0d192997d4d81db0d3a9a796b2954d9,0xd003399d7d5966d1b0659b3d0003391d,0xd86d05de4d94de94b9976de7d0399965,0x590b99e915d05df4d1311dc976d05d66,0x88b1a2d72b170915d96d5973a4d5996d,0x1b2d11499a499b114d499a1499ab4deb,0xda6d1a71a1dd0d1a4b0e3a86d156d79b,0x15]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 89 = s18_d_6.length := by decide +kernel
def s18_d_7 : List (List Nat) := decSt W_tab 133 [0x5dac665c,0x30aa91b251,0x5dac6763,0x30aa91b25a,0x381870d0,0x5dac6fab,0x5dac6d12,0x30aa99420f,0x319d4d01bf,0x381a9a92,0x19abaaadc,0x5dac6762,0x30aa91b24e,0x5dad35a1,0x30aa91b24f,0x5d6569a8,0x381870cc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelNA s18_T 7 s18_d_7 := levelStepA_fast (nl := 89) (nx := s18_x_6) (decHints s18_P 540 [0x1f9066551e25a2015e6b965558955a95,0x60a266d9666b956397700109a95022c9,0xc1d2f1d7b0e1d5cbc1d2ba05602006a0,0x2d012d29b2ea7a8a3da5c1d5cac1d5fb,0x6d96397b273109895100d288fa3c1d52,0x2d56660a1e624e78120d561210d0111e,0x2d05a9298840d0556677030d562d555,0xd1911972d470d31190b1aa2b552d4515,0xb6a58929a0d1990d182d3e3d29d3d580,0x19b0d492d104d19297baa2b562d45154,0xbda611c2d1924d18814d29a2d5c0d191,0xd101d11f0d1e0d13398b171109aa129b,0x130931d3298b70d310621d3008a30011,0x2ea077725a451d3d2d3f7d03977341d3,0x961d23e0d34d7719b0d41972d477210d,0x980dfb7b27b22212d1e288e2d37708d1,0x81d1919223954d3941d10e3919c0d191,0x61d20f0d555a2d55d3d58e63939a1d18,0x713d309093296633228864d0550961e2,0xd3e2ddb334bb2d382d36903fa3003983,0x96963dbb353d36969343d03823d69081,0x9391d99e90e69d0d69040de9020d0f,0x7713a3d092b1296883de9873d696964d,0xa1d3a113bd2d1124d11150d5b132d139,0xba9ac91155d9b184db6d11183b73d10b,0x1b2b13a44d499a19a90d17960d2b79bb,0xd1e21e7391e7397b3d3a4b23db6d103d,0x919220973b11d19c2d1919a0d1922200,0x2b1b4b33d1]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_7 : 17 = s18_d_7.length := by decide +kernel
def s18_d_8 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelNA s18_T 8 s18_d_8 := levelStepA_fast (nl := 17) (nx := s18_x_7) (decHints s18_P 36 [0xa0e09d90909c9096f9765a688909a909,0x8a7888f1d0909e1d6c3d39739ba780]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 9 := lowSearchA s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 12225489209634957737
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceDA := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[[],[1]],[0,3,5,7],[1,2,4,6])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [1,8,32,128]
def s19_QM : List Nat := [2,4,16,64]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 0 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,4,2,7,3]]
def s19_d_2 : List (List Nat) := decSt W_tab 133 [0xaf2,0x17c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelNA s19_T 2 s19_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelNA_nil s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_2 : 2 = s19_d_2.length := by decide +kernel
def s19_d_3 : List (List Nat) := decSt W_tab 133 [0x5ad23,0xaeb,0x4736,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelNA s19_T 3 s19_d_3 := levelStepA_fast (nl := 2) (nx := s19_x_2) (decHints s19_P 3 [0x80]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 4 = s19_d_3.length := by decide +kernel
def s19_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 6 [0x548120]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 5 := lowSearchA s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9765923333140350855
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceDA := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[[],[0]],[0,1,2,7],[3,4,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [1,2,4,128]
def s20_QM : List Nat := [8,16,32,64]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 0 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,4,6,2,3]]
def s20_d_2 : List (List Nat) := decSt W_tab 133 [0xd1,0x6c8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelNA s20_T 2 s20_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelNA_nil s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_2 : 2 = s20_d_2.length := by decide +kernel
def s20_d_3 : List (List Nat) := decSt W_tab 133 [0x4630,0x92,0x462e,0x11575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelNA s20_T 3 s20_d_3 := levelStepA_fast (nl := 2) (nx := s20_x_2) (decHints s20_P 3 [0x81]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 4 = s20_d_3.length := by decide +kernel
def s20_d_4 : List (List Nat) := decSt W_tab 133 [0x472f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelNA s20_T 4 s20_d_4 := levelStepA_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 6 [0x843021]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 5 := lowSearchA s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 9841359777967605907
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SlicePropA s21_R s21_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SlicePropA s21_R s21_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SlicePropA s21_R s21_T (71777214294589695,5,[0,2,1]) := mkSliceA (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SlicePropA s21_R s21_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(17361641481138401520,5,[0,1,3]),(71777214294589695,5,[0,2,1]),(1085102592571150095,5,[0,1,3])]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,0)]),(1,[(2,1,0)]),(0,[]),(2,[(2,2,0)]),(3,[]),(2,[]),(1,[])]
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[]],[0,1,4,7,11,15],[2,3,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [1,2,16,128,2048,32768]
def s21_QM : List Nat := [4,8,32,64,256,512,1024,4096,8192,16384]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 7 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[2,4,5,0,1,3,6,7,8]]
def s21_d_5 : List (List Nat) := decSt W_tab 133 [0x381870c9,0x6bf825]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelNA s21_T 5 s21_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 6 [0x583883]) s21_cfg (LevelNA_nil s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 2 = s21_d_5.length := by decide +kernel
def s21_d_6 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelNA s21_T 6 s21_d_6 := levelStepA_fast (nl := 2) (nx := s21_x_5) (decHints s21_P 17 [0x2811870061128114e0]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 7 := lowSearchA s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 12155119391699085487
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceDA := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[],[0,1,2,3,5,7,11,13,15],[4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [1,2,4,8,32,128,2048,8192,32768]
def s22_QM : List Nat := [16,64,256,512,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_4 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelNA_nil s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 5 := lowSearchA s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 9836049600660679423
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SlicePropA s23_R s23_T (217020518514230019,4,[0,3,4]) := mkSliceA (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SlicePropA s23_R s23_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SlicePropA s23_R s23_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SlicePropA s23_R s23_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceDA := [(17361641481138401520,6,[0,1,3,4]),(217020518514230019,4,[0,3,4]),(3472328296227680304,4,[0,3,4]),(1085102592571150095,6,[0,1,3,4]),(14757395258967641292,5,[0,2,3,4])]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0),(2,3,0)]),(1,[]),(2,[]),(0,[]),(3,[(0,0,2)]),(0,[(1,0,2)]),(3,[]),(0,[(1,2,3)]),(4,[]),(3,[(2,0,0)]),(0,[(2,0,0)]),(0,[(2,2,0)]),(3,[(2,2,0)]),(3,[(2,3,0)]),(0,[(2,3,0)])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[[]],[0,1,3,4,6,9,13,23,27],[8,12,16,19,20,21,22,25,26])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [1,2,8,16,64,512,8192,8388608,134217728]
def s23_QM : List Nat := [256,4096,65536,524288,1048576,2097152,4194304,33554432,67108864]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 15 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,6,8,3,15,9,12,13,16,2,17,18,19,20,21,22],[25,26,27,28,29,23,24,10,11,30,31,14,0,4,5,7],[32]]
def s23_d_4 : List (List Nat) := decSt W_tab 133 [0x6c32dd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 1 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := decSt W_tab 133 [0x5dac6f31,0x5e761ad8f,0x5dac6c0f,0x5d64e52d,0x3817ec51,0x5dac71c6,0x5d6acf9c,0x381dd6c0,0x5dac67cd,0x5dac790c,0x5dac69fd,0x5d656d4b,0x3818746f,0x5d64e423,0x3817eb47,0x1d24b296ec,0x1336a2cd,0x3836f0d5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := levelStepA_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 2 [0x44a]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 18 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := decSt W_tab 133 [0x5dac665c,0x30aa91b25a,0x33124eba93,0x30aa91b259,0x31135bf26a0,0x5dac71bf,0x30baf900a9,0xd5888ebae9,0x30aa91b250,0x5dac6762,0x5dac665a,0x30aa91b24f,0x5d6569a8,0x30aa91b255,0x381870cc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelNA s23_T 6 s23_d_6 := levelStepA_fast (nl := 18) (nx := s23_x_5) (decHints s23_P 94 [0x108b1082b05a438fb0eb001984000,0x15f99b5f9db5cb3214b0d93869005908,0x67b664b61a3b18b908910802228fb589,0x8fb70ba918773b3a8a779322a0a0b991]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 15 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelNA s23_T 7 s23_d_7 := levelStepA_fast (nl := 15) (nx := s23_x_6) (decHints s23_P 36 [0x2888db1113112590201118888b111240,0x8889911fb]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 8 := lowSearchA s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 9259544936477393679
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s24_B s21_B s21_L (by decide +kernel)
def s24_Z : List SliceDA := [(12297829382473034410,7,[1,2,3,4])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[0,2,8,9,15,23],[4,7,10,11,14,16,19,21,22,25])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [1,4,256,512,32768,8388608]
def s24_QM : List Nat := [16,128,1024,2048,16384,65536,524288,2097152,4194304,33554432]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelNA s24_T 7 s24_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x10fe0]) s24_cfg (LevelNA_nil s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 8 := lowSearchA s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 12249133468461410813
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (3689348814741910323,5,[2,0,3]) := mkSliceA (w := 0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceDA := [(3689348814741910323,5,[2,0,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[0,2,3,4,5,6,7,8,11,13,15],[1,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [1,4,8,16,32,64,128,256,2048,8192,32768]
def s25_QM : List Nat := [2,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 1 31 11 5 32 1162219258676257 36028797018963967 s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelNA s25_T 5 s25_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x5e0]) s25_cfg (LevelNA_nil s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 6 := lowSearchA s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 9836912390871169971
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceDA := [(12297829382473034410,6,[1,2,3,4])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[0,4,7,8,11,13,16,31],[2,3,6,10,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1,16,128,256,2048,8192,65536,2147483648]
def s26_QM : List Nat := [4,8,64,1024,1048576,16777216,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelNA s26_T 6 s26_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelNA_nil s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 7 := lowSearchA s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 553669727519442863
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s27_B s5_B s5_L (by decide +kernel)
def s27_Z : List SliceDA := [(14757395258967641292,5,[0,2,3])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[],[0,1,2,3,5,7,8,9,10],[4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [1,2,4,8,32,128,256,512,1024]
def s27_QM : List Nat := [16,64,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelNA s27_T 5 s27_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelNA_nil s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 6 := lowSearchA s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 9768175167314298767
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s28_B s3_B s3_L (by decide +kernel)
def s28_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[],[0,1,2,3,7,8,9,10,15],[4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [1,2,4,8,128,256,512,1024,32768]
def s28_QM : List Nat := [16,32,64,2048,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := decSt W_tab 133 [0x6bf926]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelNA s28_T 5 s28_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x7e0]) s28_cfg (LevelNA_nil s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 6 := lowSearchA s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 9841397298801912499
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SlicePropA s29_R s29_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SlicePropA s29_R s29_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SlicePropA s29_R s29_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SlicePropA s29_R s29_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SlicePropA s29_R s29_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SlicePropA s29_R s29_T (47851476196393130,5,[2,1,4]) := mkSliceA (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SlicePropA s29_R s29_T (1085102592571150095,7,[0,3,1,4]) := mkSliceA (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SlicePropA s29_R s29_T (71777214294589695,6,[0,2,1,4]) := mkSliceA (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SlicePropA s29_R s29_T (723401728380766730,5,[3,1,4]) := mkSliceA (w := 1) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SlicePropA s29_R s29_T (3472328296227680304,5,[0,3,4]) := mkSliceA (w := 4) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SlicePropA s29_R s29_T (71776119077928960,5,[0,2,1]) := mkSliceA (w := 16) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SlicePropA s29_R s29_T (67555025218437360,5,[0,1,4]) := mkSliceA (w := 4) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceDA := [(3689348814741910323,6,[0,2,3,4]),(12297829382473034410,6,[1,2,3,4]),(17361641481138401520,7,[0,1,3,4]),(18446462603027742720,7,[0,1,2,3]),(12297641735351828480,5,[1,2,3]),(47851476196393130,5,[2,1,4]),(1085102592571150095,7,[0,3,1,4]),(71777214294589695,6,[0,2,1,4]),(723401728380766730,5,[3,1,4]),(3472328296227680304,5,[0,3,4]),(71776119077928960,5,[0,2,1]),(67555025218437360,5,[0,1,4])]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)]),(1,[(2,0,0)]),(2,[(0,0,3),(2,1,0)]),(3,[]),(4,[(2,0,0)]),(5,[(2,1,0)]),(2,[(1,1,2),(2,4,0)]),(0,[(2,0,0)]),(1,[]),(0,[]),(6,[(2,0,0),(2,2,0)]),(7,[(2,2,0)]),(0,[(2,2,0)]),(7,[]),(6,[(2,2,0),(2,1,0)]),(3,[(2,1,0),(2,3,0)]),(4,[]),(8,[]),(5,[]),(9,[]),(6,[]),(2,[]),(10,[]),(6,[(2,2,0)]),(3,[(2,1,0)]),(11,[])]
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[[]],[1,5,7,9,11,17,20,27,31],[3,8,19,21,22,25,26,28,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,32,128,512,2048,131072,1048576,134217728,2147483648]
def s29_QM : List Nat := [8,256,524288,2097152,4194304,33554432,67108864,268435456,536870912]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 26 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[18,8,9,13,17,20,19,3,16,1,22,5,25,11,24,26],[28,29,0,2,4,7,12,21,27,6,10,14,15,23,30]]
def s29_d_6 : List (List Nat) := decSt W_tab 133 [0x3817eee7,0x30aa91b26e,0x5dac69fd,0x5d64e423]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelNA s29_T 6 s29_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 27 [0x93985bc9398812b1919881b8198888a9,0x87b39323]) s29_cfg (LevelNA_nil s29_T 5) rfl rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 4 = s29_d_6.length := by decide +kernel
def s29_d_7 : List (List Nat) := decSt W_tab 133 [0x381870d0,0x31aff37e30,0x5dac6762,0x5dac665a,0x5d6569a8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelNA s29_T 7 s29_d_7 := levelStepA_fast (nl := 4) (nx := s29_x_6) (decHints s29_P 115 [0x84479a911090984408444e108480e09,0x908447e129cb362078886361e2010302,0x962b66e20909084489d95108448480e0,0x6969995966891952bb592e6190b69195,0x294949fbe90053491b0e29495b5e06e3,0x29]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_7 : 5 = s29_d_7.length := by decide +kernel
def s29_d_8 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelNA s29_T 8 s29_d_8 := levelStepA_fast (nl := 5) (nx := s29_x_7) (decHints s29_P 34 [0x99289177558557770a25577971355512,0x77fb355]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 9 := lowSearchA s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 8448200673199
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SlicePropA s30_R s30_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceDA := [(14757395258967641292,6,[0,2,3,4])]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[0,3,5,9,10],[4,11,13,14,16,21,26])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [1,8,32,512,1024]
def s30_QM : List Nat := [16,2048,8192,16384,65536,2097152,67108864]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 1 127 5 7 128 270549121 34359738367 s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelNA s30_T 6 s30_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 2 [0xae0]) s30_cfg (LevelNA_nil s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 7 := lowSearchA s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 9241246795244208383
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s31_B s28_B s28_L (by decide +kernel)
def s31_Z : List SliceDA := [(12297829382473034410,6,[1,2,3,4])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[],[0,3,6,7,15,18,20,31],[8,11,13,14,22,23,26,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [1,8,64,128,32768,262144,1048576,2147483648]
def s31_QM : List Nat := [256,2048,8192,16384,4194304,8388608,67108864,1073741824]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := decSt W_tab 133 [0x5dac675b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 2 [0xbe0]) s31_cfg (LevelNA_nil s31_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 7 := lowSearchA s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 11720338787061924367
def s32_R : List Nat := [0,1,2,3,4,5]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,0,8),(4,13,29),(5,3,35)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOKA s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SlicePropA s32_R s32_T (18446744069414584320,9,[4,0,2,3,1]) := mkSliceA (w := 32) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SlicePropA s32_R s32_T (16557098926080,5,[0,3,1]) := mkSliceA (w := 32) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SlicePropA s32_R s32_T (4294967295,9,[0,4,3,2,1]) := mkSliceA (w := 0) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SlicePropA s32_R s32_T (9838113388281462784,5,[2,3,5]) := mkSliceA (w := 19) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SlicePropA s32_R s32_T (14757170082422194176,7,[0,2,5,3]) := mkSliceA (w := 18) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SlicePropA s32_R s32_T (38281180957114504,5,[4,2,5]) := mkSliceA (w := 3) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SlicePropA s32_R s32_T (3689348814741910323,8,[0,4,5,3,2]) := mkSliceA (w := 0) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SlicePropA s32_R s32_T (14757395258967641292,8,[4,0,2,5,3]) := mkSliceA (w := 2) s32_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SlicePropA s32_R s32_T (47850746051952640,5,[5,2,1]) := mkSliceA (w := 17) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SlicePropA s32_R s32_T (2863267840,5,[3,2,1]) := mkSliceA (w := 17) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SlicePropA s32_R s32_T (12297829382473034410,7,[4,2,3,5,1]) := mkSliceA (w := 1) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SlicePropA s32_R s32_T (18446462603027742720,9,[0,2,5,3,1]) := mkSliceA (w := 16) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SlicePropA s32_R s32_T (281470681808895,7,[0,5,3,1,2]) := mkSliceA (w := 0) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SlicePropA s32_R s32_T (57420895262343168,5,[0,5,2]) := mkSliceA (w := 18) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SlicePropA s32_R s32_T (1085086035219578880,5,[0,3,1]) := mkSliceA (w := 48) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_15 : SlicePropA s32_R s32_T (2290649224,5,[4,2,3]) := mkSliceA (w := 3) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_16 : SlicePropA s32_R s32_T (71776119061217280,5,[0,2,1]) := mkSliceA (w := 48) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_17 : SlicePropA s32_R s32_T (57421771422302208,5,[4,0,2]) := mkSliceA (w := 34) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_18 : SlicePropA s32_R s32_T (71777214294589695,7,[4,0,5,2,1]) := mkSliceA (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_19 : SlicePropA s32_R s32_T (4294901760,7,[0,3,2,1]) := mkSliceA (w := 16) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_20 : SlicePropA s32_R s32_T (18446462598732840960,7,[0,2,3,1]) := mkSliceA (w := 48) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_21 : SlicePropA s32_R s32_T (3435921408,5,[0,2,3]) := mkSliceA (w := 18) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_22 : SlicePropA s32_R s32_T (14757170078986272768,5,[0,2,3]) := mkSliceA (w := 50) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceDA := [(18446744069414584320,9,[4,0,2,3,1]),(16557098926080,5,[0,3,1]),(4294967295,9,[0,4,3,2,1]),(9838113388281462784,5,[2,3,5]),(14757170082422194176,7,[0,2,5,3]),(38281180957114504,5,[4,2,5]),(3689348814741910323,8,[0,4,5,3,2]),(14757395258967641292,8,[4,0,2,5,3]),(47850746051952640,5,[5,2,1]),(2863267840,5,[3,2,1]),(12297829382473034410,7,[4,2,3,5,1]),(18446462603027742720,9,[0,2,5,3,1]),(281470681808895,7,[0,5,3,1,2]),(57420895262343168,5,[0,5,2]),(1085086035219578880,5,[0,3,1]),(2290649224,5,[4,2,3]),(71776119061217280,5,[0,2,1]),(57421771422302208,5,[4,0,2]),(71777214294589695,7,[4,0,5,2,1]),(4294901760,7,[0,3,2,1]),(18446462598732840960,7,[0,2,3,1]),(3435921408,5,[0,2,3]),(14757170078986272768,5,[0,2,3])]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SlicePropA s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_22
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,3),(0,2,0),(2,6,0),(0,7,5)]),(1,[(2,1,0)]),(2,[(2,0,0),(2,3,0),(0,6,4),(1,7,5)]),(3,[]),(4,[]),(5,[(0,1,0)]),(1,[(0,0,2)]),(5,[(2,1,0)]),(6,[(2,4,0)]),(6,[]),(7,[(2,2,0)]),(8,[]),(9,[]),(10,[(2,1,0)]),(0,[(0,1,4),(1,2,3),(0,1,6)]),(7,[]),(5,[]),(6,[(1,4,3),(0,5,1)]),(10,[]),(0,[(0,1,4),(1,2,3),(2,6,0)]),(2,[(0,0,4),(0,3,1),(2,6,0)]),(6,[(0,4,1),(2,5,0)]),(2,[(0,0,4),(0,3,1),(2,3,0)]),(6,[(0,4,1),(2,4,0)]),(6,[(0,4,1),(2,3,0)]),(2,[(0,0,4),(0,3,1),(2,2,0)]),(6,[(2,0,0)]),(6,[(2,0,0),(2,4,0)]),(11,[(0,0,4),(2,0,0),(2,1,0)]),(2,[(0,0,4),(2,0,0),(2,3,0)]),(6,[(2,3,0)]),(11,[(0,0,4),(2,1,0)]),(6,[(2,4,0),(2,3,0)]),(11,[(0,0,4),(2,1,0),(2,3,0)]),(2,[(0,0,4),(2,3,0),(2,2,0)]),(11,[]),(1,[(2,0,0)]),(12,[]),(1,[(2,2,0)]),(13,[]),(1,[]),(2,[(0,0,2),(1,3,2),(0,3,1)]),(2,[(0,0,2),(1,3,2),(0,6,1)]),(2,[(0,0,2),(1,3,2),(2,3,0)]),(2,[(0,0,2),(1,3,2),(2,6,0)]),(2,[(0,0,2),(0,3,1),(1,6,2)]),(2,[(0,0,2),(0,3,1),(2,6,0)]),(2,[(0,0,2),(0,3,1),(2,3,0)]),(2,[(0,0,2),(2,3,0),(0,6,4)]),(0,[(1,1,3),(0,2,0),(2,6,0)]),(2,[(0,3,1),(2,5,0)]),(0,[(1,1,3),(0,2,0),(2,2,0)]),(2,[(0,3,1),(2,3,0)]),(0,[(1,1,3),(2,2,0),(0,6,5)]),(0,[(1,1,3),(2,2,0),(0,6,4)]),(2,[(2,3,0),(0,5,4)]),(14,[]),(15,[]),(2,[(1,3,2),(0,0,5),(0,5,1)]),(2,[(1,3,2),(0,0,5),(0,6,1)]),(2,[(1,3,2),(0,0,5),(0,3,1)]),(2,[(1,3,2),(0,0,5),(2,6,0)]),(2,[(1,3,2),(0,0,5),(2,3,0)]),(16,[]),(0,[(1,2,3),(2,1,0),(2,5,0)]),(0,[(1,2,3),(2,4,0),(2,5,0)]),(2,[(0,3,1),(1,5,2),(0,0,6)]),(7,[(0,2,0),(2,5,0)]),(2,[(0,3,1),(2,0,0),(2,5,0)]),(7,[(0,2,0),(2,2,0)]),(2,[(0,3,1),(2,0,0),(2,3,0)]),(6,[(0,4,1),(2,0,0)]),(2,[(0,3,1),(2,0,0),(2,4,0)]),(2,[(0,3,1),(2,0,0),(2,2,0)]),(2,[(0,3,1),(2,4,0),(2,5,0)]),(2,[(0,3,1),(2,4,0),(2,3,0)]),(2,[(0,3,1),(2,4,0),(2,2,0)]),(2,[(0,3,1),(2,5,0),(0,6,0)]),(2,[(0,3,1),(2,5,0),(2,2,0)]),(2,[(0,3,1),(2,3,0),(2,2,0)]),(11,[(2,0,0),(2,1,0)]),(2,[(2,0,0),(2,3,0),(0,6,4)]),(11,[(2,0,0),(1,5,4),(2,1,0)]),(2,[(2,0,0),(1,5,4),(2,3,0)]),(11,[(2,0,0),(2,4,0),(2,1,0)]),(2,[(2,0,0),(2,4,0),(2,3,0)]),(6,[(2,0,0),(2,3,0)]),(11,[(2,0,0),(2,1,0),(0,6,4)]),(11,[(2,0,0),(2,1,0),(2,3,0)]),(2,[(2,0,0),(2,3,0),(2,2,0)]),(11,[(2,4,0),(2,1,0)]),(11,[(2,4,0),(2,1,0),(2,3,0)]),(2,[(2,4,0),(2,3,0),(2,2,0)]),(11,[(2,1,0),(0,5,0),(0,6,4)]),(0,[(2,2,0),(0,5,1),(1,6,3)]),(11,[(2,1,0),(2,3,0)]),(2,[(2,3,0),(0,5,4),(2,2,0)]),(0,[(0,1,4),(1,2,3)]),(17,[]),(6,[(0,4,1)]),(2,[(0,0,4),(0,3,1)]),(0,[(0,1,4),(0,2,0)]),(2,[(0,0,4),(2,3,0)]),(0,[(0,1,4),(2,2,0)]),(2,[(0,0,4),(2,2,0)]),(18,[]),(2,[]),(0,[]),(2,[(0,0,3),(0,5,1)]),(6,[(0,0,4)]),(2,[(2,2,0)]),(19,[]),(20,[]),(2,[(2,3,0)]),(2,[(0,0,2),(1,3,2)]),(2,[(0,0,2),(0,3,1)]),(6,[(0,0,3)]),(2,[(0,0,2),(2,3,0)]),(11,[(0,0,3),(2,1,0)]),(0,[(1,1,3),(0,2,0)]),(6,[(1,0,3)]),(0,[(1,1,3),(2,2,0)]),(11,[(1,0,3),(2,1,0)]),(6,[(0,0,1)]),(2,[(0,0,1),(2,3,0)]),(2,[(0,0,1),(2,2,0)]),(21,[]),(2,[(1,4,3),(0,3,1)]),(22,[]),(2,[(1,4,3),(2,3,0)]),(2,[(1,3,2),(0,0,5)]),(0,[(1,2,3),(0,1,5)]),(2,[(1,3,2),(0,3,1)]),(2,[(1,3,2),(0,5,1)]),(0,[(1,2,3),(2,1,0)]),(0,[(2,1,0)]),(6,[(1,4,3)]),(0,[(1,2,3),(2,4,0)]),(2,[(1,3,2),(2,3,0)]),(0,[(1,2,3),(2,5,0)]),(11,[(1,1,3),(2,5,0)]),(2,[(1,3,2),(2,5,0)]),(2,[(0,3,1),(1,4,5)]),(2,[(0,3,1),(1,5,2)]),(2,[(0,3,1),(2,0,0)]),(0,[(0,2,0),(2,1,0)]),(2,[(0,3,1),(2,4,0)]),(0,[(0,2,0),(2,4,0)]),(0,[(0,2,0),(2,3,0)]),(2,[(0,3,1),(2,2,0)]),(2,[(2,0,0),(2,3,0)]),(0,[(2,1,0),(2,2,0)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,4,0),(2,3,0)]),(0,[(2,4,0),(2,2,0)]),(2,[(2,3,0),(0,5,0)]),(2,[(2,3,0),(2,2,0)]),(0,[(2,2,0),(2,3,0)]),(2,[(0,0,4)]),(11,[(0,0,4)]),(0,[(0,1,4)]),(2,[(0,0,3)]),(2,[(0,0,2)]),(0,[(1,1,3)]),(2,[(0,0,1)]),(0,[(0,1,0)]),(2,[(1,4,3)]),(0,[(1,4,2)]),(2,[(1,3,2)]),(0,[(1,2,3)]),(11,[(1,1,3)]),(2,[(0,3,1)]),(0,[(0,2,0)]),(2,[(2,0,0)]),(11,[(2,0,0)]),(2,[(2,4,0)]),(0,[(2,4,0)]),(11,[(2,1,0)]),(0,[(2,2,0)]),(0,[(2,3,0)]),(11,[(2,3,0)])]
def s32_t : TabsA := (s32_C.map (mkCutA s32_Z),[[]],[0,1,3,9,29,31,33,34,41,48,50,53,57,63],[4,5,7,8,11,12,13,15,21,23,27,28,35,37,38,39,42,45,47,51,52,56,59,62])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsPA s32_R s32_T s32_t := mkTabsPA (cutsGoodA s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [1,2,8,512,536870912,2147483648,8589934592,17179869184,2199023255552,281474976710656,1125899906842624,9007199254740992,144115188075855872,9223372036854775808]
def s32_QM : List Nat := [16,32,128,256,2048,4096,8192,32768,2097152,8388608,134217728,268435456,34359738368,137438953472,274877906944,549755813888,4398046511104,35184372088832,140737488355328,2251799813685248,4503599627370496,72057594037927936,576460752303423488,4611686018427387904]
def s32_C16 := toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfgA s32_R s32_T s32_E s32_t 181 16777215 14 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s32_PM s32_QM s32_C16 := mkDagCfgA s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[16,40,3,18,11,7,4,105,37,36,1,57,6,39,8,15],[38,13,35,98,9,5,10,12,106,111,56,107,112,113,63,99],[126,183,191,205,187,188,26,30,197,80,156,184,185,190,193,194],[195,196,199,201,202,207,128,181,182,186,189,27,32,200,203,95],[198,204,206,212,150,21,23,192,208,209,102,213,215,220,229,230],[236,237,238,245,256,261,262,139,24,31,67,69,210,211,90,110],[214,218,219,117,221,223,121,227,228,231,234,239,130,240,242,244],[246,247,248,249,250,251,252,253,254,135,257,258,263,148,152,153],[158,168,173,179,17,50,52,55,216,217,222,224,225,232,233,235],[241,255,259,260,277,282,284,285,287,288,292,293,295,296,304,305],[306,308,310,312,174,14,28,33,53,71,78,79,82,84,88,91],[93,94,96,97,100,104,109,118,226,122,243,133,134,136,140,266],[267,269,270,271,275,144,276,278,281,145,283,146,286,290,291,149],[297,298,299,300,303,307,151,309,311,155,315,318,319,320,159,164],[166,169,171,175,177,180,0,2,19,20,22,25,29,34,41,42],[43,44,45,46,47,48,49,51,54,58,59,60,61,62,64,65],[66,68,70,72,73,74,75,76,77,81,83,85,86,87,89,92],[101,103,108,114,115,116,119,120,123,124,125,127,129,131,132,137],[138,264,141,265,142,268,143,272,273,274,279,280,147,289,294,301],[302,154,313,314,316,317,157,321,160,161,162,163,165,167,170,172],[176,178]]
def s32_d_6 : List (List Nat) := decSt W_tab 133 [0x3c2d998939,0x3a5b1672bf,0x3a5b128e49,0x3a80a45497,0x3a80ab13bc,0x3a5b12a311,0x3a5b12ca9b,0x3a5c9dac66,0x3a5b0fd4aa,0x3a35e9c0fd,0x3b03110f74,0x3a5b105973,0x3a5de079a1,0x3a60d02e88,0x3a5b105cc8,0x3a5b198a0c,0x3a5ca46bd7,0x3a60d0322b,0x3a5b11b741,0x3a5c9c990c,0x3a36307893,0x3b0357c70a,0x3a5b0fd3a0,0x3a35e936cb,0x3b03108542,0x3a5b0fe385,0x3a362e9c2a,0x3a80a4be47,0x3a80a45285,0x3a80a67a43,0x3a80bab952,0x3a817d6348]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelNA s32_T 6 s32_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s32_P 3 [0x88ebd]) s32_cfg (LevelNA_nil s32_T 5) rfl rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 32 = s32_d_6.length := by decide +kernel
def s32_d_7 : List (List Nat) := decSt W_tab 133 [0x3a6450da1f,0x3a80b61f06,0x3a5b0fdf77,0x3a5b380c15,0x1e65c818b56e,0x3a80a45b12,0x1ecf6ad0ad19,0x1ed13d57a809,0x3c2d997cc1,0x1e65c818f3c0,0x1e64d55cd61b,0x3a6be35d7d,0x1f133e473c0c,0x3a5b128784,0x3a5b0fd49c,0x3a5c9ab667,0x3a374dbd86,0x1e64d55fcc08,0x3a80a78f63,0x1e64d55cd61f,0x1e64b036b81a,0x1e64d583b111,0x3a8083a85d,0x1e64d55d5af7,0x3a5b1069a5,0x3a5b0fdf75,0x3a362e9887,0x1e64d5c88683,0x1e54710c2500,0x1e548224c77f,0x1e64db64fc03,0x1e64d55d5af9,0x1ecf470c6d54,0x1ed13d10ab60,0x1e65c83cdcdb,0x1e64b07b924e,0x1e56fdcf2873,0x1f131a82fc47,0x1e514f7e44e6,0x1e521ca59dad,0x1e64d5854faf,0x1f9134b38a83,0x1f91363e6c4e,0x1e64d55d5ad3,0x1e673d1aa994,0x1e64d5c88531,0x1e514f7e445f,0x3a5f8c4a6d,0x3a5b7fd5fb,0x3a5b380b0b,0x3a6dde8569,0x3a5b1281ef,0x3a80a4a8fa,0x3b4dd11290,0x1e64d82a830f,0x3a5ddd86b0,0x3baac741be,0x3a80a9b82b,0x3a832ac211,0x1f43b0be54da,0x1e514f7e48c0,0x1e51509df62a,0x1e64d55d5ad0,0x1e64d5c88ec1,0x1ecf6ad0ae1f,0x1ecf6ad0ad17,0x1ecf470c6d49,0x1e51509df629,0x1ed13d57a90f,0x1ed13d57a807,0x1ed13d10ab55,0x1f43b0be54d9,0x3c2d997dc7,0x3c2d997cbf,0x3c2d52800d,0x1e65c8197bde,0x1e64d55d5e39,0x1e65c818f2b6,0x1e64d55cd511,0x1e65c8197851,0x1e65c83cd6a0,0x1e64d5c884f4,0x1e64b07b8c97,0x1e64d55d5afa,0x3a5b128242,0x3a6474c023,0x3f17581a7d,0x1e51509df652,0x1f133e473d12,0x1f133e473c0a,0x1f131a82fc3c,0x1e51509df64d,0x1e544bbf2c1e,0x3a60cf6042,0x1e53a3e4cc25,0x1e514f7e3fb4,0x1e521ca5987b,0x3a5b129481,0x1e544bbf2c25,0x3a60cf6049,0x1e53a3e4cc2c,0x3a5b128572,0x3a5b105cba,0x3a5c9b3e85,0x3a374e45a4,0x3a5b0fd392,0x3a5c9ab55d,0x3a374dbc7c,0x3a5b105925,0x1e514f7e48fb,0x3a362e94e4,0x1e521ca59772,0x3b0355e35b,0x1e53ad6aeb46,0x1e64d9da1a24,0x1e64d55d5e3d,0x1e64d5ca68a7,0x1e64d5829cb5,0x1e64d5668b79,0x3a80ae4ed4,0x1e53ad6aeb4d,0x3a6498a1f8,0x1e64d9da1dc7,0x1e64d55eb8ae,0x3a80a67c09,0x1e64b07d6fb0,0x3a80a67a13,0x3a80ca5ff3,0x1e64d55cd515,0x1e64b0362de8,0x1e64d58326df,0x3a80831e2b,0x1e64d55cdea9,0x1e6b06eba9bd,0x1e64b07b976f,0x1e64d5821e23,0x1e6b06ec7803,0x1e64e8289a45,0x1e64d58221fc,0x3a8082195d,0x1e64e8288f6d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelNA s32_T 7 s32_d_7 := levelStepA_fast (nl := 32) (nx := s32_x_6) (decHints s32_P 835 [0x8498492b4988880b2491b21b280b2822,0x4b80e49841b21b242422249495851b49,0xb40830d00801d879f0d6b4955b495649,0x940d494944944b46444949f0d499ad91,0xe2824911d80b2491b21b22282db63494,0xd49cafb649cb0b64921d49848ca2641,0x4d9d9449aa49dae1d649eb490b60e495,0x35991be999831dda5283cd850d403d64,0x841d84913d69aa54fa4956c98e7d5569,0x84192190942221921922988f7d550855,0x429092944429489d9892809892289289,0x4b13b19cd291b10b85981a98590e29d9,0x6908da9c989b1e1d8ecdd1df1d6b15b1,0x119021e0a91921929208d2a69db10dd,0x558989519551913599992a9919199939,0xb2594e229552901550e295895589165,0x49495557b49849580e490b8d9491b228,0x222960d6160d59591d9182e59d959d91,0x298659d92b29591b190b2191961920b2,0xe529fa295191955103e58bea19295929,0xa93dd9a092dd01d1ddf0d09292955012,0xa90b192960d480b19d95dd40d14dd30d,0x9596d989891b1919419d909421944429,0x219196a2929594094591e48989889d90,0x221b2594e2a94292a29117dd689896dd,0x59d92b291b190b219196192e28d9491b,0x928219290b198dd11d09295929298659,0xa123d80d09619840970d224a92221981,0x45e284890d2641e2add19da170d89ddc,0xddd98a0d820b2218d18d228480d81d22,0xd20e19b0d19a0d0920e1990d20e19b,0x8b0dd942d9d91e419c0d1951d120e198,0x91d89a0d09689ddd8923d68961d89cdd,0xd59889ba8951d1689edd898933d60e89,0xed121da9a1dfdd891dd946d9d903d03,0xd50d42929d0d28d298b1d0d16b80d211,0x9aa4292938d29e5d29291bb0d4092928,0xd31d2ea1e91921929291bc0d412938d2,0x99948dbb00d5212d1ed1912a31d02d10,0x31d2019584191920944e2848d55e9359,0xb31d7bc0d548858d5699901e558d551d,0xb55568db1d51919b1d1ea31d19195ed7,0x8d558963de9ba41d59089679868d5504,0x988d294fa98d1b4988d5878d55085557,0x292941d41da8d29f5d2971d41d98d0b4,0x71d2929b1dfa41d1a8d]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_7 : 141 = s32_d_7.length := by decide +kernel
def s32_d_8 : List (List Nat) := decSt W_tab 133 [0x3a80b61e7c,0x1e64d55cd480,0x3a5b0fd727,0x1e65c818a8f6,0x3a5b1281d1,0x3a80a4544d,0x1e64d55cd609,0x3a80a49964,0x3a805ccd6b,0x1e6dde489ef4,0x3a5b10591e,0x1e65c819783e,0x1e64d55d5eae,0x1e64d55cd47e,0x1e64b07b8d90,0x3a5f209876,0x1e536bf156d2,0x3a6cdea340,0x1e64d96e682d,0x1e64db642dbd,0x1e65c7d1ac4d,0x1e51509df623,0xfca62d9800cd7,0x1e64d5c88b1e,0x1f9134b5b43c,0x4389489655,0xfcba2beb55274,0x1e673d1b310f,0x3a5ddd8187,0x1ecf6ace8456,0x3a5b10597e,0x3a5b106155,0x3a5b0fd725,0x3a5b7b8918,0x3a362e9037,0x3a80a44eb8,0x1e65c81e0e5a,0x3a5ddd86a9,0x3a80a9b405,0x3a80a9b488,0x3a832a7a5f,0xfcae0f4d04c63,0x1e64d55d5a97,0x1ecf6ad0ae18,0x1ed13d57a908,0x3c2d997dc0,0x1e65c818a9fc,0x1e65c818a8f4,0x1e65c819783b,0x1e65c7d1ac42,0xfcae0f4d04c62,0x1e64d55d5a96,0x1e5ac7a06f67,0x3a6474c01c,0x1f133e473d0b,0x1e51509df619,0x3a5b1282d7,0x3a5b1281cf,0x3a5b105917,0x3a5c9b3ae2,0x1e51509df618,0x3a374e4201,0x1e64d9d94bde,0xfca62d98007a5,0x1e64d5c885ec,0x3a80a4614a,0x1e64d9d94be5,0x3a80a4523b,0x1e64d55d5e27,0x3a80a52182,0x3a805d5589,0x1e64d55cd4ff,0x3a80a4985a,0x3a805ccc61,0x1e64d55d5a9a,0xfca62d980069c,0x1e64b07b8c01,0x1e64d5c884f8,0x3a80a49664,0x1e64d5c8855f,0x1e64d5c884e3,0x3a80c87c44,0x1e64b07b8cad]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelNA s32_T 8 s32_d_8 := levelStepA_fast (nl := 141) (nx := s32_x_7) (decHints s32_P 2384 [0x1e001d490022ae039392f0d28e8791e0,0x33033393969a2492e87984bc9393922,0x1e301e3220029a26e03920493490049,0x40d1e0c9039390030d4933222e039390,0xa050d00b939621d4dab8d4900ca1e038,0x2421b29a1b27b24f0d27af1d20bb8d4a,0xd27a28ed49449f9ca449f960d42c8d7b,0x28e07e37933c8df900d490d4980d4970,0x6939392200881d08793222e03939270d,0x5b4901d496969b939660e490351d0c98,0x49491b81d0b1e4990d494950d4922d49,0xd494b53e0b494913d0e49849c0d0e0b,0x5b0b49499ed4922d13d494922d22d993,0xd408fe022d4913d4961d5a0d3b6969,0x30004bb9440bb0d1e879044b9d8d4,0x91491d010080aa909091110017384bc9,0x41f91427b241212aed7b2412129a24e0,0x1e030017001f9d0d411a1d2ba2090911,0x9392ba2193e03319331931402d0001e1,0x900e8d0c9e8dc9793920190193019003,0x93e07039208908930892e039396a1d28,0x212002942900293293e0b973d4d0d42,0x331100220002e339393e0333000220,0x8421122481a1a22467a2e21211223939,0x93939000ba9091e009090003e3fb3e3,0x1991991119939390009091100330001e,0x54b5993115a1991e14b50b693b699911,0x780aa9090943d7312d74bc9000300011,0x7832d0ebb9003001b91e7b947853d00,0xa442444a4a41a12d416d0964b94842d0,0x7ded176a48a3d5944432d93d5959ced6,0xaeb10b69f8d5c3d153b42d5b3d153d12,0x24222b3df8d1e535b3db3d5554b51155,0x24826d2281a1a2eed842120920967a2e,0x90939390e091e009092e01e3fb5e37b,0x52336dfed39390909001100330909000,0x69994b5999919d1846d5a1e3dd3d9918,0xb5599315a5a99eb1199e3de3d50b693b,0xe639394e06060002200668212e3d19d4,0x32e020910901393900661100220002,0x920e0ba909091f3d0100481a1100060,0xb33f9844111e2a909444f984400fe22e,0xb300039396e022002ba2002e304d2e3f,0x2a1d21e60fd4e639390062d190022f,0xe139390072d890022a9600039397e022,0x562d9911a93e15511fd14b59930d501f,0x44a906a29be0444d0d4ae01114d572d,0xd62e06066e060600c9002fd6a14d291e,0xe03939660066d491e066000663939656,0xd0010b939685911b91e84bc9024d5916,0x590b8a859288a259656d821211b95976,0xa92d59661e182d21e0d592e60b8a24d8,0x221e0a2d1979022ae03939282d2ce018,0xe9e914fd1e155e966de94e1c91e13939,0x5904fe01e134d5e9e9a2d5796e1e91e1,0x59590034d290879059593e0b9b95992d,0x90986d03734bc954d844d040d170b9b9,0x4d0029d064d044d44d1e011d0080aa90,0x1167a24d85916fd264d32d11ca44d407,0x39d454d183d1da1894d118b2d81a1114,0x1421dc5d1e4d1d4d18b4d4e14859c5d1,0xa9091459109095948591439d10e09444,0x996d41105d59f4d409091140909110b,0xd392f4d4b4d49d1900b2d5e030001109,0x90084d5e0c97959d049d425d0c2d0715,0x6db959a6d035d07b939605d59c4d7fdb,0x2d77e10b698fd19974d42d50d171171b,0x9b9496d42b94d6e0774177101181b0bc,0x29754bc93abe4df2d417b940bd2d007b,0x4d52976dafd9b6bfbaa80aa9a969d091,0x10e092f2d69d81b0b25d7f2d29f2d29a,0xe0984210922481a1a2242a967a222092,0xe60b8a8596661e092eb8a2596bfd8210,0x960d18a89d596611090979d21e0d592,0x99d81a1e1a91090967a109efd2dfd93d,0xa4a21a42c9d2800f209682218b9d1098,0xe9d24222d9d7b2242192ba192270d224,0x979d2191ad7b2420ad2820f2f9d22848,0x1ad19419f9b2d419f999d427b2482d21,0x67a2e6d9df9f6d4e6d192ad19d6d2a92,0xb8aa9d5923ad8a2592892a1d891e67a6,0x894ad89d6d2a9640fe0d590b8a84d590,0xdd1d1e0ba93e0950f093ad8a17d5907d,0xda9096e123dd1d1e18b11ba3d1123d80,0x3d90de1d1e1a96e185ad114add1d5be9,0xd5bc6da97e133de1d1e1ab11b52d1113,0x2e481a1a4414096592411827d1107de1,0x6a0b5ad59455d6a4494d4b9d45945959,0x4294d0d29400dbb47ad6a42942945944,0x6a296a295955d92d592989d59294855d,0x3319355d6a37d296ad2917d59f6d4a94,0xaa9090960f07c9d87984bc90304d2319,0xd12a47d15b26b357d133920147d03080,0xb6910d9ad998ad199c6d5c1d19991981,0x4b599a0d59911995a2a2a99151be9e93,0x7e3c1d10d553599c1dc1d999962d1999,0x3922008aad08793222e039392f9d28e0,0xdcad0303939280f270f000ad3e03e339,0x30222e039392d6d200fe08b2e0392057,0x220e1900eaea1919339392200867d790,0x19c2d5a2d195191910dcad99aad15d39,0x955dad31d199919190b67d11e19e6d19,0xd199910d10d4b599bad599191910d0e1,0x7d519930e19ead19510d55c1d51955ea,0x465d65d4f6d40bfe0c1d1910d1997d57,0xfadc9793be965d65d440b87d0070304,0x98935d575d895891e69e9b939660e890,0xe89550bd690b6989894b67d11e8907d8,0x5575d75d572d89554e690b69898963d0,0x3d89b7d577d51695b69898990f89563d,0x7905959b9b95917d599e0cbde075d896,0xf73994bc9c9a0fb9b959590ba7d0078,0xd311b6d11bd11199151d80aa9a92a09b,0x27dd2d554297fa5a517f2d112bd1bb57,0x73d4429290fafa2902bd20d529745d29,0xe2937d292934d2952920d29529b0db9,0x4e1eb1eb1d0f50b6969c0f29292b87d1,0x1eb112e69115bcb8ad147d11bd111c0d,0xe18ab7b9adc9169695e1db1e12bc3d8e,0xd11555751e151555e1eb1eb10b694b51,0xd5e571d2954bd15a5a5eb10b694b51e2,0xd20d5292e5f0f20d71d557e0f295571,0xd29561d5292971d292955bd41d53bd52,0xd597d5729152929520d529520d20d514,0x729292e0777b9b9443e020d2971d29b7,0xb942900]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
def s32_x_8 := toC16 s32_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_8 : 83 = s32_d_8.length := by decide +kernel
def s32_d_9 : List (List Nat) := decSt W_tab 133 [0x3a80a44e9a,0x1e64d55d5a87,0x1e64d96d99e7,0x1e64d55d5a90,0x1e673d1a62c9,0x3a5b10590e,0x3a80a9b3fe,0x1e64d564ea45,0x1e65c818a9f5,0x3a5b1282d0,0x1e64d55d5a86,0x3a80a44fa0,0x3a80a44e98,0x1e64d55d5a84,0x3a80a51ddf,0x1e64d55d5a85,0x3a805d51e6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_9 : LevelNA s32_T 9 s32_d_9 := levelStepA_fast (nl := 83) (nx := s32_x_8) (decHints s32_P 941 [0xd30d0385d3969a230301d3ec9f0dc9c9,0x8811d3c93b6390b85d06085d39640d6b,0x91150d178797910c9185d396bd621d0,0x1311f3931230133301d03a10a39a92aa,0xd3112fb11020139211f1d10039020010,0x1e390d21e312e31fb1280d01170d060,0x1d091e3733939200d25e8793c93c9300,0x220033a0d10033222e03a30a0a33fb38,0x3003a0b7787a977751d777797c973939,0xd4b0d771e077000321fb90030073330,0xe3b9394277861d0003772392e7b9392c,0x2ba23313071e8793c93c93070003e374,0xa30a0a33fb3a1d093331f39007073939,0x2092aa0960939392233078d0d0033223,0x61a6012d614a7bd1a3090d3169a081a,0x2d083d132d6b1d353d0941f81a81a43d,0x16d008bd39612d6087906d79017bd1a4,0x952d1a3d06651fb90665e79b939693d6,0x7c973e0770037770008bd3966c3d8797,0x4147173a0b7787a97771e07700879779,0x1d1030d0b9b9447711771e0442e7b9b9,0x716d01095d95d043d430826d0b0d70f,0xdb97417b91436d17170b9059790c959d,0x3d0417bb90a95da9409d0946d19bd19b,0x9640d7a95db961f48872d762d104d0f,0xa93d6124d6094aabd1a1b3b00d166daa,0xd6882d71f81a81a36d181a76d0961a67,0x9d333797933c93abd1a8854d134d09a2,0xd33311d0333a3a330a3a9fb1e303332,0x39282d28e033a5d391e3b1d21e303336,0x394d384d0339392200874d00222e039,0xdc7df3d00390200a3d0ea15d393c7d23,0x4d088a4d0fb323915da5d020a5d39292,0x9632d600070d3e4bc92e79a5d39c7d2d,0xa99b6681fb9066b9396a2d604d00bbd3,0x91c9c9113196d1bbd396605d082ba4d0,0xa0d111e9ca693a10a1a9a91109111717,0xd11162d4e10b6952d1e91e15a1e12b2b,0xd1a6d69135d1e182be4d693b74dae154,0x15a5a2a83d12b91de9da6911cbd111b6,0xd693bb2da911191f15aeb1169eb10b69,0xa970977717797c9737075a1cbd186bf4,0x6d472d7772e07777e07772e00b70a877,0xb9443bc2d1e044b5db91e74777b9b948,0xd042d4080d021d07abb974745d7070b9,0x6ab9b5d464ddbd0b9059c3d0cb073db5,0xb5db9dbd43b1b05d0d4d0a974]) s32_cfg s32_l_8 s32_n_8 rfl (by decide +kernel)
def s32_x_9 := toC16 s32_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_n_9 : 17 = s32_d_9.length := by decide +kernel
def s32_d_10 : List (List Nat) := decSt W_tab 133 [0x3a80a44f99]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_10 : LevelNA s32_T 10 s32_d_10 := levelStepA_fast (nl := 17) (nx := s32_x_9) (decHints s32_P 47 [0xc9ca4bc90e0aa911da988801d79f0dc9,0xa0aa9a90a0aa950da98da0a0aa9a94b,0xa0aa9a9888860d798aaa9a98]) s32_cfg s32_l_9 s32_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowNA s32_R s32_T 11 := lowSearchA s32_B s32_l_10 (by decide +kernel)

def T_raw : Nat := 11720338787061924367
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 11 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 11 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 11) s32_B (by change LowNA s32_R s32_T 11; exact s32_L) h hlt

end PEqualNP.Outside.V_meta_128356__k11

theorem PEqualNP.Outside.V_meta_128356__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11720338787061924367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11720338787061924367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128356__k11.upper, PEqualNP.Outside.V_meta_128356__k11.lower⟩
