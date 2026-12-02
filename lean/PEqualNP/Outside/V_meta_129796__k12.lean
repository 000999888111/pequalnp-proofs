import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129796__k12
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0x3333333333333333,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xffff0000ffff,0xc0c0c0c0c0c0c0c0,0x5555555555555555,0xff000000ff000000,0xf0f00000f0f00000,0xeeeeeeeeeeeeeeee,0xffccffccffccffcc,0xcccc0000cccc0000],[0xfafaaaaafafaaaaa,0xaa00aa00aa00aa00,0x3f3f3f3f3f3f3f3f,0xff33ff33ff33ff33,0xffffff00ffffff00,0xf000f000f000f000,0xff0fff0fff0fff0f,0xffc0ffc0ffc0ffc0,0xcc00cc00cc00cc00,0xfcfcfcfcfcfcfcfc,0xfff0fff0fff0fff0,0xfff00000fff00000,0xcc00cc00cc00cc,0xffccccccffcccccc,0xf0c0f0c0f0c0f0c0,0xfafafafafafafafa],[0xffffccccffffcccc,0xf000f000f000f0,0xf0f0c0c0f0f0c0c0,0xa0a0a0a0a0a0a0a0,0xeeeeaaaaeeeeaaaa,0xffffc0c0ffffc0c0,0xaaaa0000aaaa0000,0xfff0ff00fff0ff00,0xfcfcccccfcfccccc,0xf0f0f000f0f0f000,0xff00cc00ff00cc00,0x8888888888888888,0xff0f0f0fff0f0f0f,0xffaaaaaaffaaaaaa,0xfff0f0f0fff0f0f0,0xff00c000ff00c000],[0xff330000ff330000,0xf0f3f3f0f0f3f3f,0xffaaffaaffaaffaa,0xffffaaaaffffaaaa,0xfcccfcccfcccfccc,0xf333f333f333f333,0xff00aa00ff00aa00,0xffccff00ffccff00,0xeecceecceecceecc,0xaf0faf0faf0faf0f,0xff333333ff333333,0xf0fffff0f0fffff,0xffff00ffffff00ff,0xff000000ff00,0xeaeaeaeaeaeaeaea,0xf3f3f3f3f3f3f3f3],[0xaaeeaaeeaaeeaaee,0xafafafafafafafaf,0xaa22aa22aa22aa22,0xffc0c0c0ffc0c0c0,0xc0c00000c0c00000,0xff000000ff0000,0xffcc0000ffcc0000,0xff00ffffff00ffff,0xffff0f0fffff0f0f,0x3030303030303030,0xffff00ccffff00cc,0xbbbbbbbbbbbbbbbb,0x3333000033330000,0xcfcfcfcfcfcfcfcf,0xff00f000ff00f000,0xbb33bb33bb33bb33],[0xc000c000c000c000,0xfffff0f0fffff0f0,0xccccffffccccffff,0x3333ffff3333ffff,0xe0e0e0e0e0e0e0e0,0x33003300330033,0xcccccc00cccccc00,0x33333300333333,0xffff3333ffff3333,0xffc0ff00ffc0ff00,0xccc0ccc0ccc0ccc0,0xaa00aa00aa00aa,0xffffaa00ffffaa00,0xeeee0000eeee0000,0xaaaa0000aaaa,0xfffff000fffff],[0x505555505055555,0xccffff00ccffff,0xf3f33333f3f33333,0xf0f0fffff0f0ffff,0xf3f0f3f0f3f0f3f,0xf0f0a0a0f0f0a0a0,0xcccc0000cccc,0xfffaaaaafffaaaaa,0xeeeecccceeeecccc,0xffffff00ffffff,0xcc0ccc0ccc0ccc0c,0xccccc0c0ccccc0c0,0x3300330033003300,0x333033303330333,0x3f0f3f0f3f0f3f0f,0x8080808080808080],[0xf0c0c0c0f0c0c0c0,0xf0f00000f0f0,0xc8c8c8c8c8c8c8c8,0xfafa0000fafa0000,0xfcfc0000fcfc0000,0xff0f0000ff0f0000,0x1111111111111111,0xf030f030f030f030,0xc000c000c000c0,0xfaf0faf0faf0faf0,0xf0f0f000f0f0f0,0xc0f0c0f0c0f0c0f0,0xccffccffccffccff,0xfff0fff0fff0fff,0x1111555511115555,0xe0c0e0c0e0c0e0c0],[0xafaf0f0fafaf0f0f,0xcf0fcf0fcf0fcf0f,0xc0c0f0f0c0c0f0f0,0xaaaaffffaaaaffff,0xeac0eac0eac0eac0,0x3f003f003f003f,0xffaaff00ffaaff00,0xfffff000fffff000,0xcfcf0f0fcfcf0f0f,0x2222222222222222,0x1133113311331133,0xf5f55555f5f55555,0xff00cc00ff00cc,0xccc0ccc0ccc0ccc,0xfc00fc00fc00fc,0xeaeac0c0eaeac0c0],[0xf0f000f0f0f000f0,0xcccc0c0ccccc0c0c,0x4444444444444444,0x5050505050505050,0xa2a2a2a2a2a2a2a2,0x5511551155115511,0xee00ee00ee00ee00,0xcccc8888cccc8888,0xeaeaaaaaeaeaaaaa,0xffffcc00ffffcc00,0xfff0ffc0fff0ffc0,0xaaffaaffaaffaaff,0xffa0ffa0ffa0ffa0,0xf0f0a000f0f0a000,0xfaf0aa00faf0aa00,0xff55ff00ff55ff],[0xff00aa00ff00aa,0xff33ff00ff33ff,0xffff00aaffff00aa,0xff88ff88ff88ff88,0xffeeffeeffeeffee,0xee00ee00ee00ee,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a0,0xbbbb3333bbbb3333,0xcccc00cccccc00cc,0xdddd5555dddd5555,0xf0000000f0000000,0xff30ff30ff30ff30,0xff000000ff,0x33ff33ff33ff33ff,0xff008000ff008000],[0xffff8080ffff8080,0xfff0c0c0fff0c0c0,0xfffcccccfffccccc,0xf0f0f000f0f0f,0x2f2f2f2f2f2f2f2f,0xff330000ff33,0xff00ff33ff00ff33,0xffaa0000ffaa0000,0xf0f0fff0f0f0fff,0xc0ccccc0c0ccccc,0xffcfffcfffcfffcf,0xc0c0ccccc0c0cccc,0xfcfcf0f0fcfcf0f0,0x33333f3f33333f3f,0xffccfcccffccfccc,0xffffff0fffffff0f],[0xff50ff50ff50ff50,0xf0f03030f0f03030,0xff33ff00ff33ff00,0x3f3f0f0f3f3f0f0f,0x333300003333,0xf0fff0f0f0fff0f,0xff0faf0fff0faf0f,0xff33bb33ff33bb33,0x3f00ff003f00ff,0x33033300330333,0xff00f000ff00f0,0x55dd55dd55dd55dd,0xf2f2f2f2f2f2f2f2,0x2222aaaa2222aaaa,0x8f8f8f8f8f8f8f8f,0xeeccaa00eeccaa00],[0xecececececececec,0xfa00fa00fa00fa,0xe0e0c0c0e0e0c0c0,0xffcceeccffcceecc,0xf0f0c000f0f0c000,0x3f3f00003f3f0000,0xff3fff3fff3fff3f,0xcceecceecceeccee,0xc0ffc0ffc0ffc0ff,0xccfcccfcccfcccfc,0xffccf0c0ffccf0c0,0xf0f0f0c0f0f0f0c0,0xf0c0f000f0c0f000,0xfcccf000fcccf000,0x3030f0f03030f0f0,0xccc0c0c0ccc0c0c0],[0xafaf0000afaf0000,0xff44ff44ff44ff44,0xf3f30000f3f30000,0xf3f0f3f0f3f0f3f0,0x8c8c8c8c8c8c8c8c,0xaafaaafaaafaaafa,0x5555000055550000,0x3c3c3c3c3c3c3c3c,0xfff55555fff55555,0xaaeaaaeaaaeaaaea,0xfa00aa00fa00aa,0xf0fc00ccf0fc00cc,0xff33f333ff33f333,0xa0aaaaa0a0aaaaa,0xaaffff00aaffff,0xff008800ff008800],[0x2e2e2e2e2e2e2e2e,0xffeeff00ffeeff00,0xff11ff11ff11ff11,0xff00a000ff00a000,0xb3b3b3b3b3b3b3b3,0xfafafa00fafafa00,0xc0c08080c0c08080,0xffffc000ffffc000,0xffc00000ffc00000,0x3f3f00003f3f,0xa0f0a0f0a0f0a0f0,0xcccceeeecccceeee,0xc0c0ffffc0c0ffff,0xccccfcfcccccfcfc,0xfcf0cc00fcf0cc00,0xf0c00000f0c00000],[0xfffff0c0fffff0c0,0xf0f0f3f0f0f0f3f,0x3300ff003300ff,0xcc000000cc0000,0xf0f0c0c0f0f0c0c,0x333f333f333f333f,0xfff00000fff0,0xf00ff000f00ff,0xf0000000f00000,0xffccffc0ffccffc0,0xff0fff00ff0fff,0xcccccc00cccccc,0xaf00af00af00af,0xcfcf0000cfcf0000,0x3333ff333333ff33,0xff22ff22ff22ff22],[0xb0b0b0b0b0b0b0b0,0xbbbb0000bbbb0000,0xff003300ff003300,0x3f003f003f003f00,0xaa0aaa0aaa0aaa0a,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0x55005500550055,0xcc000000cc000000,0xffffffccffffffcc,0x5500550055005500,0xf0fff0fff0fff0ff,0xfcf0fcf0fcf0fcf0,0xefcfefcfefcfefcf,0xbb330000bb330000,0xff3fff00ff3fff],[0x3c3c0c0c3c3c0c0c,0xcc33cc33cc33cc33,0x3333cccc3333cccc,0xff0fff3fff0fff3f,0xf3330000f3330000,0x5111511151115111,0xa222a222a222a222,0xeeceeeceeeceeece,0xaeeeaeeeaeeeaeee,0xf0f08080f0f08080,0xa080a080a080a080,0xeeeeee00eeeeee00,0xfffaff00fffaff00,0x1f3f1f3f1f3f1f3f,0xeecc0000eecc0000,0xffc0eac0ffc0eac0],[0xfff0faf0fff0faf0,0xea00ea00ea00ea00,0xeaea0000eaea0000,0xfcfcc0c0fcfcc0c0,0x303333303033333,0xc0c0c000c0c0c000,0xfcfcfcccfcfcfccc,0xc0c0ffc0c0c0ffc0,0xc0c00000c0c0,0xfefeaaaafefeaaaa,0xfffcff00fffcff00,0xfcfcfc00fcfcfc00,0xfcfc00fcfcfc00fc,0xffeeaaaaffeeaaaa,0xffcf0f0fffcf0f0f,0xee00aa00ee00aa],[0xccfc00f0ccfc00f0,0xfff0ccc0fff0ccc0,0xff0fcf0fff0fcf0f,0xfccc0000fccc0000,0xfcccccccfccccccc,0xfa00aa00fa00aa00,0xccc0cc00ccc0cc00,0x55555500555555,0xf3f3f3f0f3f3f3f,0x333333ff333333ff,0xff500000ff500000,0xc0ccc0ccc0ccc0cc,0x3333bbbb3333bbbb,0x3333f3f33333f3f3,0xffff2222ffff2222,0xbb00bb00bb00bb00],[0xffff3300ffff3300,0xaf00af00af00af00,0xff000f00ff000f00,0xfaf0faf0faf0faf,0xfcf0fcf0fcf0fcf,0xf0fafaf0f0fafaf,0xf0fcfcf0f0fcfcf,0x88cc88cc88cc88cc,0xccccffccccccffcc,0xf0fcf0fcf0fcf0fc,0xeeeeaaeeeeeeaaee,0xfa00fa00fa00fa00,0xfc00fc00fc00fc00,0xeeaaeeaaeeaaeeaa,0xe0e0a0a0e0e0a0a0,0xfaaafaaafaaafaaa],[0xc8c88888c8c88888,0xf300f300f300f300,0x303030303030303,0xc03fc03fc03fc03f,0xffc000c0ffc000c0,0xc0c03f3fc0c03f3f,0xf3f3f000f3f3f,0xfaf2aa22faf2aa22,0xeeaeaeaeeeaeaeae,0xbf0fbf0fbf0fbf0f,0xff0f3f0fff0f3f0f,0xf0f7f7f0f0f7f7f,0xfff88888fff88888,0xeeeeaa00eeeeaa00,0xe0eeeee0e0eeeee,0xff111111ff111111],[0xfafac0c0fafac0c0,0xfb33fb33fb33fb33,0x153f153f153f153f,0x8c0c8c0c8c0c8c0c,0xaf0f0000af0f0000,0xffeac0c0ffeac0c0,0x1f1f3f3f1f1f3f3f,0xffafff0fffafff0f,0x15153f3f15153f3f,0xfaeaf0c0faeaf0c0,0xffc0aa80ffc0aa80,0x3f3f2a2a3f3f2a2a,0xffeaaaaaffeaaaaa,0xc0ff00ffc0ff00ff,0xff00c000ff00c0,0xff00ff3fff00ff3f],[0x3f0c3f0c3f0c3f0c,0x3f3f0c0c3f3f0c0c,0x3f3f3f003f3f3f,0xc0eac0eac0eac0ea,0x80c080c080c080c0,0xffff00c0ffff00c0,0xc0c000c0c0c000c0,0xc0c0eaeac0c0eaea,0xfcfcfc00fcfcfc,0xcf0f0f0fcf0f0f0f,0x33cc33cc33cc33cc,0xf0cffcc0f0cffcc,0xf0f30033f0f30033,0x330f3f00330f3f,0xff330033ff330033,0xffcc0f0cffcc0f0c],[0xf0c0ffccf0c0ffcc,0xffcfff0fffcfff0f,0xccee00aaccee00aa,0xaaeeaaaaaaeeaaaa,0xc0c0c0c0c0c0c0c,0xf0f00000f0f0000,0xff0fcc0cff0fcc0c,0xff00cf00ff00cf00,0xf3333333f3333333,0xf333f000f333f000,0xccc0fff0ccc0fff0,0xf2f22222f2f22222,0xf3f03300f3f03300,0xf0fa00aaf0fa00aa,0xaafaaaaaaafaaaaa,0xffafafafffafafaf],[0xcc0c0c0ccc0c0c0c,0xffcfcfcfffcfcfcf,0xc0c0c000c0c0c0,0xccfcfcfcccfcfcfc,0xffcc00ccffcc00cc,0xfff000f0fff000f0,0xbbbbbb00bbbbbb00,0xf3f3f300f3f3f300,0xafafaf00afafaf00,0xbb00bb00bb00bb,0xf0f02020f0f02020,0xff300000ff300000,0xf0f03000f0f03000,0xf030f000f030f000,0xf0f0f3f3f0f0f3f3,0xffafff00ffafff00],[0xffcfff00ffcfff00,0xcf00cf00cf00cf,0xffccff0cffccff0c,0xc0e0c0e0c0e0c0e0,0xaaee0000aaee0000,0x3f333f333f333f33,0xc0c0e0e0c0c0e0e0,0xffc0fff0ffc0fff0,0xffc0ffccffc0ffcc,0x3f3f33333f3f3333,0xc0c0f0c0c0c0f0c0,0xf8f88888f8f88888,0x1111ffff1111ffff,0xf0f0e0e0f0f0e0e0,0xff00ee00ff00ee00,0xcccc8080cccc8080],[0xececa0a0ececa0a0,0xfeccfeccfeccfecc,0xcccc8800cccc8800,0xff00ff55ff00ff55,0xff80ff80ff80ff80,0xffffffc0ffffffc0,0xaa80aa80aa80aa80,0x2a2a2a2a2a2a2a2a,0xeeaaaaaaeeaaaaaa,0x30f030f030f030f0,0xfffcffccfffcffcc,0x33ffff0033ffff,0xee00aa00ee00aa00,0xfff0fcf0fff0fcf0,0xffffcfcfffffcfcf,0xfaaaaaaafaaaaaaa],[0xccccc000ccccc000,0xfffcfcfcfffcfcfc,0xfafafaaafafafaaa,0xffffff33ffffff33,0xffff3030ffff3030,0xcf00cf00cf00cf00,0xffffeeeeffffeeee,0xffffffaaffffffaa,0x555500005555,0xffffffff00000000]]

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
def s0_d_3 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1953184666628070171
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8,16]
def s1_QM : List Nat := [4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := decSt W_tab 475 [0x1150b8,0xa560a,0x113c59,0x11389e,0xa55ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 434041037028460038
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,4,1,2]]
def s2_d_2 : List (List Nat) := decSt W_tab 475 [0x305e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 475 [0x598c52,0x11389e,0xa55ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 5 [0x83201]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10014469530089851642
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s4_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_3 : List (List Nat) := decSt W_tab 475 [0x1ffae713]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 475 [0x203c53e7,0x199e7ce5,0x19979679,0x1ffae69d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 1 [1]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 8 [0x83088000]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_2 : List (List Nat) := decSt W_tab 475 [0x9dba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 475 [0x1150ba,0x113c72,0x113c59,0x11389e,0xa55ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 1079191527864536826
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s6_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x5e0]) s6_cfg (LevelNA_nil s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 256427616558318479
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s7_B s1_B s1_L (by decide +kernel)
def s7_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[0,1,2,3,7,8,9],[4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,4,8,128,256,512]
def s7_QM : List Nat := [16,32,64,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_5 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x5e0]) s7_cfg (LevelNA_nil s7_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 6 := lowSearchA s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,5,2]]
def s8_d_3 : List (List Nat) := decSt W_tab 475 [0x1150ba,0x113c59,0xa55ed]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 475 [0x113c4f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x43210]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 164946853241684554
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (71777214294589695,5,[1,0,2]) := mkSliceA (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceDA := [(14757395258967641292,5,[0,2,3]),(71777214294589695,5,[1,0,2])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,0)]),(1,[(2,1,0)]),(0,[(2,1,0)]),(1,[(2,2,0)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,512]
def s9_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 6 4095 4 12 4096 68736258049 281474976710655 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,8,6,7,2,4,3,5,9,10,11]]
def s9_d_4 : List (List Nat) := decSt W_tab 475 [0x3eaf961c6,0x199f4cab,0x1997a907]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 3 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 475 [0x2f8911aa7d,0x3035920473,0x2f8911aa64,0x199e7ce5,0x2f8911aa60,0x19979679]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 14 [0x86208725081830]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 6 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 6) (nx := s9_x_5) (decHints s9_P 18 [0x1188b0082182e0118300]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 7 := lowSearchA s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 573936235084974071
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,5,[2,1,3]) := mkSliceA (w := 1) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,5,[2,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,2,4,5,6,7,8,9,10],[3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,16,32,64,128,256,512,1024]
def s10_QM : List Nat := [8,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelNA_nil s10_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 6 := lowSearchA s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 786453085251308266
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceDA := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,512,2048]
def s11_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_4 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 255020220199601034
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[0,3,1])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(0,0,2)]),(1,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(2,2,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,128,256,512]
def s12_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 7 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,3,0,7,8,10,14,15,16,9,11,12,13,4,5,6],[2,17,18]]
def s12_d_4 : List (List Nat) := decSt W_tab 475 [0x5fdfa7b0,0x19e6c577,0x199797d5,0xa620797c,0x1d627633,0x199f2023,0x1990bd51,0x1990bd0e,0x1ff40d32,0x132d6ec7,0x199e7d36,0x1ffaf3ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 12 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 475 [0x300f3e23a1,0x19e6c928,0x2f8911d6e2,0xb1e3b3dafa,0x1401ef82646,0x2f8911aa5f,0x199e792a,0x19979679,0x2f8911aa61,0x1ffae69d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 12) (nx := s12_x_4) (decHints s12_P 34 [0x62b00b1861b0593b413b37b808842322,0x873b05ab7980b]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 10 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 10) (nx := s12_x_5) (decHints s12_P 17 [0x886189b006b1888314e0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 17451714848096318
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32]
def s13_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 2047 5 11 2048 17600780175361 36028797018963967 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x6e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 48977393283367086
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[1,2,3,5,7],[0,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,128]
def s14_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_4 : List (List Nat) := decSt W_tab 475 [0x199e7cdb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17642961151897134
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,7,15),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SlicePropA s15_R s15_T (11574427654092267680,5,[3,1,4]) := mkSliceA (w := 5) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SlicePropA s15_R s15_T (9838263505978427528,5,[3,2,4]) := mkSliceA (w := 3) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SlicePropA s15_R s15_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SlicePropA s15_R s15_T (281470681808895,6,[0,3,1,2]) := mkSliceA (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SlicePropA s15_R s15_T (23925738098196565,5,[4,1,2]) := mkSliceA (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SlicePropA s15_R s15_T (71777214294589695,6,[0,4,1,2]) := mkSliceA (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SlicePropA s15_R s15_T (14757395258967641292,6,[0,3,2,4]) := mkSliceA (w := 2) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SlicePropA s15_R s15_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SlicePropA s15_R s15_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SlicePropA s15_R s15_T (6148914691236517205,7,[1,4,2,3]) := mkSliceA (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SlicePropA s15_R s15_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SlicePropA s15_R s15_T (3689348814741910323,5,[0,2,4,3]) := mkSliceA (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SlicePropA s15_R s15_T (1095216660735,4,[0,1,2]) := mkSliceA (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SlicePropA s15_R s15_T (17361641481138401520,7,[0,3,1,4]) := mkSliceA (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SlicePropA s15_R s15_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SlicePropA s15_R s15_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(14699973487531969536,4,[0,2,4]),(11574427654092267680,5,[3,1,4]),(9838263505978427528,5,[3,2,4]),(6148820867675914240,5,[1,2,3]),(281470681808895,6,[0,3,1,2]),(23925738098196565,5,[4,1,2]),(71777214294589695,6,[0,4,1,2]),(14757395258967641292,6,[0,3,2,4]),(71776119077928960,5,[0,1,2]),(3472328296227680304,4,[0,4,3]),(6148914691236517205,7,[1,4,2,3]),(12297829382473034410,6,[1,2,3,4]),(3689348814741910323,5,[0,2,4,3]),(1095216660735,4,[0,1,2]),(17361641481138401520,7,[0,3,1,4]),(18446462603027742720,6,[0,1,2,3]),(18374966859414961920,5,[0,1,2,4])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,0)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(3,[(1,1,2)]),(4,[(0,2,3),(2,4,0)]),(2,[]),(2,[(2,1,0)]),(3,[(2,1,0)]),(5,[]),(5,[(2,1,0)]),(1,[]),(5,[(2,2,0)]),(6,[]),(7,[]),(4,[]),(8,[]),(9,[]),(10,[]),(11,[]),(10,[(0,0,2),(1,4,3)]),(12,[]),(2,[(2,0,0)]),(1,[(2,0,0)]),(13,[]),(8,[(1,0,1)]),(1,[(2,2,0)]),(2,[(2,2,0)]),(14,[]),(15,[]),(10,[(2,2,0)]),(3,[]),(8,[(2,2,0)]),(1,[(2,1,0)]),(3,[(2,0,0)]),(4,[(0,2,3)]),(8,[(2,1,0)]),(5,[(0,2,0)]),(14,[(2,2,0),(2,1,0)]),(14,[(2,2,0),(2,3,0)]),(2,[(1,1,0)]),(14,[(2,1,0)]),(10,[(2,0,0),(2,2,0)]),(10,[(2,0,0)]),(3,[(2,2,0)]),(4,[(2,0,0)]),(4,[(2,2,0)]),(4,[(2,3,0)]),(14,[(1,2,3),(0,1,4)]),(8,[(2,0,0)]),(16,[]),(14,[(1,2,1)]),(14,[(1,2,1),(1,3,1)]),(5,[(2,0,0)]),(14,[(2,3,0)]),(14,[(2,1,0),(2,3,0)]),(8,[(1,0,2)]),(14,[(1,2,1),(2,4,0)]),(14,[(0,1,3),(1,2,4)]),(14,[(0,1,3)]),(10,[(0,0,2)]),(14,[(2,3,0),(0,4,0)]),(14,[(2,2,0)]),(14,[(1,1,3)]),(14,[(1,2,1),(2,3,0)]),(14,[(1,2,3)]),(14,[(1,2,1),(2,1,0)]),(10,[(1,0,2)]),(14,[(2,1,0),(0,4,2)])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[]],[1,2,3,5,9,10,11,13,15,17,18,19,20,21],[0,4,6,7,8,12,14,16,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,512,1024,2048,8192,32768,131072,262144,524288,1048576,2097152]
def s15_QM : List Nat := [1,16,64,128,256,4096,16384,65536,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 69 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[6,16,14,13,11,15,9,0,17,19,28,31,29,18,21,10],[12,27,24,7,8,34,50,22,32,54,36,41,46,30,23,43],[26,47,62,35,33,2,51,44,45,53,59,1,37,39,49,38],[25,60,63,3,55,42,65,58,56,48,40,20,109,201,69,77],[78,79,83,92,185,274,75,76,82,84,88,98,106,112,113,115],[117,118,122,139,151,159,164,166,184,197,205,208,214,216,217,232],[264,279,291,70,71,73,74,81,85,87,94,95,96,97,103,105],[107,119,121,123,128,129,133,134,138,141,146,149,150,153,154,155],[156,162,163,165,171,172,187,188,199,219,224,228,229,230,236,239],[245,247,249,250,257,258,280,282,283,302,480,846,72,89,90,91],[93,99,100,104,111,130,135,137,152,157,160,161,170,173,179,182],[183,186,190,191,193,202,204,206,209,211,212,213,215,225,226,231],[233,235,240,242,243,246,251,254,255,259,260,265,268,269,270,273],[276,277,278,287,292,293,294,300,301,303,310,326,330,332,426,80],[86,102,108,114,124,125,127,131,132,136,142,144,147,158,167,177],[181,192,195,200,203,207,210,220,222,223,238,244,256,261,262,266],[275,281,285,286,288,296,297,299,306,307,309,311,312,313,314,317],[318,319,320,321,325,366,367,368,401,409,430,448,476,494,64,750],[67,828,1167,1325,1687,101,116,120,140,145,148,169,174,176,180,194],[198,218,227,237,241,248,253,57,263,267,271,272,289,290,295,298],[304,305,308,315,316,323,324,329,333,334,349,350,354,378,380,381],[386,402,403,418,427,428,429,431,433,449,463,492,495,539,567,570],[571,601,655,657,665,708,709,735,789,66,856,965,967,1166,1327,1688],[110,126,143,168,175,178,189,196,221,234,252,284,322,327,328,331],[363,364,365,371,372,373,377,379,382,383,384,392,393,396,400,408],[410,412,413,415,417,421,432,434,443,446,456,459,460,461,462,464],[467,468,469,471,478,479,487,488,489,491,500,501,503,507,508,509],[510,514,540,541,542,543,620,644,646,647,648,682,683,686,688,689],[691,702,711,729,731,740,744,745,759,762,763,803,832,844,847,857],[874,875,937,952,953,954,955,956,957,958,960,968,1042,1043,1048,1049],[1063,1065,1138,1139,1169,1183,1189,1240,1307,1329,1357,1359,1547,1589,1592,1593],[1645,1646,1650,1651,1652,1653,1656,1689,1708,1709,1887,1921,61,335,337,339],[340,344,347,348,351,352,353,361]]
def s15_d_4 : List (List Nat) := decSt W_tab 475 [0x46473f399,0x4ce2acc4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 2 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := decSt W_tab 475 [0x44e586a9180,0x17d038b160,0x11c96a97b94,0x17d03c22b9,0x8e8e7fa291,0x1966fdfbf7,0x18146af387,0x180144748d,0x1801635c2f,0x2f89381bca,0x17ce4940f0,0x17d1f15e10,0x180e04837d,0x2fc28fe560,0x83203e972b6,0x1c18e3cab3,0x239404c8464,0x23bd21be3a6,0x17bccd4a5d,0x2f7158ac40,0x14bfaf683b7,0x184de5a4d4,0x8e5b6231f1,0x8e8e5a1cbd,0x8e5c4a5c51,0x1802469138,0x1801fad391,0x19b397eb30,0x3168234d13,0x19270f0653,0x30db9a6836,0x1cabcc745c,0x943c031f662,0x1cb2df593b,0x1cac7c0917,0x17bb0367b8,0x28beb710906,0x17bb0367b9,0x1c18e42597,0x82662ff1e11,0x2394026a591,0x17d488db29,0x8ea7e70489,0x8f414f24ad,0x3264d98fc22,0x209d1b5f00,0x239ccaff60c,0x2f891440c1,0x19f386d95c,0x19f37ff6ab,0x17d4865bce,0x17c7b8d16a,0x23bd87f33c9,0x14d1248c786,0x18e764f4f6,0x18e7b7a242,0x23959d646a3,0x239f325d6df,0x164c6f696e2,0x2394026a59b,0x239402694f0,0x239403eae52,0x239005d8d2a,0x9a28d65d1b,0x2390d2e8145,0x18e72de4f4,0x17c7ba7224,0x2f7c45d407,0x8ea82860e0,0x8f4177f11c,0x3264dd9d503,0x4d15f3a70c4,0x4d15f3a7db4,0x4d15f370c5d,0x83e775f9666,0x83e775f92ab,0x14bf936f235,0x84a51a55454,0x84a51a543a9,0xaca5c589a2c,0x14bf937036f,0x14bf94f1cd1,0x14bf2ebccb0,0x2f7c633670,0x14bf2ccdf67,0x2f7c444927,0x2fa8fb61fd,0x23ceb5b4c2,0x17ce53e112,0x2fb5f911f5,0x8ea7e70440,0x18212e2b89,0x2fd5b98d6c,0x2d31c62f67d,0x2d36f3de261,0xc991ed2cc5,0x2fd5b97cee,0x17cea6cd7d,0x2fb64bae97,0x17ce3b12e4,0x17ce1c3829,0x18ba76cc1f,0x306f022e02,0x1e6350df831,0x306f2108f2,0x19677d495a,0x19673bdfbf,0x1966f70136,0x3b59ac0f59,0x17d1ff0b22,0x8ea7e72014,0x4d15f3aa4a8,0x14bf9975a4b,0x14bf936f133,0x302f27ce47,0x18a0faac0c,0x3055860def,0x3c2fcbc0bb,0x3b583baf26,0x1b69f54ab8e,0x3b568bf270,0x14bf9a51faf,0x14bf936f100,0x2fb5c8ee0e,0x2fb5c20215,0xd85442feaa0,0x17c7db8dec,0x17bb03b6e9,0x2f6f8f18cc,0x576b5b725ba,0x1834e1b073,0x17bb0367ba,0x1fdb02cbdba,0x17c7db3ea8,0x17bb0367a5,0x18b4c66819,0x30bbcc46dc,0x17bb079796,0x2f6f92f979,0x18d40e3f4e,0x8ea7edfd34,0x17ce538d8e,0x8f9448818b,0x8f94486b93,0x8f9827f6d3,0x1801ed0e2e,0x17ced295a1,0x17ced29fa4,0x30c21af655,0x30c21d0549,0x190d81c7a2,0x30c20d2985,0x17ce2bfb3b,0x4d15f3de7a3,0xaca5c589dde,0x14bffb5d508,0x2f892d3ec8,0x3b56ac5329,0x3b49d47c26,0x2fb5f9177a,0x8ea7eddf86,0x8ea7e6feaf,0x8e5b3fe409,0x8ea7edda0a,0x8ea7edda0f,0x8ea7eddad8,0x1821386950,0x2fd5c3cb33,0x2d31c62fa2f,0x2d36f44bda7,0xc99ea607a7,0x2fd5c05834,0x2d31c62f67a,0x2d36f3ddcd0,0xc991e2d8ba,0x2fd5b9775d,0x2d31c39a6a8,0x2d32296c22a,0x3b57d466b8,0x2f89125cb7,0xed5af602d8,0x8e5b6219d7,0x941ee367df,0x17d2f010e3,0x1d9e8dcbab,0x17d4a1dd51,0x18db2eef22,0x18dafebc43,0x18da787d47,0x2215227c0f6,0x18e12e85da,0x187432446f,0x18e10bf576,0x17ce1cb7c3,0x18d40e3fa0,0x163addde8a3,0x17bb06daa4,0x2f6f92d0a7,0x22d2c7ea6c9,0x2bc871fecf4,0x192d7cb3c7,0x2bb67ae5346,0x18d40e51dc,0x21577d7c366,0x361d0f4fda6,0x245140fdc56,0x192e09ce05,0x2bc872356de,0x192d725851,0x2bb67a08676,0x245141052d9,0x180219d8fa,0x18d403f48c,0x21577d0d76d,0x361d0f4f9eb,0x18d410db43,0x244e0ee8728,0x244e751d74c,0x37912815147,0x244e10a08a9,0x244e76d58cd,0x2f892d3eca,0x82876aa37d,0x37905bab2dc,0x3b56ac532b,0x244e0f55bc7,0x2f89122531,0x244da844ce8,0x1953d76fe0,0x378f8e2dbd9,0x3ce2a8848f,0x3b49d47c28,0x17bc6ce2c6,0x97dd046b817,0x17bb04a9fa,0x2f6f900bdd,0x17d2f6ec29,0x3efb3ed00b,0x2f70f844a9,0x244e0f6cff4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelNA s15_T 5 s15_d_5_0 := levelStepA_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 20 [0xd888500c8400c400c61d8830d61d61d7,0x786da0eb3]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := decSt W_tab 475 [0x2f89ee0a42,0x19609e1026,0x3115297209,0x3cef6f24d5,0x244cdcee35f,0x2f6f8ec95c,0x2f6f8ec9b0,0x20c36bcac8,0x78c00d7aeb1,0x2f8f8477a8,0x8790e498186,0x2f922fe73a,0x3b49d47cb5,0x3b6c759a06,0x1847877fe5,0x1f1ddc7b6e,0x23954c8c2c,0x37906749ba2,0x252e209406,0x23954c8b9f,0x23bebbb367,0x3790c09540b,0x2f8912217b,0x3791266d1af,0x3b57663bf1,0x3b588ade25]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelNA s15_T 5 s15_d_5_1 := levelStepA_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 0 []) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := (s15_d_5_0 ++ s15_d_5_1)
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := (LevelNA_append s15_l_5_0 s15_l_5_1)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 266 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := decSt W_tab 475 [0xe16e70b12ea18,0x2c2b87b04a1b,0x2c32d75b00c5,0x3718bfef66e2,0x1db1b0d89f,0x2c2bbaf0b979,0x2c379b8c341b,0x58339a2ad272,0x2ca2022fc43e,0x589e00ce6295,0x6e9c001db39b,0x1f5c70fd51b786,0x583353c76527,0x2c08f20aca66,0x5804f0a968bd,0x6e02eff8b9c3,0x2d0cb4791b3e,0x2c1f969bb548,0x581b953a539f,0x4206f15d8cc6,0x14a117edd6dab,0x2ce925af0291,0x2c379be570a3,0x58339a840efa,0x6e9c000228d3,0x7fd5d8df9b5ce,0x7fd754907f85d,0x2c2b87d8ccc4,0x2c2b89c601b4,0x7fd5d8df9b5ca,0x7fd5d8df9a1d2,0x7fd5d8e189d83,0x2d1895480b1b,0x184dec35f3,0x2c2bbaf0b95f,0x2c8a5a03bfcf,0x2c2b87d64720,0x2c379b8c03dd,0x58339a2aa234,0x2c2b8810c69c,0x2cade271914c,0x2c2b87d7a79a,0x2c2f5f757891,0x108238e4f7501,0x2c8a5a03ce9b,0x2c8a59ddf039,0x2c8a935bc104,0x17ce29f375,0x2c2bc161c76f,0x58339a4616b8,0x5833540276e2,0x17ce48db17,0x2ca201d64134,0x589e0074df8b,0x17d4fb5a07,0x17d4ac2ba0,0x28c0519ccee,0x2c2b87b049a0,0xf34b553ffafea,0x2c2bbaf0b9bd,0x2c379b8cb247,0x58339a2b509e,0x20fff78a6f53d,0x3026db3fa92c,0x343e3a217db5a,0x2e350bd0a1a2,0x58868bbcdf2c,0x2c2bbaf0a8ad,0x2c2bc1463395,0x2c966db96bda,0x58926c580a31,0x2f2212c02f9e,0x2c2c7430cd45,0x2c2b87c8630f,0x2c2b87a98854,0x2c379b6d0997,0x58339a0ba7ee,0x6e9c2c40da9d,0x58339a2a91d7,0x2c2b8810c7b5,0x2c2bbb2b47a3,0x2c2b87d627e7,0x2c380831fc09,0x583406d09a60,0x2cae2225dcbd,0x14a11b82e4792,0x14a1d9273fa5e,0x58868cb141de,0x2c2bbbe5184f,0x2c2d86b953db,0x2c98332c8c20,0x589431cb2a77,0x2c2c75252ff7,0x2c3960f82b2d,0x58355f96c984,0x71e588ddbc7f,0x2c2f2c4d2341,0xe2cf0e4a7ec0f,0x37306e1e5f0d,0x37306e1778a1,0x1ce07b31a0512,0x2c399a7ce861,0x2c2dc0304b76,0x2c399a75fc68,0x30563763059b,0x2c2cc0b99a34,0x2c2b87b04a1e,0x2eb7664cf725,0x2ce958c98386,0x3d05dc6b75a1,0x373c7b7e910c,0x2e11769c31af,0x2c32e421a10b,0x6e9bffac1722,0x2c2b89432e7c,0x2ce925cde676,0x1b8077b69b891,0x2ca1f4e650c2,0x589df384ef19,0x6e9bf2d4401f,0x58339a1ccc73,0x14e048e159d033,0x6e19935aae0d,0x5833555d633b,0x2c2bc1274277,0x2c2b7ae2d17f,0x2ca1f4e9c40b,0x2c1f93eb2a39,0x134078ba2dfa0,0x589e004f04c4,0x58339a0bba7c,0x583353c8472e,0x17d486bf3f,0x6e9bf2db49c8,0x6e1991ddada0,0x77a3429f713b,0xd7cf51cae5e56,0x374829062aa5,0x1dcb44fbdc,0x3026db19b9c9,0x435cd673fd1b8,0x2c3d5f0a410d,0x58395da8df64,0x435cd67392fd9,0x2c08bef0494e,0x5804bd8ee7a5,0x6e02bcde38ab,0x4206be430bae,0x182134f08b,0x1cdee3fca9463,0x2d19419b8f3c,0x2c2c3429bce6,0x2100024fa8a1b,0x343e633e73a9c,0x2c349ce64b27,0x2e35b8243680,0x2c2e4cc007ef,0x315af97f2b50,0x2f22131d0f98,0x2c318b2eca56,0x2d775a824181,0x59735920dfd8,0x2d775a822d89,0x2bfe3b89f99cb,0x5973593fc9c1,0x2c2b7c6b3f7b,0x2c226c103135,0x6e1c69fe1e9d,0x17d3127e58,0x39ebbc2e2698,0x315b062dc4b5,0x315b0626d8bc,0x2c318b359c5a,0x2bffb40963832,0x2c2c3422e317,0x2d774dccc3a9,0x2bffb33be612f,0x597365f8a4a3,0x59735920fbad,0x583353c898d2,0x672e534ed3656,0x2d775a82a03c,0x2bfe37f3a123d,0x6e1991ddff44,0x2c2bbb84c341,0x2c2b886a3188,0x2c2cd3f4a941,0x2c38ae3a5a33,0x5834acd8f88a,0x2c2cd4095157,0x2c2bbc7925f3,0x2c2b87b049dd,0x2c2e9967c987,0x2c3a73ad7a79,0x5836724c18d0,0x2e9fab5072c6,0x5a9ba9ef111d,0x2c2bbb859e33,0x2c2b886a32a3,0x2c2cd58ae847,0x2c38afd09939,0x5834ae6f3790,0x2c2cd7e5641e,0x14bf93e3b69,0x2c2b87d2b6b4,0x2c2bbb84b294,0x2c2b87aa6612,0x17ce1d15b7,0x17d48065db,0x2f890bc7be,0x2c38ae1b6934,0x5834acba078b,0x2d0cb533033c,0x1920abb80b,0x30d53719ee,0x31a217025e1c,0x5d9e15a0fc73,0x1abfe30f13,0x32746e70f6,0x7fd5d8dfa10b2,0x7fd5e0dbbe418,0x2c2f590b3e4e,0x2c2b89c5e998,0x2c2f590b2da1,0x7fd5d8debe18f,0x2e58944c2250,0x2d3c1f4f711c,0x2c2bbc8a5cb0,0x2c2b896fd7e7,0x2c2b87b04a22,0x2c2eb9585a36,0x2c3a939e0b28,0x5836923ca97f,0x2d1895f0b027,0x2c8a5aac64db,0x2c38d4764121,0x5834d314df78,0x2d18951b5862,0x2d188854b81d,0x2c37552896b9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelNA s15_T 6 s15_d_6_0 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 286 [0xb3d0861d888820c93bb9898893bb984,0x3de3d0d3d08c3d78731d61d30d30d4bb,0xd09598b471dbb0f1d7847de1d7c3d69d,0x3d491d590be1d0b81d09881d79b059f1,0x99880b8f91b19cb66688f91b198f3d8f,0xbc3d0a1d012d0a1d1b80d8a996b1980d,0xb96929e3d99997dbb9b947d3dda04dc,0x6595983b09190b9b16b20449da1c9892,0x71b19ab57bdbc94498ab4b8922b5dada,0x9a9d979d979ca793ca1e79ca68a90b6a,0x790969ba7dbb9b98bd28bd0bf981b19f,0xfbb9220393eb220b92201b192a7939b0,0x22a14d7932814db9eb2806b18740d117,0x3090a22dc985a0a14d8935a2a22d1bfb,0x220b3da9a961d192a3b1bcb092a70d79,0x7d0b197393933bb093921d21d57db940,0x730d6]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := decSt W_tab 475 [0x2100b45f963ee,0x267f7690fcc48,0x2c2f5f6e8e71,0x10882208e1211,0x2f22191c8501,0x2c2b7b022b9c,0x2c37552896c2,0x26879d6bced7a,0x2cade24bfcab,0x2c2b8a720cfa,0x2c309870d477,0x2c2b7b16d3b2,0x267f775b78fec,0x2c2f5f756075,0x2c2f5f6e7dc4,0x8ea7edd9ff,0x108238e22cf45,0x10882206f3570,0x2c2b87d348bf,0x2c2bbacb338b,0x2c8a59de62cd,0x2c8a5ae6e802,0x180144eeb4,0x2c8a40843d30,0x2c8a59de39fb,0x2c8a4dd48a17,0x18013de330,0x2c3756387127,0x583354d70f7e,0x2c2b7ba7028e,0x2c3941079a7e,0x58353fa638d5,0x2c2b88bb731f,0x17cf2c1020,0x17d58f6044,0x2f8a1ac227,0x435cd67390e73,0x2c2b886da2d4,0x2c2cda39068a,0x17cee05279,0x2c084bf4a6d8,0x58044a93452f,0x2c3755ecb381,0x5833548b51d8,0x2c2d5a028c6e,0x2d0cb4798433,0x2c20fff35775,0x581cfe91f5cc,0x2c2b7ba703fc,0x2c328ab3a8de,0x2c2b7ba9b4c5,0x17c87d0258,0x2f7d08643b,0x3d4cfa0d9b47,0x581fb6db14b3,0x583771c9c4dd,0x3480fa46889c,0x2e5880f8e397,0x461c94c5b8e94,0x461d526a14160,0x461bd721950d7,0x2c2b890f7238,0x2c2e0693afd1,0x2c39e0d960c3,0x5835df77ff1a,0x2c2b87b04a26,0x2c30ab9ac4e0,0x2c3c85e075d2,0x5838847f1429,0x30d898619ff6,0x5cd497003e4d,0x72d2964f8f53,0x323c32efaa7b,0xb99212bdd90a4,0x3d64ae9216c7,0xb99211f16f239,0x477afaa46f91a,0x477afaabb06e2,0x2d3c1f754fef,0x2c2b8995b6ba,0x2c2b87b04a28,0x2c2eff9ccbb7,0x2c3ad9e27ca9,0x5836d8811b00,0x2c2b7b02af59,0x2c34d66af217,0x2c37576ad918,0x58335609776f,0x2c3b798e76a9,0x5837782d1500,0x2c2b89621283,0x2c2e9fc4403f,0x2c08d21a39b7,0x5804d0b8d80e,0x6e02d0082914,0x2c3756e12330,0x5833557fc187,0x2d0cb47a07f0,0x2c22c57e912a,0x581ec41d2f81,0x4206d16cfc17,0x2d19d48ea8c2,0x3d883d6a0ffc,0x2c3758776236,0x58335716008d,0x2e8836ad1a7e,0x5888c41ddc84,0x2c2df351a605,0x30b509af7e22,0x5cb1084e1c79,0x3a0f4aff3961,0x3a1090c8305a,0x2e88039288c5,0x2c3755477369,0x4b9cd30b2d6b9,0x2c2b87b04a2b,0x2c375547736a,0x2e87f6f8a9f8,0x2c23586ac44f,0x581f570962a6,0x2e8803b4f632,0x588659d143fe,0x2c39cd907d80,0x5835cc2f1bd7,0x477c791de16a6,0x1cfed78624,0x1cb22fcbe6,0x2c2cc70f1621,0x1cabcc780d,0x1cff871adf,0x1f519b3795,0x1cb2df60a1,0x1913e515e9,0x17d47f6fac,0x28c04ed10fa,0x1cac7c0cc8,0x17c7b8d141,0x28bf826728f,0x17d4865ba6,0x477af971f7bdc,0x477c74baaddbf,0x17d47f6fad,0x17c7b8d142,0xf34b554000ace,0xf34cd4201f8e0,0x34222e833b4f,0x2c38d476ef8b,0x5834d3158de2,0x2d1899354791,0x3026dbe84e38,0x343e372ee0822,0x2e350c7946ae,0x2c2cfa3070bf,0x2ee6c8f29a61,0x70e0c6e087c9,0x5834d314cf1b,0x154e27a2c0d321,0x154e3f1100edcd,0x2c30b86175d3,0x2e350baac2cf,0x2d189522affe,0x2c37563be2fe,0x2100b470cb033,0x2c2bd4581b57,0x2c2c6dc03b7b,0x10882208ea670,0x2f22191d1960,0x17ced2947c,0x2d188ec6c81d,0x2d19a7d777cd,0x34f3b4d2d57a6,0x2f2212c01b35,0x2d188eef01fe,0x2d19817cc146,0x2d1895224816,0x2100b464be4bb,0x2d188ec5f0e1,0xbaf07f00e3051,0x2d18956388df,0x2d1895638524,0x2d1895221c01,0x2c37ce8e4c79,0x2100bbf5f19ae,0x2c2bbb2b333a,0x2c2b87b04914,0x2c38080c1d36,0x583406aabb8d,0x2d188eef05ad,0x2d199b0d69e6,0x2d1895a863c9,0x1cdee3f6da00a,0x1cdee3f66b99e,0x1cef28804fbbd,0x3da071b446f9,0x2d188ec5c0a6,0x2d188ebeddf5,0x2d1895222e19,0x2c2b87b05bc3,0x20fff788128f8,0x2d188eb7f1fc,0x20fff787a3cff,0x2d188854a3b5,0x2c2b7ae2d15f,0x20fff6bb39e94,0x53d9e23d1feb8,0x2100b45f95160,0x583353c80bce,0x2d1895221bc1,0x2100b45f95370,0x343cbb3f0b573,0x2c3b13605e97,0x583711fefcee,0x343cdd94c8ae1,0x3026db19ca63,0x2c3755477392,0x7bb87188aa99a,0x343e42e7b4d02,0x345ecf2d25254,0x343e36ed7e8f2,0x343ef3d39b460,0x583354b1319c,0x2c375a4838d1,0x17d68ab65b,0x3026d4bd4ff5,0x3026d4b66989,0x3026db19b9b0,0x19f386ca89,0x19f386c6ce,0x19f37fe41d,0x17d4864940,0x2c2b88939435,0x2c2b7bccf3f0,0x2c375612a4e2,0x2c38fac328fd,0x2c214637c8f6,0x343e63a4a8abf,0x2c33173c32d0,0x2e3591d055ae,0x2d3d36a1b4eb,0x344ffdefcc1e4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelNA s15_T 6 s15_d_6_1 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 409 [0x67d44e3dda39dad3d239047d4757dc3d,0xea97daa91e3949b0094b45a40e1d73a7,0x1d6b1d477d0b0db1dda77da9da8da5b0,0x4d34dd97924d37977d7987d2e6bdad9f,0x8c98934d82bc92bc90e8971dc9b1db92,0x844d09d0d024d0987dd9791d5a81d397,0xd09692a54d39d90d9d92a44d32b0792a,0x7bd44b454d1b44d32d832d8d0d434dd0,0xab930a97d39c9402dc90a32d884f3d0a,0x9b9ca749dab0d0490453b19cb21930d5,0x8f9ca6331930d19cb2990b88a71f9ebb,0x2b0690ab989892893bf9da01bab48a2b,0x9890a889a7d4844b909a7d2a3799b09b,0xe2b01bca79793ca0e790ab989893b98,0x798b7db940b99bdb964d2a3799bd0dfd,0x8442a74d3b4907b990bd92ab7d79301e,0x8a8a0a0ab7d89349b0e890a88964d489,0xbb60774d42dfa8bb68b60a74dc94944b,0xd12d84dabda1d84d0a42dcb640a2a42d,0x9852d62d141dc7d88841d2241da9a9ab,0x13220692b09ba3cb272a7935b7979096,0x1b1efd13972d72da97a90bbd50900d50,0xfd0992d54a70982d500d8882d588f91b,0x9b89ab86692d5a82d7aa9ffd794d59af,0xa2d8a4d2a4d]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := decSt W_tab 475 [0x3439dcab4d0e,0x41fdb7550c526,0x343cbb418ef54,0x343cbb46b9ca0,0x2e353ec543e7,0x343e3bba19d99,0x343e454f12dd5,0x5a313d63e23d,0x345ed25ec65f3,0x2394026a591,0x343e3a1f1fc91,0x343e3a1f1ebe6,0x343e3a20a0548,0x343e36228e420,0x3444e0e9c1c65,0x5892261399a1,0x343e3a1f1fc87,0x2e35cb4e26e9,0x5887181fe35b,0x2c2c4753acdc,0x2c2b7b01c20a,0x2d9ae9722f0f,0x5996e810cd66,0x2f232bd1e139,0x2d60c579aa70,0x2e2a441387bf,0x2e350baac2d9,0x2e350baab22e,0x2e350bc2cb90,0x2e34fefc2b4b,0x2c37554773e9,0x41fdb3587ac8c,0x2c3755477448,0x3dc38722ff1f,0x343e3bb862558,0x2390d2e84f6,0x343e36ef9d83b,0x343e36ed76af7,0x2c2b87b048e1,0x2c2c4753acfb,0x17ce22f886,0x2e350baab221,0x18e73ba110,0x18e734be5f,0x343cbb3e1df52,0x2c2e53235812,0x3166d3c4dc41,0x2f2213086782,0x17ce22f93c,0x2d303ce01bdb,0x592c3b7eba32,0x23befbcc3bec9,0x592c6835d8f7,0x1088220c1c6ea,0x2f22191cb178,0x2c2b87b04a30,0x2c382e600ebb,0x58342cfead12,0x2df9fb68cf32,0x2df9c84e3d79,0x2df9bb9fb696,0x2c375547736b,0x3b1e538fb20b5,0x2c2b87b04a31,0x2c3755477356,0x2c2cba563204,0x2e704f1f4047,0x5a6c4dbdde9e,0x2c2c740aee72,0x2c2bd49977ae,0x2c2c6de907ea,0x1088299d4fbdd,0x2f22195df241,0x2d3db6675c03,0x2d47f7d59fe2,0x2d47f7d58f37,0x2d47f7eda899,0x2d47f18a5878,0x4d15f3a70bb,0xf4be77e5c0d68,0x83e775f965c,0x84a51a5544a,0x14bf937018c,0x14bf936f0e1,0x14bf94f0a43,0x14bf2ebba22,0x2f7c6323e2,0x2d3c1d8ff0d4,0x2d3c1da80a36,0x2d3c1744ba15,0x251f969c08fa2,0x2d3c1725cccc,0x251f969a1a259,0x251f99658bb2f,0x251edbc130df4,0x5886a52b16a3,0x2c2bd45ef0ce,0x2cc59d3a55a7,0x58c19bd8f3fe,0x58873e7aa6df,0x2c2c6dae7060,0x2de213daf4fb,0x59de12799352,0x5d7a75a4522f6,0x2dd6334a110e,0x2c2bd47a7b96,0x2c2bd47a8886,0x2c2bbacadadb,0x2cc5d054d6bf,0x2fb5f911ec,0x1cdedbfd4ad79,0x2c2bd4581b19,0x17ce532efb,0x2c2bd4581b0e,0x18212e1ad6,0x2fd5b97cb9,0x2c2c47761a49,0x2c2bbacac9f9,0x2c2c6dca0bd3,0x2c2c6dc9fb28,0x2c2bbae2e46b,0x2de246f57613,0x2fb64bbf38,0x2c2c6dbfa71d,0x17cea5cb9d,0x18ba95a6da,0x306f2108bd,0x2dd63319eb2e,0x2dd63319da83,0x36fdf60c78243,0x5d7a78d3d4391,0x58868b970063,0x58868b96efb8,0x58868baf091a,0x10882208e1207,0x2c2ee631fc5e,0x2c2bbacadc68,0x2c2bbae2f5ca,0x2c2b7b01d4a2,0x2c9627750ce7,0x58922613ab3e,0x589225f4bec2,0x2c2bbac40881,0x2c2b7ae2e759,0x2c9627561f9e,0x589225f4bdf5,0x2c2de04a33b7,0x2c2ba79a002f,0x2c96540d3874,0x589252abd6cb,0x2c1fcd54b33c,0x53db592121964,0x53e1ffebc3942,0x11e09c5bcb99a,0x5892261398e5,0x2f231f07d352,0x2e1d50c2e691,0x2e1d571f60f4,0x3f3d36951f4cf,0x2d614538728c,0x2e2ac3d92ed7,0x1cdef587f6604,0x2f2212c01b3f,0x2f2212c01784,0x2f2212b934d3,0x2f22191c84f7,0x2c2b87b04a32,0x5d7a75a22b1ce,0x2e29d11b56a2,0x2d5fac67d3cb,0x2d5fac790a7c,0x2d5fb2dc5aa0,0x293f374750adb,0x588744d71450,0x2c8b463875fa,0x35f09bdf36b0,0x51f4c4c4170060,0x2e1176765fd9,0x2d0ce793ac3b,0x2c2b7b01c253,0x2c8a59ddd0b0,0x2c8a4d2f4982,0x2c2b87b28611,0x2c332aec67c8,0x2c2c740aee7c,0x2c2c740addd1,0x2c2c7422f733,0x2c2b7b01c291,0x2dede15a05a6,0x59e9dff8a3fd,0x35f068c4b5a2,0x2c2b87cbf4e3,0x2c2b7b05549e,0x2c37554b0590,0x583353e9a3e7,0x2c2ba7bc6d74,0x2c3782021e66,0x583380a0bcbd,0x2d0cb4792b2d,0x2c1fcd76be5f,0x581bcc155cb6,0x2c2b87b05bb6,0x2c2b7b01d488,0x2c37554af198,0x2c1fcd76c054,0x6e19cb64adbc,0x5c9953c2cd25,0x2c1f9414f43d,0x581b92b39294,0x127880f4ad277f,0x2c37489fd7f3,0x5833473e764a,0x2d0cb4791a82,0x2c1f941477ec,0x581b92b31643,0x2c2b7ae2e73f,0x2c1f941479e1,0x6e1992026749,0x5c9953a3dfdc,0x2c728bcf8cfe,0x586e8a6e2b55,0x6e6c89bd7c5b,0x5c99805af8b2,0x1fa016c834068,0x2c1f93eb2a0c,0x42708b224f5e,0x583353c7f3af,0x581bcbf32155,0x2c2f06002c87,0x2c375a5cd03b,0x2c3ca5e91ff0,0xe00f4e6283cdc,0x2c37552b469c,0x2c1fcd5615a1,0x2c3755492324,0x21812e497b6ffd,0x2c3758101a39,0x17d487f8d2,0x6e1991dd5a21,0x2c24f7c10e4b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelNA s15_T 6 s15_d_6_2 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 406 [0x888894f49dbd04d88cbd49b4d8b4dcb2,0x2debd339975b7141d7b4b41d888c4d88,0x939e4d111da9e4ddb141da9a90b884ba,0x989d979f4d793e4d790bc90ab9c926ba,0xdcbb929ba7dbb9b9f4dc989f4d8982bc,0x5db2d1f7d05d2f7d0222071da8e7d8e7,0x8800f4da4baba71f92a0b9b910cbba80,0x774ba10fba18a4f119b09babaa2d74ba,0xfb19b0988835d291ba4f20f47ba7825d,0x5d291b15d099b4b4855d0935d295b00f,0xb8a0eba85d70bc2d29712cd775d7094,0x18db944988f7da90b8835d880b08d,0xdb94ca4d2dbadada5cd2edac7dbbf9eb,0x998e2df9f928d0f92bd2d8828db9805c,0x752dbada0b7eb0b9f2d80e2d999938d0,0x77848db9b926cdb9b98b4f7ba76cd0b7,0x1d62d4b4d5d99c5dbb2998d5d748d6b2,0x2d39771d2dfb7da500c097b5cd4da394,0x6b218d8b38d8b28d8b9997bf9eb00b9f,0x358d49b5dd5d1e2d71a5d74995d5b997,0xcb553350f8989c4f796b640a940fba4e,0x2000d50f49bbd12c4f0a500c640f4973,0x21ab57b9b890b496fa60bb5900d19bb1,0x7cda97cd6a71b1b118b3e96]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := decSt W_tab 475 [0x2c22a5acf17a,0x2c375547e991,0x671a522e50614,0x2c3cb2afc036,0x42708b25f0f5,0x2c375a672446,0x32b2b364369d,0x8975b89b0a137,0x2c2b87b289bd,0x5833590933f6,0x58398a7f0333,0x5833572aa9d3,0x58399745a379,0x583357f5c826,0x14b1640adace8,0x1f8a6ce926,0x3a91abfdd3c6,0x3166e07375a6,0x3166e06c89ad,0x2ce95911bf20,0x2c2c0dd5dc09,0x2c2b87b04a38,0x2c8ae00a45e5,0x2c8a59ddd0c6,0x2c334a5d89a7,0x2c2c0ddcd0eb,0x2c2b87b05bcc,0x2d3049c91547,0x2c37554af1ae,0x23c0744ba5d30,0x1b80801704f4f,0x23c0737e2862d,0x592c48456d06,0x583353c81c81,0x2c3350c0d9c0,0x23c0737e98fd6,0x6e1991dd82f3,0x2d304bec6e7c,0x3aa966e59f60,0x192d7ca89f,0x17d3651afa,0x2c2b8a8343b7,0x2c30b8616526,0x18c7442db0,0xd3ae363d1bece,0x2f459b72b529,0x17d4864a02,0x14a06242d0822,0x2c2c076bb431,0x17ce2bf342,0x2e93ddd86636,0x8ea7edda06,0x2c2bd45836e2,0x2c31c4b37150,0x2c31c4ac8ae4,0x108238e755012,0x1088220c1b63d,0x2ce958c96f1d,0x2ce958c96b6c,0x2c8ad999398f,0x2c8a5b930f15,0x2c8d785bf155,0x2c2c078e1f81,0x5833e0726eca,0x2c2b89658797,0x2c2ea62e7c5b,0x581c2be70ec3,0x1b8077b43d9be,0x244e0f5574b,0x1b8077b3d0053,0x2d2455e4eb1d,0x592054838974,0x58367f12b916,0x2c2ea62ee262,0x3200e92fe77f,0x5dfce7ce85d6,0x18743c8d42,0x2cade2fb2f0f,0x2cade2531ca2,0x14a117fe6447f,0x2d47f835f897,0x14bf9975a41,0x2d3c1df047b0,0x2d3c1d8fde98,0x251fa1c852779,0x2d188ec5b1d3,0x20fff7881166a,0x8f07bf7b7048f,0x26879d06083b8,0x14a117eb74e3e,0x619a18b8b89d1,0x2c2cba71f464,0x2c2cba563256,0x2e704f678c94,0x5a6c4e062aeb,0x3026db7a2318,0x16142cdb172d30,0x16142d0b2b0f0f,0x2dd639dd9406,0x2c2bd47aaf7a,0x2c2c6dca32c0,0x2dd66cf8151e,0x58868bf75918,0x2c2bbb2b3344,0x2c2bbb2b2f89,0x2c2bbacaca2c,0x2c2c2dc66c79,0x2c96da39a4be,0x5892d8d84315,0x2c2c746b4731,0x2c2b87b05ba2,0x2c2c2dc67ed2,0x2c38080c2fc4,0x583406aace1b,0x2c2b87a96fa9,0x2c2c2dbf92d9,0x2c38080543cb,0x583406a3e222,0x2c2b7ae37f4a,0x2c375529303c,0x583353c7ce93,0x2d6b803c7a4c,0x59677edb18a3,0x6f657e2a69a9,0x5c9a068764fc,0x2dd6798e863e,0x2dd679653264,0x2dd6795e4bf8,0x37061ce74a375,0x2cade3961bb4,0x2cade2527653,0x2c2b87b04a3b,0x2c354fc9e4b0,0x2cafc16aefe0,0x2fa47a1b1fa0,0x361fd1db7966,0x361fd1db75ab,0x2c2b87b04a3d,0x2e29714993e7,0x2e292b01b15d,0x2caf41a54332,0x2caee836dd92,0x3e754adbe2d0,0x2cade2531536,0x2cade36cc422,0x1d11f94740e43,0x1d11f946d27d7,0x2e93d77bcff3,0x2e93d774e987,0x2f45a7ed97df,0x1fa3fa29b2,0x2f45a18a5a34,0x2f45a7edaa58,0x2f45a1836e3b,0x2f45a7e6be5f,0x3ac115149780,0x3ac1150db11e,0x648b770893c93,0x2f459b201ff4,0x2c2b87b049b1,0x2c30e518961b,0x2c30e5189716,0x17ce22f956,0x2caddc03d8b6,0x14a11720c438b,0x14a1d4c51f657,0x2cadcf2c01b3,0x14a1165346c88,0x14a1d3f7a1f54,0x2cade3b19f16,0x34a482b44d28,0x1010b8fb3306f5,0x2cade437e3a5,0x3e81251aad5f,0x2c1f93eb29b0,0x2c1f93eb29e9,0x14a058af22ecb,0x581b928a58ac,0x14a1d4c2fafd4,0x6e1991dd1930,0x14a1181343738,0x583d42348e23,0x2c382e600b59,0x6fac9bcc8f4f,0x2e93d77c0f04,0x2e93d77bd067,0x2e93d7e9fb0f,0x2c382e8cc8d4,0x2c2b7b1753bf,0x2c37555d04b1,0x2db29e124429,0x2c2b87f1f51c,0x1cdedbfab9c5f,0x1cdedbfab5dc2,0x1cdedc019886a,0x17ce980f74,0x2c2b88255fd0,0x17d4fb5f98,0x2f8986c17b,0x2c2b87b13281,0x17d4873249,0x2f8912942c,0x2c2c541a5839,0x18a0f05801,0x30557bb9e4,0x2c2b88255b77,0x2c2b88255a59,0x2c382e600b1a,0x2c382e600c3d,0x2c382e600b1f,0x3c2fc16cb0,0x2c301f19fffa,0x2e93d77d07a3,0x2d3d69c30bc2,0x25461cc96f4df,0x2c2b8a9ed23a,0x2c2b8a9ece7f,0x2c30eb7be63e,0x2e93d77bdec6,0x2e93d774fc15,0x2e93ddd84c39,0x2c2b87b05c40,0x4cfbf626b0e58,0x2e93d76e101c,0x4cfbf6264225f,0x3e98d9a60f41,0x2e93d10ac1d5,0x2c2b7ae2d1dc,0x4cfbf559d83f4,0x2c3317aa50f3,0x2c2b7b166a20,0x2df9bbb45eac,0x2f8911ab7c,0x2d5f93fc3a6e6,0x2d5e1de42c7ec,0x2c30f1e61ccd,0x2c30f1e61912,0x2c30f1df3661,0x2c2cba7c10cb,0x2c2b89f2c6f2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelNA s15_T 6 s15_d_6_3 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 247 [0x733bb600bf981b190bf90b4b1317b311,0x93bb9892899a8933b894a3795b79693a,0x1ea9da0ea92ae9d4f30d4f109ab62b9c,0x5690b490ab9792668dda68da9da68dda,0x960f71209ab9898928909d9d94a7dbda,0x2200b8cd560f88cd88de978d78cd1772,0x9b17dbb9b92000e9497da0001ea72202,0xb404b5095b00d5510a89299689220b99,0x920a898dbb966894b0bf981b197b3574,0xa90803db940ab63b80d7bebb9c90ab9c,0x8aab519e5d8f93b198c1dab500b03df9,0x80deb639f5d8ac1d54f5d6a03dbb4e5d,0xbb2b9b93b896900d0500d00d8898d5a9,0xb94b0e4fe4f0969]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := decSt W_tab 475 [0x2c2fac165b3d,0x2c3b865c0c2f,0x2c2b87b05c1c,0x2c2b87cc6d7e,0x2c2b7b05cd39,0x2c37554b7e2b,0x2c2bce104e46,0x2c37a855ff38,0x5833a6f49d8f,0x2c2b897da106,0x2c2ed2e5ad50,0x2c1ff3ca9f31,0x581bf2693d88,0x2c37554af223,0x6e19f1b88e8e,0x2c37552a129a,0x2c37497f9f8c,0x2c1f94f43f85,0x2cb9a971b2a4,0x58b5a81050fb,0x6eb3a75fa201,0x2c3aad2b4bb4,0x5836abc9ea0b,0x2d0cb64672bc,0x3253e117be16,0x5e4fdfb65c6d,0x2c1f93eb2a97,0x42b7a8c47504,0x2c2b8bf718f4,0x2c41505c9012,0x17d4893440,0x2c37555c91a7,0x2c3f448ce4dc,0x14bf9a51fa5,0x2d3c1dfe0d14,0x2d3c1d8fde65,0x14cf25f0c8c,0x2d709e2770bcc,0x3ae4a3e5aa5d,0x2df9c870aae6,0x2df9fb68be85,0x2df9c84e3d98,0x2dfa87f1a187,0x3329406f3d26,0x3329406856ba,0x588658ea9d6e,0x588658ea99b3,0x5886587c6ebf,0x5887181fd2ae,0x2c2b87b05b6f,0x2c2c4753bf5e,0x2c3821997050,0x2c2b87a96f76,0x2c2c474cd365,0x2c3821928457,0x5834203122ae,0x2c2b7ae320a9,0x2c375528d19b,0x583353c76ff2,0x2d9ae9533e10,0x5996e7f1dc67,0x2dfa87f1a1b2,0x18c7442ddb,0x2c2b7ae321a7,0x332940d68594,0x3329406856e5,0x2fb6370a2f,0x2fb6370674,0x5887181fd2d9,0x2fb5c8db80,0x2c2c4753bf89,0x17ce230b14,0x189429bf27,0x2c2c474cd390,0x17ce1c1f1b,0x189422d32e,0x3048ae3511,0x2d9ae9538dd9,0x5996e7f22c30,0x2c2b7ae32237,0x39810fb407de,0x2c2b7ae32238,0x17c7b92072,0x2f7c448255,0x2d5ed9f02226e,0x1889bed15ce,0x2d5ed9efb3675,0x2d6ced22e31c3,0x1834e1b7d9,0x2c2c7a67547d,0x3af07e2474e2,0x2d0dad9a4fcb,0x18c7442eae,0x2d60a5890914,0x1874c2d1d1,0x2df9c84e4ffb,0x18c744403e,0x2df9c8476402,0x18c73d5445,0x17d47f6fae,0x1fdc9a8c5ae,0x2c375528826c,0x3b1e538dc2fb6,0x3af17745aa37,0x17c7b8d143,0x1fdbce22743,0x2d5d5b11472ae,0x17d4865b92,0x2d5d61d94a06f,0x2d5d5a43c9bab,0x2d5ed58c7fd8e,0x17d47f6f99,0x2c3755288257,0x3475266b0139,0x2db349ef05a1a,0x3ed41d0283f6,0x21e2dd6f97,0x17c7b8d12e,0x1c459400d4,0x2c2cbafeeb67,0x2e704239af02,0x5a6c40d84d59,0x2c2bf441c3e0,0x2c2cc0b98282,0x18b4c6680f,0x2c2cba564840,0x2c2b87d2b697,0x2c2cbea06fdf,0x17cecf2e4b,0x30bbb7a632,0x17ce1c2132,0x19071e777f,0x30bba9d962,0x17d480300c,0x2f890b91ef,0x17d2778a4d,0x17d398c2e7,0x2c2fb272b620,0x18d40e42ff,0xbaf1f2b5626b1,0x2c2b88368d44,0xbaf07703e2dc8,0x186112ff2a,0x8ea7edfd31,0x2c2bd45f1402,0x109ce0d1d6084,0x2dd639be97ef,0x2dd639be9434,0x108238e6afc07,0x2c2cc0b99859,0x2c8b92e70d53,0x2c8b92e709a2,0x1801ed1594,0x10823c7a08a83,0x2c8ac66f4926,0x2c2cc0b985d5,0x2c2cc0b994a8,0x17ced29486,0x2c2bf4642f18,0x5833cd487e61,0x58fcd28a4da4,0x2e7c294cd7c9,0x5a7827eb7620,0x2c2cc0b98261,0x2e7c2945fe5e,0x5a7827e49cb5,0x2c2cc0f40904,0x17ced295a2,0x2c2cc4990da1,0x17ced28d16,0x190d8f81e4,0x30c21ae3c7,0x435cd67813b35,0x2c35a2d4f2c6,0x2c2b6e2e4424,0x2d00c713d84a,0x58fcc5b276a1,0x17ce2c00cc,0x17ce1c2152,0x2c2b87b05c43,0x2c2b88df51db,0x2c37565e6288,0x583354fd00df,0x583353c8f94e,0x583585eaaa56,0x6e1bd0ae9b55,0x2d3c1e162683,0x1cf21eabf55c8,0x2dd63320c0e3,0x1a4cf52c70,0x2d47f7dc846a,0x2d47fe38f1dd,0x2d47fe3205e4,0x8f07bb17600b4,0x4d15f3a746d,0x4d15f3de212,0xf61e57db23252,0x370fbdda235f9,0xaca5c589ddb,0x267f775be65a1,0x14bf93de614,0x14bff9a5387,0x2f8911bd47,0x583353c71ea5,0x14bff93678e,0x2f890ad14e,0x3b5689e5af,0x2d3c240ec26d,0x251f9768a97fa,0x252054409ac5b,0x583353c71f4c,0x252053731d558,0x2f890ad1f5,0x251f96b611025,0x5833594a9d91,0x2cc59d3a5245,0x176194ace2733,0x2dd6334a14c0,0x2dd6334a110b,0x2dd63320c139,0x2c2bd5a29322,0x2c2bd5a29325,0x2c2bd52a22d2,0x2c2bd47a811b,0x2c2b87d2bfd1,0x2cc59d5cbbb5,0x2cc5d054d12e,0x2c3795112ce0,0x8eac3efe3f,0x2fb5f9159e,0x2fb5f911e9,0x2fb5cfc217,0x8ea7edd9f5,0x1cdedbfd4b12b,0x1cdedbfd4ad76,0x1cdedbfab5da4,0x17ce533480,0x2c2bd45ef654,0x182134f61c,0x2fd5c057ff]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelNA s15_T 6 s15_d_6_4 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 652 [0xd4b098803d0b79fa8c989d979d0d9b40,0xba1b8d7a8dbb1129ba686a71b8b6a9f5,0x8040040da8d6b111d740d1117a98a8d,0x8a8dc90ab9c920ab95b70acb2a60dfb4,0xb72a60d60d9cdda4960d60ddada3939,0xa0ac90a70f0a0a772ac8dda492a0bd9,0xacd4b10fac9acdb90b09cd0a0a89cd49,0xd3bdb2d92af4f4b1278f4fb9c92c8dfa,0xdc949c9c90a8acd1c90a2b70f8b92a13,0x906d2a3706d077fb757dbda569770a13,0xc93bb94b0890ab989892c90ab9c92b98,0x51d3bdb22a2abcd793278bcdb989206d,0x6ad8d0a51dc9fb890a0abcd89889892a,0xb12751d870dccd9a06d09fad8d4b10fa,0xa0a8d8d1c90ac93bb989289292accd4,0xb70e8d6177430ce8d7796b8c90ab9c92,0x898f8db928910d9923d1023d3bb94b05,0xd9b122af8d79320a0b23d1890af8d898,0xd3bb90933d4a7935b799a3bb98922adc,0x9d2ea9f7da9a92afb73791e099a88933,0x9d19d4b4e8d105d09decda9b0db0da90,0x9343d7939d7919d2e7929d68ecd09090,0x3d63d8653d9b797949d00b090b29d2a7,0xd90f865b797909fb7d97929d39623d85,0x316d799b792a7816d0953d6943dfb739,0x69816db969692a11b63d692a90f2a2a,0xb9b40a898933b898909eb60905fab66,0xa0eca15d879bb66797a0bf981b190bf9,0x6a86a0dd5a92cd6a86aca4a0ddca5cad,0xddca45d456b40d41dd4420f40da8d25d,0xd6a26d1440dc2dcb6a826deb4b4caca1,0xdd7775d1a69d8a59d548a08d00d8a69,0xd59d50950d50d4a4aa0f70d26d10970d,0xa8bd926dc0d869d5185dc0da9a9a0f50,0xa9da67a0018d44ca01d492a3b3bab092,0xdada09d4ada4adaa9daa98da3ea9daa9,0x6d5b0d9a68d9ab0d9ab0d46d4ada36d5,0x8879d00d8da5b0d81eda00d56d9ab0d3,0x99db94036db9a98846d50ea9d2d5ba98,0x6d9966d5099876df999da90f97b46d88,7]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := decSt W_tab 475 [0x2c2bd458157d,0x18212e1545,0x2fd5b97728,0x2c2b87b0fad7,0x17d486fa9f,0x2f89125c82,0x2c2bd45ef0d8,0x2c2bd45ef0dd,0x2c2bd45ef1a6,0x2d31c62fa2c,0x2cc59d3a5206,0x2cc59d3a520b,0x2cc59d3a52d4,0x2d36f44b816,0xc99e9bb39c,0x2fd5c052a3,0x2c2c6f7f3dab,0x58873e73b380,0x2de206f563b6,0x59de0594020d,0x385e93a3d933b,0x59de12617a18,0x2dd634f18a80,0x2c2b87b2a59c,0x36fdf9a2d3a0d,0x2dd63320cfb6,0x2dd63319ed05,0x2dd6397d3d29,0x2c2b87b05c45,0x36fdf6d761ba8,0x2dd63313010c,0x36fdf6d6f2faf,0x2dd62cafb2c5,0x2c2b7ae2d1e1,0x36fdf60a89144,0x2c2bbacaca85,0x2c2bbc34474e,0x5886589eee9b,0x58868b97023a,0x1b8664d93d26e,0x5887d182541e,0x1b8664d93cebd,0x58868b901641,0x108238e22b903,0x10882206f2108,0x108238e299283,0x108238e299288,0x2c2ee6168420,0x2c2ee631fc5b,0x32777cd8b9ef,0x2c2de02e9bfc,0x2c2de02eaacf,0x2c2d00b640ce,0x2c2b87cbdcfa,0x2c2bbae65ddd,0x2c37952c0ecf,0x583393caad26,0x2c2b87b05bf7,0x2c2b7b05a0b1,0x2c37554b51a3,0x2c96277876d4,0x58922617152b,0x2c37554af228,0x6e9025666631,0x3091878cf226,0x5c8d862b907d,0x2c2bbae2e33c,0x2c2bbacac9da,0x2c35af9b930c,0x3091878618bb,0x5c8d8624b712,0x2ce9267a2016,0x2c2d008ce791,0x2ef2e31968e0,0x5aeee1b80737,0x2c35b5fee32f,0x2c2b87d330a5,0x2c2b6e2dc9ae,0x2c3748737aa0,0x2c961aa09fd1,0x5892193f3e28,0x53db55f19f518,0x53dc16c50e03e,0x6e90188e8f2e,0x583393a83fe1,0x2c375529cdf3,0x2c1f94a19f2d,0x53db5921208b7,0x2c1f93eb2a9c,0x53e1ffe9d4843,0x11e098c539075,0x589225f4a7e6,0x2c314b547ead,0x3f271b4daab1,0x2c379510f180,0x36e956d8a31f,0x17d48948a9,0x384ce4a6f5a5,0x2c2b87b05bfb,0x2c2b8919d8c4,0x2c375698e971,0x2c375529d55f,0x583353c873b6,0x2c39f3e45e52,0x5835f282fca9,0x1d9e8a60f5,0x34d5d1549590,0x2fa47a1b2014,0x34d5d1549654,0x19ad425611,0x2fa47a1b31de,0x19ad4267db,0x2c37552880fa,0x6c99d20034fe7,0x1d9f8c9608,0x2fa47a14462c,0x17d47f7017,0x3a87b75a792,0x70b739c093854,0x17d4865bd0,0x17d47f6fd7,0x2d60b8af8f90,0x1874cd2b6d,0x2e2a37504bda,0x18e1657dbf,0x2e1eb015b063,0x2e1db71005d6,0x2e1eb015b066,0x18db2eef20,0x2e1db71005d9,0x2e1d50db0585,0x2e1e56a74e79,0x2e1dca39f63f,0x2e1e56a74ac7,0x18dafebc40,0x2e1dca39f28d,0x18da7198b9,0x18da750a13,0x22152244dc2,0x18da6e293c,0x221521d6ceb,0x2f8914091f,0x2d5fac69717e,0x2e292c7c68fc,0x2e29d11ce3b4,0x2e29d11b45f4,0x2e292b01b15f,0x2d5fac60f1ba,0x2d610bbaa151,0x2d6012b4f6c4,0x2d60b24c3bb1,0x2c2b87b049f8,0x2c2e3996177a,0x2c3a13dbc86c,0x5836127a66c3,0x2d5fa5f6c95b,0x293f3678f7996,0x18743ffeb1,0x2e29d11c15bf,0x2e292b089411,0x2e29d1f7a1c0,0x2e29d11b4646,0x18e0d4dfe6,0x18743c8def,0x2d60b24c3f67,0x2d6025dee72d,0x2d60b24c3801,0x1874c9ba0e,0x2d6025dedfc7,0x2c2bb460a26c,0x2eb7664cdf5d,0x2ce958c96bbe,0x2d5fac67d501,0x2d5faddba54b,0x2d5fb43ef56f,0x293f375d7a5aa,0x2d5fac67e64d,0x18743c9fd0,0x163adc947f9,0x2d5fb2bd69a1,0x2c2b87a97177,0x293f3745619dc,0x2d6025c354ff,0x187432445a,0x17ce1c211c,0x163adbb7b29,0x17d47f731a,0x2f890b691d,0x2e299155b30f,0x18e1923f3f,0x2e299155af5e,0x2c2bb460a0ed,0x2e292b01c39b,0x18e0d4f222,0x22d2c632548,0x2e2924978781,0x409d15bd3b996,0x18e0ca94d2,0x22d2c5c394f,0x58865902b322,0x588744d703a3,0x1ce05a7438071,0x1cee6da767bbf,0x2c8a5aff0171,0x2c8a4e38612c,0x2c8a5a6414cc,0x2c8b4638654d,0x1cdedf2b81e8f,0x2eb7664ce2c6,0x2ce958c96f27,0x2eb7664cf199,0x192d7ca8a9,0x2ce958c97dfa,0x2c2bb4830dba,0x5886589802a5,0x2e11767d3598,0x2d0ce79a81fa,0x2e11767661ba,0x18d40e4309,0x2d0ce793ae1c,0x6459d83668126,0x58864bd1643a,0x33fecc702f26,0x2eb76ca94c7e,0x511b96058e94b,0x2c8a59de4ab3,0x2ce958c96f5f,0x2c8a5b70a19b,0x1ba1d06420b70,0x2ce958c288bb,0x2ce92c0b5829,0x1b8664d716146,0x2e1176764f2b,0x2c2b7ae2cf79,0x2c8a59d6f6e9,0x2ce958c9f690,0x33fecc702b75,0x2ce959949256,0x2cea851d42af,0x2eb76ca27313]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelNA s15_T 6 s15_d_6_5 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 499 [0xd8a66d548a8c9d6a99dbb46aab56dc0f,0xd8aab51999896d8f93b19f9db79d0bc9,0x2b2bb0feb595d15f3989d3973dab1996,0x5a9e2da9a92b2b2dd39a5d0e01d5b5a9,0x8d1d5d39f2da92b2ba9d39b5d2b2b76d,0xddbdaa6d39da4ca3a0940d4ca00d4495,0xd0e9873de9d3a56d746d0936db6ddaa6,0x3bf9a6d020b9b920fa8c9899b4d979d0,0x88b9d6ac0f898888899d79d0db6d25f2,0x2b096986a71b197e91f9bb6a9e9d8b19,0xf793f0f7909e0f09092a3795b799b79,0x5b795b790e09d979eb4b4ca79792a79f,0xab092a0bd92a70d7930970d79792a379,0x9892a70df9d109fa6af9d14f9d2a3b3b,0xda605dabbca79793ca79799ab9898988,0x898894dd840ad4dd794a793790ad4a6b,0xd50992a79c6d3079d6db9c6d40b90a9a,0x19fa8a0ad6d548a0a89c6d3489992ad6,0x4b5792890b79791adba373310d8aab5,0x37798b73172ad6217c92ad5889891ad6,0xaab4a6dd797934a4a79795dd791adba,0x90a9a01f80e899b9a6dd898939a8989,0x83d509983db9894b0895dd2b072b901f,0x90a83adb923bb90a3ad898892ad9910d,0x62a7ddab82992a3ad798377dd0a83d58,0x4b4ca79eb0933d794a2b379790e091ad,0x7930970dab8a10d11f5410d8a11fca79,0x94adda0dada499b1b2a11f5090e2a70d,0x8921f8411fd96add0d5ad86ad6795ad6,0xab7d1dd1d077e97283dc931f7ad831f6,0x77979a6d795b990b496b9]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := decSt W_tab 475 [0x511b960520fe0,0x2eb76664f87b,0x2bc871fecea,0x192d7ca139,0x192d801293,0x2bb67ae40b8,0x2ce958c9e5e2,0x180144d69a,0x2c8a5b709dea,0x1ba1d064207bf,0x2ce958bbaf50,0x2ce92c047ebe,0x1b8664d6a87db,0x58863efa0f17,0x2e11767d31dd,0x2d0ce79a7e3f,0x2e11766f75c1,0x2e1176954b4c,0x18d40e3f4e,0x2d0ce78cc223,0x6459d835f952d,0x2c2b6e2d67ba,0x2c8a405aeee0,0x58863ef98d37,0x2c2b87a96fbf,0x17ce1c1f64,0x2c8a59d6f6ee,0x2e117cd99f50,0x3ddd56a0294f1,0x2c8a59de94e6,0x2d0cbadc6afc,0x1fa604b5f4ec7,0x2c2b7ae2d154,0x2c8a4d105883,0x2e117676c7c1,0x2d0ce7941423,0x2e11777887ef,0x2d0dba7fefe2,0x2d0dba64651a,0x2e11700c277a,0x3ddd55d351d1b,0x3f3fcf610713,0x2e1176795306,0x3f5783ec68f5,0x18d40acdf7,0x2e1176764fa0,0x21577d7b0d8,0x361d0f4fd9c,0x2c8a4e7d3c20,0x107f9064705d78,0x2d0cae0ef326,0x1fa603e91d6f1,0x17ce1c21d0,0x2c8a4d10587e,0x2c2b7ae3a9b8,0x2c35e2af31e7,0x2c8a59de4714,0x3f7a1335815d,0x3f85ed7b3253,0x2c2b87b05c87,0x2c2b88d18c77,0x2c2b7c0aec32,0x2c3756509d24,0x58356c5d69ca,0x2c21b9336b6c,0x581db7d209c3,0x2c2b88369fd2,0x2c2b87b05bf6,0x2c2c740af053,0x2c384e50a145,0x2c2d011a0555,0x2c2b87a96ffd,0x2c2c7404045a,0x2c384e49b54c,0x58344ce853a3,0x2c2b7ae41b26,0x2dede13b14a7,0x59e9dfd9b2fe,0x1cdedbfc00af1,0x1cdedc6235b15,0x1cdedb95cbcaa,0x2c2b8d563eb9,0x2c35fc4354b0,0x107e9749977f30,0x1cdedac84e5a7,0x1ce056110478a,0x2c2b6e2d67fe,0x1ce0570c8d3cf,0x2c2b80968126,0x1d34ca738a416,0x136a6aed158e58,0x6e1993bb13c9,0x1094ad03dc59cd,0x6e1993be8522,0x2c081f3d75e3,0x58041ddc143a,0x6e021d2b6540,0x42061e903843,0x2c2b87b05ce7,0x136a6aed15a0e6,0x6e19d39c3527,0x10a3d0cc84f3eb,0xf5351ba4480,0x2c2b87b05c4a,0x1094ad03dc6c5b,0x6e19d39fa680,0x17d47f6f14,0x2f890ad0f7,0x2c2b89431a1d,0x1ba1cd3278a62,0x244e0f55b06,0x2ce925a81a31,0x2ce92c0b6a55,0x1b8077b43ec4c,0x2c2b87b05b50,0x2c1fd3c8d7c5,0x581bd267761c,0x2c2b87cbdcdb,0x2c3788543b97,0x6e19d1b6c722,0x2ce9267a1148,0x2c3111d6bc4f,0x2ef2b0215542,0x5aeeaebff399,0x7a565f6edf947,0x2c2b894328f0,0x1ba1cd3279935,0x2e40df94082f,0x244e0f569d9,0x2ce925c39bb2,0x2ce92c26ebd6,0x1b8077b5f6dcd,0x2c2b8a41ecaa,0x7a56590d1125d,0x7a56597346281,0x2d0cb4800fb5,0x2c37885439a7,0x583386f2d7fe,0x2c2bae3b485f,0x2d0cb494ae85,0x645859bdc1fad,0x2c2bae0e88b6,0x17fae4887e,0x2c2bae0e88b7,0x2faf6fea61,0x2c2b87cbdce0,0x2c2b87cbdd04,0x583386f2d9d9,0x2c3788543b9c,0x2c3788543bc0,0x2c3788543b83,0x3b89b59d2d,0x2f517bd6edd6,0x583387ff5f41,0x5c99608cd57d,0x62f9f577b8289,0x2c2b87b10d68,0x2d0cbadc7d28,0x1fa017931d9cd,0x2c2b7b053e75,0x2c1fd3cc4b13,0x6e19d1ba387b,0x2c32247e4f7f,0x2f98932a6405,0x5b9491c9025c,0x645861522f34a,0x2c2b7c4fc726,0x3172b455d673,0x2d0cae31603e,0x1fa016c86bce3,0x2c2b7cd60bb5,0x645859578d166,0x2c2b7b053e70,0x2c2b7b053e99,0x581bd26ae950,0x2c1fd3cc4b0e,0x2c1fd3cc4b37,0x2c1fd3cc4afa,0x23d52daca4,0x2f517bd00b25,0x581bd3215ee2,0x5bcfd5257711,0x62f9f4ab4e41e,0x67199554dee9d,0x583353e9b675,0x583353e9bfbc,0x671a522e8847f,0x3791265cfc6,0x2c37554b6446,0x6e19d1bdd0cb,0x2c37554b644b,0x6e19d1bdda12,0x71cdd474c817,0x8977311a73f9e,0x58335586b6c7,0x5833564af398,0x2c39277a5dbd,0x6e1b70dce948,0xedcd511aa2a71,0x2c1f94d1d20b,0x581b93707062,0x6e1992bfc168,0x2c375726076b,0x583355c4a5c2,0x2c3781dfb0ec,0x5833807e4f43,0x2c2b87b0491e,0x2c2b7ae391d8,0x17ce22f8c3,0x583354aa5740,0x583353c71ea7,0x583353c71efb,0x435cd673fd1d7,0x2e40df93f994,0x244e0f55b3e,0x2ce925aeeed0,0x1b8077b445434,0x2c3a4092f961,0x58363f3197b8,0x1b8077b43da17,0x244e0ee749a,0x244e751c4be,0x2ce91f3ddff1,0x1b8076e7661e8,0x1b81348bc14b4,0x1bb2d75c6d9c2,0x1b8077b43da6b,0x35035b4bfc62,0x2c2b87b04973,0x2c2b7ae42f8f,0x2c1f94dc2616,0x2c37a83391be,0x2c3755289816,0x583353c7366d,0x2f9886528d02,0x5b9484f12b59,0x2c07ff50587d,0x31c5991e0941,0x4205fe9fa794,0x5803fdeef8f8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelNA s15_T 6 s15_d_6_6 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 272 [0xdaad096b5ad2b0b54a8ad09bb0ad8dd7,0xb7797993d52a6b6ad6972a39ad79698a,0x909d9d9792893d79d979e6d86b6d1e8,0x9ddd0db90907d8f6d798b21f894dd8dd,0x1a0a70d4a7979333dd6daadf6dc6d9ad,0x1f890a39dd0e8935f8920dcbb0d89cb1,0x309092b29eb10a8b7ad0ab0dfb50a8b3,0x540d40dda6b49e93377b12adc99a8989,0xada2a3bd9822a70d793239396b40d8da,0xad79d9eb9939bddf9add400d8addda5d,0xddb988cdd69da4ad6bda79793bab2b0b,0xd50dc9d9b9a3d70d0b1bb999d941ff9c,0xad2bc95a5a89897ad99a3d2a8bd979a3,0x3bbad139fabb39cb3b8aa3d0afac989c,0x7d1d677090a3bb989249fafadad6f9fa,0xf4939ead1961fe90969eadd1d72b09fb,0xc9ddd891ddd7bdd579addd09add59a61,0x70d8edd3b090b4939fa1c9]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := decSt W_tab 475 [0x5bcfc84da00e,0x3790c094fc5,0x58334711df72,0x17d55bc554,0x379125ee3cd,0x6e01fd41de3a,0x2c3a5a196082,0x1acca9af59,0x2c3f8aca7cf2,0x2c3b7ff1c6cc,0x71cdc79cf114,0x583353d9c823,0x583353c97d0b,0x583552d02973,0x5836856f2fce,0x583353c97ee6,0x5837f18c0799,0x583353c90a01,0x1cd2160a6c,0x3486a16c4f,0x3894023b5b74,0x175e0ecd4eeea7,0x2c2b8d64041d,0x1cc778e6e4b835,0x2c2b87a96ff9,0x2c2b6e2eaa31,0x17ce1c1f9e,0x2c0801135718,0x5803ffb1f56f,0x6e01ff014675,0x2ce92d06aa28,0x1b8077c3f2c1f,0x2c3e11e704e1,0x583a1085a338,0x2c33ca120c8c,0x2c323e04a412,0x2c3e184a5504,0x2f80d1c72b20,0x5b7cd065c977,0x717acfb51a7d,0x13d106224c16,0xedcd511a35106,0x2c08003700d8,0x5803fed59f2f,0x6e01fe24f035,0x2ceaa4f5b28a,0x1b808f42e3481,0x17d67cf688,0x2f8b08586b,0x367eaa5e913b,0x2ef2affeebcc,0x57fbb1da8468f,0x18345d110f,0x1d65023d91,0x35198d9f74,0x2c2b8d6ae6cf,0x1cf374e583568b,0x2ce925a1ed55,0x2c2b87aa321d,0x2c2b6f96e2fd,0x17ce1ce1c2,0x2c0800af8003,0x5803ff4e1e5a,0x435cd6739695e,0x2e40df947017,0x244e0f5d1c1,0x2ce925b062fd,0x1b8077c203945,0x17ceff57e2,0x17d562a806,0x2f89ee09e9,0x2c3a408c1ff6,0x58363f2abe4d,0x1b8077b3d00ac,0x2e40df863985,0x2e40e5e989a9,0x244e0e79b2f,0x244e74aeb53,0x2f890ad150,0x2ce912887668,0x1b80761c0f85f,0x1b8133c06ab2b,0x1bb2d75c00057,0x1b8077b3d0100,0x2f890ad1a4,0x2c2b8d6e5828,0x35035b4522f7,0x10c0a902741eb8,0x7a56590af28a0,0x2c2b87aacfd4,0x2c2b70bb858a,0x2c08004154e3,0x5803fedff33a,0x6e01fe2f4440,0x5833471238b7,0x2c3c19414a14,0x583817dfe86b,0x2c324467f435,0x7a5657d95ed13,0x7a57d32214ef6,0x2c1f93e7b667,0x581b928654be,0x6e1991d5a5c4,0x1fa01792aedd4,0x2c2b6e2d6772,0x2c07ff505882,0x6e01fd3e45ea,0x2c2b6e2d67c2,0x5803fdeef903,0x2d0cb4725929,0x2c2b71cef15a,0x2c2b70f97dcc,0x2c085257f6fb,0x580450f69552,0x2d0cb551ff5c,0x2c33d6d8acd2,0x2c3105024d5f,0x2f0a4b0e41b6,0x5b0649ace00d,0x645861522ef8f,0x3172b44eea7a,0x2d0ca159893b,0x1fa015faee5e0,0x2c33dd3bfcf5,0x6458588a0fa63,0x6459d3d2c5c46,0x2c2b6e2d6796,0x53d9da401fc2f,0x5803fdeef6bf,0x2c0800ea06ec,0x2c07ff5058b6,0x2c0c36dccc4f,0x2c07ff5058bc,0x3335078e7670,0x2c07ff5058a6,0x53d9d90e9445f,0x2c2b6e2d6758,0x2c07ff505869,0xc00b1ba13,0x2c2b6e2d678e,0x2f517bc91f2c,0x5803fea56c51,0x5803fdeef956,0x5805f02dee35,0x5803fdeef8f0,0x5e148fa47e2f,0x5803fdeef8cf,0x62f9f3ddd0d1b,0x2c2b6e2d6759,0x58334711e8b9,0x2c2b89992813,0x6e01fd4247fd,0x78c1a53b6a5,0x6e01fd42531f,0x2c374bbe909b,0x6e01fd41e781,0x2c3ae03ef361,0x6e03ef7d3f3b,0x74128ef3cf35,0x8977304cf689b,0x3a2a4e2b35,0x87927c5897a,0x2f891d7acc,0x583347134768,0x58334b777d74,0x58334b7aeecd,0x58334aa209e6,0x2c2b7bc28d72,0x2c21330dda82,0x6e1b30fbc7ea,0x719290f5e5e8,0x5833553403e1,0x1fa0d46aa0235,0x1fd2773b4c743,0x2c2b7c8a3b81,0x581b9289f830,0x2c2f06001bda,0x2c37552aebb1,0xe00f4e6094bdd,0x2c37552aed8c,0x671a522c61515,0x2c22a58e007b,0x3613f124ba57,0x2c1f93eb9cbf,0x42060506994e,0x32b2b345459e,0x2c2b7ca254f0,0x2c2b87b04975,0x583353c98dbe,0x583353c98f99,0x581ed0e3cfc7,0x63baa1903a92,0x583353c8828e,0x2d0cb479941f,0x2d0cb4791b54,0x2c2b7c502d2d,0x2d0caeeeaf3b,0x1fa016d440be0,0x2c1f96e772ee,0x581b95861145,0x3ffc6dd0cb7f,0x2c252abc9e4a,0x2c2b7ae2d1e6,0x2c1f93eb2aa0,0x45084a610416,0x400848167c70,0x387c474cab4b,0x2c1f93eb2b45,0x6b3875f76aa60,0x2d0cb47a277b,0x646815bb53402,0x2d0cb869d553,0x34a48a848102,0x2c2238f5ae28,0x581e37944c7f,0x1083f6313285cf,0x3172adeb9c33,0x2d0cae0ef302,0x1f9f5856ca823,0x2d0e66da63c2,0x1fd2766e74f6d,0x401ffca1de52,0x2c233216e37d,0x581f30b581d4,0x2c2b7bbf2721,0x2caddbe16b3c,0x3790c026d14,0x581b9289eee9,0x2c1f93ec223d,0x17bb07d2f6,0x2c1f98659885,0x35fc3c995875,0x78c0d8d183a,0x2c1f93eb9cf9,0x4206050704ec,0x2c1f98735de9,0x2c1f986909de,0x2c212cbf3270,0x17c89526e9,0x6718d6188bcf3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelNA s15_T 6 s15_d_6_7 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 294 [0xbbad16970beddbb6099abd97093b49d9,0xab790b49eb57f92a0bd7932fddfad2a9,0xeb280fb0917d3b1bfb2d9d917d70d862,0xa509dbda0e0991fd97917d81bd81bdb9,0x3b1b390d90ed70d860792a79d94a7dbd,0xb122a2a70d793272a379b009090ed0ed,0x993d792b09694b0bd4b0bdb92892aab9,0xe6d096bd9a1f02ed709a1f6993d091e6,0x1b3900ed90b2bd860798b782bdd0d9b0,0xad85edcdd092b5b79092edd92a7983ed,0xb1b8bfad6ed51f53b1fad5ed41fe9698,0x9c1f09692ab1f3b6b691ed94ed2a3ed0,0xa2a870d7edf8d0e33d07dd0dd0db9b90,0xdb22a8bed2a7ed867789ed13d8eda3d0,0x1ed90baed5bb692a9ed3bdb2d92a3b3b,0xd1f20d40a0ac9bb3ac98929d1f53a349,0xa896a8a9ac9db7bc949c91bdbc9eb89,0x6aced6a0a7ed1b65a0a0a89316d09e1f,0x3bd55feddcb643bd89]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := decSt W_tab 475 [0x37905984562,0x31c5a5d372df,0x2c1f93eb9cba,0x420605069007,0x2c23cb6666c5,0x2fd3d6646b40,0x420757928ef6,0x48169058a238,0x7217d5c033637,0x2c2b7ae43345,0x581b93403db9,0x2f7c5a873f,0x581b928b1238,0x581b970b198e,0x63a2ed04d8b0,0x581b970e8ae7,0x5bcfd50309f5,0x5bcfd50309cc,0x581b951b577e,0x67f13856203d,0x2c2b87b15d2e,0x67199554e52b3,0x3790c0953b6,0x2c2b87b15d43,0x583354a39f3b,0x2f89122122,0x583353c7c916,0x2c2b7c8a3be9,0x2c375b0210eb,0x77f63a8747d2,0x3b5689e63e,0x671a523a26033,0x379126633f8,0x2c3757297c8f,0x6e1b2ab0b82d,0x6e1b2a9877c7,0x2c375607f5ec,0x17d4875cf6,0x3b57663b98,0x6816eee683df0,0x6e1991dd2f88,0x3b5689e5b1,0x2c37552942ca,0x2c22a58ec173,0x17c7b991a1,0x6e1f489b1e56,0x780def12a9b4,0x2c37552ba187,0x2c3feaa441fd,0x17d9269bcd,0x2c37552a6baa,0x2c375529e437,0x2c3756e805e2,0x6e1cd03320cd,0x6e1e3c4ff898,0x583359ab034d,0x58335586a46e,0x25ccbe5961bc4a,0x583353c87ed8,0x25e2bc58b10b75,0x583353ca474a,0x583359b8c8b1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelNA s15_T 6 s15_d_6_8 := levelStepA_fast (nl := 266) (nx := s15_x_5) (decHints s15_P 80 [0x5c95af1f7b6a55f65f0a0a4bcad1090a,0x96b1984bd5980de909694bdfbc99b8ed,0xd3bd75bd69e92bbedfa56175f80d8a9,0xe914b55ffdd12f99612f8bb61985bd68,0x60b8f91b197b10a0bd8988965f5bdad5,0x4949]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ s15_d_6_3)) ++ ((s15_d_6_4 ++ s15_d_6_5) ++ (s15_d_6_6 ++ (s15_d_6_7 ++ s15_d_6_8))))
theorem s15_l_6 : LevelNA s15_T 6 s15_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_6_0 s15_l_6_1) (LevelNA_append s15_l_6_2 s15_l_6_3)) (LevelNA_append (LevelNA_append s15_l_6_4 s15_l_6_5) (LevelNA_append s15_l_6_6 (LevelNA_append s15_l_6_7 s15_l_6_8))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 1982 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := decSt W_tab 475 [0x5fb37888529ca8,0x5fb37888302b7e,0x3393ecdb8f33,0xe16e717e061ee,0x2c2b8ba7e9f5,0x1db1b7bf01,0x2c502f238302bafc,0x17e1eb0e42f10d,0x2c2b87d63861,0x51f4c50424c555,0x2c2bc12e69ba,0x2c379b741aac,0x58339a12b903,0x53ac90e8d0e01f,0x51f52396636265,0x520aab3b924c9f,0xa3a73cabe21632,0x566c50d2bac57f,0x520aab61e62d71,0x540488e60e1ccb,0x267f775be5339,0x44e19debffc8603,0x5209181e894000,0x51f5530c4b1e30,0x550c70ddc5d2cf,0x51f4c503f84fbd,0x51f4c4c4172e95,0x51f5239644b5e8,0x520b2195940514,0x2c2b6eb038b2,0x2c3748f5e9a4,0x5833479487fb,0x539692e98190f4,0x520aab02a840b0,0xa3a73c72f80a43,0x2c2b7ae443f8,0x539692dcb45da0,0x2c1f946a899d,0x581b930927f4,0x6e19925878fa,0x2cade2528ddc,0x51f4c50a624ebc,0x2c2b87d66879,0x2c379b740bd4,0x58339a12aa2b,0x7fd5d8df9b5c7,0x51f4c50a624388,0x2c2b87d63847,0x2cade2528dca,0x51f4c50a624eaa,0x339fc7282697,0x51f4c50b9b812e,0x51f4c50424c53b,0x2c8a5a03b2d2,0x2c2b87d64713,0x2c2b87b068b1,0x2c2bc12e397c,0x2c379b73ea6e,0x58339a1288c5,0x17ce2a1dd5,0x477c791ebeade,0x2c2cc71cea59,0x1913f2ea21,0x477afb0c83fc4,0x477c76553a1a7,0x51f4c50a62b0f0,0x51f4c50aae011d,0x51f4c50a8f04fc,0x51f4c875882632,0x51f4c7096b4e67,0x51f523dc8fcaff,0x51f4c50a6232d6,0x520b2d6ff8625d,0xa3a7bee0482bf0,0x2c2b87d638a5,0x51f4c50a7ae0a3,0x53ac90e8f6cf7a,0x2d188ec5c632,0x51f4c50a7aca5f,0x60ecaf6ddc22e0c,0x2c2bbaf0b94e,0x51f517c8f227a6,0x3591822a31bfcb3,0x51f4c50a7a4c45,0x2c2b87d62795,0x51f4c50a7a4c3a,0x2c379b8be452,0x51f4c50a7a4c3b,0x58339a2a82a9,0x51f4c6cfed9901,0x51f52f70dcb768,0xa3a7bee07bd027,0x2c2b8810c68b,0x52e6a2ef299d0a,0x2cade27171c1,0x2cade8d4c1e5,0x52e6a2ef2cf64c,0x14a117edd2cba,0x51f4c6cfed884e,0x51f4c50a623317,0x51f52f70bdbb47,0x520b2d700d0a73,0xa3a7bee05cd406,0x2c2bbbe51c00,0x51f517c9e68a58,0x3591822a4105f65,0x2c2b88ca9737,0x51f4c6cfed6c80,0x2c3960ff0498,0x51f4c6cfed6c81,0x58355f9da2ef,0xa3a7c2919a66bd,0x2c2b89add029,0x2c2f2c53fcac,0x339fcd849048,0x5fc976877f7aab,0xe2ce5172fb119,0x51f4c50a623480,0x520b2fb52dc55f,0xa3a7c1257d8ef2,0x37306e1e5f03,0x1ce057bcc773a,0x2c2b88e99713,0x2c2b88e99358,0x2c2dc03724e1,0x2c399a7cd5d3,0x17d418210e,0x22dc058b4e,0x51f4c53da292b4,0xa3a81df8a20b8a,0xa441466eef0814,0x51f4c50424c179,0x51f4c50a6232ff,0x520b21dbdf097e,0xa3a7b34c2ed311,0x51f517c8f216f8,0x51f517c8cc3896,0x51f518024a0961,0xa44146752c75b6,0x2c2b8baecca7,0x51f4c5bd64d921,0x3591822dc73de6e,0x2c379b73dd71,0x58339a127bc8,0x2ce925af026e,0x2c2bc1274086,0x2c379b6cf178,0x51f4c50a5b5961,0x58339a0b8fcf,0x373c48640ff4,0x2c37552951a2,0x51f4c4c417b98b,0x583353c7eff9,0x51f52f708a2233,0x2ca2019bba4b,0x51f52f708a2234,0x589e003a58a2,0x2c2b87d6279f,0x2c2b87b04955,0xa3a7bee0293ccc,0x2c379b74ea7c,0x2c379b6cf543,0x2c375528844b,0x520b2d6fd9733a,0x6e9bff89a9a8,0x58339a127868,0xb7a5ca7654ac1c2,0x2c3c7919d58c,0x583877b873e3,0x5f19868d051d20,0x3340f4fa9b4d,0xd7cf51cb537c1,0x2c2b87b38615,0x1dcb44ff8d,0x2c78fd6c3b2a9fc4,0x17f7e90d9922e9,0x53ac90e8d0e017,0x51f4c4c500fa58,0x51f5239663625d,0x51f4c4c4171f94,0x51f4c4f0ce507c,0x520aab3b923dc7,0xa3a73cabe2075a,0x51f4c576fa853a,0x57b632c86068fc,0x52e6a2e239d570,0x2646e761e1dbdbf,0x51f4cfe5237a12,0x51f4c59d4e81e1,0x566c50d2bac577,0x51f4c4c4171fd5,0x51f4c51722314e,0x51f4ad6296cf6d,0x520aab61e61e99,0x550c70ddc5d2c7,0x51f4c503f840e5,0x51f4c4c4171fbd,0x520b219593f63c,0x535498eb93a36b,0x51f4ad033d64e1,0x520aab028cb40d,0xa3a73c72dc7da0,0x2c2b8af16ed7,0x535498eb8d018c,0x2c2b6e94adea,0x2c3748da5edc,0x58334778fd33,0x2c1f944efed5,0x581b92ed9d2c,0x6e19923cee32,0x17ce5332a1,0x477c79248ce8e,0x477b05d22b754,0x477c811ae1937,0x53ac91954a6458,0x2d188f22a62c,0x60ecaf78a15c2ea,0x2c2e4cc01890,0x51f5187545bc84,0x35918234f6f9191,0x2c2c3429bc73,0x51f604c98f8424,0x2d775aa11c3c,0x51f604c98f8425,0x5973593fba93,0x51f517c8cd0ba6,0x3591822a2f6e0b3,0x51f4c4c59f583a,0x2c3756b0f052,0x51f4c4c59f583b,0x5833554f8ea9,0xa5f91e2165f137,0x566c517f3b1f6d,0x545c8cb0f72b83,0xa5f91e2146f516,0x17d425ea28,0x2c3416c78a4c,0x39ebbc2e268e,0x2c2e4cc6ee4f,0x2c2e4cc6ea94]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelNA s15_T 7 s15_d_7_0 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2522 [0xbc93bb944b40e5ab929eb4b0bb505e90,0xbb59810d199991eeb54961d893bb9ab8,0x19b59ab130200bb08ab09910d61d99,0x9eb33349eb3330049eb3332e0bb18b3d,0x9c92947d29c3d82949eb33847d1e0334,0xc90ab9ab8bc9d3dc9892bc944b45a5ab,0x4419e3d08e1d42db0e3d420db046b4c9,0xb71d77659e1dbb66871d409099bb94b,0x20e3d005969ea881d9999bb59f1d0e39,0x594b116059f1d991a1a39e1df93a3a62,0x40d44b44b444b4447bd5e91fb441b850,0x91b5ab008b4059e905501a391a39f3d,0x2db94b42b98bb94b44b40e09f9bb64b9,0xd90b02d79862ab79ab798b779ab8b780,0xb6059298a1dd91bfb2995b991e5b99d9,0xc98bb909fb4fb404d441ac999393a89b,0x890a898bd0e3bb90904d88bd4b49b044,0x481dc961dc914d0ec94b02d891b6471d,0xabb39691dfa9bfa1fa6b13ba1dc9c939,0xb457d0630d0630dab0080d07b62b12df,0x6aeb1e6877dca07aab0ca7a67d0ab005,0x1dbb591a57d8a1e3987d6a6a77d6593a,0x2d19ab193968834d2b6980d887d8a8ab,0x9bd75b24d4490ddb071b59394b80d883,0x66abd7ab0eb66842d4474d90d864d40,0xdeb34d44d4b8b6406cb4084f80d0641d,0x652d6396396b7d3968b68b1e652d1964,0x5962d032d7a7a70ab0efd7a03968862d,0xbbd0497d4400e959197a1992d782d07a,0x5972d47ba7dbb4b4ffd5a494d7407a59,0xa4d7765942deb1e67668b68a4d482dab,0x91980d1b892dbb5980d80d84d3e4b80d,0xd55b4dbb4419bb001e5443e2b551e01,0xb3e04eb668dada6b0d6651e6daeb666b,0x62e44ebb3e040eb664bb03965b1e42eb,0x9cb6bb680d80ddbd39cbd64419bb0039,0x939657bf90b8f92b596ab4df9f90b1ef,0x8a997b59dbd4b80d9b550e992b9986b5,0x5bcb239eb50cb277344044697194b80d,0x9f1d3977e1d68bb96994f19ba2220e3d,0x490ddfd698d4d446969c4d40ebd691a9,0xd0cd0fbd7787872877787599bd70e30d,0x4e7d74242e4d2464d040c4df4d2e4d90,0x15d790de7d4200fb0db7d088f7d41cd,0x8bb9ca74db9ca72b9caa4f1b595b22cd,0x6ad4d6776a7742d77083cd0eca21cdeb,0xbb2ddb490d25d6a6a3cd7b205d3a78f9,0xa8a10fab28a1a99fbd84d88ad7d3b8a6,0x35d772e20abd030d20f59cb4b44325d8,0x5a41d4b30db935d7fb208c2d30d45d20,0x7637665db955db9b92b95ab95a3b0eb9,0x7b12b9b1675d755d762c2d13367bb666,0x9865d99bb208ddb1db10e994b80d57d1,0x494198b3b27b6b4193b9b4bb5b445199,0x8d3ba985d4eb343219885cd418d485d7,0x3e9895dcaca01918d7d94a72b0002223,0xa95d2b19d2d1a9763af9bb673e97e937,0x9391a99993b9b54928dcb54549e2d6a6,0x272299993939e2d8a8aa5d5b198a8b19,0x4b2e4292a7b5d707b798b7795b2b0007,0xe9660a8989b5d45b2bc9893bb95a89bb,0x80dcb56b19496f2de96a761b1a9e98f9,0x9f999999b5999f2d8a996b191a88b52b,0xe9e9b4f76cd32b52b8b2cb58596b197f,0xab0ab19bb591939730f575b9b322b55,0x9094a3e02223948d400d0193946cd644,0xb4f3bb9bb4b5e4294a8c5d4a01974a77,0x610bf9b4d0bbb6731b9a58d9ac5d4198,0x49443e25e19a958da90b48d19a9fba97,0x49eb334e25e1949bb1144221919bb10e,0xb19939792797a40f49eb334422194b33,0x9c4f594a18d24a048585d7e7d52dda19,0xdab5b2d993ba9d2d7a905d5b55cdf7d1,0xabbd2b58d4f19ca77926bda62d08eb28,0xab5992bab5b0d843b2bb0d72d460f42d,0x8cd77393932b5192ba975949ab8598b1,0x66bb1e64ab30f4ba938d19a915d59397,0x90e3978d8f9bb659f948df96acb6f9bb,0x8d8a9999bb599910d88a88a0e99392b9,0x1d6703d2077cd88d27272059759767d7,0x5db9b5db982d03d5ab9095ab98bb9cac,0x5d795df977d767761e7898db9b942b9c,0x2b99d9e4fd94abb2d97a0b98d7bb627d,0x999fb2997b99a5d92db1dc1d99395b99,0x55e968dfb442b221919e95919e98e5d9,0x6a779173a767f97773e9a8d6e94219cb,0x999cd50b99cb57a519b8d6a7bb6198f9,0x99ab1988a94d8a99d9a8d11a99395b99,0xb898acd6a9b8955da4d48c8d4b8d8a99,0xa13d6a98dcb646a58d6a71d896a3a6a9,0xda2d81dc98a1a0e8ac980fc99adb4c95,0x9eb66727775913d8ae5d8a3948a0a65,0x19e929e93b31919e95906d6c8d762613,0x806d99bcd670f768b66e9eb664949e95,0x6a77619cb66a51d7676766f2d175d7b1,0x6351d6e935bacd766717eb673677760b,0x165bf4f766e980de9e966611e97b3ae9,0xde2d25dcb91dfa18d8d86b17b1a980d7,0xb80d4df80d4cd50e394b1b4b78d396c0,0x6acb666366511390b2b80d4b1be4f594,0x99b11a8a88a0eeb549e8d6a7760b1a97,0x799b02b00e7a5b245e94e8d8a9999bb5,0xb110d10d9910d1eeb54923d77ca7a597,0x942b213290446b485910d10d8a23dbb0,0x33349eb3334449eb3332e4bb14698b44,0xd2692bdb25949eb33448f8d4433494eb,0xa597dcdd979799b0ca07a8bab5b27af8,0x404433d198fb30d45931d7d9d91bca7,0xd82b21e8a6b1ecb60204cadb598ab00,0x9455457d992b9930d45a801b14ab0193,0xa0dbfb4596acb6449b0ab1b1b55b459e,0x95a45a09d5967d42b25b1166b598ab0c,0xdb000b1d991b3b8a3977d786cb6cab90,0x97a698ecd09db00694a9b7920027adb0,0x3b290ca7bcad0dd0d8b809b0b929d7a6,0x39d7986070d792a7979ecd78b7839dca,0x9843dd91b3903bd923dd9d919d0ed90b,0x9c91b39d891b63b6a9b899b1e893a898,0xa6b10b43dc9c91b0b8a8ac98a1ec91ac,0x19bb000849dfabb3969bfa87de8dfa1f,0x63d3b196b44005551e2b5544192b5500,0x1d66da8da655da1e601db0d2e6dada55,0x1df982b5963df9f90bf9f980ebb60e0,0x7b59eb5599993b8a8a997b5939657bf9,0xeaea9beb30d21d5931d30d293901d88a,0x2020dd1dd3e08888816d9b21d21d90f,0x98b90f5b290a0fda0ba69dba059d0ba7,0x846d098bb92959d0e8bb9b90e099b095,0xaf946df92969d3a7f9bb6779d716d709,0x9290e1a05f99391a89d6b992990d73d3,0x315f3696b69290eb3031973d1a9956d9,0xd3a0ef9293a1db63af9bb699d37b3ae9,0x99291a1a9b1391a9999eb549cb554966,0xa5993ba9fb0bf92b5b811a11a66d1a0e,0x13322ea30d00332e2113322003322001,0x2979d97979097a795b2b1e0b0f2b021,0x72dd329bb55529db269758592a7979aa,0x40d2dd645b41e0ab19bb592b5e9e9a0d,0xa0294a7790909aa5e0203976d00d4029,0x4aa9d4aa]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := decSt W_tab 475 [0x315b062db227,0x51f518754c8e88,0xa4428641084de6,0x2c318b35a00b,0x35918234f766395,0x359196e82956790,0x2d77674fb5a1,0x597365ee53f8,0x51f604d6373190,0x2d776748c9a8,0x51f604d6373191,0x597365e767ff,0x2c2c3429bc82,0x2c2b87b04981,0x51f604d63e0b39,0xa5f91e21135ddc,0x545c8cb0c3945e,0x2d775a822d32,0x2c3755288477,0x545c8cb0c39487,0x545c8cb0c3944a,0x2bffb4073cab8,0x57cc317430121d,0x597365ee5098,0xb7a5de7312699f2,0x2c2b886a4229,0x2c2b886a4d4b,0x2c2b895ea4db,0x51f4c504b8cf1d,0x51f4c61d10a8ab,0x2c2cd3dc8fd2,0x2c38ae2240c4,0x5834acc0df1b,0x2c2b886b1d1b,0x2c2b886c61d0,0x2d3c1d9728ce,0x2c2b87d31e12,0x17ce29db91,0x2c2b886a317c,0x17cedce121,0x17d5403145,0x2f89cb9328,0x2cade3e546fd,0x2c2e73140484,0x2c2e7313e8b4,0x17cfbca8b9,0x1abfe9e87e,0x3274754a61,0xed31c966e2e7668,0xed31c96f45adefc,0x2c2b87b38ba6,0x2c2b89c5ed49,0x1913f2d5b6,0xed31c966e2e65ba,0x7fd5d8df99dab,0xed31c966e2e65bb,0x7fd5d8df2bafa,0x55fe5ad62e4a41,0x2e58941f770e,0x2e589418945d,0x51f4c8028c83bc,0x2c2b896fdb98,0x51f4c643649a3b,0x2c2b887edd53,0x53ac9cb6680a1f,0x53ac90e8d0e005,0x2d1895221b95,0x53ee8ada1046af,0x51f5239663624b,0x52a4b4beb0541b,0x51f4c4c416fe2e,0x51f4c4f0ce2f16,0x51f4ad3c42cd35,0x520aab3b921c61,0xa3a73cabe1e5f4,0x52a5adb3165eb7,0x53d898b4e7cbd5,0xa5752a25379568,0x53ef0d47bd67e1,0x51f4c576fa8528,0x52e6a2e239b40a,0x2c2b8a7210ab,0x2c2b88255a49,0x51f4c517220fe8,0x51f4ad6296ae07,0x51f4c4c54cb7ec,0x267f775be531f,0x53ee8ae6b80a53,0x2c2f5f756426,0x2c2bd45ef0cd,0x108238e299278,0x51f4c503f81f7f,0x51f523964485aa,0x52a4b4be917779,0x2c8a59d70d16,0x52a4b4be91777a,0x2c8a4d106cd1,0x2c2b87b0db45,0x535498eb93a359,0x51f4ad02ff6c9f,0x520aab024ebbcb,0xa3a73c729e855e,0x2c2b88b9607a,0x17ce2a6d9c,0x51f7801eed65f2,0x535498eb8ce026,0x51f4c4b78ace81,0x2c2b6e56b5a8,0x2c37489c669a,0x5833473b04f1,0x2c2b87b0b273,0x539692e98190da,0x520aab024ebda6,0xa3a73c729e8739,0x2c2b7ba7028f,0x17ce236218,0x51f82601f672db,0x539692dcb42d62,0x2c1f94110693,0x581b92afa4ea,0x18da7196da,0x55fe5ad62eb7a9,0x55fe5b0948cb48,0x616b507a626b87,0x55fe5ad62e398f,0x55fe66a3c5639e,0x82170b003d8a533,0x51f4c5040016a3,0x2c2b7d1e4574,0x51f4c4c6525e4f,0x5833560294bd,0x51f4c8e22083a7,0x55fe5ad62e39d0,0x55fe5ac9945ac2,0x55fe66a3da0bb4,0x82170b003ed4d49,0x2c2b89e85712,0x51f4c8e22067da,0x583771d09e48,0x55fe5ad650a6fc,0x55fe5ad62e39b8,0x55fe66e38e6b8d,0x82170b043a1ad22,0x55fe5ad6b481c2,0x3591a4faf5e394f,0x3480fa5444b8,0x3480fa4d6207,0x461c965de8281,0x2e5894119b67,0x2e589a74eb8b,0x55fe5ad627601a,0x461c965d79688,0x2e588dae4d20,0x55fe5ac960c1af,0x461c95910f81d,0x461d53356aae9,0x51f4c4c418e446,0x583353c91ab4,0x2c2b890f82d9,0x2c2b8a7c64b6,0x51f4c74fafaf3b,0x2c2e067b9662,0x2c39e0c14754,0x5835df5fe5ab,0x5d35b29c34444c,0x323c32fd6697,0x5d35b29c34339f,0x323c32f683e6,0xb99212be46a0f,0x84a12f0efcad25d,0x477afaa46364a,0x477afaa3f5399,0x51f4c848d0f53d,0x2c2b8995ba6b,0x53ac90e8d0e01a,0x60ef6fea9d2071c,0x53ee8ada1046c4,0x51f4c4c4172525,0x51f4c4f0ce560d,0x51f4ad3c42f42c,0x520aab3b924358,0xa3a73cabe20ceb,0x53d898b4e7f2cc,0xa5752a2537bc5f,0x51f4c576fa853d,0x52e6a2e239db01,0x2646e761e1dc350,0x51f4c4c54cb801,0x53ee8ae6b8314a,0x44e19debffc7cbc,0x2c2b87b18068,0x535498eb93a36e,0x51f4ad0347b8ec,0x520aab02970818,0xa3a73c72e6d1ab,0x2c2b89ebc86b,0x51f7801eed8ce9,0x535498eb8d071d,0x51f4c4b7d31ace,0x2c2b6e9f01f5,0x2c3748e4b2e7,0x58334783513e,0x2c2b87b13630,0x539692e98190ef,0x520aab029709f3,0xa3a73c72e6d386,0x2c2b7c9b723e,0x51f82601f699d2,0x539692dcb45459,0x2c1f945952e0,0x581b92f7f137,0x6e199247423d,0x84a13ddf6e02a9d,0x2c2b87b21122,0x84a12f122e5534f,0x2c2df351b6a6,0x84a3f4bc096f815,0x51f7157281014e,0x2e8803929966,0x84a12f0efcac196,0x84a12fcbd61eba5,0x84a3ef8bc0089fc,0x51f4c73c85daa1,0x2e880392a488,0x84a12f0e330e2c9,0x51f4c503ffface,0x2c2b7ceaa13d,0x2c375730522f,0x583355cef086,0x2e8803b4f9e3,0x84a12f0efed2f03,0x588659d147af,0x2c2b89051e20,0x2c39cd9756eb,0x5835cc35f542,0x477c791ebd2c2,0x477c791e4f011,0x1cfed78d8a,0x2c2cc71cd23d,0x2c2cc715ef8c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelNA s15_T 7 s15_d_7_1 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2761 [0xd293a61a97a969d0bf963d0bbb69b3e9,0x51a9999494a2b079dbda009a9a93a876,0x395b9b3bb52b4b59db26936dab80b11a,0xebb6bb66bb6661a90c0f5ba9a9a0dc0f,0xa1e99392b990e39b9df98bb659f976d0,0xb73dd77970d078b9d88a99bb599910d8,0x97a86df9ebbb60f9a9df970d79f97ab8,0x9390992a50d3b5b1e99d9d9dd94a990d,0xac9d62961315f01d293a095986d99ab9,0x296e96701d6cb529e93b320b85996d63,0x979df9c0d1c0d1896d3bb519d0f63a76,0xa3dd663a199d01db6d379d67e9a6d3ae,0x5f3a766e974be96e961e9637e963e9d3,0x18e9d6b101d1a901d6b16e9b6d1e9f92,0xab1159c0dc0d1bb9d396c0d2b73d9bfa,0x901d4df4dfd9d593901d01d4df89d51b,0x880ad2f9d0e0f7cb25ba9730201b5113,0x5929082b2db1d6d2a9021330da900059,0x25e0f2a908882ad201ad7cb5e93222b2,0x5ab9294b30d295ddb90ad2cb230d51ad,0xe3883db9b9ab8bc99ab94c9d6db9840e,0x54939db183d7760b1176dd1174dd1e61,0xb13ad9999bb0b111a01f1199c6d1eeb,0xa91e059884ad211f07dd7225ba973020,0x713327707b6db121f2a905b8b221330d,0x39db13a97dd2a90a900b1738763931f1,0x2779d97ad72b3e05e2db1d1da97addb1,0x5a5ba973230d059aadd99ad788dd002b,0x30d5a5a82b8dd5ac9d1d30d3bb94ad5a,0x95ac92bc921fb9893e5a5b30d9dd3b4b,0xe175ad3e65e307dc9f6d898adb95aab5,0x59db1e1996adbedb111b0b9ad7663b31,0xdb129ea13330d47b6111b0baad9939bb,0x9cb0939db139b4b44b40b121d39b21d6,0x921d0e097a095b5b2b39b4b459db10e0,0x7a097a0921d5b790e097a835f097bfb0,0xd9bdd79aa097a7a809d97909aa5b791e,0x113a3a0b35f663b31e13a3a3e65e3bad,0xdd111a1a0badd39bb59db1e11a1abedb,0xb690b190b8ab02ba9051f6b6941f24dc,0xb193b85954dbb10969690b499b2b2535,0xe19bb1cada9a3d0bbb19b59bb5351f20,0x9eb334400194b3349eb33349eb333007,0x7909a3d07a5bdb5b27a026932ddb2594,0x9fb429cad829d9d92adad7a5970d90d9,0xdadab8bc94c94c92bc94b45a5a0aa7dc,0x5a5a2a07ead7a592a7a07a19e9c9c90a,0xd592990d8fb30dcb20a489eadab5b40b,0xd90d861fcb5e98595990d230d21d5990,0x90d1bd419859cdd4400417d698888ed,0x1f0e31d0b19e97ea7dfd17d69881f4bb,0x8880ed31d31da930de91931d9bd730d4,0x1bd034ed00064d3ede0fddd2bd44761f,0xdd696974d09f9d3591b594ed395edb7d,0x3a4ddfad331ed440adfdd096b0ed009e,0x1f9b3032ed84d91f1ac6d0bd3942d81f,0xabdeaea2b2c1f31d711a391a99733a7b,0x9bb59bb1193b85984f441db97ed5b319,0x41e0db19eda98ed39bb2b25192ba9bb5,0xed0098ed69695bbb4bb039ab859eb51e,0x9fb4431f7117b41929775b4d6d9ed09a,0xdbed09096b14bed411444b2bd1e47b52,0x9bb519bb59bb59db2693ed1193b859c7,0xb3b19bb0eb51e41e0db1a9845f39db15,0x1fa93952d1395ba91e5b3b6b4039e1f5,0xa45f7a55f13bda9ced39db1114edda1e,0xd962d079db61b3bd4d1f5ad1d1bced0a,0xd0e2b0d92b02b0796bda797975f794bd,0x5df896b3bd4893902fd9795bd79793ce,0x95bd89893c90e8472dc98484892bc989,0x69cb82199b095969efd0008591b8bc98,0x51c4b5971b28051c9b0ab0f1f0db0db0,0x96df39735f786051c382db909bb095a2,0x2b1b27adb0db0db0db1e092dadd991b3,0x7a07a07a07a7a87df09db004bd694a20,0xd975f790955f5b7969551c9b792b9b0,0xa697a09699dfd9751c79651c0959697a,0xd0dadf0909d0d09a51c09951c7a09697,0x5bdeadb9dadd0dd0d651cd0d8bb9bdf,0x98b7751c797df72a07079822fd0dd0d4,0xfd98df1ed92a22f7979302a79bdd70d7,0x48b592a32fd91b3900bd9bad3b0ed99d,0xc5b402f465f4846edcb57b859eb28b44,0xc9e6dddf393a8993dcdf32978cdf4a51,0x2fc99afb4b94b4fb4c9442f4edf4441a,0x98561c45a45affd45a45a86badf5a441,0xc595a5a4c95df2bc91b7ed2bc93b42f8,0x9dd42f4b98bb9edffdfc9861c898b251,0xa89f6d83d8989861c89361c890a48489,0xc9c9fdfc9461c1ec90a22f898934a4d0,0x94b33000a32fc9c93940ac9a2d07d3ad,0x5194b334400194b330e2b55194b33551,0x6098b65bcb239a61c50ba1e02b5e92b5,0x45b2bc909bb4b1e42905191a9910d7e9,0x99db1810d9b1eb549cb554985f89094b,0x99e969b44b48b65b451910d85f0e6b19,0xb554995f79ca2b0197d98b72b1e02ab5,0xa10d95f10d1910ddb19910d9b1eb549c,0xb6ab5993ba9e965b58b6594a02b010d8,0x79a5f01977794a5b2b6e0245a894b3b8,0xa8989a5f45b895a3bb9b94b6e4294a79,0x910d8a99bb599910d999b139db10e399,0xedb9dedb940b9a5fb9eadb98bb9b9099,0x4a990797afed7ded793078b779f93e7e,0x1b998eed993909995f0b5b0e99d90bd9,0x71c89ded89349b899b896a9b895a8989,0x48a85f0ac98a1a8ac90ac99adb4895a1,0x30b10df2d10ddb11db1118a0beed8a39,0x9b19910d50b99cb5651910d8fed10d39,0x570025910d8a9999ab197bbb39fa1a0e,0xcb5e9325929085988b5f2271c0ba7cb2,0xa5ab929b9292bb5f2cb2888671c20ba7,0x66366852fb9b9ab8bc94b9899ab9b945,0x9eb1e50b52f7760b1a97871ca9c5fbb6,0x96e98f5f9999bb599b11ae5f99d5f0b4,0x6f7772f7a5970795b792a07a7a5b229e,0x8bc943bb9090a45a5a16f29eb89e9290,0xb591aa91ba90b49eb1e526f898972fab,0xd92a82f7aab01bca040181c6b10b06fb,0x929181c859cb24c90a82fab5b40ab940,0x9ea78888481c90dba381c8b19e932b25,0x692b09271c51b59ba1297381c39e959e,0x3ac5f781c8c9b5f681c0946ffb09481c,0x490eaa81c2b21a53ba9761ad5f36f551,0x1a51a494a097a09297759ab599b95ab9,0x81c9b0ab0db05b2196b39b0959db0859,0xd956f5779b81c6b90909db5591b2b28b,0x98d81c09db00209b792b1b200db0099,0x66f0909d0df81c091b7a697a697a697a,0xc78b780fdd0dd0d4082fb972fd0d8bb9,0x1cd90d90d90b0fd798602a7970d79d81,0x9eb28b48b59892fd9d95006fd93bd9e8,0x959298491c4f81c5b49a446f7b19e935,0x909fb44691c441ac9591c53a89491c6e,0xf5a691cb98bb985b66f5a44fb416f3bb,0xc96b0fd891b640a8952f89791c0e8916,0xb15b92fc9c95426fc9f5fc976fc94c94,0x1d30d4ba2ffa7b56c0da962f6b116b16,0xdb001b5e93000bb085919b91c586f192,0x28b193b2000400019e91c04904896f40,0x19b6f496da8da8c6f400a1c0b6ffb420,0x94a1c300400bb0bb04cb286f33a1c304,0xcb198a1c5986a1c40d6f0e91c40003ba,0x49a6f88a99c6f196ff98f92b3b0a1cb9,0x90149490134a900bb0bb04455193bb2f,0x9bb8bb94b5e4290052b56bd4bb16bd0a,0x13a96ff9f9b4df9bb6318c2f094b49bc,0xa6f99eb5ab50bcb5bb1c2f0e1b1b1bb6,0x1c0bb446b46b441d2f9999ab199b111a,0xb0d5b0de2f0bb14a9e2f4149494131e9,0x11b0db0d2fd40d4e1b6f7db1b0d40d5,0x5b1318f2fcaca0192fdd97aaa72b5e02,0x16a6af2f2b1b161c6f796f8f963d8bb6,0xb1b11b2f99a6f8aeb59b53b8a49cb5bb,0x957792fd2e797a0b7da797918a8ae6fa,0x897bb0d2e895a0eb0d898bda797903f7,0x3322211283300283300b0d898903f895,0x5b2b6e03b1c2b020112833f6f30d0028,0x4292a79794b1c019d9797a79ca79aa79,0x49bc9895a3bb989f6f3bb94b7e45b1c8,0xa89894b1c]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := decSt W_tab 475 [0x18db212b95,0x1cff872245,0x1f519b3b46,0x1913f2d5c0,0x1913f2d205,0x1913ebef54,0x17d4864917,0x28c04f3ea65,0x477afb0a26fc9,0x477afaa3833ac,0x477afb09b83d0,0x477c76526e5b3,0x477afa3d4e565,0x477c758604748,0x17d4864918,0x22fbf61bfd,0x788735c0b89bb6,0x1c36cc72db45885c,0x2c2b887eddb1,0x53ac90e8d0e063,0x51f523966362a9,0x520aab3b92cacb,0xa3a73cabe2945e,0x51f4c643651de7,0x53ac90e99f7486,0x51f4c6436507a3,0x60ecaf6de6ad318,0x51f4cc53a9ab63,0x51f4cc5a0cfb86,0x51f525159221b2,0x51f4c643648989,0x520d72374f407e,0xa3aa03a79f0a11,0x51f517c99accb2,0x3591822a3c4a1bf,0x51f4c64364897e,0x2c38d4762196,0x51f4c64364897f,0x5834d314bfed,0x2788029dee55fc1b,0x53ac90e8d17464,0x2d189522aff4,0x51f5239663f6aa,0x52a4b4beb0e87a,0x51f4c4c4366f2c,0x520aab3ca568a6,0xa3a73cacf53239,0x2c2b88bcd1d3,0x2c2b7bf6318e,0x53ac90e8d15e20,0x60ecbe3e4b1a79f,0x53ac9d2faef3eb,0x51f4c576fa95ca,0x53ac911beb71bf,0x359190fb067f0b4,0x6700ce4d858572,0x485e01221e7015d9,0x53ac90e8d0f0b1,0x53ac90e8d0e006,0x53ac90e8e8f968,0x53ac90dc225923,0x53ac9cb6680a15,0x51f4c4c435db37,0x3d3af0497a38400,0x53ac90e8d0e1ba,0x53ac90e8d0f0a7,0x2d189522480c,0x53ac90e8d0fbc9,0x53ac90e9124d45,0x2d18956388d5,0x53ac90e9314966,0x2c2b8810b222,0x53ac90e8f35124,0x53ac91158ef751,0x1cdee3f6da000,0x53b7e8c726ccde,0x53ac90e8d0dffe,0x2d188ec5b1d3,0x2d188ec5ae18,0x2d188ebecb67,0x2d1895221b8b,0x2c2b87b04935,0x53ac90e8d0dffc,0x20fff7881166a,0x2c2b89b4b695,0x59580cbb4359bd,0x3026db19ca59,0x60ecaf6dd9cbcb2,0x343e36ed7e8e8,0x51f4c4c43658e8,0x520aab3c7c187a,0xa3a73caccbe20d,0x17ce2af511,0x3026d4bd4feb,0x19f386ca7f,0x52e6a2ef07959d,0x51f4c4c500fa3f,0x2c2b87b0c6e6,0x2c2b889381a7,0x2c2b7bcce162,0x2c3756129254,0x60ecaf763c1e218,0x60ecc07737be4bd,0x60ef6fee99b1f98,0x60ecaf710b6d051,0x343e3a1f1fc87,0x51f4c59087d656,0x60ecaf79d3fb353,0x2c2c4753bd7d,0x60ef751ae687517,0x51f6c27a992ab7,0x60ecd006196b8a5,0x2e350baac2cf,0x60ecaf6dd9c4f43,0x60ecaf6dd9c3e98,0x60ecaf6ddb457fa,0x60ecaf6d0edb7b5,0x60ecb02ab3368a7,0x60ef6fea9d206fe,0x51f4c4c435dbab,0x60ecaf6dd9c4f39,0x343e36ed78691,0x343e36ef9dbec,0x2c2b881e7786,0x17ce91272b,0x18e73ba4c1,0x60ecaf6dd9c3e8b,0x343cbb3ef9b6e,0x343cbb3e8b8bd,0x2c2e532368b3,0x51f5184ef1dbb2,0x2c2c0dd5dba1,0x2d303cfef696,0x51f5bdabed5e7f,0x592c3b9d94ed,0x188c43ea4faffa4d,0x52e6a2ef52e5ca,0x51f52396971724,0x52a4b4bee408f4,0x51f4c4c4698fa6,0x520aab9b82ab04,0xa3a73d0bd27497,0x52e6a32221a93c,0x57b632c860798c,0x52e6a2ef071783,0x52e6a2e25890a0,0x52e6aebc9e4192,0x2646e761e3c78ef,0x2c2b88255a41,0x566c50d2bad607,0x542c38b450198d1,0x51f4c4c44a9385,0x520aab6204d9c9,0xa3a73cd254a35c,0x542c38b77ef5864,0x542efe615a0fd2a,0x51f687373cb602,0x2df9c84e4e1a,0x542c38b44d4c6ab,0x542c38b38263fc8,0x542c397126bf0ba,0x542ef93110a8f11,0x51f4c5773bf268,0x51f6fdbe370907,0x2c2cba5642a5,0x51f4c8fbadb911,0x15adc2cd5ce1e42b,0x51f5240faa4c17,0x52a4b537f73de7,0x51f4c53d7cc499,0x51f4c53d7cb3ee,0x51f4c53d94cd50,0x51f4c4c435db2f,0x520b8c4225e9e5,0xa3a81db275b378,0x53ee8b13760f1d,0x2d47f7d59fd8,0x14bf9370182,0x2d3c1d8feef1,0x2d3c1d8fde46,0x2d3c1da7f7a8,0x2d3c1744a787,0x53ee8ada1046a6,0x251f969c07d14,0x51f5530c4b1e0e,0x2c2bd45ef0c5,0x51f4c590aa36d3,0x51f66f82d3c19a,0x2c2c6dae8101,0x550c70ddc5e357,0xa441466ec9363e,0x51f4c503fef35e,0x51f4c503fee2b3,0x51f4c50416fc15,0x51f4c4c435daed,0x520b2195b2b16c,0xa3a7b306027aff,0x51f5533f433ea0,0x2c2bd47a7b8d,0x17ce532ef2,0x51f6289829af92,0x2c2c47761dfa,0x51f66fb5cbd538,0x2c2c6dca0bc9,0x17cea5dc3e,0x550c7110e0646f,0x2dd63319eb24,0x58868b970059,0x3591822d6109ef8,0x51f52396636244,0x2c2bbacada85,0x51f5239663624c,0x2c2bbacac9da,0x51f5239663623f,0x2c2bbae2e33c,0x2c2b7b01c214,0x51f52396636241,0x2c962774fa59,0x5892261398b0,0x559065065fc50c,0x2e1d50c2e688,0x577438ca728c0b,0x577438f73092b5,0x2f2212c01b35,0x543085116adf50,0x2d5fac67e46c,0x55a66305a83e79,0x359447d73c243be,0x35918817523a568,0x51f517c8cc48dd,0x51f517c8cc3832,0x51f517c8e45194,0x51f517bc1db14f,0x51f4c4c435db1b,0x52a4b4beb05411,0xa441462f001da4,0x2c2b87b28607,0x51f4c5bd3f074b,0x35918238f50b2ef,0x2c2c740aee72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelNA s15_T 7 s15_d_7_2 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2356 [0x334400194b3344194b333000e4b33300,0x1c30d1e03311003332e0333001ab194b,0x21d2e43311443331e43334441100336b,0x662e44e0198b61ebb0191b1144337b1c,0x7b1cca2b6e08b1c4e03939664400198b,0x407fd9ab1c799b1cca00bb0d979d9e2f,0xb9446b4c92bc96bd6b1cb987e4cb1c3e,0xf96a1c1e6cbd668e317fc9db1c899b1c,0xbd390b5ebb11db1c6aab1cbb664b31e1,0x7f8a07f9939ab19bb3e1997a1c11e39d,0xb659f98f9f9db66db666fb1cbb666111,0x1cb91b03f82fb9b98b0eb9099bf9fa8b,0xf97ab792c1cf97792ab983fdb940b99b,0x7bd979d97af92a3fdbb60f9f2f2a79f9,0xa13fd950d907fd90bd9e6f99995b99d9,0xc2f0a896a6a3a9b893c1c6a0a890ad92,0xa8ac91ac95ac92bc95b6a0a3fdcb646a,0x765e18c90a13fc954c917fc90ac9d2f8,0x13c1c6a2c1c7fb1c61b2e179a1c16bb6,0xb1144001919bb10e494449491e05e1b1,0x696c1c05c1c49069ebd4c1c29e90649b,0xc1c000c4d5c1c06987c1c4001b594c1c,0xb41990d9c1cea790d17d69d7d27fd4d7,0xcb29c1c90d347f01990d37f90dac1c6,0xf3a6a7c1c09db59bb00400cb237f90d5,0xe91919a990d4eb34b30da1bd191a8a27,0x6cb63af98f967f3e9f96ae9381f57f19,0xb54977fcb56b194990d23f80e1b1b1db,0xb23f8a0e6b198a9b13b8a391a91f8aa,0x1c096969a7fa91d1c6b3882d1c6b6969,0xf3a7fad1c15b97f89d1c12d1c87f886d,0x92a79099b7937909bbdb0694fd6969b7,0x71e9dd1c0a89093b8982bc94b4fb7090,0xd5a90692e1c69ba1e71e1c2694988c7f,0x96930d2b36930d4a7f2695bcb2d7f27,0x695b69e9731dea71a86d1c83772b1b27,0x9785e9ea84e1c70969693e1c8b272b09,0xae1cea88e7fa9296e1c30dea831d30d2,0x1c2033fe9cb5e9cb2e229082b2e9ea78,0xd90f749ea71f1c533f85e97885fdeade,0x938fe928f73f1c55e95e9e92f1c69731,0x1d21d30d59198b21d30d0ee9ea76f1ce,0xc40e7f043e1c30d591931d21d30d8593,0xd21d5b26930d30d888848fe93900d3f1,0xd21d78f773b48fe974a71b2f7f07a0e,0xce9c99a28fb99b4b45a1ed30db929ea3,0x77e9616d7102c69e9e969e9880b2b8f1,0xcb227b85998fe988f79f1ce919b35fd3,0xf1c7af1ce9e9ae1c77a1ffcd7cb569e9,0xed05ffbd549502ccb538f5498302ce9f,0xb1b0b58fe912b18f11a4e1c6fd99392,0x98702c40069ba41e0602c5dd1c0bbb08,0x9902c5e92b090cdac1c699b09e969e96,0xa9ba1b602c8b02c096969a02cba09096,0xba02c90d8012c09696988d02c3b1695b,0x5443e2b551e019192b802c57b702c1b3,0x269e90b859e97b55312cbb4419bb001e,0x33d74b5e9e9512c7412c35552ba9e98b,0x698612c1e5e97b55e92b094b55e95b09,0x612c8595919e9055a12ce9912c09812c,0x900d8853f00d51b412c00d65900d5919,0xe094ac8f096953f5812c769db0db00e6,0xb31b9ad8f0909a8f52b512c094b44b40,0x8888022c2a98c8fa9b8f5312c0bbb639,0x8888b22c49a22ce4d8822c498622c698,0x9722249ba7102008bb822cd02c288888,0xcb2c7f327d363f1188932c2832c063f2,0x9c32c326df4d47f67bd22ce02c7b322c,0x2c88888fb3b1b622c8d32c11d222c3ba,0x42c2132c696b6b032c549f32c0f22cf0,0xcbb57b83f495b332c012c1b242c09291,0xbb12169693997f2532c69432c112c642,0xb129bb1532c69742c0bbb10969690b49,0xab132222900859bb1e0d8942c39842cb,0x3e249491e022bb1e0db42c20149bb118,0x9eb331e649bb118c42c2200bb10ebb11,0x42c663349842ceb33349eb33311d97f4,0xb269e42c226969cb20eeb33052c11d8e,0x97f42cd9792a1b2d92d9942c2a07bbb5,0x9b4b45a0ec929c9c90ad9d92a152c3b4,0x1e02c9c90a152cc949c9052cc9890ac9,0x52c0ba352cba2252c0ba72e2022c122c,0x9252c8bb98bb9552c09695b695b29724,0x52c77652cf929352c1e78652c09cbb92,0x1a99752c99291a1a991a93f6b995b698,0x21b52c3a52c272009e9287f6b697852c,0xba272201a4e1c1a1773343e1c46a52c,0xb55e1c0bbb01a7209c52c30d5bcb2185,0xde0d4909b8169e98d52c40069ba42e0e,0x2201acb5e52c53a11a9d52c439400d90,0xc72223ba97302007cb2737363f71f52c,0x162c29062c832cb9888162c2062c0f52,0x1a9732000ea83ea32362c83f9973f72b,0x962c6b696e1c218308762c2ea662c0ab,0x6e8fab1d62c31b962cb62c133fa62c29,0x3308f75b269f7f26969662c35b20e7f0,0xba04ba71e62c4862c18f43f1762c5fd,0x88f62c7ba771b2ba21422c811522c4ba,0x472cfb709372c4ba42bd444b409baba8,0x7972c09872c09772c47ba672c7fb7098,0x8c72c296bf62c4060d6044b72cbaa72c,0xc296b072c0e09fb1092b39b4b4f72c48,0x2c092a9b0ca29b4b4182c09082c09c72,0x72c771776a773282cfb709d72c296b17,0x8a8a1a1a1ba1ab1382c770be72c296b2,0xf1c3bbb00742c051a880bf72c291a11a,0x50490809f0408f8f4ba4a62c2e0eb50,0x2c2e0d982c029fe0dba7b62c2cb25720,0x8f2929f1c82c1f8f2929962c169e98a8,0x42c2db05b692b582c5db2039000d90de,0xb519fbb5a82c11a909fa42c5b24990d9,0xba40ba02b39a22c0ba0ba400ba4b82cc,0x2cba7b8d1c00ba8092cba8e82cbad82c,0x9ba0892cba8692c1e0888292cba8e072,0xac3fdb149bb11cb2ba0ba039532cba24,0xcba7bab22c2ba40ba0baba20bb1a92cb,0x822cba79d1c1e022200ba8d92cba8b92,0x2c3a2cba2a2c72280a2c007f92cba1e2,0xc77784a2c29297ba7271770729ba71d8,0x1cba7a2c1163f4edba292cbadae7d6a2,0xba888a2c75b295b29a52cbaf92cba7ad,0x2c0390ca2c04000404ba749392c49fba,0xcba2298888da2c292b4a2c0b92c039f2,0x1cd492b2c49b929aa0a2c032c832c492,0x98884bda2c292b2b3bc92cb95be82cb9,0x7d9132c2c3f20a3f07b2c229aa422022,0xcf7d291a72ba20b0ba883b3b59f2939f,0x71692ccb2c7ba1b2b3bfa2c29bac9232,0x2c71332c1173f4bb3ff905ddb2c749f7,0xb2dfb2c291a4b491b0b2b3b69f292be9,0x3b79f291b3a2c6b99494983f892c6b99,0xeb5bb01f1c3ba40130c2c399fba2b,0xf7a2ccb2bd1c3c2c02c2c401c2c0ba04,0x2c8595eda0f00feb3ba3e3f32b0c2c97,0x82c29e3fcb28d62c2d3f229b52cf0d45,0x3d3f3088888a9fcb56c2ce93c32c3bac,0x2c288ec2c02ba229785732000badc2c1,0xd2c9ba96c2c2d2c49badc2c13e3f341d,0x9bb1c2c54d2c6b38a2c40396a9f690d3,0x86d2c39f092a798c2cdb0695d2c9a2c0,0xcba138d2c6b36990dfc2c0a899c2c4b4,0xc53c2c549f3a0d2c1ac2c32c2c82b5d2,0x96969c9f5b2b35556b38591a1d2c1cc2,0x92e1c2db2015d49e9db22f1c269a95b0,0x888888b82d2c297cd2c249e]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := decSt W_tab 475 [0x3591822a2f61dea,0x3591822a2f60d3f,0x3591822a30e26a1,0x35918229647865c,0x359182e708d374e,0x359442a6f2bd5a5,0x51f4c4c435db5f,0x51f4c4c416f131,0x520aab3b920f64,0xa3a73cabe1d8f7,0x51f4c4c435ed52,0x2c2b87b05b50,0x2c2b87c874b2,0x2c2b7b01d46d,0x51f4c4c435ed47,0x2c375547855f,0x51f4c4c435ed48,0x583353e623b6,0x51f4c4c435dbc5,0x51f4c4c435db87,0x520aab3b921e3c,0xa3a73cabe1e7cf,0x51f4c4c41701be,0x2c2b7ae2e767,0x51f4c4c417010a,0x35f068c4b598,0x51f4c4c41700cc,0x2c2b87a98769,0x2c2b7ae2e724,0x51f4c4c416fffe,0x2c3755289816,0x51f4c4c416ffff,0x583353c7366d,0x520aab3b92061d,0xa3a73cabe1cfb0,0x2c2ba799fffa,0x51f4c4f0ce18d4,0x2c3781dfb0ec,0x51f4c4f0ce18d5,0x5833807e4f43,0x2d0cb4792b23,0x51f4ad3c42b8cd,0x2c1fcd5450e5,0x51f4ad3c42b8ce,0x581bcbf2ef3c,0x2c2b87b04928,0x51f4c4c6fe925c,0x51f4c4c435dad3,0x2c2b7b01c1fa,0x51f4c4c435daf7,0x9b9537f6931dd48,0xa3a73cabe1d366,0x520aab3b920a27,0x520aab3da79db9,0x520aab3b920a44,0x2c375528841e,0x520ab065fec544,0x520aab3b9209e8,0x52105114301adc,0x520aab3b9209ed,0x2c1fcd5452da,0x520aab3b920a11,0x9b9538b36c8f6b6,0x51f4c4c435dab9,0x520aab3b9209d4,0x6e19cb424042,0x51f4c4c77a82e0,0x51f4c4c435db23,0x51f4c4c435daef,0x57cc30c7afc8b7,0xa3a73cabe1d597,0xa3a73cada4c6f4,0xa3a73cabe1d671,0xa3a742bc45d3c3,0xa3a73cabe1d59f,0xa3aaf0b510dce5,0xa3a73cabe1d5aa,0x5c9953c2ba97,0xa3a73cabe1d576,0xb7a5ca71f1e69b0,0x51f4c4c435daba,0x52a5adb3168b2e,0xa5752a258a1635,0x17cecf2323,0x52e6a31c0d7ed1,0x2cae6edb58a3,0x52e6a375338d0a,0x14a1204e3c378,0x53d898b51b5081,0xa5752a256b1a14,0x2c341d2ada6f,0x17d251b2e2,0x3a91abfdd3bc,0x2c2e532a3e72,0x2c2e532a3ab7,0x3166e0736318,0x55906506a81508,0x54308511b32256,0x3591881fb500dfc,0x51f5184ef8b171,0x51f5184ef8adb6,0x51f5bdb89be5b7,0x52a5adb3165ead,0xa4423f23662840,0x2c334a5d899d,0x35918232922867e,0x35945236391e041,0x51f5bdb89bf7e3,0x2d3049ad8ffb,0x51f5bdb89bf7e4,0x592c484c2e52,0x2ce925f73e08,0x2d3049a6a402,0x51f5bdb8950beb,0x592c48454259,0x2c2c0ddcbe5d,0x2c2b87b0493e,0x9b9537fef5e45dc,0xa5752a253782da,0x2d3049a6a7cd,0x2c3755288434,0x9b954842b2f0152,0x53d898b4e7b948,0x23c074497efb6,0x51f5bdb89be58b,0xa5752a2537850b,0xa5752a25378513,0xa5752a253784ea,0xb7a5da01384744c,0x583bfc6b972a,0x17ce2d2921,0x2c2b8b6d5f5b,0x2c2b7ea6bf16,0xd3afb1ec7660d,0x2c2b87b0e842,0x2c2b8a834768,0x18c74b1412,0xd3ae363df7aea,0x188c43ea4fafe9a0,0xd3ae363d89839,0x51f4c576fab19f,0x52e6a2e28c34d7,0x52e6aefc677602,0x2f45a7edc44b,0x2cade8aee3b9,0x2caddc340071,0x14a1d4c821c38,0x52e6a2ef67a9b5,0x52e6a2ef52d51d,0x2cade2975094,0x2c2b87fc06ab,0x2c2b88255a50,0x2e93ddd8662c,0x51f4c4c44aaf5a,0x267f775be7f96,0x2c2bd45ef0d4,0x2c31c4b37146,0x108238e29beef,0x51f4c503ff0f33,0x51f4c5044aa04c,0x51f52396970677,0x52a4b4bee3f846,0x2c8a5a298de3,0x52a4b4bee3f847,0x2c8a4d62ed9e,0x2c2b87fc18e9,0x51f4c4c469917d,0x2c2b7b3578a4,0x58335419c7ed,0x2c2b87b048cc,0x2c2b87b04a79,0x2c2b87aaa8dd,0x2c2b7ae40898,0x2ce925aeee05,0xa3a73d0bb381bd,0x2ce925aeea54,0x2ce925af16d7,0x2c2c076bb207,0x2c37e1b162f9,0x5833e0500150,0x2c2b8965878d,0x520aab9b63ba05,0xa3a73d0bb38398,0x51f4ad9cf42750,0x2c2ea62e69cd,0x539692dd06ae2f,0x2c202d2602f2,0x581c2bc4a149,0x51f4c576faa0ec,0x52e6a2ef0717c4,0x52e6a2e26d38b6,0x52e6aebcb2e9a8,0x2646e761e512105,0x18743c94a8,0x542c40d9f76f389,0x2d5d5fda40fc0,0x52e6a2ef488111,0x52e6a35b9f69ca,0x51f4c53d7cb431,0x2cade2531c98,0x2d3c1df047a6,0x2d188ec5b1c9,0x53f1a5009fb2cd,0x54050b40b04d40,0x26879d06083ae,0x53ef0d4160fe1f,0x44f0bbceaec6f1a,0x52e6a2f26e201c,0x52e6a3228201fb,0x57b632c8c0d24b,0x52e6a2ef0717d5,0x52e6a3951d3b05,0x52e6af6f62ebf7,0x2646e76d1012354,0x51f4c576fa8641,0x2c2cba56699c,0x51f4c57a618dc2,0x28f7432c681d5feb,0x51f4c5045f4c13,0x2c2bbb2b333a,0x51f517c92ca192,0x3591822a356769f,0x2c2b8810b22c,0x2c2b8810ae71,0x51f4c576fa857b,0x2c2b87b04914,0x2c2c2dc66c44,0x51f4c576fa851e,0x2c38080c1d36,0x51f4c576fa851f,0x583406aabb8d,0x52e6a33bb5d20d,0x52e6a3d5055553,0x550cf33ee6de2f,0x2dd67965325a,0x790b29bcb6d735,0x2646ec922f54785,0x26a2fe42289783e,0x52e6a2ef2988ab,0x52e6a2ef2984f0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelNA s15_T 7 s15_d_7_3 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 2412 [0xf29f3f7697ed2c3b9b3dd2c39c9f3f1c,0x92ba9492e2c3ba938f1e2c19b3c90928,0xb3bf98bb6f9cb6dbb9cab90b8595919e,0x900d3e2c60b94db59bb0488a992b88a2,0x40400888d9fdb0da2cc72ccab9b90b3,0x4040882bd9f2059fd72cd953f48f2b00,0x6882b1b5e2c290c9a8f8f1c81e4be2c0,0xb8ff9cb6f91f2c60f2ce72c9f1c6fe2c,0xf3900d4cb394b1b1b6e2c3a069f8f9fa,0xf72c8a9958f10d88a2b993f2ccb3979,0x4b991a74bba82eb329e93b1b1b7e2c1a,0x84f2ccbb928bb969cbb9092b09092b09,0xb55694d2c2b09692b098591b8fb72b09,0x7a0e692b2ccbb96f2c69e909693e2cc,0xb980af09d9f26989f0909694a9b792db,0xc5b69eb099a3b899b4b4bb099f2c098b,0xb6df2c3e9082ce93cf2c3e981af095e2,0x695b2c70d652c46d3cd1a974f2c1bebb,0x9ff2c5496b2ccb50b5492b1bfb6e2c3a,0xc50d752c56d10f6f2c1995f2cdbab993,0x9b02899991a773a1b1bfb7e2c1a69182,0x9e9fcb2152c0968f8bb9099b4b4fb72,0x9ab793a71bdb6a78b7778b779698003c,0xd94a094a690b7bcbf9f3a29b2c2ac8ff,0x8f7b9999d91a99dbbb8a303cabd9ab2c,0x7d2c270a277704487bcbae2c1a2282c7,0x503c788fab7890929403c777cbbe2cba,0xbce2cbb290ad8f6a9b893a73a73a8b89,0x91a991a999ac9bac99a5b9a09ba4b4bc,0x93b4bcbde2c1a29002c4b8a8ac9403c9,0x97fd69b9f09fb7496b4b5e90b19191b5,0x757f72972728307e9225b83703ce9096,0x949102c3785803c77bbfe2c29ad2c173,0xa03c6382c98f1803c1703c903ccb2c36,0x213cf9e96888e03c3d03c87b3c03c3a8,0x113ccb503c70f2c69e9779d7e911e9e9,0x304f37b3813c3e904f3713c3a3e9881b,0x971e9913c7ab1f2c771767f7413c3777,0xa9fb6b17e937369b13cdb2c3a13c137e,0xc73d25d23ffa913c1313cc13c6b199f1,0xadb22495bbb52b2bab2f2cbb3ac0d852,0x51a8e13c8bb511fb2c49402c29d13c31,0x3f51a5491a023c023c1a53989d4cd77f,0xa2bab3f2c290e1a8a491a5123c5491a9,0xbcb5bb5491a511502c51a223c49c13c1,0x2ea30d00331e2113322003322008b224,0x714f6b21337714f7fb7373230d011332,0x3af996fdbb2119b199996fd9b1e13af7,0x77aa0298b779095b2b000727223bf999,0x44005553e2b5544192b550019bb0002a,0xc329bb55529db249781b55423c3b196b,0x523c64442e05900d592b5e9e9a0d7523,0x7790909aa2e01e200d623c00d402900d,0xca9423c0bbb69b32b4a723c4aaa0294a,0xd0530340a9a93a8623c293a3a1771352,0x799b0823c0900d606408fd7b553383f0,0x9733a7f98b23c53298923c098fd4a792,0x73bb52929497249780b11a51a99993ba,0x6eb08e23c3ba90d23ca977a0d7d23ca9,0x9233cf98f970f9623c8bb6bb68033cbb,0x8a991a09910d88a992b9999393900d03,0x333cfb729b009823c21b27091b2233c8,0x9d9d94a2d9433c7ebf9727723c78b4e7,0xe09433c99ab991a2997b99d9333c2e9,0xb383859533c70909e23c2b23c13091b2,0xc7b3a7f23c29c23ce9e97b1fcb529e9d,0x773777c0d13af18533c29733c5b09633,0xa7e917b3a373bb6833c7440c033cfb71,0x1a9713b33ca98933c3a7133ce9e977b3,0xc0d0b233c1a7c0d852c9bfa18833c6b1,0x8511491a0b9993f4df491acb5db32c0d,0x1b18a0e6b19db1810d12b9b110dab5bb,0x4b55334419bb003355333e2b55330019,0x4a79099b793aa0969db0db069699fd69,0x3699a89093b8934b44b409d33c090929,0xb49bb132825b0b859bb10969690bdb8,0xc0bbb1bb13bb5387f20b859bb1096969,0x349eb334e249eb330022bb1f33ca9e33,0x9e33c07a5b269749eb334af11d22003,0x2911d29f33c8297d97143cd937272d97,0x43cc93c94afc92bc92bc909090a45ac9,0x43c2108b2211008b2705b2773c9c90a1,0x98bb92243c1709ab621343c736b31a92,0xa899b30d37799443c9b1bb21443cb90,0xe9543c7027705b2643c720a543c0e892,0x3c22509a95b9b0069a900eb540bbb02a,0x9fb75ab1bb41743c39396617093b174,0x43ca9a91e0eb5bb04a96b1098140d1e1,0x3bb82129bb172697859a9a90943c0a98,0xc7116b11843ca94bdb117b43c7a43c11,0xdb040da43c661d43ca95af140d111a52,0xb7792796af7227280bb43c09943c5af7,0x153c2a79053c797935af79d9727921e8,0xa3bb9c9894af2e890a893bd43c11d891,0x79d979ca2b002b02b00a89053c898930,0x895a4653c4489553c4453c79353c7920,0x960d60d39753c89353c899b0893bb9c9,0x191b5910d1b453c10d1010d88a10d2b9,0xb1309ab68316b36b649bb882695b0b19,0x7693b13096b62b313ab6cb5cb25b0b80,0xe4b4bb09292a75b7983796972692b9b0,0x8591b2b20a893b892b8898909099a890,0xf24f3e91b20cb556937d9b1b25b225b2,0x7af4a696af2b9b07adb05b22db09b124,0x3e9099b799b8b709db0a53c6979b0269,0xe98b53c09353c1b2db143c8bb94e092a,0xaabd92ab53c7793278b78b779e977272,0xac53c2a453c121b7b99d97b992aa53c2,0x92b153cfb7cb5cb8309095b2b098592,0xc44b4e53c1a0ad53c13aab73d53c72b3,0x3c09253cc9099b099b4b409db0909e53,0x90a0e89f53c890a1e89298f53c090965,0x443c8ac9063c1a0a9ac90ab53c898930,0x3bdbb91162ea8500ac53c0a753c1090a,0x33163cf0d00283322258283358283300,0x99ab9b9890ab9ea4b30df0d4b30d5828,0x34ea028bb9263cb90ab90ab92163cb9b,0xce91cb2729047463ce9e9ea7363cab18,0x5b69785931dea7963ce9e9863c788563,0xb5e9db349afe9e9ea78afcb5e9cb2ea2,0x77c63c440dc1f78825e9e93563c1205b,0xe9ea7d63ce95e9ea29663ce9eaea71fb,0x201a0b3b463c1d63c01b2b363ce63ce9,0x9b92930df63cea188220f63c2e9220e9,0x73c7221a97322e020f2999b1e973b92b,0xea28573c18473c8b208273c2ea173c00,0x73c2073c290873c035dea773cdb28210,0x3830888888b73ce9a73c49673c2db229,0xf44e059bb0283c3ba9e93b73ceaeb3ea,0xd230d220888383c02c73c763c3900d8a,0x3c230d888783c02d73c7d94a72b00030,0xcf0fb9b945dcb569cb2b9229f0f85917,0x30d8e92b9230d0882b2b383c2e73c863,0x981b1b2b483c2c99aea29eaeab9fb45a,0xf73273c33af9bb6c2de930ee933e95b6,0xccb51ea5490b0b1b2b583c2083c1a914,0x6fd9b1373c11a99993908d193c549183,0x5873c05293c080b1b2b683c2963c9af1,0x73c1e96977755a73c57293c55973c570,0x90593ce9e9493c7393ce95e955e91e97,0xd393c06f63c22e920b73ce9e97da294,0x4ad73c24a70ea693c00dc73c00]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := decSt W_tab 475 [0x52e6a2ef0717ac,0x52e6a32221988f,0x52e6aefc674981,0x51f4c503fee2f6,0x2646e765e0580de,0x52e6a2ef07ddfa,0x2cafc16af391,0x52f0973932481d,0x361fd1db795c,0xd123ff8df19c1bc,0xd123ff8df19be01,0xd123f7684779167,0x2e2971499798,0x52e6a31bc52b1d,0x52e6a31bbe486c,0x51f517c8cc3875,0x2cade253152c,0x52e6a2ef8d5fb6,0x1d11f94740e39,0x2e93d77bcfe9,0x35918a4fd983dd7,0x35918a4fd91576b,0x52e9bd08e11667,0x52e9bd0f44668b,0x52e6a2ef07193c,0x26a2fe422670716,0x1fa3f6bc0a,0x2f45a1912e12,0x2f45a1912a57,0x57b632c86068df,0x2f45a18a47a6,0x2f45a7ed97ca,0x2c2b8a9b60d7,0x17d10e107c,0x2cf3684663a24e20,0x1839e30b802db9,0x52e6a2ef072a05,0x2cade24ba57c,0x2cade8aef5a0,0x52e6a2ef072a07,0x14a117eb76075,0x52e6a2ef003e0c,0x2cade244b983,0x2cade8a809a7,0x52e6a2ef003e0e,0x14a117eb0747c,0x52e6aebc7f5093,0x51f4c4c416ea08,0x2646e761e1d87f0,0x52e7841bcfe937,0x34a4891e74da,0xba2ff6a65abd03f,0x52e6a2e2399fa2,0x2caddbe16b3c,0x2c2b7ae2d12f,0x52e6a2e2399fa3,0x14a1171e9d611,0x2cade8aee327,0x2c37552883c2,0x2c37552883fb,0x14a1d4c2f88dd,0x51f4c4c4177c50,0x583353c7b2be,0x26472dc2ac7a935,0x566c50d32fd6dc,0x51f4cd731eccac,0x51f6400d00a0ee,0x520c3e0c4ff01a,0x51f4c59d4e65f0,0x2c382e5ffe08,0x58342cfe9c5f,0x2e93d77c0f01,0x51f4c5a1fc7eaa,0x2c2b8825725c,0x2c2b87b06503,0x2c2c541a68eb,0x2c382e6019dd,0x2c2b8828ac08,0x2c2b87f1f519,0x1cdedbfab9c5c,0x17ce2a1dd8,0x17ce29df3b,0x17ce9809e3,0x2c2b88255a3f,0x17d4fb5a07,0x2f8986bbea,0x566c556a2344e4,0x51fd49b2fbaaa0,0x61d952449ab8e2,0x566c50d2bae133,0x566c50d2e786de,0x566c50c620e699,0x2d3d69c30bb8,0x2c2b8a9ed230,0x566c50d2bac55e,0x2e93d77bcff3,0x2e93d77bcc38,0x566c50d2bac55a,0x2e93d774e987,0x2e93ddd839ab,0x2c2b87b049b2,0x4cfbf626afbca,0x51f4c59087e178,0x2c2c4753c89f,0x2df9c84e593c,0x542c38b383ae7de,0x2d5ed724adf38,0x2d5ed65b1002a,0x2d5f93ff6b11c,0x542c38b45018824,0x2d5d5b788ee6b,0x2c30f1e61cc3,0x2c2cba564dc7,0x51f4c53d7ccfbb,0x51f4c53da97566,0x51f58e42eb42cf,0x53ee8ae6bee954,0x53ee96b46a9fac,0x44e19dec02fda71,0x2fa47a1b3b20,0x3591822a322ceb7,0x3591822965c2e72,0x51f4c4c416f172,0x51f4ad6296a10a,0x520aab61e5f036,0x2c2b89f2aedd,0x2c2b87b05b91,0x2c2b87dd1cc8,0x51f4c4c44a955c,0x2c2b7b167c83,0x51f4c4c44a955d,0x2c37555c2d75,0x583353facbcc,0x2c2b87b0498e,0x2c2b87aa0004,0x2c2b7ae35fbf,0x2c37552910b1,0x520aab61e5e6ef,0xa3a73cd235b082,0x7a56590bc60ff,0x2c2bcdede0cc,0x51f4c51721f9a6,0x2c37a83391be,0x5833a6d23015,0x2c2b897da0fc,0x539692e981ac9e,0x520aab61e5e8ca,0xa3a73cd235b25d,0x51f4ad63765615,0x2c2ed2e59ac2,0x539692dce7b20e,0xba2fee7fe76a746,0x51f4ad6296999f,0x2c1ff3a831b7,0x581bf246d00e,0x51f4c4c44a82e9,0x520aab61e5eaf9,0x2c37552884a9,0x520aab61e5eaba,0x520aab61e5eabf,0x6e19f1962114,0x2d3c1dfe0d0a,0x2d3d16b7f9f1,0x2d709e2770bc2,0x3ae4a3e5aa53,0x542c49bdabb428f,0x2df9c870ae97,0x542c38b44f73418,0x542c38b77ef47b7,0x2df9c8bc6c3d,0x542c38b44d4c6ca,0x542c38c04782ab9,0x5eed8a8ed491cb,0x3329406f3d1c,0x588658ea9d64,0x2c2b881e7790,0x2c2b881e73d5,0x51f4c59087c5d4,0x2c2b87b048e1,0x2c2c4753acd0,0x2c3821995dc2,0x58342037fc19,0x18c7b25c80,0x542c38c04782ae4,0x2d5d5b75c2d11,0x332940d6858a,0x2fb6370a25,0x17ce912735,0x17ce91237a,0x2c2c4753acfb,0x17ce22f886,0x189429ac99,0x3048b50e7c,0x2d5ed9f08f64c,0x2d5ed9f08f291,0x542efe615a0ec7d,0x2d5ed9f020fe0,0x2c2c7a751099,0x51f687373ca555,0x2c2c7a6e2de8,0x542c5598572bb56,0x2d5d6b07d623b,0x1874c2d937,0x4160fb23a374,0x18c74b141c,0x18c74b1061,0x2df9c84e3d6d,0x18c7442db0,0x17d4864919,0x1fdc9af9f19,0x542c38b44d4d92d,0x2d5d5b75c3f74,0x2d5d5bdbf8f98,0x2d5d61d94a7d5,0x542c38b44cded34,0x2d5d5b755537b,0x2d5d5bdb8a39f,0x2d5ed72440582,0x542c397124cffbb,0x542ef9310eb9e12,0x51f4c4c416ea77,0x542c46c719d985f,0x2d5d5b75c2de4,0x27c6788e932720,0x2d5d5b0f20534,0x2d5ed657d6717,0x2c2b7ae2d19e,0x17d4864904,0x1c459ae736,0x68443d0b6eaa,0x51f6fdbe36f859,0x51f6fe2a8de112,0x51f4c53d7cb449,0x51f6fdbe17ffe9,0x2c2cba4f4f46,0x2e704f0726d8,0x5a6c4da5c52f,0x51f6fdbe561b6c,0x2c2cba90b8e1,0x51f6fdbe36f8c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelNA s15_T 7 s15_d_7_4 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3062 [0xb99a493cb9b929ea5f73c2893c3793c6,0x9949e920829993c2a9083ce9a977b39a,0xb1ea29ea313330d4663183cab5593c99,0x1212ab130d8fb30d321b93c3eaa93c6b,0xc601e93c1ea8c93cdb21ab1ab1eacb21,0x13130d334636b93c2cb221ba93c10c93,0xc7f93c01a3c1ea0a3c3f93c6ea8529ea,0xeb32700a3c720537d3a3c0a0ab9b92a3,0x38b2505a9283c2a9e921e915a3c74a3c,0xa3c3252ba9e982bb180b8517a3c76a3c,0x1eb9c90b0b5a3c00b0b4a3c5e91aaf78,0x445519bb1e01bb29999bb16113f9aa3c,0x551919ba3cbb4400192b550e2b55196b,0x3c026a3c8a3c600d400d5e05900d592b,0x3c0277794a094a2e012122200d00d8ca,0xa81b3c299a299af0d410b3c294a4a8ea,0x3caaf899ab9163c9ab909243cb949a45,0x1ba3c0bbb6131aa3c9a9a3b0bca3c27a,0x2290080b1a92b0bda3c2a9fb6b113131,0x491e022bb184b3c20149bb118ab1cb22,0x22949bb1186b3c2200bb10ebb113e249,0xdc9c90ab9c920a45ac929c929295b3c,0xc9ca3cb93bb95a4b9b9430d4483c8043,0xcf9583cf9bb666bb66f9cafb9bafb980,0xd3900d9903960ddaff9baf7b30f9da3,0x998caf9b1099683c10d99992b0e99396,0x90a3bb93b3bb9b98bb909883c30d21b2,0x14f86976b3fafb9eafb9b92b9ea3cb9b,0x12d920bf7eaf7b327fa3c7983c779137,0x1299a83c99d91999b16fd9999d91d94a,0x9b9de1c293ae83ceb7b3a14f998faf9b,0x9291bf29ea1af83c6fd991a6fdb9f0f2,0x3c82bfb9fb3cb9b92c99a45ab94b30db,0xdfb3c3a14f093c3c893b893b2bc9eb2b,0xab83c2987b1bbaf3b90a3b3c7b9b8955,0x9b92b9b9543cb9b9f0f8b98bb93bb945,0x2bf1afb9ac90ac9db0ab9c90a0b4c3cb,0x1fb7696987b1bcaf1b90a443c8ac965d,0x331e13ae951d6e9644fe909696b2aa3c,0x7e9e917b3ae93e9bb613c3c763e91761,0xf2dfa75d44f1144f1112b4c3c76b8377,0xb99cb52a821b6b1bdaf13c0d093c3af,0xc999b127b0e9924f991a9b19999392a5,0x4b44551919db119eb5ac3c193c80b6c3,0x98f97b3e9a9bc3ce93f93b19e9195b5b,0x99eb1e5cc3c80e1b8b6a93acb61f90bf,0xc3c8a9999ab199b11a8a0b0b992b992b,0x5a9a988dc3c55545b0919a97b506969c,0x4a0d3c9b04b5dc3c2b0969390390445,0xb400d81d3c000d500ec3c00d400d5939,0xf96a0ea99a0b1d3c090b59a09fc3c094,0xb41919eb51e40bb1e0a980b0d3c7b50b,0x4d3cbb44eb546b40a9069a9bb419a90b,0xeb5a9885d3c5543b197b5069a9bb4bb4,0x888d3c9b00bb05d3c4a094a094d3cbe0,0xc440019196d3c00d1e43e05e19bd3c4a,0x47d3c9a1e4b98bb94b7e4ed3c00d8cd3,0x3c192e3c0691e3c9a8fd3c448d3c096b,0xca91b1b9d3ca986a0bf90bf9a9eb543e,0x90bf9d52cf9f90ea96e3ca95e3ca94e3,0xe3c6add3cf9ad3c1b19a980bf90bf98f,0x91ba988a1ba999e52c99ab5e57e3ca90,0x97e3ca91e3c8aed3c99bd3c6b2b50ba,0x3c69dc3c100d9e3c86a00d8e3cab115b,0x9e90909ae3c55e95e951e9812b0e09fc,0xce3ca9e92b3555a9cb28b20b859be3ce,0x60d039743c59198595919a9a9ee3ca98,0x9b07a15b2698888fe3c56000d40bae3c,0x3c09e9ab15f3c773bfe3c5724a09de3c,0x3c5c99adb0ab9094b45a6f3c9b0929ee,0x71f3c531e96b131e96551169881b2b0f,0xf3c5a9e977325e929e928b80b1e97f3c,0x3c51aa9be3c1bb199eb1e5a9e98f3c72,0xf3cba021e0db2e0dbae0d506b12b0b3f,0x1311da9491e0bb1bf3c2ba01db22211a,0x51cb55cf3cb909bb1cf3c2a903b8b222,0xb92b90e0999ef3c0969bb29999df3cab,0x9ac91ff3c7ef3c6b214b11b9ff3c098b,0xb1092b6b12128b88bc9c90a9ac92c90a,0x4ca9021330da91e011a988004c1325a,0x68204c4b4104c694d3cdb0004c661123,0xe3c1a8a3ba9e9a93a8b300d400dae3c4,0xcbb10e09cb8149bb1139b4b44b461a5b,0x68e3c00dbb66bb45a5a485959190b5d3,0x9eb591919cb398504c5404ccb3909e3c,0x39000d88804c505b9909900d64704c3,0x4881b804c20fe3c79ca53f7a404c0039,0xb90f3c895a504c5a4f04c44a8f5ae04c,0x4c6bb64bf1f3c66600d83b0b904c9b08,0x390390391b2b0ba04c10faf96ab8f660,0x98b8590b2bd04c00d503f3c10d8acb1e,0xa0e4b5414c0909704c0b50969cb2e932,0x9294a514c09804c282699b792b9b07a7,0x9904c0b59a8bb9093b89094b45abb090,0xef3c7a9a9414c1a9db669b31b9a614c0,0x9b00226999db227f971a989ba04c85a9,0x3c098d3c8bb94e0969d92a9b029b792b,0x2a8b77799d3c79698714c09b04c1b24f,0x90b0b7bc04c1270dc8f8b0d3cab79171,0x825f3c5b50d4abd3c4a993b49d92bb24,0x9a09cb2e9350909298b85986bf4ad04c,0xad8f6aa14ca9e95fb48a14c0b509e04c,0xb4b40909c14c094b44b45b9a8ab14c53,0xb4c14c8d14c0909f04c099b096f3c099,0xd14c3a89f14c7f3c89fd3c894b46f3c4,0xb99a7b84b014c1090aff3cbb3d3c9b89,0x114c5099f3c9a1e3c9a8ac9e14c1ab98,0x9e96bc3c1224c63a3e3c124c56b6bf9a,0x3c3131424c1f14c74bf5e913ae9324cf,0x7e3ca9cc3c6b1171713a6e3c524ce94e,0xc171131272903945b7bfa95bf51c0da9,0x99bf171332737066171824c78bf49624,0x18529624c1e0d58517440d517311d764,0x12111b2ab17859e0d851e0d7a24c19bf,0x4c68bf171e0d7b24c829297112121cb2,0xc24cdb149bb136b1f52c2a90a90608a2,0x33e21e0d24cb929c24cc3f0bb1d24ca9,0x4cc9c42c29bb18e24c20149bb1149bb1,0x21211229785921de0d1211f24c2e0de2,0xb1da39da1e91134c7034c82929e911cb,0x94034c63e0591b11888234c8e1763f5d,0xb1e01e23988634c02234c39398bf60d3,0xb82b2888934c02334cd9c3f70bd9aa72,0x9a92c824c0ab9932cb9c9829e932c927,0x49ba712c92e0d039882b1b634c2434cc,0x81b1b1b734c2534cc929134c3bb9fb48,0xb1b1b834c21e1773f73af9fabb611131,0xbc34cfb21e19983f51a1e0b0ecb5bb10,0x44c2200bb10ebb115e249491e02210b1,0xa8b9b9c9c929c90b244ce0d49bb1182,0xe127703921dc9c90ab9c92c9344cc90a,0x1139da397db171644c7544c49624c171,0xdbe01e188844c7744cdb9e1763f139db,0xd44c60d8b44c002039744c0e39544c60,0x44c00227844c0bd9c3f72a3e05e23939,0x2cb9c949ba712e0d039154cd9054c78e,0xcb9c982b1b0b944cc9a92c644c0ab993,0xbf3cb90ac98b98b9c9c98554c0ab9454,0x54c0af44cb9c44cc92c42cc9a44c0ac9,0x44c6b22e1773f11f9fa74b6e1854cc97,0xb2bb1e19983f3e0b6ebb113b0b054c7d,0x34c60d60d1eda0edb113b0b154c9939f,0x4cdb693960d60d954cda53939744c392,0x54cda577844c7334c2a2a7d9da5777a5,0xbcbb0dc90e0ac54c0a534c1b497772ab,0x95b2b1e0d54c7227220e0a0b954c52ed,0x89eb89f0d737292a77e54c0278b78b77,0x9163c3bb93b89845a064c89f54c2911d,0x24c2eb0a8989e54c892c92bc9893bb98,0xab9c920a8b9b9c92bc9164cc911dc9f,0x8338264c00283311283300283300c9c9,0x6ce017311d76499bf171332737066112,0x22d54c3e23939668464c00206639396,0x4cd9864c78664c0022779d9c24c72b3e,0x1d89264cb9162cb9893ba973211d0696,0xdc64c3bb911db98982b0b464cc9d24c1,0xc92bc9cf3c364cb92bc90e3bb92bc911,0x66e3e64cc9d64c89764cb9564c89211d,0xe0b5ebb111b0b864c766831e17262c3e,0xc04111b0b964c9939fb2bb2e199362c3,0x4cc989954c8b9b95a4c94c94464c4734,0xb6074cf93bfa60dc9c9f64cb90b0c956,0x27f9faf64c4b10f9d44cf9834cfabb6b,0x34c21b22a17174c027557d54c272a722,0xbb54c1eb98bb9174cb9aab909664c09a,0x8b2e7474c1e7b98abfb9c92b9764cb91,0xdb69d9bb4b572aabf4b127054c7b34c7,0x982d9964cd90bd9154cd9c34cd9d9599,0xcc9144c49bb3a044c13a574cd92abbfd,0xc98774c2bc54c29674c29c9b42c29b64,0xc9c90ab9c92c9164cc90a0ac98bb94c9,0x4c1e0ac9c90ab9c92c9974cc9890a45a,0xa1bf64c1c90aff3c9b890a7b0a3a89a7,0x9e64cc90a0a0ec91ac91a7b0ec9090a0,0xb9c945ad42cd34cc929c90abbfc95c9c,0xc90ab9c92c90a8b9b97bc9b74c0ac93b,0x474c7074c6b22e17562c11f9fa74b6e1,0x4c2200bb10ebb113e249491e022113b8,0x9db113910d999b110d5bb149bb113b67,0xd33f7282a902797b89c74c2188a996b1,0xc99ab929b9304cb9845ab93bb9294b30,0x7621175fd117762c1e61e38d74c0eb92,0x1a43f1199862c992b99ab5bb1117d74c,0x98890a0eab7ab7eaea199e74c99bb211,0xc74c0a89f74c898]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := decSt W_tab 475 [0x2c2b87f1b2b8,0x2c2cba564836,0x2c2cbea07745,0x17cecf232d,0x17cecf1bbd,0x17ce29db74,0x19072c31c1,0x30bbb793a4,0x17d4561d08,0x17d27791b3,0x51f4c8fbada863,0x2c2b89f61c76,0x2c2fb2798f8b,0x2c2b87b3a5a0,0xbaf1f2b562a62,0x2c2b883690f5,0x15adc2cd5ce1d37d,0xbaf07704be9e4,0xbaf0770450733,0x2d3c1dd147d4,0x2c2bd45f13ff,0x51f66f82f2b0be,0x2dd639be97e5,0x108238e6affb8,0x51f4c504404ffc,0x51f4c504404c41,0x52a4b537f72d39,0x2c8a5a1f39d8,0x2c8ac6762291,0x51f4c53d7cc66f,0x2c2b87f1c4de,0x2c2bf448ad97,0x5833cd2cfce0,0x51f709987cacfb,0x2c2cc0b985cb,0x51f4c53d7cb425,0x535498ebd51099,0x51f4c4c416e855,0x51f58e42b7a7df,0x520b8c4206f70b,0xa3a81db256c09e,0x51f4c53e780642,0x51f709987ca94a,0x2c2cc0b9821a,0x2c2cc0b9a90c,0x17ced2947c,0x51f4c53d75daba,0x535498ebd50ce8,0x51f4c53d75dabd,0x51f4c53d7cb3e1,0x2c2b87a96fc2,0x2c2bf441c19e,0x2c37ce877290,0x5833cd2610e7,0x2c2b87b0493d,0x17ce29db94,0x2c2b87b048d1,0x2c2b7ae3adad,0x2d0cb4ba87c1,0x2d00d3c941d3,0x58fcd267e02a,0x51f517c8ccdf1e,0x2c2b87b0efb8,0x2c2b87b049b5,0x2c2b88df3f4d,0x2c37565e4ffa,0x51f4c4c54cb7e3,0x583354fcee51,0x2d3cc3a97a87,0x53ee8b137ce121,0x2d3c1e162679,0x1cf21eabf55be,0x2dd63320c0d9,0x359193338dc8923,0x1a4cf1bec8,0x2d47f7dc7597,0x540488e60e1ca5,0x2d47f7dc71dc,0x2d47fe38df4f,0x4d15f3a746a,0xf61e57db23248,0x370fbdda235ef,0x14bf93dd741,0x267f775be5313,0x14bf93dd386,0x267f775be5315,0x14bff9a40f9,0x2f8911aab9,0x53ee8ae6bee008,0x2d3c1d96d379,0x2d3c23f340ec,0x53ee8ae6bee00b,0x251f9766f1679,0x44e19debffc3f81,0x2d3c23ec54f3,0x53ee8ae6b7f412,0x251f976682a80,0x2c37552883c7,0x2520543e73ee1,0x44e19e0bf0c23dc,0x2f8911ab60,0x51f4c504016fc1,0x550c712a747ab0,0x51f5530c4b1a54,0x5312aafb05e7d7,0x5886a52b169a,0x51f5530c28acdc,0x2cc59d3a44f4,0x58c19bd8e34b,0x51f5530c4b1f65,0x2dd6334a14bd,0x51f5530c4b1e0a,0x2c2bd45f034f,0x2c2bd47a7b8a,0x2c2b87d2ba40,0x2cc59d5cb624,0x2c2bd8b0150d,0x2fb5f9159b,0x1cdedbfd4b128,0x17ce5332a4,0x17ce532eef,0x17ce29df1d,0x2c2bd45ef0c3,0x182134f08b,0x2fd5c0526e,0x51f670427718b7,0x51f66f82d3b4a7,0x51f66f82d3b0ec,0x51f66fb5cbc48b,0x51f4c503fee3d5,0x55227aea7553df,0x58873e7a99e2,0x2c2c6da78da2,0x2de213c2db8c,0x59de126179e3,0x550c70dde843de,0x550c70dde84023,0x550c7110e053c2,0x2c2b87b2a592,0x36fdf9a34206f,0x550c70ddc5d2ae,0x2dd63320c0e3,0x2dd63320bd28,0x2dd63319da77,0x2dd6397d2a9b,0x2c2b87b049b7,0x36fdf6d76091a,0x2c2bbacb9051,0xd123f76b792122f,0x70b7395acc19a,0x5886589edfc8,0xa441466ec92590,0x5886589edc0d,0x58868b96efac,0x108238e29926e,0x3591822a3187aac,0x3591822d6108e4b,0x51f4c503f81282,0x51f4c4c416f15a,0x520b219593c7d9,0x2c2ee616841d,0x51f4c503fef534,0x2c2b87d2c8bd,0x2c2b87b05b79,0x2c2bbacadc5c,0x51f4c503fef536,0x2c3795108d4e,0x583393af2ba5,0x51f91ef69dcb37,0x2c2de02e9bf2,0x51f4c503fee2ea,0x51f780520eaa31,0x535498ebb61478,0x51f4c4c416e813,0x51f52396446f66,0x520b219593be92,0xa3a7b305e38825,0x51f4c503f809bf,0x51f4c504fa3507,0x51f91ef69dc786,0x2c2de02e9841,0x51f4c503f8097f,0x2c2d00b62e40,0x51f4c503f809a2,0x535498ebb610c7,0xe2fe3738db14010,0x51f4c503fee2a6,0x2c2b87a96f80,0x2c2bbac3f063,0x51f4c503f8093d,0x2c379509a155,0x583393a83fac,0x2c2b87b04969,0x2c2b7ae33337,0x2c375528e429,0x51f52396447142,0x2c962756095a,0x589225f4a7b1,0x51f4c503fee2bd,0x51f4c503fee2c2,0x53db55f19f8c9,0x520b219593c29c,0x520b219593c25d,0x2c37552884ae,0x520b219593c262,0x53dc16c57b9a9,0x6e902543f8b7,0x583393af194c,0x6876ac41ca7d23,0x384ce4a6f59b,0x2c2b87b10f43,0x2c2b87b0496d,0x2c2b8919c636,0x2c375698d6e3,0x58335537753a,0x1c78b1faab,0x51f831e9098738,0x2c2d606c5585,0x34d5d1549941,0x1c79b42fbe,0x19ad425908,0x2fa47a1b1f50,0x19ad42554d,0x17d4864982,0x3a87b7c80fd,0xd123f768477a3a5,0x70b7395914960,0x70b739bedb6d3,0xd123f8251efc859,0xd126b7e508e66b0,0xd123f768470b7f3,0x70b739be6cada,0x70b8b50722cbd,0x17d4864942,0x3f3d36951e41c,0x1874cd2b6b,0x18e1657dbc,0x559065065fc508,0x2e1d50db03a9,0x559065065fc509]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelNA s15_T 7 s15_d_7_5 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3560 [0x9f74c797938b7f0f2a2b0794fd79084c,0xa9284c111073c184c19b32a90a9062a7,0xe0112a9484c0221330da91e011384cea,0xc60d6600584c30d20661e030d284c667,0xbb90e3bb989ea30dea3b4b30db989684,0xc89784cb9584c89230d0a3bb9484cb93,0xf00227792a384c72b3e05e2984c0a884,0x31e17273c3e65e3b84c2aa84c7784cf0,0x9373c110e9910d7e1a84c7884c14f668,0x19bb0011b84c99984c6fd684cbb22e19,0x5533196b4400331e2b5533192b5533,0x553322c84cf0d00331e2553322553322,0x7954f7979302b07ad84c795b22db05b2,0x8954f893c84c3bb94b4845aafd89bb4a,0x6bb10969690bbb1eb32535b0b8599a89,0x2c20b859bb1a0da9094c1b29829db3db,0x69db2bb1a0da9cbf0bbb1bb13bb52996,0x37aad979d979098094c2a07a795b21b2,0x92bc94b45a2bc929c90ad9d92a294cd9,0x79394c797bc9c90a294cc93c929c929c,0xb44eb56b4a62c0a90a92a7779792972a,0x4c17694c183b62c2a9bb44a98494ca9b,0x94ca94bdb1a9a0d18794c292ba9bb518,0xc40d129ab129ab12b6b11e8f694c1114,0xca94c40d794c39396284c6120d6b1994,0xc79c94c092a79a90b86b094ccbf79594,0x79793994c7909d979aa2e79e94c79d94,0x9eb89290a3e8920d89eb8920d2a79dbf,0x4c791a4c00790a4c00a8989dbf893c98,0x844a4c793a4c797987979cad9797a02a,0xbf89893a4cfb42bc989584c3bb984484,0x1410d8a684c10d9910d2b9960d60d39e,0x8591b5940f69c74cab610debf10d4a4c,0x94ccb829b099b09db69263c696b3090b,0x3b8926b328b262091b286a4c309693bb,0x9b0e2b07969992a7a4c17796a4c3b909,0x94a2791b29b07a697a698a4c9b792b09,0x1e79092a1e7989a4c2b091a4c69c94c6,0x92b092a0e7969ca4c795b792a793ba4c,0xc792ad94c7969da4c9b79095b394c5b7,0x92b0e1b20b4c2afa4c79369ea4c092a4,0x7a5b22792695b2e94c8a4c2b4c21b4c7,0xaa2a793b4c7930e7970d794a5b8b72b0,0x4c2979bb2b54fb9d0d1bba4c8b5b7fb7,0x2a0e79fa4c799a4c72afb75b7988eb3a,0x90b4c2aaa4c992aabd92a4b4c7979379,0xb19191b592a5b4c2a4a4c1792aab99d,0xc661309ab66b33113309ab66cb82295b,0x664fd6b33311333663366113309696b4,0xdb31e9376cb529e920b80b11337b4c6b,0x89899aeb89897b4c3b845a8989133a76,0xe90a3e9ab789890a7740a893b4c89db8,0x290a89884c89d74c0e897b7b2beb8929,0xc4b8ac90a1a0a1a0a9ac90a894b4c893,0x19297eb37340a0aebebf129984c0ae74,0xab4c488b4c29363c43900d8af0404459,0x9698b4c29709fb7cb55b2cb25b0b8598,0x4c29769721b29b06969295b8b4cb4c70,0x4c29719b33a3a776e93e9db4c709699b,0xf111a1a8a99eb549cb5549eb4c3a77ab,0x1317330636eb4c1a88bb4c29463c1a9a,0x9e9132974b44a09eb81773f0d6855727,0x4c532b7b51109e9747b51e91a97fb4c4,0xc329bb1e529bb1269e9780b851a0d70c,0x96b445519bb2e0488fb4c5e91a0d71c4,0x2b5519192c4cbb44000e2b5550e2b551,0x1c4c65e4a24c00d000df62c445900d59,0x855b22900d00d4c4c43c4c290c4c40d,0xaaca4a04a07afb75b2aafb71b269172c,0x4a5c4caa3c4c2974a779aa090eaa09aa,0x311a97a9272c1a92c4c0bbb611313a4a,0x55c63cbb4372c41a93a84c4cab119b31,0x544558c4cbb4486c4c444555445552e4,0x78529624c7e0d5e0d557672ce0d7440d,0x7b5a9e909e9747b5757e0d79c4ce99bf,0xd4772c4bc4c5e4e95e9a0d7ac4c552b,0x448cc4cfb4ac4c40d3e49c4c00dd63c4,0x90b5e91299b094b47fc4c00dec4c40d,0x709cc4c09fb7fb70909972c09096c4c7,0xc4cca4a7bed09ebfb7fb7aa0efb70d4c,0xc7aa09dc4c3b9bfb74aaa09aa09aaaa7,0x91e917a9e918529e91e94e92d4c4a1d4,0xd740d1e913ae91e91e9a93a740de911e,0xbab13afba97a97a72c3a8c4c6aa92b40,0x1a1a8af3d7e53d4ca93a3a1d4c7ec4c7,0xc4c8abb51a1aa9e63ca91ab72c1a0ba9,0xcacc4c09b4cd72c4043d4ca91a1a0b8f,0xd4ceb4b4d98b3c4ccaca79ca7a0caca0,0xc4c6a8f9ab4ce72c666cb666a5d4cca4,0x3900ddb43960d6d4c6a6a4d4c34fa8b4,0x410d8a99bb4cf72c2b88a8a3b8a3960d,0x9db4c282c1a991a7d4c8a6d4c8a5d4c1,0xf770d4d4c3fb7ab5c4c72a77970d4e79,0xb9950d4a9d4c3bd90bd98b2a09d92afb,0xe96650dfbf50d5d4c1092aab99d950da,0xfac0dc0d11c0d3e13a763e9176133117,0xd4c49c0dc0d0b6d4c13c0deb4c382c9b,0xb7d4c391b29bb1e11a1a3e0b5ecb58a,0xddabba94a519db119390052b5111a1a,0xb40d540d5140d57da40de1fa9eb55da4,0xde93f9a9ab19e9193940d5da8da40db,0x6db6170ef90bf98f9f940d3e9a9cd4c4,0x1e992b992b9939eb1e5dd4cf98f91b8b,0x9293cd82c005dd4c88a99ab199b10b0b,0xe4c55a9a988ed4c3e519a97b54a9a90a,0xe4c4a54abbcaed4c4a82e4c0a3f04a41,0x49a4e4c59afd4c9ab9eb39439444a884,0x500d440e4c00d092c000d593949a7e4c,0x6e4c586ab3ff91ea900d8e4c400d5e4c,0xe4ca93b1919eb52e40bb2e0a987e4ca9,0x8da843c7b5550edacbf8fa93b19bb409,0xdae4cdada9e4c7b555b0d494c7b555da,0xbb4a90a9392cde4c7b55ce4cdabe4cb0,0xa1e0cabbca594c8e0eb5a988ee4c5519,0x8e44f4c4a82f4c001f4ccbbb02bae4c4,0x441f4cb96b42bbe4c9a1e4b99ab9943c,0x192bce4c00d1e44e05e197f4c9a85f4c,0x519df4c4cf4c08af4c00d88f4c440019,0x9de4ca90bf986a0bf9a9692cef4c5b7b,0xc0ea9105ca9005ca9ff4ca91b1b2f4ca,0x1b190bf986a0bf98f90b0ef9fb09f205,0x9f5405c4e5305ca99f4cf96f4c6a3f4c,0xa4f4c6b2b51ba90ba988a1ba90e99fb1,0x92c00d505cbaba0305ca9af4c997f4c8,0x92c0bf9d92c4a05b699ab929c3f0239b,0x7dae975694c5171775f92c29f7da571e,0xcc929b9899ab945a8b929b95b757605c,0x1a92a2ca82c77673e978705c0eb92605,0x999939a05c555905c7705c76b21a9717,0x99805c99bb29b11a0b990b993a2cb82c,0x9a9afd4c1eb4a4aed4c400d00d0b905c,0x96969c05ca9e96b35555b25b0b85929,0x8595919e985d05c740d185e957e95a97,0xb40d60d439794c0c05c393c4a2c596b4,0xcbf894c07a5b2778888e05c5644ac4c6,0xa0da0d415c773be05c57aaaa74a72a09,0xc5c92929eb9ad05cb909493c4cb1c929,0x33a1e9131e977e968551e91880b2bf05,0x73e9bb5e929db20b80b1e9515c7015c5,0xeb585585a9e9615c7115c5a9e9a9a9e9,0xa46b11b0b215c51bb11ba9593c6a2c99,0xabd9915c29bb1ba8815cdb1494b49bab,0xd40d8a2cda390e1bd9d92aab4b29d92a,0xd0cf00da15c540d40d440d00d440d440,0xc4ad15c7095af39f7dac15c20d540d40,0x94c4afb74aeb4aaaced4aae4c4adae15,0xab9a294920d20d025c4af15c4aa15c59,0xa2920d29d43c9a605c3bd9abe4c9ab0d,0x1325c11225c39125c9a9a2b0cf5d05c9,0x25c40d513a3a16b149f71de4ca96bbb,0x85959bb07a7a09afe4c4aee4c1125ca9,0xd425c4b394b05c6ca2c505c00dbb663b,0x25c059f053f7a4725c039625c5525c00,0x8a25caa4a15c8cae05c797a425c7a088,0xafa2c48a00d6390b0e25c59191900d88,0xa525c44394394400d83ba25c5400dc98,0x39600d80b2bb25cfb4abf05c3bb9a8f5,0x9ff9b8f6625c6f940d6335c40d015c66,0x9f99cb2e394394391b82bc25c14fa6a6,0x7b2c691e4c0b235c00dbfd54215c10d7,0x69725c25b6b3296b69693c4b50b85929,0x15c4b82390735c2022049db28535c509,0x7b98bb98bb9aa835c8b2c1a2697a825c,0xb2c994a991a635c59b2c7c8ff93a535c,0x9b07a4a2b09aa2e4c4a04a00aa935c2a,0x5c200e1b28a35c2b09825c5b2aa9b792,0x35caad35c925c29d15cd97aa03e4c0c3,0x4ae15c694a145c0c35c6970aa045c28e,0x79d94a07a7a4a5b2735c2db05b5b2d90,0x9f4a8245ca25c5eb4a5b50dd35c094a7,0xb315c54fbb4e4cb9d0d8bb9fb09d9aa8,0x5c7792f4c645c8b780b245cb25c29aaa,0xa2a70dbb6e4cab792ba35c7745c8b702,0xbb35c99945c09fb094a2b8345cc25c1a,0x91b545c4abfd5aa415c4a4f4c4a99d92,0x45c0969e25c4b5793c5b229e93298b85,0xbb59a295b9a3bb94b45a5a9ac91a1a5a,0x6b1a97a45cdb66a99b3e91a7b245c64f,0x45c899aa96b345c035c85a9c0dbb2ca9,0x8913a13a3ae45c892cfab515c895f4cc,0x9492b5b445c1cf129705cd8fdb7e4c9b,0xa805c9a7f4c9a8ac949c91a055c291a2,0xf4c49155c543cf1a545c235c529715c9,0xb2c7ef4ca939325ce9cf4ceb35225c7b,0xccd4c1255c651c45ca9645c0bcb5ab1c,0xe91717e9555cf9e967ff4c1455ce9355,0xb2c7205ca940d1005c313112cf7335c5,0xdd4c6b116b16b111e45ca9745c6bbb1d,0x493cfa9845c435c5199f905ca9305ca9,0x11055c5945c0bbb1fb2c4b405c51bbb5,0x4591b1e91ea7655cdb2cb212ab178597,0x5939955c48755c29394394390655c640,0x755c29815c09fb092bdb26b3cb25b0b8,0xc09d9272b1b20698295b8b48a55c0969,0xa113a3a8bb61318c55c0969855c29915,0xa1851a0e0b49cb5bb13a0b8955cab113,0x2221128330028330011a0bb55c1bab11,0xa93c1b22b2b35b2112833ea30d002833,0x5b79aa795b0e2b07a5b79e55c795b209,0xdea46662a7979aa7929d979d979aa79,0x33661065c3eaf55c6bb1ea29ea311333,0x165c33ea30d6611331ea130dea3331e6,0x3966448365cfb4663e439396667e4118,0x9fb09f55c0e09eb093b5b2b39b4b4639,0x9098765c5b790e5b798565c09365c090,0x65c799b09d979090eaa5b79d90e795b7,0x3a1113a3a3e67e3a65cd9965c79aa094,0xe11a1a3e0b6ebb113a3a2b565c66db31,0x365c0855c40111a1a2b665c391b29bb3,0xd9b65ceb4b4d9465cd9798caca7a0d90,0xb65c14fa8f9955c6bb6c65cfa60ddbd9,0x2a0b665cd9d55c0b997c55c177fafa6a,0x2a70db65c1092aebab792a779d65c2a7,0xa3bd9509d9a65cd92a0b0e5b991ed92a,0x5c7c65cebab2e173a113a3a7fa5e1d92,0x810d999b1392b992b99eb1e5113a3ad6,0x5005e3551e0339b18a99ab190b490b49,0x75c2e5445e3551e433551e0338e65c1e,0x475c0075cda2b07958275c3551e43380,0x3794a79794a79175c79ca6bda8575c79,0x9a8489e65c18875c34a0e79775c]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := decSt W_tab 475 [0x2e1d50dafff4,0x18da7196dd,0x18da719328,0x18da750482,0x17ce29e004,0x22152244831,0x55a796fda88b90,0x2e29d11b49a5,0x51f517ca46f014,0x543085116acea2,0x5430851163ebf1,0x51f517c8cc3877,0x2c2b892b00a4,0x543084e4acbafc,0x2d5fac60f10d,0x2d5fb2c44131,0x293f3745cf16c,0x2e29d11b4d5b,0x18e12e682a,0x543085116b9e6d,0x79a64fdc8f3c16,0x543085116acea3,0x2d5fac7fed2e,0x543085116acef4,0x2c2bb46e5cae,0x2d5fac68a389,0x18743c94b2,0x2d5fac67d3bf,0x18743c8d42,0x18743ffe9c,0x17ce29db5e,0x163adc9356b,0x51f517c8cdd5e5,0x55a66305af107d,0x55a66305a9cb8b,0x55a66305a82dcb,0x2e292b20ad2e,0x2c2bb4677a58,0x18e0d4e34f,0x2e292b01b10d,0x18e0d4df94,0x18e0d16e3d,0x22d2c6312ba,0x58865902b6d3,0x1ce05a7513c8d,0x359447d73c23311,0x1ce05a74a59dc,0x2c8a59de6fca,0x2c8a5a64187d,0x3591881752394ba,0x1cdedf2c5daab,0x3591881752394bb,0x1cdedf2bef7fa,0x51f517c8cc4ab3,0x2c2bb46e6eea,0x51f517c8cc4ab4,0x2c2bb4678c39,0x5886587c8124,0x51f517c8ccc349,0x51f517c8cc3869,0x56ae4afd66ca32,0x2eb7664ce2bc,0x5354f7bdc12ad5,0x5354991851baa5,0x2ce958c96f1d,0x51f517bbfebe75,0x51f4c4c416e841,0x52a4b4be916137,0xa441462ee12aca,0x51f517c9c78a86,0x51f517c8c55efe,0x51f51941b692e8,0x56ae4afd66c681,0x2eb7664cdf0b,0x2eb76664ffe1,0x192d7ca89f,0x5354991851b6f4,0x2ce958c96b6c,0x58865875956f,0x51f517c8cc3825,0x51f517c8c55ebb,0x2c2bb460a040,0x2c2b87a96fae,0x2c8a59d6f6d4,0x58865875952b,0x51f517c8ccb0bb,0x51f517c9ce70e9,0x557a67071075d8,0x2e11767d358e,0x539693163fa826,0x2d0ce79a81f0,0x51f4c4c416ea1c,0x52a4b4be916312,0xa441462ee12ca5,0x51f517bcde7cc7,0x51f5199b1e1221,0x557a6707098f76,0x2e1176764f2c,0x2e1176954efd,0x18d40e42ff,0x5396931638c1c4,0x2d0ce7939b8e,0x6459d83666e98,0x2c2b7ae2d143,0x2c8a4d105869,0x58864baef6c0,0x2c2b87b049bb,0x17ce29dc12,0x2c2b87b0492a,0x17ce22f8cf,0x2c8a59ddd054,0x2c8a59ddd059,0x359182297509e21,0x2c2b87b0e84c,0x2c2b87b049f9,0x2c2b88d179e9,0x2c2b7c0ad9a4,0x2c3756508a96,0x583354ef28ed,0x3591822a37c51c1,0x35918238f50a242,0x520a28bb2ffcbc,0x5202efb8b829e0,0x2c2b883690ff,0x51f4c5bd3ef69d,0x2c2b88368d44,0x2c2b87b04968,0x2c2c740addc5,0x2c384e508eb7,0x58344cef2d0e,0x3591822a2f61fc0,0x1cdedbfab6c21,0x3591822a2f61fc1,0x1cdedbfa48970,0x1cdedc607d994,0x3591822a2f69856,0x359182296289382,0x359442a6f0ce2cb,0x3591822a3f15f93,0x35918241be067f5,0x28346e8b2695a8,0x3591822a2ef33c8,0x1cdedbf9d9d77,0x1cdedc600ed9b,0x1ce057a8c4f7e,0x2c2b87a96ff2,0x3591822a2f685c8,0x359182e706e464f,0x359442a6f0ce4a6,0x51f4c4c416ea60,0x3591822970851d4,0x35918247547e72e,0x3591903cfbedef3,0x107e97499e589b,0x1cdedb93a4f30,0x1ce056dc5b113,0x2c2b7ae2d187,0x3672c9c34ff3,0x2c3755298596,0x583353c823ed,0x34eba6c780e2,0x2c3755298771,0x583353c825c8,0x2c37552a2172,0x2c2b6e3e9c39,0x2c3748844d2b,0x58334722eb82,0x2c1f93f8ed24,0x581b92978b7b,0x6e1991e6dc81,0x3672c9c34ffd,0x2c37554bf310,0x583353ea9167,0x34eba6c780ec,0x2c37554bf4eb,0x583353ea9342,0x583353eb8dbf,0x2c37554c8eec,0x17ce29db0c,0x17d486487f,0x2f8911aa62,0x2ce925aeee0f,0x51f4c4c4395558,0x2c2b7b053c7f,0x51f4c4c4395559,0x2c37554aed71,0x51f4c4c439555a,0x583353e98bc8,0x2c2d009ab606,0x2ce925aefce2,0x7a56590bc738d,0x2c2b87cbdcc5,0x17ce3e8c6a,0x2c2b87cbdcc6,0x17d4a1dc8e,0x2c2b87cbdcc7,0x2f892d3e71,0x2d0cb48000e2,0x51f4c4c4395734,0x2c37554aef4c,0x51f4c4c4395735,0x583353e98da3,0x2c2d5a02353f,0x2d0cb4792d04,0x645859bc09e2c,0x2c2b7b053e5b,0x17c7db3e23,0x2c2b7b053e5c,0x2f7c66a006,0x2c2b87b05b5a,0x2c2b87b05b5f,0x2c2b87b05b83,0x583353e98f7e,0x2c37554af13c,0x2c37554af141,0x2c37554af165,0x2c37554af128,0x3b56ac52d2,0x2f517bd6df03,0x583552d71537,0x5c99607153fc,0x62f9f57600108,0x51f4c4c51913ab,0x2c37562aabc3,0x51f4c4c51913ac,0x583354c94a1a,0x33fe9955ae0e,0x2c2b7ae34d31,0x2c375528fe23,0x51f4c4c417660c,0x583353c79c7a,0x2c2b87b15b51,0x2c2b87c86224,0x5204ed61e69a1b,0x51ff0c1953d28c,0x571c4c9aad75f3,0xa8b8de0afd3f86,0x51f4c4c417a6fb,0x2c2b7ae38e22,0x2c2b87b0c32b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelNA s15_T 7 s15_d_7_6 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3754 [0x89890a89f65c3bb9890a8b75c89a75c4,0xb000ca4a00ca2b5e09a0e89775c8899a,0x85e4f75c4a00e75c79d75ccbbb0002a2,0x4085c89d75cb96b4440a8444b99a44b9,0xb36611661166f92c2c33362e3185c9a4,0x98b661e43e06e1b1166085c6ae75c1b4,0xd11999b11993c2c5e5285c60d6644001,0x2c285c9b11185c8af75c6b2b51119910,0x34636652927d3329485c32385c3f0ddc,0x85c3685c655529e3f52e355f0d585c1e,0x9685c058985c2ba485ceb327d3830587,0xc77922b0537d690a890a893bb9b85c77,0xd888c85c20ba7cb5e932e229082b2785,0x93bb929b98b11d29d85cb9fc2c2cb2f0,0xb9b92c99ab94afb93bb99ab93bb945ab,0x5c1170d2c1e63733295c73195cb9095c,0x1991d2c992b99ab1e517095c762117e8,0x3063669b1195c99bb21bb1491af85c11,0x495c3f0d61e82d3f52e3555f0d395c1e,0x5c33662e5f0d595c55e3551e63335f0d,0x353f0d0ba395c13d3f3055895cf0d869,0x8c95c89b95c899a89f0d89e65c18995c,0x85c9ae95c0e8930a9a1e89f65c0e890a,0xb02b08b70a5c9fd79f95c779695c0589,0xa7979e95c7934a74a79795c79495c0e2,0x665e04a5c2881a5c02ba227857320004,0x7a5c60d006685a5c2000660002b00d00,0x64c0a9ab92a5cf0d3bb989882f0d7306,0xe890a9ab9f0dba5c3bb989881b5a5c2,0x6a5c892f0db9db0a3bb9364c3bb93bb9,0xc3e6333295c2e3ea5c9ada5cb9ca5c89,0x2b3e06e211fa5c72b8a5c66831e173a5,0x5e50b5c4afa5c72b9a5c00227792a4a7,0x1b7a5cbb25111994a5c11999b119910d,0x9eb095b29385ceb327d3340b5c9b112b,0x5c51b5c2b3ba585c13e3f344a794a797,0x75c0e794a82b5c795b792a79685c0907,0xd20dafd89bb4a4b5c0e7934a4a1e791,0x8939a890a89895c89885c3b898484892,0xfb1e4664442b00d44665e49a89894b5c,0x9eb8859b092b3467b5c60d446685b5c,0x795b799b5c091b5b5c09092a0e09f93c,0xaaaa2a7909aa79ca795b0e79094a0e5b,0xa2e3bb5c4aaa09ab5c796b5c799b0909,0x3a3a0b8b5c66db313a1113a3a3e63333,0xdbb51111a1a111a1a118a10d584e511,0xd11851112d2c7140d1a1a110b0b7b5c1,0xc793cb5c798b78b77911db5ca9cb5c40,0x30a0e890afb5c89db5c8949e97779eb5,0xc5ca95b6b1bb1316b160a8989eb5c89,0x5ca92c5c0b3b6b136b113d2c6b16bb18,0x5cd932c5c4a4a79abd94a0c5c49bb13c,0x5c9a899ac9c99a3c5c9a4949d9d94a4c,0xda2b0797ada85c5c0c9c99a4c5cc931c,0x9ca0e797a797a0da88c5c797c5c05b5c,0x5c4bc5c7979ac5c86d979a15c796b5c7,0x488fc5c89ec5c40cf84895a5c5a398cc,0xc1b8c989954c896a5c3bb90e895a895a,0xd2e3910d3910d3939da392d5c8989ac5,0xc5610d7b5c10d8a10d10d7a5c10d9910,0x1b2053d5c1b242534b31910d10d5bbc5,0x90b85950f4b537d092a79985c69275c,0x5c5c2555b839b09a54cdb0e6b31a3c2b,0x5fb77926077926d5c725d5c34d5c0969,0xc2a77932a85c2823cda67d5c6375c7cd,0x5c38ad5c6af6c5c499d5cc15c8d5c1b5,0x97a32b54c053cb98bb99aad5c3b898cd,0x7779f974d5c3fd5c32a795bd5ced5c26,0xe5c699b5c7b994a995b5d5c57498b5c,0x792e5c2b9b0fb71e5c1b2094a2b02b0,0xa6af09475c4a3e5c794a799b79d15c9b,0xa5b2792b9b07a694a699b792b099b794,0x9575c0e795e5c694e5c097c5c5b27af4,0x96e5c794a4a793e5c4a792b5c795b0e7,0x94a2b095b792a799b0e795b794a3797,0x5c798e5c098c5c79697e5c8b2a799b79,0x73e5c20b0e5c4a5b2b069ae5c4a3699e,0x9ee5ce15cde5c3b5cda8be5c79675c2a,0x777af4a77da1f5cfd5c8fe5c9c5c37dd,0x37d5b274a2f5cda57e94c4ada0b74a69,0xcdbf0954feb092a83f5c09fb7792db05,0xb9d0d1b5b0b6e5c8bb988885f5c09f15,0x88af5cac5c0b794beb5c03f5bd4b775c,0xa0f5c70e79098df5c2b07a7a795b2279,0xff5c79794a79af5c793794a794a0e794,0xd7979e75c0e8b79e5c794e5c78b77979,0x8b2a0b72a79bf5c79379025cab5c7970,0xabd9f75c4a99d95bae5c4a5e5c997d97,0x34b3192a4acf5cbc5c5792abb5c5b50d,0xb9a8920d89995c875c29eb38320290eb,0xb9a89320d8926920d6d2c85920d8949a,0x92974106c3006c20d3f5ccc5cbb5db3a,0xd297206ca95c7d2cb0d6975c20d49e98,0x306c20d4f5cdc5c49e920d20d8932920,0x606c39a891306c29506c09fb329406c3,0x8a1b106c5fb5125c3a898a5c5b1006c3,0xbb94906c2bb0d84848706c0a5b9aaa5c,0xc8920d20db95ca75c0aa06c890a3bb98,0xdeb3bb94b45a0a20d4cf89906c20d706,0x75c0e896b506cc06c5f5cec5c20d2920,0xc890a9a89a06c0a89c95c89b85c0e89b,0xa3c890a89e06c0e8960f899a889896f5,0xccbfc5c890adb0a894cf890a9a8f06c2,0xafb5cba5c40a4cf316c9a38116c897f5,0xb0d89c75c416c0a20da06c2920d806c0,0x16c8f5c0d5c20dc9616cc54c516cd95c,0xe0ab0dc90a416c0a20d2b29816c606c7,0x45a5a898929eb890e0a9f5c1d5c49c91,0x8899a890a0e890a716c9a1e89916c3b8,0x116c89c06c2e89a16c89899a89af5c89,0xc898890aca5c89095c8989085c0e890a,0xac93b316c9ad06c5b9ac92edb0a89bf5,0x5c2d5c5890aea5c9a195c9ac9185c9a8,0x3b85853309ab66288835b0b8590a9acf,0x6b3355335533668553309ab665309ab6,0xd2c66bb5db320b81b5533916c6b669fd,0x55338b16c66536bdf5c620d5533923c8,0x533ef5ced5c66afd216c335533553366,0x295c37b23c63649bb13e16cb9fd16c65,0xe93f16cb9f613a16cfd5c637d225c311,0x35bff5c620d1325c3a33a13ad2c63649,0x26c4939394a3c608a3c04c9f599bc91,0x69026c3ba97732829b096b0b85939888,0x6c490c5c727209db0696b696b69a9709,0x95a3cc909aaf4b4090929426c7096912,0x1317a97611318526c0909226c491c5cc,0xb8511aa9390b49cb5bb1526c77326cbb,0xc9f591949cd2ca90b49710b426ca90bb,0x9888726c49394b39fb4c641c4c4dd2c0,0x97d9aa72b07ab26c5b2f3f269a0d5b23,0xb5293b8b20b8598883b726c494bcb5cd,0x949c9a0da9a92b2b826c3b1ea90e2c3b,0x2b926c494bdb5cc929a0d29b94b4849e,0xa92ba26cbb1311e2c70bbb611131881b,0xc0bbb8512e2c1ba9390b0ecb5bb1136c,0x79d9726c7a0d900126c3901236ca9f26,0x9226c5a4c944926c394d9d98336c76d9,0xf9326c66fa66fac9c90b336cc98c92bc,0xbfbb9098bb919a9fafa8436c36faa26c,0xb9b07a697a69abb26cd90636cd9426c3,0x8bb96cf0909d26c70969d97093b49bb2,0xe26c78b3e7884b336c6b74beb5cb9d0d,0xd9f26c0e5bfb79d9d98b72a3b436c377,0xb497d978b777fb7075b2d92aa36cd957,0xc9236c3ba93a136c13b197b5d97b36c3,0xc929e36cfb5c29c94b48c36c29c9a929,0xdb0a899ac9c90a6cfc949c90ac94b45a,0xc9c9890a0a2b5cf3c90a526c9b890a3a,0x36c29c90aa36cc95c9c9626c0ec91a2b,0x90ab36cc949c9c90a2bc99a8b94b45a0,0x636f36ce964019cb56fb442ab08599bc,0xbab549046c8bb62b598bb61a93abb6bb,0x9046c8a992b7b5988a9939f36c11a992,0x146ce964019cb55e968b5b420008b591,0x9246c8bb63a59f9bb64b1a97bb6bb636,0x9391a598a99992b99146c199992bab54,0x988bb6159db6fba97db6db636246c8a9,0x9d0db9d0dd0db9d0d0eb98bb9b9caeb0,0xab7979ab79f9ab798b70e8b78346c40b,0x5b995b9999d95b991ed90b346c60ab79,0x896a9b89893a1e898446c390995b99d9,0x8ac9c91a1ec91b346c649b899b89899b,0xfafa6b10b446c3948ac98ac9c98ac98a,0x396b9dfa78dfafa246cfa046c7bfa17b,0x46c640193900d64440ab05919198546c,0x3939946c8bb62b59cb66faf98bb66687,0x19946c8a992b7b5988a3939846c88a99,0x6c6401939b46c00da46c645b41e05919,0x939e46c8bb62b59bb666fa0ebb6668c4,0x9e46c8a992b7b598a990e39d46c0e993,0xebb66610d8a992b7b590e3b8a0e99393,0x77909aa5b2b3e05e2fa8bb62b7b66fa0,0x1e173a3e65e3056cd9f46c7aa9b002b2,0xb51e11a1a3eeb5e5113a3af46c7663b3,0x2b002b059bb0bb0111a1a056c9939bb1,0xc68456c0239356c00d256c6c5c4156c0,0x895a4b9ca5e2c4b9e9f480ca756c0656,0x8856c9b0b9b04cb9353cb9b98b9456c,0xf98bb6ab79b56c6f9ab79556c60a56c6,0xd900d02b856c70f9c04cf9f9f79f9fa,0x9656c88a992b9999d9cb39d9d04c2b99,0xe0d56c001b956c99099453c99ae2c5b9,0x56c08f56ccaca20d9e56cca79925cca2,0x6c20d988366c9c5cca266c1e0166c00d,0xa66c20d979d9966c1e0166ccba56c866,0xa4ccab9cab98cac66c797a0d9f0d9d98,0x76ccacab9f66cb988cf4b4cab25cca3,0x5cd0db9d0db9a66cb9666c0eb9176cca,0x9676c7a02b0888acfaab9480ca336cac,0xacf76436c794d4c0e79766c7979776c7,0xf9f56cab79ab79a76c79976c0e79f94b,0xff46c86eb079b65cc25c79ab79f9b66c,0xd0e5b99d76c79cad97a0804c086b4b8c,0x76c0ed9e76cd95bccf1b39d9bc5cd9bf,0xc5b995b99866c99066c995b99086cd9f,0x6b42b1b5b9cf056c1b2b990d95d4c4a4,0xc66c293900ddc5c48444b0186cbe2c59,0x86c66a9b89286c64486c64386c6286c4,0xf3a46a1cf6ace2c896afa8f9cb68b895,0x88ac9cb39c9235c3bdb4c900d4686c8c,0xcf1a48aebf8ade2cc98a386c10d88a2b,0x1e48886cb9b9290c9786cb982e4686c9,0x86c076cfb4c9c86c0d5cb9b86c44a86c,0xcfb4c9891d5cc9f86c1e4a86c8b486cd,0x6c8989296c89196c5a484c9c9096c176,0x6c0e896a396cacf1b65cf89baf0e89d8,0x9b896a096c6a886c9b899b89596c8949,0x8696cbcf856c3a1b6ab489f64c014c89,0x2d5cc9114c0ec98a74f3bb9c95a464f4,0xb96cc9a96c0ec9fcfc9696cccfc939c9,0x9caf753cc98ac98ae86c8a986c8ac98a,0xfd597b6192b396cdcf956c1ac93bdb4c,0x6c30660dbb6e23c63939c96c00d09b47,0xfe2c63900d4fb07fd5919d96c6196ca5,0x400d000d5919e96c6cb676c34660dcb6,0x93bfa10d3960d6296c776c339fa2e6fa,0xd4c10ddaf7bfa10d10de96c99d96c2b9,0xa6cfaf96c4bf6a0f2c1e6396cecf166,0x66cb496cb56c36556c60d033c61a6c66,0x36286c60d1f2c63a6c66fa335cf90f2c,0x660b1a6c66a335cf94bf664a6cab976c,0xd6afaf9fa6bb6fa60d596ca76c3660d,0xa7bfa696cb76c139fa435cfa5bf0efa6,0x10d4a6c10d2a6cfa10d6a6cfa5a6c0ef,0xc1bb3910d6fa233c2f2cfae46cfa946c,0xd460d60d060d60d591939fb8bc76cc56,0xd997a6c3e39660d74fd76c5610d3910,0x10d998a6c3f2c1e399ba96c99ab50991,0xd60d9960d60d2e396a6c8a8af76c548a,0x9f9e930b19860d60db96c086c53b8a60,0xa6c8bb61b195b1a93acb68b7799a6c3e,0xb1988a9b11a8a395b99d9549cb51949a,0xe93d5c9b0909cb1e282b2aa6c8a992b6,0x99b4b47b2b092b09ba6ce9e91b20cb55,0x771777bb63e980df8bb9cb2b98bb93b8,0xba6c11a9999eb549cb5820b0df7f9727,0xb0069390db029045981df99991a20e99,0x697db000cb2cb208fa6c097a0db0db0d,0x5b225b20e5b281b6c09db029735c09bb,0xb6c292b6c990b6c991b6c7fa6c75b20e,0x2897bc93bb9845a5b6c894b6c29eb893,0xb02b9b069390db0db01b590a3bb98989,0x6b6c7097a6d5c0db0d]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := decSt W_tab 475 [0x2c2b87fc065b,0x55d25ed78f9b2c,0x435cd673fd19a,0x33075e1b6e4fe02,0x535498eb93a38a,0x2ce925aeee47,0x2c2b89431a13,0x5356ae437753ea,0x1ba1cd3278a58,0x244e0f55afc,0x2ce925a807a3,0x2ce92c0b57c7,0x535498eb93a350,0x1b8077b43d9be,0x35035b52e2c4,0x51f4c4c4176b9b,0x2c2b7ae352c2,0x2c37552903b4,0x2c2b87dd0a3a,0x5201450664ffbc,0xe2fe37f5b0709d8,0xe300f7b59a5a82f,0x2c2b8a41ddcd,0x7a56590b57e4e,0x2c2b87b048c2,0xba2fee80b108606,0x520aab02256d7a,0xa3a73c7275370d,0x2c2d59fb4946,0x539692dcb4171e,0xba2fee7fe430c56,0x51f4ad02d61e4f,0x2c1f93e7b667,0x51f4ad02d61e50,0x581b928654be,0x2c2b87a96f61,0x9b9537f6931cc9a,0xa3a73c727538e8,0x2c3748731a39,0x2c3a607cb0a5,0x6a029402d57ee7,0x9b9538b36aa03dc,0x520aab02256f56,0x6e1991d5a5c4,0x2c2b87a96fab,0x51f4c4c416e849,0x51f4c4c416e815,0xa3a73c7381be50,0xa3a73c72753b19,0xa3a73c72753b21,0x58334711bab4,0x583552d0293e,0xa3a73c72753b2c,0xabd095f2246192,0xa3a73c72753af8,0xb7a5ca71eff76d6,0x51f4c4c416e7e0,0x17d0da6894,0x389402491790,0x1cc778e6f27451,0x51f4c4b7627341,0x2c2b6e2e5a68,0x2c3748740b5a,0x58334712a9b1,0x2ce925af7578,0x2c2b8b51d493,0x2c2b8c2ab97a,0x2c2b8b5545ec,0x2c2d4d34a900,0x51f4c69668c1da,0x2c39277a59f2,0x51f4c69668c1db,0x58352618f849,0x33fe9955aa5d,0x284a6c8a75e4d3,0x2c2b6e2de3a8,0x2c374873949a,0x51f4c4b761fc83,0x5833471232f1,0x2ce9267a113e,0x17ce2aeda8,0x2c343d1b6b1e,0x2c3111d6a9c1,0x51f7801eed4fb0,0x2ef2affee7c8,0x51f7801eed4fb1,0x5aeeae9d861f,0x17d1299793,0x1cf374e59112a7,0x2ce925aeeabb,0x51f4c4b7623d72,0x2c2b6e2e2499,0x2c374873d58b,0x5833471273e2,0x7a565f6edf93d,0x535498eb8d3b11,0x2ce925af64ca,0x17ce2a5582,0x2c2b89431662,0x5356ae43775039,0x1ba1cd32786a7,0x2e40df93f5a1,0x244e0f5574b,0x2ce925a12e38,0x2ce92c047e5c,0x535498eb8cc9e5,0x1b8077b3d0053,0x35035b52df13,0x7a56590bc6146,0x51f4c4b7620212,0x2c2b6e2de939,0x2c3748739a2b,0x583347123882,0x2c2b8a41da1c,0x2c324475b051,0x7a56590aea4e3,0x7a5659711f507,0x7a57d4b9d56ea,0x2c2b7ae2cf05,0x2c3755287ff7,0x583353c71e4e,0x2d0cb47ffd27,0x645859bc76e4f,0x51f4c4b7618031,0x2c3748731849,0x51f4c4b7618032,0x58334711b6a0,0x2c2b6e5a2701,0x2c2d0d5387a2,0x2d0cb472410b,0x645859bb9b233,0x2c2b6e2d6758,0x17bb036720,0x2c2b6e2d6759,0x2f6f8ec903,0x2c2b87a96f66,0x2c2b87a96f8a,0x53d9da40fb84b,0x58334711b87b,0x2c3748731a72,0x2c374ab8ea2f,0x2c3748731a78,0x2c3b268364e2,0x2c3748731a3e,0x392243e2f6e4,0x2c3748731a62,0x53d9daa654c53,0x2c2b87a96f4c,0x2c3748731a25,0x3b49d47bcf,0x2c2b87a96fb6,0x2c2b87a96f82,0x2f517bd6db48,0x58334711bb12,0x5833481e3de3,0x58334711baac,0x58368bd27ff1,0x58334711babf,0x5c99606a6803,0x58334711ba8b,0x62f9f5759150f,0x2c2b87a96f4d,0x51f4c4c4f6a631,0x2c3756083e49,0x51f4c4c4f6a632,0x583354a6dca0,0x2c393447d3a3,0x51f4c6a3363b8c,0x583532e671fa,0x539692e98191dd,0x2c2b87b10d5e,0x539bda162df260,0x2d0cbadc6a9a,0x539692e98190d1,0x1fa017931c73f,0x2c2b87b155bb,0x51f4c7cf71f1f7,0x51f4ad02d9919d,0x2c2b7ae2d0fb,0x51f4c4c416e9f8,0x9b9537f6931cc9b,0xa3a73c7278aa41,0x520aab0228e102,0x520aab0228e0c3,0x521051141129dd,0x2c1f93eb29b5,0x520aab0228e0ec,0x9b9538b36aa05b7,0x520aab0228e0af,0x6e1991d9171d,0x51f4c6c326cc39,0x2c2b7ae2d14b,0x51f4c4c416e9f0,0x57cc30c7afb80a,0xa3a73c7278ac72,0xa3a73c7278ac7a,0xa3aaf0b4f1ebe6,0x581b9289ca36,0xa3a73c7278ac51,0xb7a5ca71eff78b1,0x2d0cb479930b,0x2c2b7ae46cca,0x2c2b7f6afbe7,0x2c2b7de5f39e,0x51f4aea1fc4075,0x2c21330dd88d,0x51f4aea1fc4076,0x581d31ac76e4,0x2c372214d849,0x2c32247e3cf1,0x51f82601f65e73,0x2f989307f68b,0x51f82601f65e74,0x5b9491a694e2,0x645861522f340,0x539692dcb60df3,0x539692de20fcb1,0x2c2b7c4fb498,0x61ae2ba5191a1b,0x539bda16270bfe,0x3172b455c3e5,0x1e9ae396d264b136,0x539692dcb418fa,0x2d0cae0ef2c4,0x539692dcb41914,0x539692dcb418fb,0x1fa016c644f69,0xba2fee800363678,0x2c2b7cd5f927,0x2c33dd42d660,0x64585955663ec,0x6459d49e1c5cf,0x51f4ad02d99198,0x2c2b7ae2d0f6,0x2c2e863dd91e,0x2c2b7ae2d11f,0x53d9da408d59a,0x581b9289c7f2,0x2c1f9584d81f,0x2c1f93eb29ef]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelNA s15_T 7 s15_d_7_7 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 3384 [0x4b55b22a709db028b72b09db005b25b2,0x76972b09697694b56972b0969775b269,0xfb79b6c071b27b996b6c9987b6c7db0b,0x69cb6c398ab6c697d5c2bfb7ab602b09,0xe9cb829b092b09db385988ddb6c6e909,0x699d5c37d72ab6c8eb6c0e09156c8d5c,0x9d5c2b0969697692b0969bb6c699b6c7,0x4b55e95b0909d769690c6ce90969256c,0xc6c097af69356cda1e5e97b555e92b09,0x74c1e4b4bb095a03d099b0b552c6ce91,0x4c6c093c6c09456c2091c6c9a09ad5c1,0x6ca9e9e9eb6c7e937e96e967e92e92e9,0xd5c3beb549e9695c6c33c6c7556c212c,0x9939db6c39c1d5497c6c496c6c5bcb5c,0x184c6ca53c656c21afb6c2a1992a333c,0xb99c6cbb51e98c6c2032e52b8b1e280b,0xc0eb929ab9098c6c2b8b945aac6c2929,0xb2a9bc6c74b12773a717bb6731b9abc6,0x7695b24acc6c09db0272b09db1e0db2d,0xb2ab1369bb58594a22cc6c77fb75b269,0x7bc923b891e090a4bb0929bb10e090bd,0xc09092b092bcb56b32695b0b887bc9db,0x70ddc6c7269db28dc6c0969756c29835,0x3c1a1df9950dec6ceb70d003c3a0df7,0x8bb9cb2b98bb98bb9099b4b4092950d1,0x98bb9b9098bb9b9098bb9aa9f2c8fc6c,0xd1af3a81d6c897beafb53c3c6c3bb90,0xc709abf714c98d02d0abc6c9b89fc6c7,0xd6c9ac9bbf6bfc99ab9097bc93d6c856,0x3ce5da1d4c6c4b8ac90d6c50d2af1a84,0xb22b09db000e6b33d6c956c8b09fafc5,0x7d6c709a56c32fd5c130e696d6cbb695,0xf977730bf2a5c6c1997d6c1bb2697327,0x36971440c9a6c7379d6c2a7770d78d6c,0x93272a78bd6c7779e977e97b1d6cb56c,0xa97ab6b17ed6c73777dd6c372a2d6c77,0xbaa6c6b2aad6c13bffd6cab6b12a7bf1,0x4b53d6cc56c997433c203cf5d12dc0d2,0x95b2d92a09d9825695b26972b09db069,0xb99d91e6c49d90e6c9999d982695b226,0x569d92a5d90bd93b0ed94a599cb5e4f2,0x7b993e6c993b49d92e6c99492a4d6cd9,0x3c5991a99d94e6c498b5d6c99ab8299,0xa2a516c6c2e6c0b99d96e6c0b995e6c3,0x9aa5b2b3e07a05e2d9fbcb824b82992,0xa707022208e6cd97e6c7aa9b002b2779,0xc000222ae6c779e6c059779795b2b007,0x8b80de6c2d9d92ace6c0597797909be6,0x909ce6cb99e6cb9b9fe6cb9ee6c09d0d,0x72a77e6c70d2e780f6cb95ab92b9d0db,0xae6cd98e6c3b2ed90b0f6c8672ab798b,0xb07adb02b00db081f6c1b39d920e5b99,0x5b2b02000204f6c693f6c9b00690e5c9,0x92b0202b07a2b02085f6c099b00b094a,0x200022a797f6c2b07b7909d979aa5b7,0xc8bb91e094a88f6c4a0194afb779094a,0x7793f6c0728af6c8bb942098f6c097f6,0xbaf6c0e6b2f99f6cf95f6cab8b78b7f9,0xb2997b990b4f6c995b9999d9d94a0d90,0xf6c4a091e5c0e9b002221b208bf6c0eb,0xa9b025b790e9b00222ef6cfb79b0209d,0x91b2098bb98bb98bb92b092b0909d92,0xbff6cf977270d7f92a7f97778ff6cb9,0xebb2ab9999ef6c9999d9abd95b8b1b2,0x4fd699b7969c35c2b0909db0db08007c,0xdb0db0307c69207c2b09d56c692e5c69,0xa7aab0d97909aa5b792e7a097adb0db0,0x7a79694fd795b2507cd9407c79aa097,0x695b22a7979aa792979d98b71b27922b,0x7724a607c4aaae56c294a7791b2aa07a,0xc70d79f970d78b77707c78b779207c69,0x807c70d70df56c3a22a607ce35cf9407,0x99307cab99abd93bd94af35cbb69fb09,0x7c50d50d066c1a21b2aab99507c3b5b,0xa9b00cb277909aa5b2b3e022907c3e28,0x27797909c07c0002222ab07c2aa07c7a,0xa37e07c02772a907c1b20d9d92ad07c0,0x9d07c0eb9117cb9017c098bb9f07c22,0x7c70d778b76976978217cb93bb92e07c,0xb07cab0e99d9abd92a217c793722a7a0,0x94a699b79dbdb0692a317c9b1bb27b99,0x6969417c0090e692a12a09166c9fd696,0x709717c69698517c69be5c2b09096970,0xa7a77a7a097adb0db0db07adb0817c69,0x7917c097a7aab07ce5c7909145c5b797,0x4a22b07a09694fd095b209b17cd9a17c,0xf517c69698c17c0909266c09de5c0909,0xe5c2b0969617c69417c6971e69ee5c6a,0x7a4a6979fd4a5b269e17c709366c69e,0x4a4a8f17c466c574a279094a094ada4a,0xcda4a7951c0929d7e5c6976972b09697,0x227c7127c09566cda56974a094a091b4,0x9fe5c09917c09d0d09e07c2e09327c4a,0xc72772527c09427c666c1b2090bf17c0,0xce9270b027c77c17c7a17c7792adb3f6,0xbd94a1f5cd9db69d972627c7427c766,0x91b817cd97b99db4f6c4a8827cd9727c,0x2a2227d6c8527c866c24f250dd17c9,0x22ac27c77b27c0277af4a74a709a27c,0xb27c0eb9f27c098bb9e27c25d92ad27c,0x2a770d7f91e78037c0eb922f5cd27c09,0x9ab9999d9337c69bb694a0b037cf9772,0xb2aa5b2b07a695b28137cab5bb2c27c9,0x7a779699fd795b28437c0909966cab1,0x92a7979637c793d927979aa795b792b,0xa098737ca66c1b209637c09d0dd27c1e,0x22a2a737cb66c122a437cab792a78b72,0x2a837c3bdb2d90bd9537cd9d92a2d9d9,0x92b98bb98bb9098bb93b84bb0e0929d9,0x7cc6c71b6c779173a7bb6773e98937cb,0x99d924f11a99992b99d95490b937c6b2,0x79fb707aaa5b278a37cbb2997b992b6c,0xaa07a5b2c37c77aac66c2974a4f5caa7,0x37c7909d9d92aaa4b297790bd9aa09d9,0xbab790af770de37c8b770d4b4c77909d,0x7c8cf3a0970d445c70d39d70dff6c2ae,0xd147cabd950d545cd94a09047c4a09f3,0xc50d43d50d007cc37c7b99d98f2c9950,0xd0909247cb90909f37c9cf1a0950d5b4,0x98547cf66c09092b09447c09347c09d0,0xb9290b9947cb9847c8bb9b9747cb98bb,0x5cb9d0d8bb9c47caa093b247c8a47cb9,0xc47cf47cd37ce47c076c2976cfd47c8f,0x176c29d96cf057c9f5cb9d0d8bb9aa09,0x70d8357cb9d0d8bb93b4c09047c8157c,0x7cacfab77cfbf5cfb22f427c217ce47c,0x70da47c70d547c70d888888657c70d55,0xc70daad57c3fd0fd5b037c8b0f6c157c,0xd8bb9245c098e57cbcf346c3a937cf46,0xcf5c13f92f5b137c257c50d8067cb9d0,0xc50d888888267c50de57cccfc9d9a36c,0xf527c317c8b1f6cf47c50db47c50d647,0x7cdcf446c1aa37c056c50daa967cfb32,0x76c37ff5c2a77c9d7d97fb7075b28b55,0x76c37772a2a777fb7075b2a67c7d37c6,0x8b77909b67c645c07a795b274a7357c7,0xc99d97b992a2aabd979d979457c79379,0x97557cecf17fbf2afed2a627c2a2aa67,0xc67c757cf9e9272a707cf9772a770d7f,0xa7770d7772a857c8b739b8b78b78b1e7,0xc8b778b7e67c957c793772a78b7d67c2,0xd72a7f97772aa57c797930792a79f67,0xe8b770d7077ce37c976c3772a3dd777,0x3772a1e72a7f97772a7970d7935b792a,0x37979177c745c1e8b772a72ab57ca76c,0x78b78b78b778b7fb7075b2792ac57c79,0x37c2a2a0bcbab79514c78b72ad57c793,0x77c0e2ae57cb76c1d92a845c2aa2f2a2,0xc2a077c2ae67c2ac67c477c2a377c2a2,0x1b37c056c2af46c2a86d49d5b3b8b2f6,0xd92a09d972b07a5b22dff37cc76c546c,0x7c7795b2b07a5b2d92a047cd95d90bd9,0x7bbb5b27d979067c7930e79945c7933,0x7c3b1ed94a77167cd76c58b777092a2a,0xa367c3bdb2d90b5b99d9677c0bd9d957,0x6c4a5698b2a4a877c99777cd94a99d92,0x92ad9d0ed90bd93bd9977cd9cb467ce7,0xd9d950995b995b991ed92a567cd957bd,0x95d9d90bd93bd90b0ed9a77cd9bb667c,0x76c5098b7b99d94a9950d3bd92a147cd,0x79d90b1ed93b0ed9b77cd9477c5b50df,0xb2a7b99d9d94a99727c0bd92a767cd95,0x5b9977909d907a5b28b2a867c086c578,0x3ae93c77c19cb2a967cd95d9abd9ab0e,0xabb6f94b4b1db6ab7f93a89f9d77c37b,0x9b139c999991ac9ab549cb51949e77c3,0xb1a93a1e7673e9e77c1a992b99291a99,0x991a99992bab549cb8249f77c3a77f9a,0x5cb2db30985b4297f77c1a0e9989b11a,0xe920d29087c7096969186c206ce969cb,0x86cab1a93ae93e977e963ae929e929e9,0x49287c1bcb5406c1a549e90a3df33a72,0x7c386c29eb11a3b99087c403c99391a5,0xb1bb169cb213bb5ab190b80b13df1ac3,0xb45a89333bb29387c229bb10969690bb,0x486c329606c133a3ac77cc99a293ab94,0x7cc45c329490ae9299a129487c3ad37c,0xc3a89687c6c0d0a3df11a487c11a2958,0x33a440c440c987c3a503c6a887ce9787,0x87c37b0a2cfb87c503c9b8989889a87c,0xa2cf1e9d87ce37c586c33a3a13ad77cc,0xcf1a97b6b6b189e87ce45c33a1c87c33,0x7cc0de77cab0ad87c1c0dc0d6b6b10a3,0x7c229f37c686cbb3ac0d603cc0d53df7,0x529fb51a2b29c90a3bb94b45a1a529f8,0xfb529e9055c8eb89097c29c90a047cc9,0xc51a1ac9297c494df391ac9197c8290a,0x5c9c90ac95c90ac9497c0ec91a51a397,0xa0afb51287cc951ac9597c490a147cc9,0xc747c44806c897c45a42f4848697c441,0x98bb90929fb44797c4429a97cc77c997,0x44fb4845a84298b97c4b4090b8bb944c,0x4fb1e4290a89847c845b3bb9c93bb94b,0x99ae97c947c9a419c36cb9d97c3bb94b,0x7c6a3a893a890a7c3a9b89997c4f97c2,0x99a4c91a7ca47c6a6abb3b6ae97c6ab9,0xa1a0b8a4b8ac97c8aa97c1ac91a8ac9c,0x922bc909099b4b40e09291a7cb47c8a8,0xc22a7c09099b4b40e099b090a89093b8,0xa3a894a7cfb3c8989099a3a7c0909786,0x95a7c0dffc6c886c7290a3a7c9b896a3,0x6c1a292bf4b8ac98a1a5b9ac9c99ab90,0x7c0a89416c0a0a6a7c45a7c1df0d6c98,0x7c42f0aeb10ac47ca86cafd0a4cf9a7a,0xc9099b4b40e0929897c9a7cfb48a7c69,0xc4cf9a7cea8aa7c0909b86c69516c1bf,0xd45a9a20dafd9a20d2920dca7c20d7a7,0xada7cd47cc86c5e36ceb89774cb9cbb0,0x97cea7c293a89eb89eb89ca7c616c9a9,0xcd86ce9290ada7cfb3caa7c9b890a3a9,0x99a816c0a9ac90b7c29eb89fa7c3ae47,0x292bfba7c8ac90e1aa97c9ac91b7c1ac,0x96a7c090929c94487cfa7cf47ce86c1a,0x9f86c49c91c3c9b092b7c094b44b4090,0xbb93b845a8920dafd8920d2983b7c090,0x3a3a890a0a7b0a8989057c893c9eb893,0x90ec9290a0a157c096c1290a3b7c9b89,0x7cc90a257cc9829c90ac94b7cc9c92b2,0x97b7cc9098bb94b440e09eb89890a85b,0x98b7c3c3c09196c309a16cdb0909c8d0,0x290a893bb9892899a3b0e845a89eb892,0x296c39a9a890a0aea7cc99ab94b45a2b,0x7c8982e897bc945a898929c9db0a357c,0xa0a8b7c8ac90a1a0a0a9ac92bc98945,0xa3a89557c396c18934f0a171c0afa7c,0x7c890a657c8989889890a8989b7c0e89,0x5a890aeb7c8989db7c0a8989cb7c89bb,0xfb7c957c893]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := decSt W_tab 475 [0x2c2371f804db,0x2c1f93eb29b0,0x31c5a5d372ca,0x2c1f93eb29d9,0x53d9d9d9eade8,0x2c2b7ae2d0e1,0x2c1f93eb299c,0x23954c8b46,0x2c2b7ae2d140,0x2c2d79f2b360,0x2c2b7ae2d117,0x2f517bcff897,0x581b93403d84,0x581b9289ca23,0x581ed7471fea,0x581b9289ca2b,0x5bcfd5030997,0x581b9289ca02,0x62f9f4a9276a4,0x2c2b7ae2d0e2,0x2c2b87b0bf77,0x2cade8aee312,0x51f4c4c4f334ed,0x2c2b87b0bf8c,0x17ce29defd,0x67199554ddc0f,0x3790c095376,0x583353c748fb,0x2c2b87b12ce9,0x17ce23dc8e,0x51f4c4c72b434f,0x583353c75242,0x2c2b87b18243,0x2c2b89992bc4,0x2c3ca5d10681,0x78c1a5a9010,0x2c375528f70b,0x6e1991dd2452,0x2c37552af31d,0x2c37552a468e,0x520aac9ae8416d,0x2c375604da02,0x2c375604ccf0,0x17d486bf3f,0x6f5617d80aaf1c,0x671a522c61705,0x3791265bd38,0x2c3a60838a25,0x2c375528f6cc,0x6e1991dcaf6d,0x2c3756cfec73,0x17c9603b4a,0x520ab0b8eae801,0x2c37583cdb4d,0x2c3cb297a6c7,0x2c375528f6d1,0x6e1991dcb8b4,0x2c37599c04c3,0x2c37576e4a71,0x2c3ae045cccc,0x2c3756eb773b,0x2c3954386452,0x6e1cd69670f0,0x71cdd4525a9d,0x897731184d224,0x2c2b87b139e6,0x58398a66e9c4,0x583552d70307,0x583552d702de,0x58335586a439,0x5839972d8a0a,0x5833564ae10a,0x583bdc7b067b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelNA s15_T 7 s15_d_7_8 := levelStepA_fast (nl := 1982) (nx := s15_x_6) (decHints s15_P 1245 [0xaa57c898934890a890c7c9b893a8989,0x5c7c0a4c7cf14c3c7c6a2c7c891c7c7b,0xc1d6c496c3093c6c0aacd440c86c7c89,0x2d6c89889890a0e893a893a6c7c898c7,0xa0a897beb7c0a0af14c9b890a7b0a89,0x99c7c0a1e897b0a0a890ab57c596c3db,0xa89899a894b45a89eb890ac57c898898,0xb45c3a890a0ad57c8930a896b7c0e893,0xc90a024c0a1fd0ac0d0a0aac7c7b9b89,0xc0ddc7c0acc7c0abc7c0e0ae57c696c1,0xd22d5a7cc0d1a7cc0d0a8c7c0afb7c0a,0x909292df3d6ccfd646c181a0a7b0a13,0x945ab929c9db7bc950e090ac909db4b4,0x45aec7c299aac7c0eb929a8bb9b92b8b,0xb7cc989067c8980e2bc92bc9c93bb94b,0x167c74f5899ac99ab9090a45ac99a290,0x9a1d7c8a0d7cc99a1afc7c1ac99adb0a,0x3d7cc92d7cc9bc7c267cfcf1a55bdb0a,0x8a1ec90a567cc955ac90a80f0ec90ac9,0xec94d7cc9cc7c667cc9c9548ac98ac9,0x1a85d7cc90a4d6cc957bc90a5d7cc90a,0xd7cc9dc7c9a5d6ca96c5b9db4b8ac99a,0x7cc952bc90ac96d7cc9fc7c8d7c0ec97,0xc59adb0a4b8ac9c99a1a1b7c0ac90a76,0xec95b9a3bb94b45a1a29db0a867cb96,0x966e94e900b19e90a967cc95c99ac99a,0x76666b336980d5b7c79d7ce96e96e96e,0xb08b4ab67ad7c61e96b7c76211e95fd1,0xce90969cd7c0d16c7ab6fb7bd7c2b69d,0xc80d51d644001919e961e43e05e19dd7,0x96c3b113b1fb712b09698ad7c6939ed7,0xb2ebb1149bb11096949493edb110969c,0xcdb185fd7c50ebb117b7c096d6c69390,0xf344f1533c06d144f1a703ced7c99dd7,0x322cb5db32290080b18b7c7d6cd96c24,0x1e21133220033220013387c23b6c0113,0x3c99db18549661133225b6c0e7c0033,0x87ca67ce96c1a3c0d1803c96d1c0d997,0xab6349eb3090edb2835bab6190b80b14,0x67c63eb3829db3903c2ab6859eb30969,0xa971e7cb03cbb6363666eb3587c097cb,0x7b61e17c03c4e614e62e7ccb7c7760b1,0x76396161166611611db7c787cd67c766,0x39fa3119bfa2e7cfa113e7cfa111eb7c,0xf976113ad03c51d6bb6333fb7ce67cbb,0xe03c65b117d03c6633310c7cbb61b1b1,0xc80de9e96ae9674e7c616af67c62b1b1,0x636667e7c2c7c76e7c69e9777e9765e7,0x96e98e7c8f9bb61b1a93acb63bb6bb67,0xc7424c7613cf99e7cf96a7bb6e96e96e,0xe7c80d3c7c6a8d6c7ae7c1b8b680d355,0x9177111ce7ce984e7ce9e97ce7ce96ab,0x2e17713c11a6dfa7fa7e14c7c7f96c1e,0xc37621317115c7c987c9d6c70a6cdbbb,0x1117c7c71a6c1e91771e1e9e961e16c7,0x833cd8d11c0d313c1b87e7cfa118de7c,0x4f1173a1e61e38c7cad6c2a6c15c6c3,0x31e1704f3e65e31a87cbd6cfe7c62117,0xb1db637f9bb6731e611cd6c780f7c668,0x1a97337813c7763e9e92f7c8f9bb6194,0x6c1e917b6d1e1e961113f7cb87c776b2,0x13ce9d113f7c313c2f7cfa2e1c87c73a,0x3a113a3a6661e3d87c077c4a6c13df39,0xaa13c685f7c66133313add6c4f7c6ab1,0x666133319c7ced6c7f7c6311a33c1e13,0x6b1311e87c8f7c177c63111b13c7a13c,0x79f7c177613118bb61b8b6a9a9fa74b1,0x377ca9fa51a9faa9fa3e1ac7c776b217,0xc7ca9fd6c5a6c51a9af7ca9fa2e1cc7c,0x9c0d477c6a6c51a9bf7cc13ca9fa1e1d,0x9f7cf87c29c6c05572bb5e932290859a,0x9999bb0b111acf7c1f13ceb5eb549cb5,0x6c0bcb5df7c5bb15d7c599fb2bb13d7c,0x99ef7c1491a999939df7c55516d7c52e,0xcb54949af7c397c3e6cff7c7a6c2ad4c,0x9eb5551497c9999fb2111a51123c0e0b,0x5e6c108c8a6c299c3c1a008c1491a8a9,0x999fb2851a208c1990eeb54949bf7c1a,0x18d7c9]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := (((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ s15_d_7_3)) ++ ((s15_d_7_4 ++ s15_d_7_5) ++ (s15_d_7_6 ++ (s15_d_7_7 ++ s15_d_7_8))))
theorem s15_l_7 : LevelNA s15_T 7 s15_d_7 := (LevelNA_append (LevelNA_append (LevelNA_append s15_l_7_0 s15_l_7_1) (LevelNA_append s15_l_7_2 s15_l_7_3)) (LevelNA_append (LevelNA_append s15_l_7_4 s15_l_7_5) (LevelNA_append s15_l_7_6 (LevelNA_append s15_l_7_7 s15_l_7_8))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1993 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := decSt W_tab 475 [0x3393ece27595,0x17e1eb0e49d76f,0x2c2b87d62b64,0x51f4c4c435dadd,0x51f4c4c44a82f3,0x53ee8ae6becda0,0x51f4c503fee2cc,0x2c2b87a9b5cc,0x51f4c4c4172e60,0x2c2b7ae31587,0x2c375528c679,0x583353c764d0,0x2c2b87d62b5c,0x2c2b87d62b4a,0x477afaa4607e4,0x51f4c50a624377,0x2c2b87d63836,0x51f4c50a625f4c,0x2cade2528db9,0x51f4c50a624e99,0x2c2b88ca9ae8,0x51f4c50c5fbdee,0x2c2b89add3da,0x339fc7282686,0x51f4c50b9b811d,0x2c2b88e99709,0x287668891486da,0x51f4c53da29665,0x51f4c50424c52a,0x51f517c8f21aa9,0x3591822a31befb6,0x2c2b87d62b43,0x2c2b87d62788,0x2c2b87b04926,0x2c2bc12e19f1,0x51f4c50a6232cb,0x2c379b73cae3,0x51f4c50a6232cc,0x58339a12693a,0x2c2b8a758204,0x3340f4fa9efe,0x17f7e90d99269a,0x51f4c4c435dad5,0x52e6a2ef071794,0x51f4c4c44a82eb,0x51f4c503fee2c4,0x51f4c4c4171f87,0x2c2b87a9a6f4,0x2c2b7ae306af,0x2c375528b7a1,0x583353c755f8,0x477afaaa2eb94,0x2c2c3429cd14,0x2c2b87b11c36,0x51f604d63e377c,0x51f604d63e26c9,0x2c3416c78dfd,0x2c2e4cc6ee45,0x51f518754c9239,0x35918234f766746,0x2c2c3430a2d3,0x2c2c34309f18,0x51f604d63e0afb,0x2d77674fa313,0x51f604d63e0afc,0x597365ee416a,0x2c2b886a352c,0x17ce2a42ef,0x17cfbcac6a,0x7fd5d8df9a15c,0x2e58941f5b45,0x51f4c4c435dac3,0x51f5bdb89be55f,0x52e6a2ef071782,0x51f4c4c44a82d9,0x53ee8ae6becd86,0x51f4c503fee2b2,0x2c8a59ddd049,0x51f4c4c416fe21,0x2c2b87a9858e,0x51f4c4c416fe22,0x2c2b7ae2e549,0x2c375528963b,0x583353c73492,0x477b0d67e3c45,0x55fe5ad62e4a30,0x2c2b87b17cb2,0x55fe5ad62e5552,0x2c2b89e85ac3,0x55fe5ad650aaad,0x3591a4faf651fb1,0x3480fa544869,0x288c668863d605,0x2e58941f5b3e,0x2e58941f5783,0x2e58941874d2,0x2e589a7bc4f6,0x2c2b87b049c7,0x55fe5ad62e3985,0x461c965de6ff3,0x2c2b890f75dc,0x323c32fd6a48,0x477afaa45f39f,0x51f4c4c435dad8,0x51f5bdb89be574,0x52e6a2ef071797,0x53ee8ae6becd9b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelNA s15_T 8 s15_d_8_0 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4169 [0x95949050663961d29060660025e0be59,0x90491e08eab0595947d3900668b3d005,0xe3deb34949682949d3d0ebb162490494,0x3e271d205e591ebb168e1d0059594949,0xd691d423b225959396481d463b23b23b,0xb0db069292906929290591b59f3d397b,0x9b0db00a1d9b028b6902d6071d20008a,0x5b20008ab049050390390001b559812d,0xb47b6329fb443914d9b0db000208bd64,0x4b464822d446422b0985b44416292905,0x81d4cb561d1b2939077d01b55967d464,0x88824d39394b39487d6a1d2db0b1d859,0xe07a0007a0007a0020202bb022bb0039,0xd997d7932d9b1e02b2d9790924d5b2b5,0xfb45a409394dfd4248ab004595929a7d,0x9bd4b44b444d4844b1e4e1d09b3d0929,0x9c3d5abb7bc9474d44b444b7d09fb48,0xb4c92bc98bb94b45a45a91d44f1d5abb,0x3a8e6366684dc942d8932d095a4bb095,0xe67b6fa54df914df912d1e67bd661666,0xe391a8eeb50b4939abdfa2b1b97dbb1,0x3967d10d9910d9904d1e39f3d393947d,0xd0604446e59abd10d2b1ba7d991ebb59,0x419c7d059593961e46b46b47b6b40841,0x66b40882d06088bbd7e5962d3952d644,0xbd19b4d0595939a2d64a4d4619894d8b,0xd1e2b57ebb0bb3e040ebd3994f6dbd4c,0x19fbd19d7d1939d4d4b6b46b1e419c4,0x1d208591b591919e4d390cdcb4419bb0,0xd29cb2421cd2e7d22239f4d76072d047,0x440a4f5b4815d42200f0b2d4205d2f7,0x435d1e42424cb22488883cd4040efd40,0x60662087b65988865d4442808d40845d,0xd028d6d2d2260628b8325cd22e7d3964,0x761e22b22b2832e2000222b2082d0041,0xd22e2d6a5d30d2200227630d95d238d2,0x6cd2221cd764f4d06b84f20bb08598b5,0xb4196b41985b4bb08830f22b4f028212,0xe449454443426cd25cd2242b2fb46b46,0xb62b21988850f1e4c4f2419858d4d5d1,0x193b1e6b43964422242b22b2198b6487,0xb6194b36b41983b3bb060f648b628b64,0x333eb333db3332132832f7d3b32b8338,0xe1994d2e1b113378d4338cd264b33341,0x8d644221e2b519e96447b6b46b443e21,0x42242b20e19ffd40e82b219803d19198,0xb5bb08e5d41998d219741e193b6b4764,0x8b205d2b2555192b519ab6b4c4d51981,0xcd2b8d19a8d2e54a9e4f535bb5582282,0x6b4194949444e25e2b5570fa9c8d4559,0x9bb1144221e19f4f4b319bb187b19acd,0xb46b44b33464262646487b67b6419194,0x85981d480f646413d46443964bb4334f,0xd446b42b554bb35d4b2d2f4d4a4d46b4,0x68d8d451d4bcd406d4476cb5544129d5,0x58d766262645dd4deb6a2d668b687b66,0x639606d646461497563368b64b33620d,0x740f277c2d859bb591e396dcd6688e8d,0x739396409d198b1933d39749a8d57e93,0x401e598595985981e5985939397ecd7,0x59593961e41919b8d0e8b60e6b4bb3e,0x2239d2e22b1e22b229d3919d64419bb0,0x3d229cd2228cd222c4f21e0b4d00c7d0,0xe198849d743dca22002b27e8dcabcd71,0xb4193b219198b0e1990f0e197b0e8592,0x4221985919723d1e43e2421e19cbd196,0x5db9d2d1e4dbd491d5e4fb4e48816d74,0x43db9445b42bf8d44c8d44478d4b94ba,0x7194b3a0f76269d76198b6598880dd44,0x988d673367abe2d67665deb694f3e674,0x673679d7656d746d664b0dd77676761a,0xcd6a748d7cb7b0cdbb6f952d67bd6667,0xa16d749d719d67b66ad8d175be5d3a77,0x64ab192b5490bdb2ab859593987b1dd6,0xeb552b03d11ad4f394b7b85de4d4e397,0x3915f396b2b2b53d3939dcd39ccd4949,0x62d39f3d393999d3b8aeb599492b9939,0xa9968d8af2d9928d99db2cd99ebd2b99,0x5f9963d9929dbb593b8abbc1d9b160f1,0x422822832cb244e242ae593b1b59d8a0,0x46644be59b0f3966d6441e259593961e,0x4476d75959494546644fb3e4392dd246,0xf0ebb16446e5b4595b45959a9d394466,0x9b9deb349496829494494944944249c0,0x248b444591b591ebb16448c9d5959494,0x6d0e2939886d629fb2e485b490d490d4,0xd0016220ab07b6322008b6d298d0f449,0x90ad06f9d0060e0f2925f06008ab0041,0xb084f4c6d859cb52ddfb23944dd41b55,0x41b55b439398881ad0e390d6d629d9d9,0x901f696d0d9d29fb4485b44494543944,0x859ab0440592b2397dd29883d447b292,0xc7d000c9d7a77a2207a0ab39011f0290,0x7a021f7a20884ad07a02ad02b0a6d00,0xa07aaa003dd0e7a76d0e7bd9031f0ca0,0x797adca7a07a7aab0d979d983dca2b07,0x5a4445a43e7b190e7b1929298ddd9d1d,0x3b4ad1e45929c92bc95bf9d86e45a444,0xa6652d66166666d8e636669adc98ad89,0xd3a3b5ad1e67b63a7ddfa6dd3ab6d663,0x3939a9d0e39b0f8eeb50b4939aadfa8a,0x5939810d0ad10d1ae9d39391a393962d,0xbb1e00ebb000aad10d9ad1a3b6ad1ebb,0x1939e6d01d1993d1e2b54e6b46b2e419,0xb6e0ab01919f6d399dd01d196b44000e,0x8bad29bdd1e291e01e29add09807d9,0x297b19bb0198ab088851f29290041f9b,0x2e291e00e29490500030590e7bbb0bb0,0x3292966060859888ddd29292e0198ead,0xd609b06060a903306002003962929030,0x2000bd6292905059b9b09b0bb0859fa,0x83b3297bbb0817d09b09b0cb550019b0,0x90e290133381f38333297b8b6194b319,0x11e3292991f064b333eb3333e8b598b5,0xddbb5192b5193993d51981b5297bbb01,0x5550ed5352e8b590ebb55508b255529b,0x668b687b66552ed7b552929a1f01ed2b,0x620d66296296da6060620d5b5be6d01d,0x620d20d2bd6396cb5520d6336296db33,0xe9329a0da0d0fb75bcdd859393963ed6,0xeda0da0d5ed39396298294ed39a0dcb5,0x1e019bb0bb0002e5981e5980e5939396,0x196b4400595939619191ed0e8b66b2e4,0x9aaaa09aa2e0aa5e023e0c1f39b1f6,0x887ed00aa9b00ab01b2bd00a1f00091f,0x2e6d1f29db345f3a629bed3a60098598,0xed61a93a63a3363a63a6bb674b51f01d,0xf3655f3a63bd3a6ced66e1f3a3a7ed66,0x3a3aedd3a3aa3d3a9ddbb63a66bb6665,0xf1e3a8edf9b1f67b613a2ed0e3af917d,0x975f629bb5490b829390ab85959398f1,0xeb551a1a1391a1a391bd1a4b8bf6d2e3,0x9939395bd39f1f1a1a9ed39393ed4949,0x1a99391a392b993902feb51a49391a2b,0x59391a1a11e1a99fad1a1afdd1a1adad,0x8322212f2be594be1f1e1aaed99c1fbb,0x93396df7322822832cb2051c2225df22,0x2651c5e59551c398df38251c1e259593,0x22f388a51c259593933989df32751c83,0xf59593931e29398cdf3298b5e5932f39,0xb11e59bbd5959461c39361c329298ed,0x49861c0ebb13249761c0ebb138561c4e,0x13888a61c59594949fdfeb3349eb3329,0x33416b4330194dbb0330ded15e591ebb,0x90d591b0b13964b33fed4eed059598b6,0x9561c90d292990d90d12f290d698171c,0x871c405ba988d5f3ded00872d48b5f85,0x90ab05929fb4422008888f5f90d90d88,0x8fd26f0a90330040008ab0661c8fd292,0x83b3082d0013cdfea3328338181c0400,0x1b50b103581c00301308381c033094d0,0xb859cb5ddf0939395df23939681ca9bb,0x733db1836fa91e3901346b1092d781c3,0x4343305b9b871c83b34441329db339df,0x9bb1b5596b6df39db143456f434b81c1,0x6b14e81c3b859a4dcb529293939d81ca,0x3db10fda966f3939f81cdb139413e5f0,0x334b52f66634b3366a2d66eb333fdf9e,0x39393388892f663339f81c393330e393,0xa0ab390791c340859ab0691c7a0592b2,0xb062f00b4d000a61c7aedf097a7a2207,0xa096f7ab91c7a208876f07a92f036f02,0x7a85f0e7a42faa1e7bd90e91c0a6f007,0x7a7aab0d9a2f79d92b56f2b07aeed000,0x593a1c5a4595929b2fd9c6f798b6f7a0,0xb29fb45a45a7b251cbb093944a1c3048,0xb484bb6f45a491c40fd48472f2e495f0,0xf1e5ac946bd49a1c4448a1c5a7a1c0bf,0x2b581c845afed44dbd45aa5f0e5a7b7d,0xc9c2f896b76f5a45aab5b4c9591c2bc9,0x61c3a1e37b8df2e312e34b3334b33d2f,0xb1fd66333b31e11b06f1e694f6613333,0x1c1a1e397b551caeeb50b49db114b2b6,0x6f1ebb59db1e11b16f11e39ebd393946,0x6b440e6b4419bb000ebb1e0114b2b6b8,0x91b16440019e2f1e2b51e4b319396619,0xfd19bb06069e930ded000859191b1ab1,0xb1c0f6f4003f008f2f290fb442000392,0xab03029060bb0bb0bb019bb0198ab03,0x6b1c665b1c42e08b6644b1c464e04905,0xb1c002019bb0505e9342fd010bb08598,0xb41985b4bb0cb1c08ab1c09b1c0cb508,0x94545b4fb408b1c060420646b46b4196,0x4146b4859817f661e4db1c048b662e44,0x55440d44fb4196b4545e9343bf2f02fd,0x7e9687b65939363c1c42c1c483fd4cb,0x65c1c76198b87b659496566344c1ce96,0xf5192b5e2f51981b58b666b4bb039396,0x68b6551b531e5bb555460582555060e6,0x9bb01949491e05e2b1e5667c1c46c1c0,0x49bb164400191949687b6b4194949441,0x440019bb0bb1e00e5981e5982e591919,0x198b6644005959198b68b6644196b46b,0xa3fd00db1c072b000eed5e024e027fab,0x37f00ac1c79c1cca00ab0006c1c0779c,0xbb9ab1c445b1c4b98444fed5e4fb4e48,0x7f4457f899c1cb9445b4447c1c45c1c3,0xf88d6667f6f13e6367b663636337b686,0x57f6aac1c7663b3166612c1c3a666107,0x3e198b0e85919197b0e3b23e1977f166,0x981d1c664400198598b661e43e01e8b6,0xb1c12eab192b5496bb134390ab859593,0x9eb5510ddb1393c1c1a17f39cb1c03d6,0xb13b8a2b9939db1391d1c11b37f0b494,0x1c999b1993b1c1392b992b99eb59949d,0x9927fbb59391a99fb1c10d8b1c1d997b,0x282e287f20ae592d1c9977f123f8a47f,0x7f1e25959eb5eb57622822832cb297f2,0x92e6eb822e679d1c1ae598d1c5b7f68a,0x9dd1c51e688ad1c7595949655655eb52,0xcb554619cb55060c7f1595b459ab0595,0x598b2b551627d4d7f059591949cb5519,0xd292990d90d87f290d6981e1c90d591b,0xc400b494e1c53e1c6c7f0048599d1c90,0x290ab059fb42088886e1c90d90dba5e1,0x818f04008fdcb550060400085978fd29,0x50de1c061e08ab0220ab07b63ea62200,0x9fb45b47b6329fb447643f065fd006cb,0xc4641f1c46cb55446409b5e1c4485b42,0x2f1]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := decSt W_tab 475 [0x51f4c4c4172518,0x2c2b87a9ac85,0x51f4c4c4172519,0x2c2b7ae30c40,0x2c375528bd32,0x583353c75b89,0x84a12f0efcad237,0x84a12f0efcadd59,0x2c2b87b160dd,0x84a12f0efed32b4,0x2c2b890521d1,0x477c791ebd673,0x2c2cc71cd5ee,0x477b0f00eea72,0x1913f2d5b6,0x477afaa45f383,0x477afaa45efc8,0x477afaa3f0d17,0x477afb0a25d3b,0x477c7652dbf1e,0x2c2b87b04a88,0x51f4c4c435db21,0x51f4c643649a2a,0x2c2b887edd42,0x51f4c4c4366f22,0x2c2b87b0dd20,0x53ac90e8d0f0a7,0x2d188ec5b1c9,0x51f4c4c43658de,0x2c2b87b0c6dc,0x60ecaf6dd9c4f39,0x343cbb3ef9f1f,0x2c2c0dd5ec42,0x51f4c4c4698f9c,0x52e6a2ef072824,0x51f4c4c44a937b,0x542c38b44d4d74c,0x51f4c53d7cc48f,0x2d3c1d8feee7,0x51f4c503fef354,0x2c2bbacada7b,0x51f517c8cc48d3,0x3591822a2f61de0,0x51f4c4c435dabc,0x2c2b87b0596d,0x51f4c4c435dac4,0x2c2b87b048c2,0x51f4c4c435dab7,0x2c2b87c86224,0x2c2b7b01c1df,0x51f4c4c435dab9,0x2c37554772d1,0x51f4c4c435daba,0x583353e61128,0x51f5bdb89c11d6,0x2cade29ac953,0x51f5bdb89c0123,0x2c341d2ade20,0x2c2e532a3e68,0x51f5184ef8b167,0x359182329228674,0x2c2c0ddcc201,0x2c2c0ddcbe46,0x51f5bdb89be555,0x2d3049ad7d6d,0x51f5bdb89be556,0x592c484c1bc4,0x2c2b8c5af009,0x5201bb8d1e15a9,0x2c2b87b25038,0xd3ae363df7e9b,0x52e6a2ef0743f9,0x2cade8af0f93,0x2cade252a222,0x51f4c4c44aaf50,0x53ee8ae6bef9fd,0x51f4c503ff0f29,0x2c8a59ddfcc0,0x2c2b87b07542,0x2c2b87b0495e,0x51f4c4c4697eee,0x2c2b87fc065b,0x51f4c4c4697eef,0x2c2b7b356616,0x2c37557b1708,0x58335419b55f,0x52e6a2ef073346,0x2d5d5fda41726,0x52e6a2ef4884c2,0x53ef0d4160fe15,0x52e6a2ef6780e3,0x2c2b8810b222,0x52e6a2ef2988a1,0xd123ff8df19c1b2,0x52e6a31bc52ece,0x35918a4fd983dcd,0x52e9bd08e7fcc9,0x2f45a1912e08,0x1839e30b87141b,0x2cade252795a,0x2cade252759f,0x52e6a2ef071777,0x2cade24b92ee,0x52e6a2ef071778,0x2cade8aee312,0x2c2b87b04905,0x52e6a2ef071779,0x14a117eb74de7,0x51f4c59d4e81be]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelNA s15_T 8 s15_d_8_1 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4366 [0x2207a0cbcb528f0408593f1c7a0592b2,0x7a208838f07a04a02b0e7f1e077a097a,0xd1c0e7aaa0e7bd90af1c09f1c0008f1c,0xa7aab0d979d94a1f1c79d7f0007a07aa,0x9ff1c5a459592988fd978f79858f7a07,0xd1c0b29fb45a45aa7f09cb5002c40485,0x4302c0bfb484b58f45a49a484f7f1e4b,0x45a4fd0e5a6d1c0e5ac94502c4402c44,0xf5a45aab5b4c92bc99a5fd8927d4445a,0x63a666b7f8e63666702cc9602c895b38,0xc13b2b5b6f1c1e67b616b1a90b08f13e,0x9dd1c5551a5558d1c6e52b5552b55802,0x5b48f39eb551b52f1c143f10bae1c3e3,0xcb5902c6c7f2e0400bb0859802c13b2b,0x2c29c02c04b02c4200019bb0a02c069,0x550002b58ab08112c40012c00f02c08d,0x512c05049412cbb8549312c205bb8545,0x2c0bb0bb0bb0019bb0c4d0198ab0cb51,0xb149612c4149493e059cb500030290a0,0x5442b585b4912c49812c1712c42e019b,0x3f449a12cbb85fb45bb85499bb02c055,0xb46b44196b493d41985b44bb0cb51455,0x598fb4443449312c010c02c420a02c46,0xd8f49c8f11e4b8f041949a8f14949444,0x651bb12e65dad02c3e61b5e6d66d4d66,0x6665122cb0d022cda666496649a8f12e,0x8b63194b33e2f31983b36b4d7dbb0149,0x333db3db333bb10333222c383330e02c,0xeb1e3422c4322c0619eb3333b333bb14,0xb419494944419bb01949492e08b8e1b1,0xfbdbb0191949bb16440019194968b196,0x4349412c622c030f02c8b6522c4b36b4,0x2c3a22c4922c0822c19eb349a12c722c,0xb1e419bb0bb3e081e5987e59c22c49b2,0x6440059591919822c8b6193966196b46,0xd953fca2ad7f7e027e019193939d22c,0xca00ab000922c0322c0d9022c2a00b8f,0x90a27d7e4fb7e400032cd9f22c2ae22c,0xa22c4422c4c9122c0a44712c4c9512cb,0x6161644232cc9132c0ae22cb9445b444,0x12c1669ddbb60cdbb636332c11166161,0xf22cf9d22c67b611c8f2e1812c111f91,0x5949cb549cb5cb5cb5559bb1e1132c6a,0x12cbb1199212c13939f6d3939e4d39bb,0xbb1b54949c22cbb10e49d8fbb1149499,0x97b0e3b23e1949bb11232c8a032c9939,0x494449491e0198b8e8591919432c11e1,0x2c69532c6949bb1144001985919bb10e,0x932c4b408b69832c60a4f8b463fdb063,0x32c0b5f040063fdb0873f09696990d69,0x242c40142c0042c2929040040229888c,0x2e19c5f196b419bb0198442c400342c0,0x2c2e4192b50e4b38596b4bb3e059197b,0xcdc32c6069888842c4419bb001919864,0x988f42c09093b1698d42c69c42c2b093,0x969eb33366331e64b33b38252c090e6,0x1133552c09452c6b3366333113331133,0xea786b8d42cdb090dd5f07d10f3b832c,0x8888888888a52c2972993f7852c25b69,0x19e959562ce98671c35fea86d25d702d,0x862c2e9297e9762c7ea7662c902c3e1c,0x62ce9e62cead62c29e98b62ce98962c7,0xce9572ce9472cea372c78172c49e958f,0x72c692b094cde32c69972cdb06988672,0x90e69e72cba0909698c72c69652c698a,0x2fd5b09d9df4d69182c52b51b58f72c0,0x82c1e5097b55f8f2b09698282c553555,0xd20ff32ceb55982ca929f0919f4b5585,0x25b69e0dbb8c72c69752c1090d4e1cad,0x88888692cd52c888292c29888888b82c,0x2cbb11e0dd92c199b5949490b493e398,0xa2c490a2c0e49f92cbb11128294949e9,0xd83a2c390b49492a2ceb349bb1829491,0x82c697db1e00ecb222001ebb115a2ce0,0x9cb228a2cdb0077a2c296a2c1ecb2e2a,0xc76b35b69db33db0e7d0db06889a2c72,0x9f09da2c21b2ca2c69295b693b169762,0xa2c2221f8fe93200200879f090e69885,0x8b2c286b2c25b2c02889fcb22993f72d,0x5862c15b69bb55db01cd9b2cdb0db039,0x9bb2c21b2ab2c69295b6969e92c6b4b,0xc2e2cb5712002008db2c090e69cb2cba,0xc2c022c2c280c2c29b3f2a3ffb2c7bb2,0xc3e8fa9f93f336929090d446288d3f23,0x2c29298ac2c292988c2c23b1a98fb852,0xc0efb4871c444b440982d2c2988888cc,0x92974d2c7090e29781b82cfb734b45e1,0x929ad2c7b9f098d2c097d2c42985d2c2,0x3fa3f55692996d8dd2c090d44398c9f2,0x92980e2c269f92c49c82c5d62c10a2cf,0xc8e9f2988883e2c0e29cc2c2e2cac2c2,0xaf2fe5f8be2c0ae2cba8bb2da1d7b932,0x82cba9bf42c1a2c7fdb3fde2cbab02cb,0xf2cbafb2cba3b59f80f2c2fe2c4b498d,0x2c6ff2cba88cf2cba88888884f2cba82,0x203c3369d02c52f8003c090dbad45d64,0x3c26920d7a2c149292c5e62c33052c88,0xf2cbadb5bdc2c29703c298bfbfa2c850,0x52c3090dcddc2d742c688888888803c4,0x69a0d74949d52c113c1b69cb5f62ce9b,0xbb019888888ab8803c2988213c5f2c72,0x85990d5990d090d02900024005990d59,0x39582c172c6090d090d00044000bb0,0xd04000405990dbb08d13c40c13c6f2c4,0x9f40039eb6bab272ce52c6152c90d090,0xc2909ba03c40afbb7d2c4ec2c0cb2c06,0x2269295bdb090d8888223c4123c08f13,0xc69f52c2b0908d342c6969823c69723c,0x91b5988923c0969f13c8f2c090969792,0x96b4b58e23c6b3d23c2c23c0929aa0b1,0x969012c6e1c03ff5f41f09d0fbb00f6,0x9f2cbb8d2c09ab3c2c695b2c69aa8a2c,0x88133c09033c692bc13c5b699bb03c09,0x2c697db020005b25b2cb22229cb20288,0xa8b4028633c09db01af1b25b25b2223a,0x7f062f00a6d007a695b25b25b5b2229a,0xb9f090d2cabfb19f69372cab452cdb0e,0x33c09033c69123c0cb29bc03c092afbb,0xe29d33c29cb20ecb229290292988888,0x9472cab552c4b4f7f472f444b44bb09,0x23c429299bd03cd3f096b2c09abfb29f,0xc3243c69e9090d8884b833c09133c092,0xf51f65d842c68643c298443c726b3343,0x4b79f3a71a9572ce9262c33252cf6f06,0x88b3b5bdb8b8bf03cdf2cad2c73a2d2c,0xd12d3b442c673f8253c3a88837d38888,0x2c3a1fb8bf72c112c08fa3d3ab6dcb15,0xb5bd13c29453c3aef2ce9f6bdb2c3a9a,0x53c56b6949090d8553cf33c3a2b1b8b3,0x1ccad85da42c3987af2929ba24f24b57,0xb99f1a39f4949b92c557b772c1212cae,0x553c3b5bdb9b8b013c1aff2cbacbc9f6,0x2c3983f88263c1a88f53c5e53c49884b,0x1352c3b1c16fdad1ae9ddb2cd04d4b54,0xccd2c1a3d2c4b2b2c1a49f1a872c462c,0xcb5b143c1a3b0b9b2b6be13c29563,0x3c721b29b0663c28b83221b27099b1b2,0x1e832230dea22ea27ea0022002220076,0x9af228af722ea30d00227963c1e2863c,0x63c21b29b028212221b27099b1b23e08,0x863c328332929063334b33b329cb208d,0x1e32929f63c260333eb3336ecb213283,0x96a2cbb5550a9073c52b51b529cb2011,0xc2273c0555173c5356ecb22828b22552,0x26f0573c06b20d655473c7b552929373,0x20d2920d71b663c2673c20920d7a2cda,0x7cb5520d20d3320d2920ddb330e20d29,0x2fb7a0d708fd7688a73c20d20d88773c,0xd75b773c729829d73c77cb5e9329a0d,0xc000601e42e043e0ab0bb2e07f73c77a,0x3c8e2888083c0044002904b873c00273,0x73c222f63c209aa09aa1e02202002248,0xcfb70788583c722aa9b00cb27973c223,0x77181c76a83c729db3983c7e92972883,0x7083c7b73c1a93ae9733773a8af7773a,0x9e83c737d83c73a77c83c7f97b83c73a,0xe3a7d63c3a9a2c3af918f3a760e3a7f,0x8f83c3a73a3a583c7183cf929717473c,0x3f1a397193c29bb5491a8291a29b08fd,0x49491a551a1a11a1a991b9af1a39f993,0xe1a99393c991bf83c1a1a2b1b1bc73c,0xf1a9982f1a1a390e1a99998493c51a49,0x9383c99290e1a10e1ac63c99763c1a49,0x2e4b3196b419bb0193bb83c1e1a783c9,0x3192b58594b3197b6b4bb1e030059bb0,0x1e306643693c1634419bb00198b63444,0xc34b33b3130e2b36311331331b2693b1,0x33553385533096929db1e355331e6793,0xe49633963965533993c09893c6b3366,0x3249b93c4949a93cbb1137ca2c199b59,0x64949d93ceb3349eb332949c93c0ebb1,0x2da2c1373200320031ebb1388e93c739,0x220022031832a3c830211321a3c2b321,0x1b225a3c30024a3c213a3c3e2132b300,0xc33133ea33062033060337a3c1226a3c,0x60db11ba3c8338aaf336021331128a3,0xb30969a93cbb8581b93c3b1353ca3cdb,0x333066431109693b1ea3c11212da3c16,0x2b3092b361fa3c12b313326b309813db,0xf269cb5ab11b3c6b13530b3ca9064db1,0x333115b3ca94b3c182b3c2e1313a3c59,0x833663cfa2ceb333d93c4e36663331e6,0x6bb011338886b3c336612b3c13331113,0x660ea3c600069f3966641e606060007b,0x33b30bf60d6688daf0663066660d3b3c,0x9ab66331e63353833db3fb3c31bf334b,0x331c3c092bfab662e311331135a3c330,0x72b095b2000125b2225b22c3c5b20211,0x284c3cdb023c3c709db06b3c25b1e269,0x52cdb02b02b02b007a695b234f5b225b,0x7b3c79094b3c5b79e93c7893c69aa094,0x329063bf2a44f76c3c092bf69daf0327,0xb09552c0e3b8481fb732699c3c0909db,0x91bbaf095b3c3b89aaf0e09f93c09299,0xec3c0e09dc3c099b09cc3c098ac3c090,0x3c0a993c090a0e89d2d4b489bb09db09,0xc3c09faf893090acaf89db092b2b0b0a,0x31333833381e30d3c0afc3c896c3c091,0xb44f73366331e1779f13333a3334e61e,0xfad10d28d10d693c1db5e851bb2e13b1,0x3c110bf10d31e17a3c1763c2b2c1a2e1,0xd3c22122e93eaf8f2021e0113b1b3b3c,0x1122200221e05d3c283d3c22d3c02821,0x187d3c0026d3c1e281e8321111e21122,0x329a9f3ea13133ea8383460362211221,0xb770646381cea71bd3c3ad3c39d3c611,0xd3c0ee9129dd3ce9ea3ea12cd3ce973f,0x3c0ee9ea72e3c180e3ce91fd3c29cb2e,0x85e3c222e914e3ce9328a3c6e21e023e,0x25fbb059be3c38d20ae3c2887e3c202,0xa2293f863cce3c222993f0de1c0481c0,0x9ee3c5dbed3cb62c29a9f21d3c21a3ce,0x4f3c23f3c081f3cea8fe3cdd3ceaa9f4,0xf3c2f8f4390cf3c0695d88887f3cea88,0x4c54e3c5ff3ce9ef3c3113a3cea89f2d,0x304ccb558104c1ea299b5e3cfe3c2200,0x29ea1212a04c11130d0643930d888888,0x8e04c29cb2d04c1c04ccb51b04c131ea,0x3111338383963c66630303611014c1ea,0x384bf61bb8513104c20d1f3c3114c3ea,0xce92f3ce92514c17131706e9671414c3,0x14c77bf2db26bf1e949714c5e9131614,0x4c26e3cea4e3c4e2122022e0211e91a,0xb5010e0f20e14c288b14c20222e9e932,0x6d3c8225824a3c124b2c055f14c52b51,0x24c0714c556bf531e5bb555fd3c88225,0x23b22b249491e0221e5424c188124c20,0x8bf2200bb18cb2624c2524c249bb113e,0x3c02e3c600064e0ab0bb5e02249bb118,0x4c689bf002000024c07bf69b304c003f,0xd3c0022021e016e2ea220228c24c00b2,0xe24c001e2124c271b9b404c224f3c279,0x29ea29e932eaea30d068134c22034c78,0xf09ea30db96b2c45ab9f9d30d1ea22ea,0x4cea604c29b929db8e3ceaea1b7d3caa,0x29ea634ceab9eaeab9ea883b3b0b3b22,0x4b95ab9b9581ca5db9b9834cea734cb9,0x96b85b5bf8d3cb93d3c2b2b2a3cb95fd,0x688b34cb988bf24cb9a24cb92ea824cb,0x3ce931333766636311bfe933e9283e93,0xe93e933e34ce9361e9934c761113e98f,0x77b2c1688de966bb6e2d7631e34cf34c,0x116bc14c1704c3ae9eb9e3c114d3c8af,0xb22b2144c1044ce95b1b034c7b24c683,0xe2ba3c2e23e0222db2222c3c22cb3e23,0xce95b434c220022e92b6b804ce9bd3c1,0x3d39b5d225bb1bb13ea121110680b044,0x4c111904c1aaf3c1115d3c119af143f0,0x4c19b119b1244c19b3bc24c49bb855e1,0xd992b999b1990adf2d99ab599bb11144,0x11a99fb5b3e3c117a3c1c63c998b2cc1,0x555344c99144c16b1b234c99d24cbb2,0x5055010644c5020544c545550a90c6d0,0x58744c00]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := decSt W_tab 475 [0x2c2b88255a38,0x2c2b88255a47,0x17ce2a1dd5,0x51fd49b2fbaa96,0x566c50d2bae129,0x2e93d77bcfe9,0x542c38b44d4e26e,0x2d5ed724afaba,0x2d5d5b7632b67,0x51f4c53d7ccfb1,0x53ee8ae6bee94a,0xd123f768477ace7,0x3591822a2f62902,0x51f4c4c44a82d2,0x2c2b87b0648f,0x2c2b87b04903,0x51f4c4c44a82cd,0x2c2b87dd0a3a,0x51f4c4c44a82ce,0x2c2b7b1669f5,0x51f4c4c44a82cf,0x2c37555c1ae7,0x583353fab93e,0x542c49bdabb4285,0x542c38b44f737c9,0x542c38b4542f56f,0x2c2b881e7786,0x2d5d5b7ca5bb6,0x17ce91272b,0x2d5ed9f08f642,0x2c2c7a75144a,0x2d5d6b084489d,0x18c74b1412,0x2d5d5b7631352,0x2d5d5b7630f97,0x542c38b44d4c69f,0x2d5d5b75c2ce6,0x2d5d5bdbf7d0a,0x2d5ed724adeed,0x2c2b87b04974,0x2c343054ce89,0x51f6fdbe36fc0a,0x2c2cba5635a8,0x2c2cba5658e9,0x17cecf2323,0x2c2b89f62027,0xbaf07704bed95,0x2d3c1dd14b85,0x51f4c504404ff2,0x2c8a5a1f3d89,0x2c2b87f1b60b,0x51f4c53d7cb3e1,0x2c2b87f1b250,0x2c2b87b0492d,0x2c2bf4489b09,0x2c37ce8e4bfb,0x5833cd2cea52,0x2c2b87b0efae,0x53ee8b137ce4d2,0x359193338dc8919,0x2d47f7dc758d,0x14bf93dd737,0x2d3c1d96c4a6,0x53ee8ae6becd7a,0x2d3c1d96c0eb,0x53ee8ae6becd7c,0x2d3c23f32e5e,0x53ee8ae6becd7d,0x251f9766f03eb,0x51f5530c4b1e05,0x2c2bd45ef0bc,0x2c2bd45f034c,0x17ce5332a1,0x51f66f82d3b49d,0x2c2c6dae7404,0x550c70dde843d4,0x2dd63320c0d9,0x70b7395acc54b,0x5886589edfbe,0x3591822a3187e5d,0x51f4c503fee2ab,0x2c2b87d2b9ea,0x51f4c503fee2a6,0x2c2b87d2b62f,0x2c2b87b048eb,0x2c2bbacac9ce,0x51f4c503fee2a8,0x2c3795107ac0,0x583393af1917,0x2c2b87b10f39,0x2c2d606c5936,0x19ad4258fe,0x70b7395913a8d,0xd123f7684779117,0x70b73959136d2,0x70b739beda445,0x70b8b50790628,0x2e1d50c2e67f,0x2e1d50db03a6,0x18da7196da,0x543085116ad253,0x2d5fac67d76f,0x2d5fac7ff494,0x18743c94a8,0x55a66305af142e,0x2e292b20b0df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelNA s15_T 8 s15_d_8_2 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4424 [0xe059bb00e2b50e19781c0e6b40ebb019,0x919eb54544592b50e4b3197b6b4bb051,0xc44c5554555b44c58944c4419bb001,0xe44c03e5097b550a90d44c5050db0db,0x50ca3c09b2cbb055154ca9054c09f44c,0x19554c0454c5454354c2b519254c6b40,0x69b54c1e50394545a54c588754c4654c,0x544c55d54c0e0b5c54c558850b51b269,0x555095b0b572694b555b54c5039c44c5,0x59a9e910bdd6d78bd5a9a98f54c5e54c,0xe911882e9b93c7e9da3c17ab2c8519e9,0x4c78364cbb8558558529e9264ca9164c,0x820cb8200505a64c5964ce9864c18856,0x4c21cb82c64c2b64ccb8212bb2c85e0d,0x1e27850b8221e022008251e64c2502d6,0xeb55822174c1074c1b22f64c5003e281,0x390249cb58249cb551181e82cb550390,0x4c19b335039354cbb46db255118abf55,0x4ca9674c1109cb511574c121132ba947,0xe92b3299b099b0cb4b44b4611874c177,0x4ccb55811811b22b09299b0b50b5164c,0x5bb85bb549394545b74c09a74c0e0997,0x4c5eb5cb51090b50b49c74cbb855124b,0xd74c5eb553b8b24b5bb13a0d549eb545,0x9bb59cb53903902059bb592b519cb518,0xf74c00364c64582c03903903900bb085,0x3903903900059284c59abbb0398084c0,0xea3c0cb2c4be54c600d4c54c09fcb,0x8484c0384c00d5039cb3900d1b674c39,0x35bb5a84c5cb552b5591b55984c39888,0x2d3c2b094b559b1c5b091adb4f5b21e5,0xc84c09b84c692bf74c3e5097b5f64c55,0x5b22e0db2225b25b249db20255d84ca9,0x49094cdb02854f09db01e25b26972b09,0x36f02ad5be44c007a696b5b225b25b2,0x4a09774c4bf54c893c69aa0919fdb04a,0x4c4a88cbf09b84c69484c082d74c4a09,0x409cb5694c1269594c0909bb52903949,0xabf0e09664c09299b0929f0e095dd44b,0x99b09994c098794c0909584c099a094b,0x54c4744cbb09c94c09b94c0e09a94c0,0x5b064c993c09512c9aab1c46f30f095b,0xc094b084c509e74c9a1b0be64c3d3c09,0xa4c26b313551039dbf9a8abcbf09c84,0x64c19b331fba907f1854ca9944c6cb51,0x1a4c19b294ca9784c11a74c1114d3c18,0x5b0b844c66b1114a4c13a4c312a4c6b1,0xb2c3ad54c982c6b1a917d6dd48d14d6b,0xb3b8d84ca95b184c5116b1174c1d63cd,0xc5d39a54c5b44c4e8255821e5ebf15b2,0xc1e63c99fa64c5551a555cb1c391bd39,0xdebf15b2b3bafd55984ceb55b74c15d3,0xa4c131296a4c1e0d1e11b271746039e0,0x171e0d7aa4ccb2299a4c17498a4c5717,0x97fd49f3f5bb85551fb2c25493905051,0x4e22e0cb51da4c5ca4c0b49ba4cbb852,0x18fa4c202ea4c21122249bb11cb511db,0x2229a3f49390390039abbb059fb202bb,0xd1149829f3f81b4c312b64c21220ba3f,0x5b4c24b4c0493b4c14949dbf3f6a4ce0,0x20249491e022ab4c499b4c18b4ce0d88,0x18cb4c220022bb4c212bb10ebb11db6e,0xc12c64c212b3f49390390fb202249bb1,0x4c4c1881c4c20c4c049fb4c1497fdeb4,0x570c2c149db139db185da397395c4c49,0x4c76c4cdb1bb1149fb4c13b4c3e854e8,0x1c2c49603334b33b306201bb1185887c,0xbb17a4c333db33321328336d3c328332,0x491e0221eb1e388ac4c260eb333eb333,0xbb1db22bb4c2ea4c249bb11db6e20249,0x322c2c4960306202249bb118dc4c2200,0x4c21d4c0eb349ba4c0d4c32d64cfc4c8,0xc60d394e0ab0bb6e06d4c495d4c3882d,0x4c060396c4c39000c4c04b4c03939aa4,0xd4c3e20039399d4c60d87d4c0020001d,0x221c4c25b4c2d9ca4c72a22023e04e2a,0xdd4c78bd4c001e22d4c2ac4c277c4c2a,0x22e0d29e0d29cb5712e0d0fb22ed4cd9,0xc9da4ce0d0aabf097d3cb9d3f45ab9c9,0x7d4c8bf4b0b1b8c4c29c9296b0b4ce0d,0xc29e0dc9e0d2e4c0ab9e0db9c9882b2b,0x3cb90a4c95a0e8b98b9c94e4cc9293e4,0x4cc94b0bcc4c0ac99c4c0a1b0be64c8d,0xcc96e4cc95e4c0acd4cb9fbfc92e0d82,0x4c17e3f116111f9fa77b318e4cae17e4,0xb0bdd4c79d4c6b21114c4c19b4c1e117,0xb493e0b0ecb549cb5cb5549cb5bb1e14,0xb10e495c4c49ab4cbb2e1996c2c49490,0x249bb114b0bed4c9939fb2549496d4cb,0x9491e022db229e4c11e229cb4e23b22b,0xbb114b1e4c220022bb10ebb112db4e24,0x4bb000319bb0bb001e4b3196b40e1949,0x4400198b63192b5859197b6b1e43596b,0x131133ea8c2c333460366ae4c163196b,0x2202138ce4c3be4c63113db3ea29a9f,0x8f222574c22832229c2c200033b22b20,0xfe4cea220013228222cb21ee4c73cb2e,0xa2f4c133366331e603331f4c10f4c322,0x61133883f4cea33663331133113ea3e,0xf4c01327f4c8316f4cea32ce3c060320,0xc34b33b366cf4c1bf4c3af4c29f4cea8,0x533553320dac2cef4c38333553366df4,0x9633963965533105c20d338ff4c66335,0x249205c0ebb13a0dbc2c199b59494964,0x98db349eb332949405c4949305cbb113,0x33433461ebb13705ca0d8505c3964982,0x3805c7640edb331331129db3e34629db,0xca96f4c1ee4c1905cbb464db1129db1e,0x5c19b3305cbb85405c6b1353cc2ca05,0x663336633366112b6b188c05c111e29b,0xb33eb333db3db3311133320ddc2c1e36,0xb4641133115c20d338f05c661c05c13d,0x60d674c664ec2c8f4c601e6464447b66,0x6415c4668215cfb46664d05c64439666,0x91a9915c32988615c5b83246515c60d6,0xd3c79aa0d2c2be4c2452c79db07a13d7,0x15c798886b1bf05c7094bff4c2a774c9,0x2b0797a792a8425c79aa8888f15c279e,0xaa4b805caaaa605c2a005c792a0e79aa,0x825caa725c79315c7929625c2a015c79,0xbfd33838b25c334b33b3a25c2a925c79,0x1133a3311333a1d2c66331e63353db33,0x2964f3eab1133e25c3abba15c66db1e3,0x1bce4c552c84848445a8489292964f0e,0x5c89705c0a105c890a874cad3c894b2b,0xf0a035c89e25c89bb5b415c429290a11,0xc30f4c3332e633366313db333db3e31c,0x3a33bbc15c66db3111333113a2d2cbf4,0x810dae4c1db180f10d2e851bb4e1035c,0x5c10dab111a1111a3d2ccf4c11f4c2e1,0x1c0efb440b6b4593b111cf1a11bb6b51,0x690e29497569ed3c73691efb40f1c4a8,0x5c69435c69335c47235c1e29769cd3c7,0x35c3734d2c66634343688635c7292953,0x6cb5520d13120d33db3db3120d235c39,0x31109e97e9746e96a0d120d3320da35c,0x829d35c1e949c35c5e91329b35c1a0d1,0x52b51b54129fb422d11e91a0d7e35c29,0x8a4c55825550e3c1295d2cfb4555f35c,0x5c1292988045c4c35c555d35c535be29,0x296d2c29445c454b81c29fb457d1e534,0x92988745c4645c53e29545c51e3cfa3c,0x2e3c647d2c4445b46b5e4c45c58a45c2,0x45c44e35c6444644aa4c974c04335c4,0x9b094b468055c443cf64482cffb4445b,0x9b9f099b07afb7817295b5b21b2e9329,0x5b145c09fb7fb71b21b2535c09697090,0x7aa1b209fb7aa0efb7255cfb7092cf09,0x5caaaaca1f1c0098bca756faa09ebfb,0x3b9b09aa095b245caaaa7a35caa09aa8,0xdb3e93e9368455caa09355c7aa09e45c,0xc1e9131333e97e9376663631bfde9329,0x313a655ce9333ae93e93617b3a761a45,0xc3ae9635c77ad2c3a163ae9663a3a676,0x355c73cf6db3116b345c3a3a113a1a74,0xbb5bb1bb13ab1117146755c13a7b3a3a,0x11a111b74c1a735cc9f12f1c1a391a29,0x11855c18b11a11a2b055c49bb8551a2e,0x391a8b10e1a8a67d51a955c1abb1111a,0xab111a11a1a835c1a3e3c11acd2c0e1a,0xb445554b1d1a1a755c11a1a1b8155c8a,0x455fb4854fb4b55c54a55cae2c05554b,0xe19e81c0e6b40ebb02b5d55c445c55c,0x6b4544596b4bb050019bb0bb000192b5,0x5c196b4400191939e55c559197b0e4b3,0xe5cf3cbb4265c4cbdd2c0555165c58f5,0x4665c4558465c2e547b5454bb44365c2,0x6b40500b3cbb00cbed2c55865ca9765c,0xd65c4c65c08a65c52b519965c454905c,0xb0e2cfe2c5554390505175c588e65c19,0x529004c85e0d297fd275cf3f755df3ce,0x2c2205003b22b20022588575c58375c5,0x2e0d57a05ccb21a2c20a2c2282e2eb1e,0xa75c722975ce0d22007875c822cb2283,0x4ca9ef3c2f2c75439365c5b55c5b75c5,0xe75c58c75c529bb2e5a0d2ba97b55500,0x2e2c8519e959a9e91a0d01f787d5a9a9,0x5ca9e9b05c1882e9f75c7ff3ce917fb,0x8185cbb12929645c585085c518529e94,0x5439785c5685ce9585c1485ca0d385c7,0xbb5585529885cbb55185529bb554eb55,0x5e55c5506d7b29bb5518558985c3940e,0xb3e2c875c5540df81c855520d40da65c,0x55085c555bb5bb55104c2b3c855520df,0x855e85c20d5588b85c40d20dc05c85bb,0xb5bb133ba95f2c754939b65c5eb5f85c,0xb592b519394cb51195c5095ceb5552b7,0x39439446b4859bb5b40bcb5394fb459b,0x39495c48295c40d44185c66f2c0582c4,0x75c09fcb3943944459595c59ab6b4394,0xc4bc75c6cb3900d304c3b3c40afd9f03,0x4895c00d8695cfb439b85ccb39444d05,0x12929888d95c5b282439c95c3988995c,0x75c219f4adb0465c07abcd24dcb51a5c,0xff4cca4c4a404c4b3caa2af6e2c1af24,0xa5caa888a5c24a88888ab8b1b985cfb7,0x66faa83d5b565c0c55c7a4aea5c4a88b,0xa85c0eaae05c4bd75c005c4a53f4a3fd,0x1b5caa0b5c4a3b295c29fa5c1bd85c4a,0xe535cb58255b5c52b5591b554b5c4a88,0x91acf2c7e2c5513fa91a3ad51d34dbb1,0x1acb8b3b395cbb2e51a551a7b55504ca,0x445a9a444d82e2984ebb557b5ca96b5c,0x604c5b3c2b575c29f9a49a40fd5b665c,0xc429291be85c9a4be75c105c9ada4c9a,0x511bb5c439ab5c9a80b6b5c9acb8b995,0x1c1f65ca9f55c6db5cbb8529cb5c3135,0x5c1e13a1585c19b331704c1df2c7a92c,0x5c6b1fb5c1eb5c18b5ca92b5ca95c1f8,0x6b1bd55c6a9d8d54d2c5c1111c5c310c,0x93aef2ce9f1b775c982c6b1a93a7dd6b,0x19b5c3a7b5ca9db7b5b495cab113a11a,0x165c555ccdeb54c5c5bb555bb3e53c5c,0x11aff2cf9fb75c5553c1c391a39175c5,0xc1a55db7bc95c1bbb51a1785c555904c,0x29493941b29fb44ab6b459393c5c1ab5,0x9496b69a04c10e2949cb56985c5c311e,0x9299c5c698c5c697c5c4bb129885c1e2,0x949643334b33b329fb46bc5c49ac5c12,0x3eb333be29bb1b04c333cc5c38333292,0x4964329fb461eb1e329298dc5c64eb33,0x29881d5c4eb33e2949c74c8fc5c32929,0x39e04c60d445b46b6e45d5c494d5c329,0x6d5cfb4441d5c4640e392e4047c5c439,0x21b2cb5819b4b4394439398d5c60d448,0xc5c0969fb09f04c0e9b08beb09295b5b,0xc096d5c092d5c09dc5c985c091b21b29,0x9d9aa1b20909bd5c092a0e09fb0989d5,0xcaad92aa85c0eaa09aa0097b0e8cafb0,0xd5c2aaa097d5c4b9b09aa093d5caaec5,0x61113a3a6afa31ed5c9e1aa09dd5cd9c,0xa1b88d5cebab113a111ac5c1113a3a11,0xb493e0b0ecb5cb5549cb5cb5bb1e13a3,0xd5cbb1bb1114949bc5cbb111a1a49490,0xb01949bb111a1a1bad5c391bbb549495,0x30519bb0bb0300192b50e4b31e6b40eb,0x8592b58b635919fdf4b36b457b6b46b4,0x5c30333573c003cfd5c5198b63440019,0x552e3555663331e5c34333855663330e,0xb44305bb0030103c55661e38882e5c65,0x198e5c37e5c46e5c02b51319522c3456,0x854e3673c503c6663030366ae5c59e5c,0x5c6858552e3520dde5c3ce5c3be5c385,0x2603c2053b22b20300220250f5c338ee,0x1322d93c83285cb21f5c27322822831e,0x30333665f5c8224f5c382f5c22002282,0x88f5c3337f5c36f5c333655663330e5c,0x306558cf5c1e38af5c6685552e3555,0x88ff5c025132fc4c3882ef5c935c3082,0x20d703c6663434366406c5306c2206c3,0x62e52e31e54e3120d506c36f5c3be5c3,0x655663331e5c3433366520d3320d606c,0x61e52e385520d706c3337f5c3ce5c333,0x55a06c20d1e38806c6]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_3 : List (List Nat) := decSt W_tab 475 [0x18e0d4e345,0x1ce05a751403e,0x1cdedf2c5de5c,0x2c2bb46e6017,0x51f517c8cc3825,0x2c2bb46e5c5c,0x51f517c8cc3826,0x2c2bb46779ab,0x2c2b87b04919,0x2c8a59ddd03f,0x5886587c6e96,0x3591822a2f6acbf,0x2c2b87b0e842,0x3591822a37c5572,0x2c2b883690f5,0x1cdedbfab5d4e,0x3591822a2f60d32,0x1cdedbfab5993,0x3591822a2f60d33,0x1cdedbfa476e2,0x1cdedc607c706,0x1ce057a9328e9,0x2c2b87b0495d,0x2c2b87b04942,0x2c2b87b04943,0x2c2b87b049ca,0x2c2b87b04996,0x2c2b87a97891,0x2c2b7ae2d84c,0x2c375528893e,0x583353c72795,0x2c2b87b05bd0,0x2c2b87b05bd1,0x2c2b87b05c58,0x2c2b87b05c24,0x17ce29debd,0x2c2b87b05b43,0x17ce29ed9a,0x2c2b87b05b44,0x17ce230ae9,0x2c2b87b05b45,0x17d4865b0d,0x2c2b87b05b46,0x2f8911bcf0,0x2c2b87b0d3d9,0x2c2b87b048f9,0x51f7801ef42919,0x2c2b87b0491c,0x535498eb93a34d,0x2ce925aeee05,0x2c2b87b048fc,0xe2fe3738d8ed296,0x7a56590bc64b0,0x51f4c4c416e7de,0x2c2b7ae2cf05,0x51f4c4c416e7df,0x2c3755287ff7,0x51f4c4c416e7e0,0x583353c71e4e,0x2c2b87a96fce,0x2c2b88ab9b16,0x2c2b87a96f8e,0x2c2d009aa378,0x2c2b87a96fb1,0x2ce925aeea54,0x2c2b87a96f91,0x7a56590bc60ff,0x2c2b87b048b5,0x2c2b87a96f4b,0x17ce1c1ef0,0x2c2b87a96f4c,0x17d47f6f14,0x2c2b87a96f4d,0x2f890ad0f7,0x2c2b87b0c14b,0x2c2b88b28179,0x2d0cb48000d8,0x645859bc77200,0x51f4c4c416e9ba,0x2c37552881d2,0x51f4c4c416e9bb,0x583353c72029,0x2c2b7bc28d57,0x2c2d5a0222b1,0x2d0cb4791a76,0x645859bc08b9e,0x2c2b7ae2d0e1,0x17c7b8d0a9,0x2c2b7ae2d0e2,0x2f7c44328c,0x2c2b87b16849,0x51f4c4c416ebaa,0x2c2b87b048cc,0x2c2b895450d0,0x51f4c4c416ebaf,0x2c2b87b048d1,0x2c2b87b048f5,0x53d9da40fbbfc,0x583353c72204,0x2c3755288401,0x2c37573e1793]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_3 : LevelNA s15_T 8 s15_d_8_3 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 4219 [0x40eab130eab852929114c34529fb4346,0x3c64962e31e6f06c52929e06c3884cf,0xb1e388116c76649016c13e31bb12e378,0xccb1e53773c903c496cb1e533963961e,0xb5553888616c39649516ccb2e5349416,0x5c60666873ca03c3e67b67b68b2e649c,0xb85c00d6664cf646666c4c3900d666ff,0xd8f16c6e16c391e6888a16c36396639,0xc07ae8d79cb55788326c38126c5b8322,0xc2ee5c2893c7969973cc03cda92f02e5,0xb806c09ff4c7c4c2a74a4bf7b3c796b3,0x27988a26c79888ab2b616c7c85cf05c2,0x97a792bd792a336c4a8136c79888d26c,0x6c005c79022c2a7979a2f791b3e5c07,0x16c2a2ad85c4aa35c015c792b906caa6,0xf4a6cf79736c7985cfb16c793436c4b1,0xc20d38c36c20ddb329b36c20da36c67c,0xcb0d491c44e5c45a20d8914920d58e36,0x105c8920d8c4cbaf4b6b2f5c0920dd03,0xc20de85c9a20d20d115c8920d2920d29,0xceb89446c20d346c89889b5cf2b4b216,0x95a89f8d89b46c0a20d8946c89888546,0x5c993c89122c0a8989591c890b5e5c48,0x4b316c0a9c4c0a9a5bfcaf894b6b2bfe,0xe46c9ad46c89c46c89eb7bd16c89320d,0x52e3db38156c33838f46c334b3593b33,0x333555333855333a73ce03c6553331e6,0x56c33356c33635533ab7beb726c66335,0x5c333b73cf03c6668e5c363331e65e34,0x6c66331f85c1e06c33a333111206c34f,0x5553ed39dcdeb5e584e51133ab7beb82,0x6c55f5c555c73c013c13939ae5c5fd5c,0x7beb9be16c3935111f06c51a55511140,0xb13ba91ebb1cb5137a949393961855ab,0x97cb09397ab197590b49bb1556c770bb,0x71096949cb5696bf7319b09113c69493,0xc69656c0b49416c13b5b81496b69514c,0x939396b56c49a56c1956c09856c69756,0x9c56c0bbb11ebb1cb5133ba9313c7a94,0x39a0dab19e56c593909d0b49bb1d56ca,0x14c1a0d0b213c2f56c113ca949394c1c,0xba9b35ca0d14982ba9d35ca9ab13ba96,0x66ca0d366ca988066c0b493b016c1493,0x4f7b6193963966639639666c49566c14,0x66c0e39e35c6039656c0e397bf6e73c0,0xc66c61e39b66c6888766c49639664390,0x777713c07a73b496b5b272cb5e93a0d7,0x4b766c616c709166c272856c7697d74c,0x5edd9176c727d9777076c7f66c779cf7,0xc2aaa74bc56cd9095c72a077b0ed97d9,0x6676c7dcfd9ccf788b866c3b4974b116,0xa0dc94949a0d2ba929cb5e937a0d776c,0x56ca0dc9195ca0d0a8bf09a0d813c45a,0xdb76cc9884b7b966c4b216c29c9295bd,0xdc9e76cc929a0dc9a0dd76ca0dc76ca0,0x56cc9e74ca14c0a4c95a0ec95c1cc9ec,0x4b1ba66cc949a0d4b316c0a824cc92b5,0x65113351313136186cc9086cc9f76c0a,0x11566c2e1a56c1117913c1166166ed67,0x53cb5cb5cb5bb1e15b2bccf7b66c6eb3,0x6cbb11f73ca13c49490b493e39349cb5,0x2b5b9cf390bcb54949666cbb114949b5,0x9cb5498290edb20e8b199b590ebb115b,0x1ebb10ebb1149bb117b13c49493e3934,0xe197b0e85985949bb115b2b676c7390b,0x93961e43e0403e5980e598b0e19286c0,0xb20e859859486c39386c644005959191,0xe44e01e5980e59859598b0e19586c0e3,0x59859786c39686c6440059597b193962,0x595982e59859598b0e197b0e3b20e8,0x5980b1393344005959194b3344330033,0xb2e544551e086e59ab0e197b0e3b20e8,0x7a0007ace02055886c644005959192,0xd979d9295cca2b007a0007a0007a07a0,0x4445ace4fb4b86cd9a86c79986cdbab0,0xbc9084cb98445a4445a4445a45a4445a,0xc8e63666d86cc9c86c89986cb95b4c92,0x666b1f66619d2e6886c666686c666386,0xaa86c2b7b6fa495cf9184cf9d13cd22c,0x6c0e39486c8eeb50b4939e86cfac86c6,0xe13c27f0e39c1f0e3929d2edb10e3978,0xc10dd86c8ab86c7b593b8a10d9910d99,0x43e0406e59ab0e19f86c0e6b40e19e86,0xe19196c39096c64400595919193961e,0x19193962e44e07e59ab0e19296c0ebb0,0xe6b40ebb00e19496c39396c644005959,0xc396644005959198b661e43e07e59ab0,0x9661e43e06e59ab0e6b40ebb00e19596,0x83298b5e593939696c64400595919193,0xbb0fcf574f32929cfd25959eb31ecb28,0xdaf000123c8e039000a96c0004000ab0,0x766ca16c6d5c695c2cf215c00484c000,0x7a03a6c02a6c01a6c00088888b96c20,0xab0866cb16c7d5c795ce45c315c7a07a,0x9444aa6c44404445b46b488888bbcfd0,0x444415c47d4c584c9bfeaf44223c8e43,0xc4448885b7bb96cfb4966cc16c44995c,0x84ca24cfaf5a45a45a41b6c40b6c4fa6,0x8b6888bb7bc96cfb45b4a66cd16cfbf6,0x83c3af9e68b6c6467b6c6066b6c67b6,0x6c66660da95c3cf66660d784cb24c666,0xbb6c6ab6c669b6c60d5b3b7bd96c36b6,0x84c183c423c6696c6396c6096c6cb6c6,0x988b5b3b7b4b74f67b68d5cb95c9d4c8,0x3c7e39fb6c3963940e3900ebb59ab193,0x39055c60d3939984c39c24c60d283c52,0x6c60d5b3b7bf96c50e39e16c0e39c95c,0x496c39196c2c6c391c6c390c6c0e39db,0x9155c515cd24c0bf383c623c39596c39,0x7b6b48599e193b2b5b3b7b5bfcfbb593,0x9c66cf16c1e420020240192b50e4b319,0xc6c222cb223b22b28883c6c4402590e1,0x7026c09f95c09815c5e23e0222db2227,0x205b25b1e202889c6c78c6c1b2200cb2,0xa5c1b25b269dc6c5b1e2db0cc6cdb00,0xb4e23b22b280d6c2b9b069fc6c69ec6c,0xc2200283311335e200330022db22229c,0xb2db04d6cdb0205b1e25b202113382d6,0xb06986d6c69326c2b1b2695d6c5b1e25,0xad6c599d6c0791c011f39d208d6c6979,0x26934f35b2234f69483c2db028fbb059,0x98426c091a5c5b69bd6c09e9915cad4c,0x9fd6c094c3c2a96c06b69ed6c58cd6ce,0xe6c222cb3e23b22b281e6c1bf690e6ce,0xe6c784e6c2200222e578b5e2551e0223,0xc5b1e25b25b2db00202225b25b202556,0x90390fb206989e6c9b0698e6c2b097e6,0xebb11cb5db2249bb12120b199b590e4,0x11ce6c09094c239049eb30e82949be6c,0x1b2209aa2b9b009de6c2b09cb2291ebb,0x6c092d6c299b098c6c094b45aee6cfb7,0x9e24c09aa0909833c0e094adeb09094e,0xc099b098fe6cb96c093a5c090cfbd4c0,0xab93f6c092f6c091f6c09aa8bb909133,0x2d09ce6c095e6cb9fd6c093d6cb94095,0xbf09f24cb96c3c8bb938fb976f43db93,0xe98884f6cc96cb92098cf626ccd4cb9c,0x73c6c69f6c7fb72278f6c6970736b322,0x744f777933c71fd779170e6ce973373a,0xc74b4f6cd96c7826c7c15c7294c034c7,0xbb67ef6c7df6c7cf6c7bf6c7f9737044,0xad49d797d4b11b6e6c73a5b9c6c74c6c,0x5cdd4c73b54f583c72b633cf96f1cf95,0xa54b8224988b4bfe6ce96c6b279d5c4a,0xb5c6c397307c09207c224a107c69d907,0x3c9948f53d3b4949ae6c55991e6c11a3,0xa5ced4c5b99494c4aafd134c2a683cb3,0xc5407c0b997b6f6cf96c9cf926cad5c5,0x996c6c992b998888807c998607c99507,0x996ad63d99a7d998b8d6c1991a4bbc6c,0x15c234c993b3c3c783c993b733c9986f,0xcaa1e24b1b5b0f6c0a6cbb2d07c255cd,0xe07a007a03e2022017c222f07c222e07,0xd9317c78117c002b222779d96a5c72b1,0x717c000617c5e02517c02002022417c,0x3b2f66ca26c097a5c09e15c00817c00,0x22f17c222e17c22202228888917c9b1e,0x1e27b26c09aa5c09325c3e01e2aa220,0xab5b2427c5b2aa220288127c7027c9b0,0xcaaaa09aa09f1c0a6f00527caa8bca00,0x76cc26caa69727caaaa69627caa09ba5,0xa1e20222888827caa69aa091a6c0cb20,0xaca5c72b3e022e27c3e2d27c222c27ca,0x2517c02237c2a137c78f27c001e27792,0x437c0e91c031f337c5b2e27c22427c5b,0x5caa69737c0909425c0af1c008537c7a,0xa6c02c3c2176c69888837c78136c09da,0xaa22202228e37c8f6c69d37c7c37c092,0x6c4abd5c4a7525c3e0147c5e2047c222,0x5b25b202547c4a447c78247c001e2733,0xa5c092a007bd90d90d90d9147c22337c,0xdb2176c69747c0bd92aaa69647c0909e,0x2b2107c69a47cd9947c2a847c093a6c0,0xdc6c23e02202db2222c3c222cb2223b2,0x436c09fa5c09625c227e6c2225d6c222,0x9033c1b209d47cd07cc47c7b47c9b007,0x9117cf47caaaa09e47caaaa9b0ca7a0,0xfaa097adeb09247c09f27caa09027c09,0x5cfaa091b5caaaa09825caaca58fcab6,0x557caa457caa888057c4a6c3b9b09acf,0xa1c3b5bab037c5b217c757caa657caa,0x86c29b47ccfdaabcf636ce22c68f9c1c,0xa79c57c70797a72bf727888857c5a6c9,0xd37c7137c7827c7a17c7e57c79d57c7a,0x55c7925c792a79ac1c7c6f797ed792a7,0x2a6b057c6a6c7937ccf76cf792a2b5c3,0xedd1d3b447c6b4b6b317c888888882df,0x6c74fc47ccfd867ccd5c3b5cf22c78f8,0x90d97bd9b84c4a2d98eb6b157c7a6ca8,0xa6b4bc17cd9d67c4ac67cd9eb4ab67cd,0x88fd937fd99edd9a47cd9547c4ae37c2,0xfd97cf4add5cd94b5c4a455c2a032cd9,0x888883b967c2a6b257c8a6cd95d07cdc,0xa25c47fb2faed8ddbb5b6b4b7b417c88,0x6b357c9a6cb86cfcfd47ccfd677c555c,0x859197b19bb02e19297b197b0e199b2b,0x19776ca36c2e291e02907b192b50e4b3,0x1e0297b3b22b1e2888777c292900590e,0x7b36c1ecb22822832cb2cb1e229cb229,0x77c44a1c0efb4dfd88b77c729cb1e200,0x4c2e9f77c7e9729d33cfb4002c6b459e,0x95087ce98e36c0e2964f1e2964f29769,0x8287cbfde93dfe92929e47c7aa6c449e,0x7c0ebb11297b199b590e4941b29fb439,0x6c39449eb349bb14981e2981ecb24948,0xc4b4fb33a32929e91ebb112929f47cee,0x33a73a777c68887c29eb89787c3a8587,0x4cac3c3ae33c6ad6f3a891a93df7b3a3,0xcba6cecf146c3a8b5c0e3a035c893a33,0xa3ae87c3a8c87c6ab87c30e3aa87c057,0xa9bd10e3ab77c0e3a877c3a63a8f87c3,0x4c794c3a3af33c3a6a102c3a3a8ad3a6,0x8197c157cfe6c0df6a290e3a9b5c3afd,0x9291a497c1ac9397c4b4db51a5292949,0x9491a551a287c1c77c1a977c398597c2,0xc9a1a1a0a0e4c894c1a4af8a98f1ac94,0x491a197c257c1df976c246c1ac91aab5,0x91a8b97c1a1aa97c1a8897c8a797c51a,0xd1a8a64d387c1a11ad77c0e1aa77c1a3,0x1a534cbc3c1a1a143c1a8a6a1c1a1a9a,0xe296ba87c357c0f6cea6c8a290e1a1cf,0x440a7c444f97c444e97c5e42929d97c5,0x57cb91e42929b76c346cb9994cb9cc3c,0x4402c49a1c44bb4b44096e298881a7c5,0x4e4cb96a7c09734cb95a7c8bb98bb94b,0xa7c8c6c091f6c09fa6c42929c76c446c,0xca7c46bd474dba7c5e29d97c29298887,0xcb94c734c88da7c634cec3c4502c445a,0xc0b6c42929e76c880b7cd76c8946c2e4,0x29ba7c3e2986b7c787c883b7c657c2f6,0xb7cc9c94c834c0a445ac94c94c94c90e,0x2929e76cc9ab7c0ac9b46c0a4e4cc988,0xa497cc9cb7cc9bb7c0a757c3f6c1b6c4,0xc7c0afb7c898db7c4895a89e25c89293,0xa3a83b7c3a897a7c3a1a7c891c7c890,0x4c8934cfc3c890a8957f89c2f890dd89,0x57c4f6c2b6c8933af76c0ad46c890ad9,0xa8a7c3a2a7c3a8888883c7c3a2c7c0a8,0x9ac7c5e4ce94c132c602c1dd42dbb7c3,0xa29c98bc7c957c5f6c3b6cc86c74fbb2,0x9afc7cc9ec7c9adc7cc94c95ac96b5c9,0xcb7cc91a1a6b7c1a9a7c1a3a7cc90d7c,0xbf9ac34c0a232cc9702cc967fc926dc9,0x6f6c4b6cc951a086cc9e46c9a6e4cc9d,0x7c1a4a7c1a8888881d7c1abc7c0aa57c,0x8d7cd34c0d3c23fd2f59d84d7b7c1aaa,0xe198b2c7cb57c7f6c5b6cd86cfcf1a29,0x433003300192b585919197b6b40ebb09,0x37b3ae99d7c6e9611334400590e4b334,0x913e931e93337636313e91e361e1ad7c,0x9b09243c69dd7c198bd7c7b61db7c76e,0x6636b669d76fd7c49ed7c855b2e34ce9,0x6c31bb5ce931169e34ce933883c093b1,0x1f34c3eb7c098f6c696b6c62c3c3b135,0x322cb281e7c7e20033003b22b2220e7c,0x7e9661133fb7c587c1e2003311332288,0x9131e9333e937636311e3e936113a3e9,0x9293ae927243ce9193e7c7b61687c76e,0x310a4ce9378443c1663bed3a676bb85e,0xac57c77b6c629e91456c311cb5c3ae93,0x55bb55825552b51b54e7c1655c3787c3,0xe53355113551137643c55613d1f676cb,0xeeb331e655130c7c887cd57c78b6c61,0xceb33835e7c30eeb33a83c743c4b33b3,0x7c987ce57c9f6c664e3db36e7c349db5,0x7c1110e7c111db8e851bb13349eb331c,0x11b83c843c77f111e1f10d36d10d114e,0xa87c2dfaf6c9b6c10d31755c111144c1,0x636366338e7c11e63a6667e7c6662c7c,0x7663b3661eb5c11a4c7943c13e639e7c,0x31e646d663e3633ae7c14c7cb87c267c,0x3664b31e1f9a43c331333ce7c333be7c,0x115c7c6a367c7b3]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_4 : List (List Nat) := decSt W_tab 475 [0x2c37552883c2,0x2c3a60838a10,0x2c37552883c7,0x392243e9d04f,0x2c37552883eb,0x53d9daa6c25be,0x2c2b87b048b7,0x2c37552883ae,0x3b5689e558,0x2c2b87b13bc1,0x2c2b87b04916,0x2c2b88c3b836,0x2c2b87b04921,0x2c2b87b048ed,0x2f517bd6def9,0x583353c72435,0x5833558a1592,0x583353c7243d,0x583552d702a9,0x583353c72448,0x5c996071416e,0x583353c72414,0x62f9f575fee7a,0x2c2b87b048b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_4 : LevelNA s15_T 8 s15_d_8_4 := levelStepA_fast (nl := 1993) (nx := s15_x_7) (decHints s15_P 994 [0x12f7c12a4c7b3a1f7c5afe9888de7c66,0x16ced656d7635f7c13e94f7c33363f7c,0x6c61bf30e6ce91fb5c113a4cc83c737d,0x661e34f7c1e36f7c16c7cc87cbf6c7ab,0x66831133133387f7c331176af1e63363,0x7c75afe989f7c66117c7cd87c33cf6c7,0xbd3a6763cf7c13a333e936110c5ce9bf,0x6c6bfd33dfe9111c5c14a4c78053c163,0x33631e6333a3e3df7c1e87c3a467c7bb,0x67cdf6c66db333131e133ef7c33a3a66,0x9e7c6110c5c1112a4c1116611333a3a5,0x3e17253c1665f6761333cf7c135f7c13,0x3634e615e3118c7cf87c667c7cb6c653,0xe3008c312c5c133ff7c3111e83c353c3,0xbf34b33b333119c7c097c767cef6c661,0xc3337453c6663331e63353db3bfd3831,0x2e1ac7c3a867c7661333113a33311ad7,0x1ffa73dfa7e13a111208c111108c1613,0xa51113c5c111ebf1f83c553c11802c1f,0x8c1308c111bc7c197c967cff6cdb6cf,0xbdaad89dabd1df7c16f7c1ae7c508c14,0x67c007ceb6ce86cfcf174f1093c653c4,0x591e4b3197b6b40ebb08e19cc7c297ca,0xb59cb55108c14400590e2b2e544551e0,0x110969cb53efb249bb1eb38290e8b199,0xc7c09107c69390b0ecb5cb51149cb551,0x832cb2608c6e2551e03b22b222cb511d,0x59cb55208c1ec7c397c1e2002e57881e,0xa24fcb53e1b2949bb1eb3db20e8b199b,0xc207c391b2949bb8549cb55111cb5111,0xb33db33383334b33b3cb511497c1ab67,0x4c5c53349cb533193c7af49cb5331e6e,0x970bcb533fc7c597cc67c307c663e349,0x85825851117a53c552b51b51393975f3,0x110d7c697cd67c7fb6c3935e5bb58511,0x5cb549eb5510e491a0e49708c0ecb1e5,0xe1293cb53c139395bd393915f39eb5cb,0x55112d7c797c077c507c39bb1b549bb1,0x9c53c55eb555eb555eb53eeb5eb2e5eb,0x8c13d7c8a177cab5539ab2b58b19b19,0xcb549808c555bb10e491a0e490b0e493,0x8607c390bcb549bb2e1393cf53c3eeb5,0xeb599eb5908c555808c1e5114d7c897c,0xc8558555a08c59b199063c992b99eb55,0x408c15d7c997c55807c990c6cfb25855,0x9491a555cb5bb10e49b08c0e490b0e49,0x7c907c390bcb549bb2e11a163c3eeb54,0xeb55eb51a3b8aeb551a3e511a97c1a27,0xbb555851a1444c855c08c51a263c1a8a,0x90b0e49508c8551a1a377ca07c1c6c1b,0x5554949908c549eb5491a0e49d08c0e4,0x7cb07c39393549bb1e1493c363c3edb8,0x51393902f3999ddb85e5116d7cb97c47,0xc6ceb1e5851185585111593c463c55eb,0x25cb52b51b555117d7cc97c577cc07c2,0xcb555111a563ccb5553eeb5535bb5cb8,0x118d7c1a677cd07c390bcb555cb55511]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := ((s15_d_8_0 ++ s15_d_8_1) ++ (s15_d_8_2 ++ (s15_d_8_3 ++ s15_d_8_4)))
theorem s15_l_8 : LevelNA s15_T 8 s15_d_8 := (LevelNA_append (LevelNA_append s15_l_8_0 s15_l_8_1) (LevelNA_append s15_l_8_2 (LevelNA_append s15_l_8_3 s15_l_8_4)))
def s15_x_8 := toC16 s15_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_8 : 447 = s15_d_8.length := by decide +kernel
def s15_d_9 : List (List Nat) := decSt W_tab 475 [0x2c2b87b048db,0x2c2b87d62b39,0x2c2b87b048d3,0x2c2c3430a2c9,0x2c2b87b048c1,0x2e58941f5b34,0x2c2b87b048d6,0x477afaa45f379,0x2c2b87b05963,0x2c2c0ddcc1f7,0x2c2b87b07538,0x2cade2527950,0x2c2b87b06485,0x2d5d5b7631348,0x2c2b87f1b601,0x2d3c1d96c49c,0x2c2b87d2b9e0,0x70b7395913a83,0x2c2bb46e600d,0x1cdedbfab5d44,0x2c2b87b048ba,0x17ce29dec7,0x2c2b87b048b5,0x17ce29db0c,0x2c2b87b048b6,0x17ce22f85b,0x2c2b87b048b7,0x17d486487f,0x2c2b87b048b8,0x2f8911aa62]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelNA s15_T 9 s15_d_9 := levelStepA_fast (nl := 447) (nx := s15_x_8) (decHints s15_P 1303 [0xd3e59c3d5959b3d0e5961d0e598b0e59,0x1d688f1d01e59396398e3d60d3d06047,0x1d8591902d5919f3d59c3d59597bd399,0x88b1d19867d7b1957d42814d28bd288a,0x4d49bd19dfd2a7d59832d454d4834d19,0x3d595984f0e5941d0e59abd0e5988886,0x629bbd29639852d629c7d1e598b5959f,0xb595985994d3992d682d29872d1e5939,0xbd0b4d2929a2d2929a4d29ffd8598598,0x7d0d4d598ebd292994f0e29dbd3e290c,0xe59f7d8b1e598e7d1e59888fbd1e29d,0x3982cd3800f5959b2d1e5902d595905d,0x8d39c2d38884cd1e593925d33983cd3,0xb1d1975d0060855d859b2d5959859859,0x938d1928d6d2d645cd7b1918d446085d,0x5930f0e5988f2d19b5d6e2d4a5d095d5,0x5c4f6eb540f688c5d5e5948d0e598b0e,0x859a1d8598cd560f688850f1e59eb5eb,0x1903d04988d0109bc5d595955d859ffd,0x1988f5d149e5d17b1998d449c1d4134d,0x98f4f19acd4970f1c8d49cd0b8d5938d,0xbcd8bd5dcb00fa4d29c7d8ab47d880f5,0x3d298843d29888809d2933d298888888,0x15d298b590ecb20888859d2988888886,0xe2989d2ecb2879d256d2933d29058d0,0x3b388876d1e292dd2b0f0899d292915f,0x9d186d3293dd51d31663b4d68bd6c9d6,0xad3f9d61e0f318e9d31888fb56d09dd,0xb1d2ab002cd052d14d205dd12ad38888,0x84adcb2888801f2bb88eb79d2ecd040f,0x35f1b5889dd288888ad28dd0d1d28888,0x529cdd23d588d5bba4f9b62ddbd3d888,0xdd5ddd58888a3dabb6d73d19d841f86d,0xab049390390fb201ed5888888fad588e,0x28882bd498a1f188a3d01f21229d34d2,0x45f1889ed28ed0d1d288b1f1496ed1cb,0xd51d31663296ced63b344d6e1f2d1f49,0xbd292975f14bd31ead83d32939d8883b,0x1c18df37df29251c3885df6112f32985,0x943dfb4c4f298b59fb43cd0efb4e3d55,0xe295bd2929bb61f2929651c29cbe9d2,0x832f292988adf429298951c29298751c,0xb10f29bbd88842f1b554de1d8ddf2929,0xbd52ed5eb25f29849d8661c23d5c1d5b,0x9171c58888885f5a61c0e2902f8861c4,0xe8b5929493941b29fb439d5f588271c2,0x71c29bb1a61c4e29671c2949ddd5ad11,0x2972f4962f1292988e5f42929871c297,0x63de5d85625d38806f63b3ebd632d629,0x81c4bd36ed85fbe0f3888181c86d399d,0x888a81c6836f1185f57b12f38681c295,0x939d2d39c4d3997d390fd566f3f81c38,0xd49892f49edd21f166d90f38d9b590b4,0x8691c39836f129498491c4995f9df1d1,0x9b6f0e59e91c59a6f4996f49b91c1888,0xe59d4d0e59a7d2e59c6f0e590a1c0e5,0x2f03964a5f46071f06016db8d0e5995d,0xc598a1c597a1c598d6f394a1c63a1c4b,0xfb9bdedabfb8edfdd8ddfbfbfcd599a1,0x22984b1c23b1c02b2888888886bd59ab,0x50f04cd0cbdfd2f1d0889b1c2886b1c,0xbeedabfb9ed280bd8ad284dd2dd281dd,0x20fcbefd8888888888888fbc2f0abfb9,0x8bb2f6bdac1cabfb9bfedab6dfdbcbdb,0x7f0e292d1c0e291d1c8b59298888837f,0xdfb4d4f435d292982dfb471d97f0e298,0x29271c0e297df29fb1bd9add6d292959,0xd1c299d1c298888bdbdbe2f4abd81c29,0xad1adcbdbcb45d64d81d4fd29bd1c29a,0x888fbdbdb9b3a1c6bd29abe81cfb81fa,0xb7d6f7f3e7f1db3884e1c3881e1c37b6,0x3191f893d2ad3bb69d16b5d6c2d3fbd6,0x16b6bdbdbf2f6b91c166f31b5f88b8df,0xdbba0fcb60fcbbb74d91d8888888808f,0x1c6b6bdbdbab4a1c6bd2f1c6bc5feb0e,0xc8bb58f1c4948f56f1c4938f5594983f,0xacd498cd56cd39e4d3942d39af1c59f1,0x572f49d5f5ddf1d1f491ed5f6d1bb36d,0x88886b3f1c16b6bdbdb03f3996f490fd,0x51c07d5ddbb46deb08ddbab84d7bd888,0x9b7b6b6bdbdbbbd6f6bd302cab5]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
def s15_x_9 := toC16 s15_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_9 : 30 = s15_d_9.length := by decide +kernel
def s15_d_10 : List (List Nat) := decSt W_tab 475 [0x17ce29debd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_10 : LevelNA s15_T 10 s15_d_10 := levelStepA_fast (nl := 30) (nx := s15_x_9) (decHints s15_P 30 [0x8888888888888888888888888888861d]) s15_cfg s15_l_9 s15_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 11 := lowSearchA s15_B s15_l_10 (by decide +kernel)

def s16_T : Nat := 361738227458013040
def s16_R : List Nat := [0,1,2,3,4,5]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,5,21),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (3689348814741910323,11,[3,2,5,0,4]) := mkSliceA (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceDA := [(3689348814741910323,11,[3,2,5,0,4])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[4,5,6,8,9,12,26,40,45,50],[0,1,7,11,18,21,34,36,37,44,47,51,54,61])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,32,64,256,512,4096,67108864,1099511627776,35184372088832,1125899906842624]
def s16_QM : List Nat := [1,2,128,2048,262144,2097152,17179869184,68719476736,137438953472,17592186044416,140737488355328,2251799813685248,18014398509481984,2305843009213693952]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 16383 10 14 16384 (ofL [72061992352890881,4503874522055680,64]) (ofL [1152921504606846975,1152921504606846975,1048575]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_11 : List (List Nat) := decSt W_tab 475 [0x28b8628702745b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_11 : LevelNA s16_T 11 s16_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1afe0]) s16_cfg (LevelNA_nil s16_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 12 := lowSearchA s16_B s16_l_11 (by decide +kernel)

def T_raw : Nat := 361738227458013040
def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s16_B (by change LowNA s16_R s16_T 12; exact s16_L) h hlt

end PEqualNP.Outside.V_meta_129796__k12

theorem PEqualNP.Outside.V_meta_129796__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361738227458013040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361738227458013040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129796__k12.upper, PEqualNP.Outside.V_meta_129796__k12.lower⟩
