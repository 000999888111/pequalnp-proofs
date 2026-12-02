import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130272__k12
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
def W_tab : List (List Nat) := [[0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0x8888888888888888,0xf0f0f0f0f0f0f0f,0x7777777777777777,0xff00ff00ff00ff,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffff0000ffff,0x8080808080808080,0xf8f8f8f8f8f8f8f8,0xf0f00000f0f00000,0xff88ff88ff88ff88,0xff000000ff000000,0xf000f000f000f000],[0xfff0fff0fff0fff0,0xffffff00ffffff00,0x8888000088880000,0xf0f00000f0f0000,0x808080808080808,0xf7f7f7f7f7f7f7f7,0xffff8888ffff8888,0xff0fff0fff0fff0f,0x3333333333333333,0xf8f88888f8f88888,0x7777000077770000,0x5555555555555555,0x7070707070707070,0x8f8f8f8f8f8f8f8f,0x8800880088008800,0xfffff0f0fffff0f0],[0xf080f080f080f080,0xff0fff00ff0fff00,0xf0fffff0f0fffff,0xf888f888f888f888,0xff0f0000ff0f0000,0x707070707070707,0x7f7f7f7f7f7f7f7f,0xff77ff00ff77ff00,0xf0f08080f0f08080,0xf7f70000f7f70000,0xff77ff77ff77ff77,0xf0f0fffff0f0ffff,0x7700770077007700,0xf8f80000f8f80000,0xff80ff80ff80ff80,0xff770000ff770000],[0xff08ff08ff08ff08,0xf000f000f000f00,0xffff0f0fffff0f0f,0x77007700770077,0xfff0ff00fff0ff00,0xf8f8f0f0f8f8f0f0,0xf000f000f000f0,0x8080000080800000,0xff0f0f0fff0f0f0f,0x8888ffff8888ffff,0xf777f777f777f777,0xf0000000f0000000,0xfff0f0f0fff0f0f0,0xeeeeeeeeeeeeeeee,0xf700f700f700f700,0x8880888088808880],[0xff888888ff888888,0x88008800880088,0x777077707770777,0xf800f800f800f800,0xfff00000fff00000,0xff880000ff880000,0xff000000ff0000,0xf000f000f000f,0xffff0808ffff0808,0xffff0f00ffff0f00,0x7777ffff7777ffff,0xfcfcfcfcfcfcfcfc,0xff88ff00ff88ff00,0xff00ffffff00ffff,0xf0f08080f0f0808,0xfff0fff0fff0fff],[0xf000ff00f000ff00,0xfff8fff8fff8fff8,0xaa00aa00aa00aa00,0xf0f0f000f0f0f000,0x88ff88ff88ff88ff,0xa0a0a0a0a0a0a0a0,0xf8f0f8f0f8f0f8f0,0x7070000070700000,0xffff00ffffff00ff,0x707777707077777,0x8800ff008800ff00,0xf0fff0fff0fff0ff,0x7777770077777700,0xffffff00ffffff,0xf0ffff00f0ffff,0x8f8f0f0f8f8f0f0f],[0xf0f7f7f0f0f7f7f,0xf7f7f0f0f7f7f0f0,0xf000ff00f000ff,0x8f8f88888f8f8888,0x8f8f00008f8f0000,0x8000800080008000,0x808ffff0808ffff,0xffff8080ffff8080,0xf7f0f7f0f7f0f7f,0xff00f000ff00f000,0xffff7777ffff7777,0xf7770000f7770000,0xff007700ff007700,0xf0808080f0808080,0xf7f77777f7f77777,0xf0ff0000f0ff0000],[0xecececececececec,0x7770777077707770,0xf8888888f8888888,0xff000f00ff000f00,0xf070f070f070f070,0xf0f0f000f0f0f00,0x8f0f8f0f8f0f8f0f,0xfafafafafafafafa,0xcc00cc00cc00cc00,0x88ffff0088ffff,0x8888880088888800,0x8808880888088808,0xf0fff000f0fff00,0x8080f0f08080f0f0,0xf700f700f700f7,0xff008800ff008800],[0x8888808088888080,0xf7f0f7f0f7f0f7f0,0x8800000088000000,0xc0c0c0c0c0c0c0c0,0xeecceecceecceecc,0x2222222222222222,0xdddddddddddddddd,0x8787878787878787,0x7878787878787878,0xff70ff70ff70ff70,0xf080f080f080f08,0xff8fff8fff8fff8f,0x7777707077777070,0xff777777ff777777,0x77ff77ff77ff77ff,0x8f888f888f888f88],[0xa8a8a8a8a8a8a8a8,0x888088808880888,0xff70ff00ff70ff00,0xff0f0f00ff0f0f00,0xfffff8f8fffff8f8,0x8080888880808888,0xfffff000fffff,0x4444444444444444,0xbbbbbbbbbbbbbbbb,0xff808080ff808080,0x8800ff008800ff,0x8ff08ff08ff08ff,0xffff00f0ffff00f0,0x8080ffff8080ffff,0xf0800000f0800000,0x7070f0f07070f0f0],[0xf0f0f000f0f0f,0x3300330033003300,0xf0f0f000f0f0f0,0xf00ff00ff00ff00f,0x707ffff0707ffff,0xf8f8fffff8f8ffff,0x808888808088888,0xf8f8f888f8f8f888,0x88f888f888f888f8,0x8f008f008f008f00,0x8880808088808080,0xf0ff0f00f0ff0f0,0xfff00ff0fff00ff,0x7f7f00007f7f0000,0x8f8fffff8f8fffff,0x77777700777777],[0xfff88888fff88888,0x1111111111111111,0x5500550055005500,0x8f0f0f0f8f0f0f0f,0xffff0088ffff0088,0x7070f0f07070f0f,0xf0f0fff0f0f0fff,0x8888080888880808,0xf0f8f0f8f0f8f0f8,0x80f080f080f080f0,0x808000008080000,0xf780f780f780f780,0xff8f0000ff8f0000,0xff0fff08ff0fff08,0xff00ff00ff00ff0,0xff800000ff800000],[0xf8f8f800f8f8f800,0x70f070f070f070f,0xfff8f8f8fff8f8f8,0x77ffff0077ffff,0xfff8f0f0fff8f0f0,0xf080f000f080f000,0x888f888f888f888f,0xf8880000f8880000,0x7000700070007000,0xbb00bb00bb00bb00,0xee00ee00ee00ee00,0x88ff880088ff88,0xf00ff000f00ff00,0xf7f70000f7f7,0xfff8ff88fff8ff88,0xf0f000f0f0f000f0],[0x777f777f777f777f,0x8088808880888088,0xf8f0f0f0f8f0f0f0,0xff80ff00ff80ff00,0xf0f07070f0f07070,0xf3f3f3f3f3f3f3f3,0x1313131313131313,0xf3f0f3f0f3f0f3f0,0xff7fff00ff7fff00,0x8f8f80808f8f8080,0x8877887788778877,0xff08ff00ff08ff00,0x777777707777777,0xf7777777f7777777,0xff88ff00ff88ff,0x77ff00ff77ff00ff],[0xf00ffff0f00ffff,0x707000007070000,0xf8f00000f8f00000,0xf8f08800f8f08800,0x8080800080808000,0xff88f080ff88f080,0xfff80000fff80000,0x70f070f070f070f0,0xf0f7f0f7f0f7f0f7,0xfff0fffffff0ffff,0x8880880088808800,0x7700000077000000,0x7f0f7f0f7f0f7f0f,0xf8f0f8f0f8f0f8f,0x7f7f0f0f7f7f0f0f,0x7707770777077707],[0x7077707770777077,0x7070777770707777,0xaaa0aaa0aaa0aaa,0xb3b3b3b3b3b3b3b3,0xf500f500f500f500,0x55ff55ff55ff55ff,0xfcccfcccfcccfccc,0xeeaaeeaaeeaaeeaa,0xf5f5f5f5f5f5f5f5,0x3030303030303030,0x7878080878780808,0x8787f7f78787f7f7,0xf8f80808f8f80808,0xf7f78080f7f78080,0x878087808780878,0xf787f787f787f787],[0xff770077ff770077,0xff070000ff070000,0x7777888877778888,0xf0700000f0700000,0xff777700ff777700,0xf8008800f8008800,0xfffff080fffff080,0xff88f888ff88f888,0xff07ff07ff07ff07,0x77777f7f77777f7f,0x8888008888880088,0xf888f000f888f000,0x8880000088800000,0xfff08880fff08880,0xfff0ff80fff0ff80,0xff0ff000ff0ff000],[0xf00ff000f00ff,0xf8f8f8f0f8f8f8f0,0xffff7070ffff7070,0xffff8f8fffff8f8f,0xff8f8888ff8f8888,0xf0f000f0f0f000f,0xe0e0e0e0e0e0e0e0,0xb0b0b0b0b0b0b0b0,0xf4f4f4f4f4f4f4f4,0xf300f300f300f300,0xc8c8c8c8c8c8c8c8,0xfa00fa00fa00fa00,0xeaeaeaeaeaeaeaea,0xfc00fc00fc00fc00,0x33ff33ff33ff33ff,0x5050505050505050],[0xf808f808f808f808,0x70f0f0f070f0f0f,0x7788778877887788,0xf0f70000f0f70000,0xff0f0808ff0f0808,0xf777f700f777f700,0xfff70000fff70000,0xf7007700f7007700,0xff080808ff080808,0xf7f7f700f7f7f700,0xff000000ff00,0xff007700ff0077,0xff08ff88ff08ff88,0xf880f880f880f880,0x7f7fffff7f7fffff,0x80ff80ff80ff80ff],[0x7ff07ff07ff07ff,0xfff8ff00fff8ff00,0x88888800888888,0xf870f870f870f870,0xf800f800f800f8,0xff88ffffff88ffff,0xf7f7fffff7f7ffff,0xfff7fff7fff7fff7,0xf0000000f000000,0x777777ff777777ff,0xfff7f0f0fff7f0f0,0x7f777f777f777f77,0x7f7f77777f7f7777,0x77f777f777f777f7,0x7070ffff7070ffff,0x80f080f080f080f],[0xf070f070f070f07,0x8080f0f08080f0f,0x7f007f007f007f00,0x1133113311331133,0x5757575757575757,0x44ff44ff44ff44ff,0xf5f0f5f0f5f0f5f0,0x3232323232323232,0xd5d5d5d5d5d5d5d5,0xdd55dd55dd55dd55,0xfaaafaaafaaafaaa,0xf555f555f555f555,0xddccddccddccddcc,0xff80f080ff80f080,0x7f7f08087f7f0808,0xf8f888f8f8f888f8],[0x8f808f808f808f8,0xf707f707f707f707,0xf077f077f077f077,0xf00f0000f00f0000,0x888ffff0888ffff,0xff0f0000ff0f0,0xf00f00fff00f00ff,0x7f007f007f007f,0xff008000ff008000,0x8f808f808f808f80,0x80008000800080,0x8000ff008000ff00,0xf8000000f8000000,0xff00f800ff00f800,0xf8fff8fff8fff8ff,0xff778800ff778800],[0x800080008000800,0x8f0f88008f0f8800,0xff8f0f0fff8f0f0f,0xf080ff88f080ff88,0x7700ff007700ff,0x7700ff007700ff00,0x8808000088080000,0x88f800f088f800f0,0xf0f88880f0f8888,0xff0fff7fff0fff7f,0xfff0f8f0fff0f8f0,0xff0f8f0fff0f8f0f,0xff0f8808ff0f8808,0x777000007770000,0xf777f000f777f000,0xfff00f00fff00f00],[0x8880fff08880fff0,0x7770770077707700,0xf0f80088f0f80088,0xff77f070ff77f070,0xff8f8f8fff8f8f8f,0x7770707077707070,0xff707070ff707070,0xf0707070f0707070,0x8f8f8f0f8f8f8f0f,0x7070700070707000,0x8f8f8f008f8f8f00,0x8f8f8f888f8f8f88,0xfff7ff00fff7ff00,0x7777070777770707,0x7777007777770077,0xf070f000f070f000],[0xfff0f7f0fff0f7f0,0xf0f07070f0f0707,0xff080000ff080000,0xff0f0000ff0f,0xff0fffffff0fffff,0x8808880088088800,0xf0fff0f0f0fff0f,0xf0000000f00000,0x2a2a2a2a2a2a2a2a,0x3f3f3f3f3f3f3f3f,0xa0a0a0a0a0a0a0a,0x6666666666666666,0x9999999999999999,0x50ff50ff50ff50ff,0xaff0aff0aff0aff,0xcff0cff0cff0cff],[0xec00ec00ec00ec00,0xeca0eca0eca0eca0,0xfeccfeccfeccfecc,0xeac0eac0eac0eac0,0x2200220022002200,0x22aa22aa22aa22aa,0xa888a888a888a888,0x333033303330333,0xdd00dd00dd00dd00,0xdcdcdcdcdcdcdcdc,0xc4c4c4c4c4c4c4c4,0xbabababababababa,0xa2a2a2a2a2a2a2a2,0xbbaabbaabbaabbaa,0xfaf0faf0faf0faf0,0xfcf0fcf0fcf0fcf0],[0x807f807f807f807f,0x8077807780778077,0x80ff800080ff80,0x8787808087878080,0xff80ff80ff80ff8,0x707f0f00707f0f0,0x7f807f807f807f8,0x707f8f80707f8f8,0x707ff000707ff00,0x8877007788770077,0xf0770077f0770077,0x77f0f00077f0f0,0xf08ffff0f08ffff,0x70ffff0070ffff,0x87870f0f87870f0f,0x887700ff887700ff],[0xff77ff88ff77ff88,0xff0fff88ff0fff88,0xf000f700f000f7,0x8ffff0008ffff,0x8787777787877777,0xff7f0000ff7f0000,0xff07ff00ff07ff00,0xff808880ff808880,0xf8f88080f8f88080,0x7f087f087f087f08,0x80f780f780f780f7,0x7f707f707f707f70,0x808f808f808f808f,0x7f7f70707f7f7070,0x7f7f7f007f7f7f,0x7f7f7f007f7f7f00],[0xffff0080ffff0080,0x8080008080800080,0x70f870f870f870f8,0x8f078f078f078f07,0x7070f8f87070f8f8,0x8f8f07078f8f0707,0x808f8f80808f8f8,0xf7f70707f7f70707,0xff070707ff070707,0xf8f8f800f8f8f8,0x70707ff070707ff,0xf8f87070f8f87070,0xffff00f8ffff00f8,0xf8ff0000f8ff0000,0xf8f800f8f8f800f8,0xf800ff00f800ff00],[0x70f77ff070f77ff,0x8f0f00008f0f0000,0xf880f880f880f88,0xf08ff880f08ff88,0xf0f70077f0f70077,0x770f7f00770f7f,0x70f0f00070f0f0,0xff887700ff887700,0xffff0f08ffff0f08,0xff880f08ff880f08,0xf080f0f0f080f0f0,0xf7f0fff0f7f0fff,0x7770fff07770fff,0x7770fff07770fff0,0x888f000f888f000f,0x8f880f008f880f00],[0xf777f000f777f,0xf007f000f007f,0x777ffff0777ffff,0x70007000700070,0x7777700077777,0x7770000077700000,0xfff07770fff07770,0x8880888888808888,0xf7f07700f7f07700,0x77077700770777,0xf7f7f7f0f7f7f7f,0x70707000707070,0x888f8f8f888f8f8f,0xf7f0f0f0f7f0f0f0,0x8f8888888f888888,0x8808080888080808],[0x88f8f8f888f8f8f8,0x707070f0707070f0,0x707077707070777,0x8f8f8fff8f8f8fff,0xf7f7f7f0f7f7f7f0,0xff700000ff700000,0xf7000000f7000000,0xf7f00000f7f00000,0x700070007000700,0xff7fff7fff7fff7f,0xff770000ff77,0xff77ffffff77ffff,0xf0f8f8f0f0f8f8f,0x8f8800008f880000,0x7777f7f77777f7f7,0xff888f88ff888f88],[0xf0f80000f0f80000,0x88f8000088f80000,0xf8f8f0f8f8f8f0f8,0x7777ff777777ff77,0xffff0707ffff0707,0xfff8fff0fff8fff0,0xf800f000f800f000,0x88000000880000,0xffff8880ffff8880,0xff88ff80ff88ff80,0xffffffff00000000]]

def s0_T : Nat := 10995706271387654296
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [1,2,4,32,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,4,1,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 524 [0x1f6d5f4,0xca229,0x25c575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x83810]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := decSt W_tab 524 [0xd10a0,0x25c5c6,0xca438,0xca229,0x25c575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 573936235084974071
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SlicePropA s2_R s2_T (12297829382473034410,5,[2,1,3]) := mkSliceA (w := 1) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceDA := [(12297829382473034410,5,[2,1,3])]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,2,4,5,6,7,8,9,10],[3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [1,2,4,16,32,64,128,256,512,1024]
def s2_QM : List Nat := [8,2048,4096,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 1 63 10 6 64 18300341342965825 1152921504606846975 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x7e0]) s2_cfg (LevelNA_nil s2_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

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
def s3_d_3 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1808504320951916825
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[0]],[0,3,4],[1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,8,16]
def s4_QM : List Nat := [2,4,32,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,7,12,2,3,4,8,6,10,11,13,19,20,9,27],[26,14,15,5]]
def s4_d_2 : List (List Nat) := decSt W_tab 524 [0x13f5,0x1f378]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelNA s4_T 2 s4_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := decSt W_tab 524 [0x25c57b,0xd109c,0x490ff64,0xd7904,0x1d98046,0x25c6fa,0x2291ab9,0x2234a1,0x380aad4,0x380a8d9,0xca424,0xccb19,0x21b7b1,0x25c6fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 2 [0x80]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 14 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 524 [0x19dff9b4,0x1abe0994,0x19dffa06,0x25c5c6,0x40524ce24,0x19dff9c9,0xca229,0x19dff9b5,0x25c575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 22 [0x3eb19cb8881b21b09828db6088180]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 9 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 9) (nx := s4_x_4) (decHints s4_P 14 [0x888b988885b88880]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 542410556649703303
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceDA := [(12297829382473034410,6,[1,2,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[0,1,2,7,8,9,10],[3,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [1,2,4,128,256,512,1024]
def s5_QM : List Nat := [8,16,32,64,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_6 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelNA s5_T 6 s5_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x8fe0]) s5_cfg (LevelNA_nil s5_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 7 := lowSearchA s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 9765923333140350855
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[0]],[0,1,2,7],[3,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,2,4,128]
def s6_QM : List Nat := [8,16,32,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,4,6,2,3]]
def s6_d_2 : List (List Nat) := decSt W_tab 524 [0x62a,0x835]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelNA s6_T 2 s6_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := decSt W_tab 524 [0xca214,0x628,0xca229,0x25c575]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 3 [0x81]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 4 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 6 [0x843021]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := decSt W_tab 524 [0xca424]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 4 := lowSearchA s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 1853259525159131576
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SlicePropA s8_R s8_T (3689348814741910323,4,[2,3,0]) := mkSliceA (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SlicePropA s8_R s8_T (71777214294589695,4,[0,2,1]) := mkSliceA (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SlicePropA s8_R s8_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(17361641481138401520,5,[0,1,3]),(18374966859414961920,6,[0,1,2]),(1085102592571150095,5,[0,1,3]),(3689348814741910323,4,[2,3,0]),(71777214294589695,4,[0,2,1]),(12297829382473034410,4,[1,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(0,0,1),(1,0,1)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(2,[]),(2,[(2,1,0)]),(3,[]),(1,[(0,0,2),(2,1,0),(1,4,3)]),(1,[]),(0,[(2,1,0)]),(0,[]),(0,[(2,0,0)]),(4,[]),(0,[(2,2,0)]),(1,[(2,0,0),(2,1,0)]),(1,[(2,0,0),(2,2,0)]),(5,[]),(1,[(2,0,0)]),(1,[(2,0,0),(1,3,2)]),(1,[(2,1,0),(1,3,2)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(0,0,2),(1,3,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(2,0,0)]),(1,[(0,0,2),(2,1,0)]),(1,[(1,0,2)]),(1,[(0,1,2)]),(0,[(0,0,2)]),(1,[(0,1,2),(2,0,0)]),(1,[(0,1,2),(2,1,0)]),(1,[(1,1,2)]),(1,[(2,1,0),(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[3,4,5,7,8,11,12],[0,1,2,6,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,256,2048,4096]
def s8_QM : List Nat := [1,2,4,64,512,1024,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 35 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[6,18,8,10,12,14,19,2,4,11,13,7,3,5,15,0],[22,16,33,36,39,44,61,23,37,40,42,43,55,59,35,38],[41,45,47,48,49,50,52,53,56,63,65,69,46,51,58,62],[64,86,25,29,17,57,60,66,67,68,75,76,78,83,85,88],[93,108,109,111,113,114,122,123,137,138,140,147,150,151,158,54],[70,72,73,74,77,79,80,81,84,87,89,90,92,24,95,96],[98,99,100,102,103,106,107,110,116,28,120,126,127,128,129,136],[139,143,146,152,157,159,160,163,164,166,167,168,171,34,1,71],[82,91,94,97,104,105,112,115,117,118,119,121,124,130,131,133],[134,135,141,142,144,145,148,149,154,155,156,161,162,165,169,170],[172,173,176,185,190,197,200,201,202,227,228,235,236,237,238,239],[248,268,269,101,125,132,153,175,177,179,180,184,186,187,188,189],[191,192,195,196,198,199,204,205,206,207,209,210,211,213,214,218],[219,222,223,224,225,226,231,232,233,234,240,241,242,244,245,247],[249,250,251,255,256,258,262,266,267,9,20,21,26,27,30,31],[32,174,178,181,182,183,193,194,203,208,212,215,216,217,220,221],[229,230,243,246,252,253,254,257,259,260,261,263,264,265]]
def s8_d_4 : List (List Nat) := decSt W_tab 524 [0x8a00a5c,0x8a00c69,0x8a108b2,0x8a001e4,0xac0a9c5,0x8a0789d,0x8a121ee,0x1abf1ff3,0x8a03297,0x1b93dd27,0x19dd70db,0x8a1ebfc,0x1db88de7,0x8a1093d,0x73c80e07d,0xd28bda9,0x1d08bf49,0xd2cee39,0x969f1b727,0x19e023e6,0x19e0242e,0x8351e20d9,0x19e0242f,0xdeda819,0x9726bfa99,0xc1c99a9,0xf0880553,0x507cfec5,0x9615a19b3,0x19de5421,0x6c470cb31,0x19dbed7c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 32 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 524 [0x11a79679e0,0x11db06b1b9,0x11a874f82c,0x11a8745886,0x13a18ac035,0x36bcf76237,0x11aac319e0,0x11a7964332,0x13a18ef0c5,0x36bcfb92c7,0x11a94a0534,0x11a99dd074,0x11a99e69f8,0x11a99dd280,0x8a108b0,0x11a796e43a,0x11a7964376,0x11a8cc4c39,0x11dc40b4a5,0x12c27d6824,0x11a7964b36,0x11a79646b4,0x11db067e8d,0x34f673208f,0x11a9a633a4,0x11a9a633b8,0x11a9a633a0,0x11a7964333,0x11a78180e9,0x11daf5e955,0x34f6628b57,0x11d2627c71,0x34edcf1e73,0x9e4014db83,0x11a8752f74,0x141a7ca596,0x11a8745b1d,0x11a8745911,0x8a077e9,0x141a7ecffc,0x1419bc59f0,0x141985e2b4,0x14198574c2,0x5362cde1387,0x11aac319f8,0x11aac317e9,0x185abe90b5,0x19d3fb84e0,0x11a8748189,0x13a18f21e5,0x36bcfbc3e7,0x11a8745906,0x11a7923d72,0x11a7923d9e,0x13a18aeb31,0x36bcf78d33,0x11db07de9d,0x34f674809f,0x4409f77c983,0x11a94aec84,0x11a94a0758,0x11a94a0549,0x11a7964b87,0x3872591337,0x11a94a05c1,0x11a94a0583,0x11a94d29a4,0x11a94a054c,0x8a0dfd8,0x11a94a0607,0x8a009a7,0x1b93b437,0x1592f0afa1,0x83abac6c94f,0x14199f3734,0x14199b06a1,0x5365f70dd4f,0x11ae04d9d4,0x11a8d90f09,0x34f7ba1977,0x8a1ebe8,0x34ef26ac93,0x11a7987db0,0x34faf34f57,0x1f0dcdb564,0x1b1148f238,0x1b1148f029,0x1592db4619,0x83a87561aa7,0x11a7964bf8,0x11a7923e34,0x83a8751e3f3,0x14198673f4,0x11a99dd298,0x11a99dd089,0x11a7964bf4,0x1602707835,0x11ae0d3af4,0x11a796e4c5,0x11a7940161,0x11db0869cd,0x11a796e4cc,0x11a8cc7d59,0x11dc40e5c5,0x11a79773cf,0x11a7923e81,0x11a9f2354d,0x34ef1a1b7e,0x11d3ad78e1,0x11ac1aa609,0x3e35621c37,0x14199f955c,0x5366177c367,0x11acd300c4,0x11acd300d8,0x11a999c8e9,0x34f87ad357,0x391545a5b3,0x11a7964bf5,0x11a7976338,0x11a79332a5,0x34f6743d13,0x1419bbed88,0x1419bbeb79,0x1b226fbfb8,0x1b226fbda9,0x14198574a8,0x1419859d98,0x1419859d19,0x5362c002ea7,0x1419869ce4,0x5362bfbf7f3,0x11ab7fa139,0x19dca7a075,0x11acd73154,0x11acd73168,0x11a79674bf,0x11a96bb2b9,0x11dce01b25,0x11a7964c46,0x11db08bdb9,0x159b839971,0x1ca458cd69,0x11a7964c47,0x19d3fb1878,0x19d3fb1669,0x11a7964c48,0x1cacec3624,0x1cacec3638,0x35327f4e13,0x11a7b3c7a9,0x35327b174e,0x11db07a965,0x34f6744b67,0x11a796429c,0x11a9a631a9,0x16139745b5,0x392f03e7b7,0x10ccb95b7ecc,0x11ace3c304,0x11a793783d,0x11db07e0a9,0x11a7967426,0x11a7e608b2,0x11a9f1c4b9,0x11d2c709f1,0x34ee33abf3,0x9e40796903,0xd2cc758,0x11a9a63434,0x11a7e70c39,0x11db5b74a5,0x34f6c816a7,0x11ae222dd8,0x11a9a65a99,0x1613976ea5,0x392f0410a7,0x11ae265e68,0x11a7e82299,0x34f6c92d07,0x11a79983b0,0x19c2d44af8,0x8351df9f8,0x19e5220cd9,0x1112f034eba7,0x11ace3c318,0xded8138,0x11a7e7437d,0x11db5babe9,0x11a7924329,0x11db06ab95,0x11a7967442,0x11db5a70b1,0x34f6c712b3,0x11a7e608de,0x11a789e209,0x11a7e60926,0x18b8fb0099,0x11a7e608ce,0x11a79673b9,0x11a7e60831,0x908e9b1,0x1a2fb733,0x34f6c6e9c3,0x4da3f6c3,0x11a8745899,0x11db07848d,0x34f674268f,0x19e186d0,0x11dd660435,0x34f8d2a637,0x18ca3ac889,0x11db07bddd,0x9e406cd753,0x11a9f19c36,0x11d2bb575d,0x34ee27f95f,0xd2894b9,0x11aabee759,0x1d089659,0x16adf07171,0x39c95d1373,0x11ae2ebd79,0x34ee28e6cf,0x11a7955735,0x1b002222a9,0x9726bd1a9,0xeac9043a1f3,0x11ae371e99,0x18ca36bb4e,0xc1c70b9,0x11d2bb90ad,0x11db06a571,0x34ee26f153,0x4503fe53]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 32) (nx := s8_x_4) (decHints s8_P 169 [0x92a7981a79c9870a65d888b965d6a79,0xd02598d909a393a0d9093a07985988a,0xa283ba34987a70ba3aaaa8040d822d94,0xa29ea48da0198549020e84002a8091ac,0xd2900d42929114a99fa72dbb0999eaf,0xb099985a7b0960d5b2960d42911600dd,0x2859370d470d251e949609e97699e95,0x1b2191b2210d720d198bb50d110d39da,0xe9872b398b19e0d819ca27f0d195a8]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 235 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 524 [0x24c0cf9991b4,0x11a7964acf,0x2424ce2966f4,0x11a8745884,0x11a8745a90,0x242307a1904c,0x2c289883bdb4,0x242307a18a28,0x11a796e438,0x29243d2dd1b4,0x242343acf074,0x11a7964ab6,0x242307a0e88c,0x11a796429c,0x11a7921209,0x242307a0e875,0x11db067a75,0x34f6731c77,0x2424ce296746,0x2424ce296743,0x2424ce2a64c8,0x29243e0be194,0x141985e2a0,0x2424ce2a4e44,0x2424d294a0e4,0x2424d1563624,0x11aac319e4,0x2423448b0054,0x11a8745aa8,0x2424ce296709,0x11a8745899,0x11a7964b62,0x2424ce2966f5,0x13a18ef8f5,0x36bcfb9af7,0x11a94a0744,0x8a0dfc4,0x1592f440c6,0x242307a18a7a,0x14199e97c6,0x2423097a6086,0x242307a19064,0x11a796ea74,0x242307a19061,0x11a792b9e1,0x34f673c44f,0x2c289883be03,0x11a7987d9c,0x2c289884a504,0x1b1148f224,0x1592db1f38,0x2c289883bdc9,0x1592db1d29,0x83a8755f1b7,0x24272f0ae683,0x11a99dd284,0x4062e59b1503,0x242309a876b3,0x29243d2dd203,0x11a7964ba6,0x242307a18a40,0x11a796e450,0x242307a18a3d,0x11a792b3bd,0x242307a18a29,0x11db071c29,0x11ac1aa804,0x14199f9548,0x242309a8767c,0x11a797489c,0x11a9999ff9,0x34f87aaa67,0x11a7964b41,0x29243d2eb904,0x1419bbed74,0x1b226fbfa4,0x29243d2dd1cc,0x1419857638,0x29243d2dd1c9,0x1419857429,0x5362c0005b7,0x242b0942f5c4,0x11ab7fa334,0x407473524d04,0x2423097a604c,0x11a7973218,0x11a7964bcf,0x11a96b89c9,0x2423097a6035,0x11dcdff235,0x1ca458cf64,0x19d3fb1864,0x242343acf08c,0x11a7b3a0c8,0x242343acf089,0x11a7b39eb9,0x11a7964b48,0x24274031b3cc,0x11a9a633a4,0x350101628ecc,0x11a7964b63,0x242307a119a9,0x11a7924329,0x242307a11995,0x11db06ab95,0x34f6734d97,0x11a7967438,0x11a9a633b8,0x11a79674c0,0x19e521e5f8,0x11a7967453,0x11a7964acc,0x11a79673b9,0x8a031d9,0x11a79673a5,0x8b95525,0x19e022a7,0x242307a113f2,0x11a7964b36,0x11a7977384,0x242307a11466,0x242307a1140e,0x11a7964b52,0x242307a11371,0x11db06a571,0x34f6734773,0x11a7923d72,0x11a9f19bc9,0x11a7923de6,0x18b8fad7a9,0x11a7923d8e,0x11a7964ac9,0x11a7923cf1,0x8b51e71,0x19dbebf3,0x34f6731e83,0x4d502b83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 235) (nx := s8_x_5) (decHints s8_P 1423 [0xa228a65d28c9117a10a795b926a22402,0xa898988aa3ab338940d3320a9a440882,0x200d2da27a3540124a23472d0089888d,0x12885b00d266a7b098e918e0d1188d0d,0xb2bc949b904400481b10d22ea721b212,0x80b5b60d22b1a8b596b530b0b5bd0d28,0x30d08a2d790b82d40075d23482d0a8,0xb40f9bb31138a113b30d41d79798821d,0xd2d10931d1e131021d85d15f2d58d2d9,0x2d2b5b7990d13d290d24a1803d151d11,0x1b71d11c2d2a131405a111883b51d17e,0xb0b3b03d149f2d2bc90479407904798,0xd001430d9a80b3b61d18b5941d2b1a53,0x53da3d0030d883d08863d350053da5,0xd4e3d10440d3d53d00888b3d0053db8d,0xe5d0b1d48a1d04482d000bb43a3d3091,0xcda1d6096b63d0909414291b3d044a5d,0x939f5d39839cb73d2020d1d09c1d0904,0x6b83d59599b5304d39c1d80eb19e3d73,0x2206d2432401023590bd1d590b1d590b,0x110554824d44314d26d2103242116d4,0x19e3d2c8d1b248f1d129e1d0124d106d,0xbf1d06916d5991d5334d1919e1d0736d,0x54d3540544d13bb380b40d33aa569691,0x405235376d45044db0d34d8d035f9888,0x954d6a3174d381135886d63665650d15,0xa6d222d7ea64d2584d256802d63667b0,0xd4b6cd04494050474b1b86d37772b398,0xc6d13500014102493b1b96d30e49fa66,0xd609f6d1109e6d032d420a4d400d6d01,0x8cd72c6d2424252d0942d0907cd09a4,0x9b4d5952d8590bd6d59db53b4d39242d,0x27d488e8d76d40b75d92d35400093d25,0xd443a903db15a9408c4d34a90a9021d0,0x4d2912947d107da1d31d41437d5548d4,0xd0392057d20405d2929f4d060bc4d09a,0xd41d53a915d1919f4d070b62d1917df3,0x354013512269690b05d85932d6927db1,0x45d3667b0977d116a67d12f935d125d1,0x25d232325f8d245d35252403219cd688,0xb97d3494935db90440047a7d287d31b2,0x3501acd85d8b1009d13403125014980,0xd19d098dcd181095ccd0a9bcd0819d34,0xd3983b762d29d2502060909b7d3666c4,0xd11331144101173939b7d377709d3949,0x7de0d3540e921e979d11859d21137d74,0x1351170d4410fcd131ecd0911889d4ac,0x2b398c9d23b51d10dc7d21d7d2158a9d,0xb047b094015b048e7d199db7bc1d7a9d,0x530be7d8c0d12d03d80d493b2b59d095,0xd29118f7d17bd1d61d20d8b592b69d66,0x1dd7b09e9d188f9d1147d1e9d168110d,0xad095ad0109168112dd18bbd7d2ad5a6,0xdd18ad29297ad4684dd0e293dd7b0916,0x179d31405a1689ad1139d8117dd29116,0xbb42d2bf9d6dad7b0900d168bad18109,0xbd99b7d992b3b5ad9988888818d2997b,0xb097b0967b097b09158d99838d7bad61,0xdbb2b0ad097b097b09291b38d07b097,0xb1ad3e678dc0d7b18d0cad609c0d97dc,0x3540190d228887b28d3666bb52d3b1b2,0xadd5140012184d1183bd13dd7d5a90d2,0x5254450351522bdd7221985bd21157d3,0x1b3bd393b082b39403920457bd7dad35,0x1b4bd775388d18d255da7d23df0d491b,0xd2722d2b3988d28d2cbb4d33d01d8b59,0xdd22cdd392a6d28bd289bdc9d4ac7d8b,0x9ead00e391b2739fdd398bbd2d9d128d,0x2debd219fad4281ed21b20ed1b22dbd3,0xa7fbd0bd5749db6d725ed194ed393ed2,0x72b391b27b70cd1bd721b22bd2354014,0xd392b392b391998d38d02b392b392b3b,0xd55d48de7d00cd71955d94d55d9b3b9b,0x98d58df7d37778b04d2b0b3babd3e7a8,0x4998d68d08b598b59598b59ab4949538,0x8d7b78d08d34904981d11d598b59ab3e,0xa]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 137 = s8_d_6.length := by decide +kernel
def s8_d_7 : List (List Nat) := decSt W_tab 524 [0x11a7964ab4,0x11a8745a94,0x11a7964b06,0x1592db1f24,0x11a7964b03,0x11a7974888,0x1419857624,0x11a7973204,0x11a7b3a0b4,0x11a7964acc,0x8a00af8,0x11a7964ac9,0x8a008e9,0x11a7964ab5,0x8b92c35,0x19dff9b7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelNA s8_T 7 s8_d_7 := levelStepA_fast (nl := 137) (nx := s8_x_6) (decHints s8_P 464 [0x2899acb2d92898888880a389b9246a02,0xf98884a172d1cb880aea8988ca28840d,0xdf988f0d18810d1f970d318e0d4105a,0xb2d00a0da2d092d0bb1a3000882d1e03,0x92d018ae2da0d0088831d00a0d00a0d8,0x861d13403d44014d51d4485d4401f2d0,0xba2d9b82a495d05823db9571deb44408,0x4a2b8d00033888888a5d53e3843d3336,0x8c3db0d00b0d20b3d03000b0d43d00,0x981d44e3d44b2d08abd9d3db0d00d5d2,0x4440888b1d34f3d44a1d0a991d0b3d0a,0x91d2416d02336bfb60d2804db92f5da9,0x300c8d000fb9a3388e1d236d2826d2e3,0x866d1331e088844d3e3a1d0034d00033,0x8188b61d18bb10d18aa3696d1486d018,0xbc5d68888822d688874d644d66b6bc3d,0x420807d28852d688832d3a4d654d66b6,0x77e1d286bd5d279b6bbb8dbca232827d,0x6d79b6bd2d788888e4d789b9b74d764d,0xa30400040004067d7825d9b02d315d75,0x7b9b12d400049f1d40004993d4000fbd,0x4d304946d49a3dfb50d04040477d497b,0x2d337bd3d6b9bfbea3e345d497b7b9b8,0x887b7b9b2]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 16 = s8_d_7.length := by decide +kernel
def s8_d_8 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelNA s8_T 8 s8_d_8 := levelStepA_fast (nl := 16) (nx := s8_x_7) (decHints s8_P 20 [0xda388888d933a3881a388886a]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 9 := lowSearchA s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 9763952978238146432
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [128,256,512,1024,32768]
def s9_QM : List Nat := [1,2,4,8,16,32,64,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x5e0]) s9_cfg (LevelNA_nil s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 646276407923050744
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,4,[1,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,32,64,128,2048]
def s10_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12451517064844979404
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := decSt W_tab 524 [0x8a00ae4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 542674409375659904
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (47851476196393130,5,[1,2,4]) := mkSliceA (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (18374966859414961920,6,[0,1,2,4]) := mkSliceA (w := 8) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (1229782938247303441,4,[3,4,2]) := mkSliceA (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SlicePropA s12_R s12_T (11574427654092267680,4,[1,3,4]) := mkSliceA (w := 5) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SlicePropA s12_R s12_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SlicePropA s12_R s12_T (12249977906276641280,5,[2,1,4]) := mkSliceA (w := 9) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SlicePropA s12_R s12_T (12297641735351828480,6,[1,2,3]) := mkSliceA (w := 17) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SlicePropA s12_R s12_T (12297829382473034410,9,[2,1,3,4]) := mkSliceA (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SlicePropA s12_R s12_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SlicePropA s12_R s12_T (187647121205930,4,[2,3,1]) := mkSliceA (w := 1) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SlicePropA s12_R s12_T (57421771435671756,5,[0,2,4]) := mkSliceA (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SlicePropA s12_R s12_T (14699973487531969536,5,[2,0,4]) := mkSliceA (w := 10) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_13 : SlicePropA s12_R s12_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_14 : SlicePropA s12_R s12_T (14757395258967641292,9,[2,0,3,4]) := mkSliceA (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_15 : SlicePropA s12_R s12_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_16 : SlicePropA s12_R s12_T (281470681808895,5,[2,3,0,1]) := mkSliceA (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_17 : SlicePropA s12_R s12_T (225176545447116,4,[2,3,0]) := mkSliceA (w := 2) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_18 : SlicePropA s12_R s12_T (14757170082422194176,6,[0,2,3]) := mkSliceA (w := 18) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceDA := [(47851476196393130,5,[1,2,4]),(18374966859414961920,6,[0,1,2,4]),(1229782938247303441,4,[3,4,2]),(18446462603027742720,7,[0,1,2,3]),(11574427654092267680,4,[1,3,4]),(71776119077928960,5,[0,1,2]),(12249977906276641280,5,[2,1,4]),(12297641735351828480,6,[1,2,3]),(12297829382473034410,9,[2,1,3,4]),(71777214294589695,6,[0,1,2,4]),(187647121205930,4,[2,3,1]),(57421771435671756,5,[0,2,4]),(14699973487531969536,5,[2,0,4]),(17361641481138401520,5,[0,1,3,4]),(14757395258967641292,9,[2,0,3,4]),(13889313184910721216,4,[0,3,4]),(281470681808895,5,[2,3,0,1]),(225176545447116,4,[2,3,0]),(14757170082422194176,6,[0,2,3])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_18
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1),(1,4,2)]),(2,[]),(3,[(0,0,1),(0,4,2),(1,4,2)]),(4,[]),(5,[(0,0,1)]),(6,[]),(7,[]),(3,[(0,0,1),(2,2,0)]),(3,[(0,0,1),(2,4,0)]),(5,[(0,0,1),(2,3,0)]),(1,[(0,0,1),(2,4,0)]),(1,[(0,0,1),(2,2,0)]),(8,[(2,0,0),(2,2,0)]),(8,[(2,0,0),(2,3,0)]),(9,[(0,0,1),(2,2,0)]),(5,[(0,0,1),(2,2,0)]),(1,[(0,0,1),(2,3,0)]),(10,[]),(8,[(2,1,0),(2,0,0)]),(3,[(0,0,1),(2,4,0),(2,2,0)]),(3,[(0,0,1),(2,4,0),(1,5,3)]),(8,[]),(8,[(2,0,0),(0,4,1),(1,5,2)]),(1,[(0,0,1),(0,2,3)]),(3,[(0,0,1),(2,2,0),(1,5,3)]),(8,[(2,1,0),(1,4,0),(0,5,2)]),(8,[(0,0,3),(2,1,0),(0,5,3),(1,6,2)]),(8,[(2,1,0),(1,4,2),(0,5,3)]),(8,[(2,1,0),(0,4,3),(1,5,2)]),(8,[(2,1,0),(1,4,0),(0,5,2),(2,0,0)]),(8,[(2,1,0),(1,4,0),(0,5,3),(2,0,0)]),(8,[(2,1,0),(1,4,0),(0,5,3),(2,6,0)]),(8,[(2,1,0),(1,4,0),(0,5,3),(2,2,0)]),(8,[(2,1,0),(1,4,2),(0,5,3),(2,0,0)]),(8,[(2,1,0),(1,4,2),(0,5,3),(2,6,0)]),(8,[(2,1,0),(0,4,3),(1,5,2),(2,0,0)]),(8,[(2,1,0),(2,0,0),(0,5,1),(1,6,2)]),(8,[(2,1,0),(2,0,0),(1,5,2),(0,6,3)]),(8,[(2,1,0),(2,0,0),(0,5,3),(1,6,2)]),(8,[(2,1,0),(2,0,0),(2,2,0)]),(8,[(2,0,0),(0,4,1),(1,5,2),(2,3,0)]),(8,[(2,0,0),(1,4,2),(0,5,3),(2,6,0)]),(3,[(0,0,1),(0,4,2)]),(8,[(0,0,2),(2,1,0),(1,4,5)]),(8,[(2,0,0),(0,1,2),(1,4,5)]),(8,[(0,2,3),(0,0,1),(1,4,5)]),(8,[(0,0,1),(0,0,2),(1,5,1)]),(8,[(1,0,1),(1,1,2),(0,5,0)]),(8,[(0,0,3),(1,1,2),(0,5,0)]),(8,[(2,1,0),(1,1,2),(0,5,0)]),(8,[(2,0,0),(1,1,2),(0,5,0)]),(8,[(2,0,0),(1,0,2),(0,5,1)]),(8,[(2,3,0),(1,0,2),(0,5,1)]),(8,[(2,3,0),(1,1,2),(0,5,0)]),(8,[(0,1,3),(2,4,0),(0,5,0)]),(8,[(0,1,3),(2,0,0),(1,4,5)]),(8,[(0,0,1),(0,0,3),(1,5,1)]),(8,[(0,0,1),(2,0,0),(0,5,3)]),(3,[(0,0,1),(1,4,2)]),(8,[(0,0,1),(2,0,0),(1,5,1)]),(8,[(0,0,1),(1,0,1),(0,0,2)]),(8,[(1,0,1),(2,1,0),(0,5,0)]),(8,[(1,1,2),(2,0,0),(0,5,1)]),(8,[(1,1,2),(2,1,0),(1,5,0)]),(8,[(0,0,1),(1,0,1),(0,5,3)]),(8,[(2,0,0),(0,1,3),(0,5,0)]),(8,[(2,2,0),(0,1,3),(0,5,0)]),(8,[(0,2,3),(1,4,1),(0,5,0)]),(8,[(0,0,3),(2,0,0),(0,5,1)]),(8,[(0,0,3),(2,1,0),(1,5,0)]),(8,[(2,1,0),(0,4,0)]),(8,[(1,0,1),(0,0,1),(2,5,0)]),(8,[(2,0,0),(2,1,0),(1,4,5)]),(8,[(2,0,0),(2,1,0),(0,5,0)]),(8,[(0,1,0),(2,0,0)]),(8,[(2,2,0),(2,0,0),(0,5,1)]),(8,[(2,2,0),(2,1,0),(0,5,0)]),(8,[(0,1,0),(2,2,0)]),(8,[(2,3,0),(2,0,0),(0,5,1)]),(8,[(2,3,0),(2,1,0),(0,5,0)]),(8,[(0,0,1),(1,0,1),(2,5,0)]),(8,[(2,2,0),(2,1,0),(1,5,0)]),(8,[(2,3,0),(2,1,0),(1,5,0)]),(8,[(2,1,0)]),(8,[(2,1,0),(2,0,0),(1,5,1)]),(8,[(2,0,0),(2,1,0),(1,5,0)]),(8,[(2,2,0),(2,0,0),(1,5,1)]),(8,[(2,3,0),(2,0,0),(1,5,1)]),(8,[(2,0,0)]),(8,[(0,0,1),(0,0,3),(2,5,0)]),(8,[(1,1,2),(0,0,3),(1,5,1)]),(8,[(1,0,1),(0,2,3),(1,5,1)]),(8,[(1,0,1),(0,0,2),(1,5,1)]),(8,[(1,1,0),(1,1,2),(0,4,2)]),(8,[(2,1,0),(0,0,2),(1,5,1)]),(8,[(2,0,0),(0,0,2),(1,5,1)]),(8,[(1,0,1),(1,1,2),(0,0,2)]),(8,[(1,0,1),(1,1,2),(0,2,3)]),(8,[(1,0,2),(0,4,3),(1,5,1)]),(8,[(2,1,0),(0,0,3),(1,5,1)]),(8,[(2,0,0),(0,0,3),(1,5,1)]),(8,[(2,2,0),(0,0,3),(1,5,1)]),(8,[(2,1,0),(0,1,2),(1,5,0)]),(8,[(2,1,0),(0,1,3),(1,5,0)]),(8,[(2,2,0),(0,1,3),(1,5,0)]),(8,[(0,0,2),(2,0,0)]),(8,[(2,0,0),(1,4,2)]),(8,[(1,0,2),(2,1,0),(0,4,5)]),(8,[(0,0,3),(2,0,0)]),(8,[(2,0,0),(1,4,3)]),(8,[(1,1,0),(2,1,0)]),(8,[(2,1,0),(2,0,0),(0,5,1)]),(8,[(2,0,0),(2,1,0),(0,4,5)]),(8,[(1,1,0),(2,2,0)]),(8,[(2,0,0),(1,4,1)]),(8,[(2,0,0),(0,4,3),(1,5,1)]),(8,[(2,0,0),(2,1,0),(1,5,2)]),(8,[(2,3,0),(2,1,0),(1,5,2)]),(8,[(2,1,0),(0,2,3),(1,5,1)]),(8,[(2,0,0),(0,2,3),(1,5,1)]),(8,[(2,1,0),(1,1,2),(0,0,2)]),(8,[(2,0,0),(1,1,2),(0,0,2)]),(8,[(2,1,0),(1,1,2),(0,2,3)]),(8,[(2,0,0),(1,1,2),(0,2,3)]),(8,[(0,2,3),(2,0,0)]),(8,[(1,1,2),(1,0,1),(2,5,0)]),(8,[(2,0,0),(2,1,0),(0,5,2)]),(8,[(2,0,0),(1,1,2),(1,0,1)]),(8,[(1,1,2),(0,4,0),(2,5,0)]),(8,[(2,1,0),(1,0,1),(0,5,3)]),(8,[(2,0,0),(1,0,1),(0,5,3)]),(8,[(2,2,0),(1,0,1),(0,5,3)]),(8,[(2,1,0),(1,1,2),(0,5,3)]),(8,[(2,0,0),(1,1,2),(0,5,3)]),(8,[(1,2,3),(2,0,0)]),(8,[(2,1,0),(1,4,0),(0,5,3)]),(8,[(2,0,0),(2,1,0),(0,5,3)]),(8,[(2,2,0),(2,1,0),(0,5,3)]),(8,[(0,0,3),(2,1,0),(0,5,3)]),(8,[(0,2,3),(2,1,0),(0,5,3)]),(8,[(0,0,2),(1,1,4),(2,5,0)]),(8,[(2,0,0),(0,2,3),(1,4,5)]),(8,[(2,1,0),(2,0,0),(1,5,2)]),(8,[(2,3,0),(2,0,0),(1,5,2)]),(8,[(2,1,0),(0,2,3),(1,5,0)]),(8,[(2,1,0),(2,0,0),(0,5,2)]),(8,[(2,1,0),(1,0,2),(0,5,3)]),(8,[(1,0,2),(0,4,3),(2,0,0)]),(8,[(0,0,3),(2,1,0),(0,5,4)]),(8,[(2,1,0),(0,0,3),(0,0,1)]),(8,[(0,0,3),(1,4,1),(2,5,0)]),(8,[(0,0,3),(0,0,1),(2,5,0)]),(8,[(2,1,0),(2,0,0),(0,5,3)]),(8,[(2,2,0),(2,0,0),(0,5,3)]),(8,[(0,2,3),(2,0,0),(0,5,3)]),(8,[(0,2,3),(1,4,1),(2,5,0)]),(8,[(2,0,0),(1,4,2),(0,5,3)]),(8,[(2,0,0),(0,4,3),(1,5,2)]),(8,[(2,0,0),(2,1,0),(1,0,1)]),(8,[(2,2,0),(2,1,0),(1,0,1)]),(8,[(2,3,0),(2,1,0),(1,0,1)]),(8,[(2,0,0),(2,1,0),(0,0,1)]),(8,[(2,2,0),(2,1,0),(0,0,1)]),(8,[(2,3,0),(2,1,0),(0,0,1)]),(8,[(2,0,0),(2,1,0),(1,1,2)]),(8,[(2,3,0),(2,1,0),(1,1,2)]),(8,[(2,1,0),(0,4,2),(1,5,0)]),(8,[(2,0,0),(2,1,0),(0,1,2)]),(8,[(2,1,0),(1,4,2),(0,0,5)]),(8,[(2,1,0),(0,4,3),(1,5,0)]),(8,[(2,0,0),(2,1,0),(0,1,3)]),(8,[(2,2,0),(2,1,0),(0,1,3)]),(8,[(2,2,0),(1,0,1),(2,5,0)]),(8,[(2,2,0),(0,0,1),(2,5,0)]),(8,[(2,3,0),(1,0,1),(2,5,0)]),(8,[(2,3,0),(0,0,1),(2,5,0)]),(8,[(2,1,0),(2,2,0)]),(8,[(2,0,0),(0,1,3),(2,5,0)]),(8,[(2,2,0),(0,1,3),(2,5,0)]),(8,[(2,0,0),(2,1,0),(1,0,2)]),(8,[(2,0,0),(2,1,0),(0,0,2)]),(8,[(2,0,0),(2,1,0),(0,0,3)]),(8,[(2,1,0),(0,0,3),(2,5,0)]),(8,[(2,1,0),(2,0,0),(2,3,0)]),(8,[(2,1,0),(2,2,0),(2,3,0)]),(8,[(2,2,0),(2,0,0),(1,0,1)]),(8,[(2,3,0),(2,0,0),(1,0,1)]),(8,[(2,2,0),(2,0,0),(0,0,1)]),(8,[(2,3,0),(2,0,0),(0,0,1)]),(8,[(2,0,0),(1,4,1),(0,5,3)]),(8,[(1,0,2),(2,0,0),(2,3,0)]),(8,[(2,0,0),(0,4,2),(1,5,1)]),(8,[(2,0,0),(1,4,2),(0,1,5)]),(8,[(0,0,3),(2,0,0),(2,2,0)]),(8,[(0,0,3),(2,4,0),(2,2,0)]),(8,[(2,0,0),(2,2,0),(2,3,0)]),(1,[(2,2,0)]),(5,[]),(11,[]),(1,[]),(12,[]),(9,[]),(13,[]),(0,[(2,1,0)]),(14,[(0,0,2),(2,4,0),(0,5,1),(2,0,0)]),(5,[(2,2,0)]),(14,[(2,0,0),(1,4,2),(0,5,3)]),(15,[]),(3,[(2,2,0)]),(3,[(2,2,0),(1,4,3)]),(8,[(0,0,3),(1,0,3),(2,4,0),(0,6,5)]),(14,[(0,0,3),(1,0,3),(2,4,0),(0,6,5)]),(3,[]),(16,[]),(8,[(0,0,3),(1,2,3),(2,4,0),(0,6,5)]),(14,[(0,0,3),(1,2,3),(2,4,0),(0,6,5)]),(1,[(0,2,3)]),(17,[]),(8,[(0,2,3),(2,0,0),(0,5,3),(1,6,2)]),(14,[(0,2,3),(2,0,0),(0,5,3),(1,6,2)]),(1,[(2,3,0)]),(8,[(2,0,0),(2,2,0),(0,5,0),(1,6,3)]),(14,[(2,0,0),(2,2,0),(0,5,0),(1,6,3)]),(14,[(2,0,0),(2,2,0),(1,5,0),(0,6,3)]),(8,[(2,0,0),(2,3,0),(1,5,0),(0,6,2)]),(14,[(2,0,0),(2,3,0),(1,5,0),(0,6,2)]),(14,[(2,0,0),(0,4,2),(1,5,3),(2,2,0)]),(8,[(2,0,0),(0,4,2),(2,3,0),(1,6,5)]),(14,[(2,0,0),(0,4,2),(2,3,0),(1,6,5)]),(8,[(2,0,0),(1,4,2),(0,5,3),(1,2,6)]),(14,[(2,0,0),(1,4,2),(0,5,3),(1,2,6)]),(8,[(2,0,0),(1,4,2),(0,5,3),(2,2,0)]),(14,[(2,0,0),(1,4,2),(0,5,3),(2,2,0)]),(14,[(2,0,0),(1,4,2),(0,5,3),(2,6,0)]),(8,[(2,0,0),(0,4,3),(1,5,2),(2,6,0)]),(14,[(2,0,0),(0,4,3),(1,5,2),(2,6,0)]),(8,[(2,0,0),(0,4,3),(1,5,2),(2,3,0)]),(14,[(2,0,0),(0,4,3),(1,5,2),(2,3,0)]),(14,[(2,0,0),(0,4,3),(2,2,0),(1,6,5)]),(14,[(2,0,0),(2,2,0),(1,5,4),(0,6,1)]),(8,[(0,0,2),(2,0,0),(2,2,0)]),(8,[(2,2,0),(0,4,0),(2,3,0),(1,6,5)]),(14,[(2,2,0),(0,4,0),(2,3,0),(1,6,5)]),(8,[(2,2,0),(2,3,0),(1,5,0),(0,4,6)]),(14,[(2,2,0),(2,3,0),(1,5,0),(0,4,6)]),(8,[(0,0,1),(1,1,2)]),(8,[(0,0,1),(1,0,2)]),(8,[(0,1,0),(1,4,2)]),(8,[(1,0,2),(0,4,1)]),(8,[(1,1,2),(0,4,0)]),(8,[(0,1,3),(0,4,0)]),(8,[(2,0,0),(0,4,1)]),(8,[(2,1,0),(1,4,0)]),(8,[(0,0,2),(1,4,1)]),(8,[(0,0,3),(1,4,1)]),(8,[(0,1,2),(1,4,0)]),(8,[(0,1,3),(1,4,0)]),(8,[(1,0,1),(0,1,2)]),(8,[(1,0,1),(0,0,2)]),(8,[(1,1,0),(0,4,2)]),(8,[(1,0,1),(0,1,3)]),(8,[(1,0,1),(0,0,3)]),(8,[(1,1,0),(0,4,3)]),(8,[(2,1,0),(1,4,2)]),(8,[(0,1,2),(2,0,0)]),(8,[(0,2,3),(1,4,1)]),(8,[(1,1,2),(0,0,2)]),(8,[(1,1,2),(0,1,3)]),(8,[(1,1,2),(0,2,3)]),(8,[(2,1,0),(0,4,2)]),(8,[(1,1,2),(2,1,0)]),(8,[(1,1,2),(2,0,0)]),(8,[(0,1,3),(1,4,2)]),(8,[(1,1,2),(0,4,3)]),(8,[(2,1,0),(0,4,3)]),(8,[(0,1,3),(2,0,0)]),(8,[(0,0,2),(2,1,0)]),(8,[(0,2,3),(1,4,0)]),(8,[(1,0,2),(0,0,3)]),(8,[(1,0,2),(2,1,0)]),(8,[(2,0,0),(0,4,2)]),(8,[(0,0,3),(1,4,2)]),(8,[(1,0,2),(0,4,3)]),(8,[(0,0,3),(2,1,0)]),(8,[(2,0,0),(0,4,3)]),(8,[(0,2,3),(2,1,0)]),(8,[(2,1,0),(0,0,1)]),(8,[(2,1,0),(0,1,2)]),(8,[(2,1,0),(0,1,3)]),(8,[(1,0,1),(2,4,0)]),(8,[(0,0,1),(2,4,0)]),(8,[(0,1,3),(2,4,0)]),(8,[(2,2,0)]),(8,[(2,1,0),(2,3,0)]),(8,[(2,0,0),(1,0,1)]),(8,[(1,0,2),(2,0,0)]),(8,[(1,0,3),(2,0,0)]),(8,[(0,0,3),(2,4,0)]),(8,[(0,0,2),(0,4,3),(2,0,0)]),(14,[(0,0,2),(0,4,3),(2,0,0)]),(14,[(2,0,0)]),(8,[(0,0,2),(1,0,2),(2,3,0)]),(14,[(0,0,2),(1,0,2),(2,3,0)]),(8,[(0,0,2),(0,0,3),(1,2,3)]),(14,[(0,0,2),(0,0,3),(1,2,3)]),(14,[(0,0,3),(2,0,0)]),(8,[(0,0,2),(1,2,3),(2,0,0)]),(14,[(0,0,2),(1,2,3),(2,0,0)]),(8,[(0,0,2),(2,4,0),(2,0,0)]),(14,[(0,0,2),(2,4,0),(2,0,0)]),(14,[(2,0,0),(2,2,0)]),(14,[(2,0,0),(2,3,0)]),(14,[(2,0,0),(1,4,2)]),(14,[(0,0,2),(2,0,0),(2,2,0)]),(8,[(0,0,2),(2,0,0),(2,3,0)]),(14,[(0,0,2),(2,0,0),(2,3,0)]),(14,[(1,0,2),(0,4,3),(2,0,0)]),(14,[]),(18,[]),(8,[(1,0,2),(2,0,0),(2,2,0)]),(14,[(1,0,2),(2,0,0),(2,2,0)]),(14,[(1,0,2),(2,0,0),(2,3,0)]),(8,[(1,0,2),(2,2,0),(2,3,0)]),(14,[(1,0,2),(2,2,0),(2,3,0)]),(8,[(1,0,2),(2,4,0),(2,3,0)]),(14,[(1,0,2),(2,4,0),(2,3,0)]),(8,[(0,0,3),(1,4,2),(2,0,0)]),(14,[(0,0,3),(1,4,2),(2,0,0)]),(8,[(0,0,3),(1,4,2),(2,3,0)]),(14,[(0,0,3),(1,4,2),(2,3,0)]),(8,[(0,0,3),(1,0,3),(2,4,0)]),(14,[(0,0,3),(1,0,3),(2,4,0)]),(8,[(0,0,3),(1,0,3),(2,2,0)]),(14,[(0,0,3),(1,0,3),(2,2,0)]),(8,[(0,0,3),(1,2,3),(2,4,0)]),(14,[(0,0,3),(1,2,3),(2,4,0)]),(8,[(0,0,3),(1,2,3),(2,0,0)]),(14,[(0,0,3),(1,2,3),(2,0,0)]),(8,[(0,0,3),(1,2,3),(2,2,0)]),(14,[(0,0,3),(1,2,3),(2,2,0)]),(8,[(0,0,3),(2,4,0),(2,0,0)]),(14,[(0,0,3),(2,4,0),(2,0,0)]),(14,[(0,0,3),(2,4,0),(2,2,0)]),(14,[(0,0,3),(2,0,0),(2,2,0)]),(8,[(0,0,3),(2,0,0),(2,3,0)]),(14,[(0,0,3),(2,0,0),(2,3,0)]),(8,[(0,0,3),(2,2,0),(0,5,3)]),(14,[(0,0,3),(2,2,0),(0,5,3)]),(8,[(0,0,3),(2,2,0),(2,3,0)]),(14,[(0,0,3),(2,2,0),(2,3,0)]),(8,[(2,2,0),(2,3,0)]),(14,[(2,2,0),(2,3,0)]),(8,[(1,0,3),(0,2,3),(2,0,0)]),(14,[(1,0,3),(0,2,3),(2,0,0)]),(8,[(1,0,3),(0,2,4),(2,0,0)]),(14,[(1,0,3),(0,2,4),(2,0,0)]),(8,[(1,0,3),(2,0,0),(2,2,0)]),(14,[(1,0,3),(2,0,0),(2,2,0)]),(8,[(0,2,3),(1,0,4),(2,3,0)]),(14,[(0,2,3),(1,0,4),(2,3,0)]),(8,[(0,2,3),(1,2,3),(2,0,0)]),(14,[(0,2,3),(1,2,3),(2,0,0)]),(14,[(0,2,3),(2,0,0),(1,5,4)]),(14,[(0,2,3),(2,0,0),(0,5,3)]),(8,[(0,2,3),(2,0,0),(2,4,0)]),(14,[(0,2,3),(2,0,0),(2,4,0)]),(8,[(0,2,3),(2,0,0),(2,2,0)]),(14,[(0,2,3),(2,0,0),(2,2,0)]),(8,[(0,2,3),(2,0,0),(2,3,0)]),(14,[(0,2,3),(2,0,0),(2,3,0)]),(8,[(1,2,3),(0,0,4),(2,5,0)]),(14,[(1,2,3),(0,0,4),(2,5,0)]),(8,[(1,2,3),(0,0,4),(2,0,0)]),(14,[(1,2,3),(0,0,4),(2,0,0)]),(8,[(1,2,3),(2,0,0),(1,5,2)]),(14,[(1,2,3),(2,0,0),(1,5,2)]),(8,[(1,2,3),(2,0,0),(2,2,0)]),(14,[(1,2,3),(2,0,0),(2,2,0)]),(14,[(2,0,0),(1,4,2),(2,3,0)]),(14,[(2,0,0),(0,4,3),(2,2,0)]),(8,[(2,0,0),(2,2,0),(0,5,0)]),(14,[(2,0,0),(2,2,0),(0,5,0)]),(8,[(2,0,0),(2,2,0),(1,5,0)]),(14,[(2,0,0),(2,2,0),(1,5,0)]),(14,[(2,0,0),(2,2,0),(2,3,0)]),(8,[(2,0,0),(2,3,0),(1,5,0)]),(14,[(2,0,0),(2,3,0),(1,5,0)]),(8,[(2,0,0),(0,4,2),(1,5,3)]),(14,[(2,0,0),(0,4,2),(1,5,3)]),(8,[(2,0,0),(0,4,2),(1,4,2)]),(14,[(2,0,0),(0,4,2),(1,4,2)]),(8,[(2,0,0),(0,4,2),(2,2,0)]),(14,[(2,0,0),(0,4,2),(2,2,0)]),(8,[(2,0,0),(0,4,2),(2,3,0)]),(14,[(2,0,0),(0,4,2),(2,3,0)]),(8,[(2,0,0),(1,4,2),(2,2,0)]),(14,[(2,0,0),(1,4,2),(2,2,0)]),(14,[(2,0,0),(0,4,3),(1,5,2)]),(8,[(2,0,0),(0,4,3),(2,3,0)]),(14,[(2,0,0),(0,4,3),(2,3,0)]),(8,[(2,0,0),(1,4,3),(0,2,5)]),(14,[(2,0,0),(1,4,3),(0,2,5)]),(8,[(2,0,0),(1,4,3),(2,2,0)]),(14,[(2,0,0),(1,4,3),(2,2,0)]),(8,[(2,0,0),(2,2,0),(0,5,3)]),(14,[(2,0,0),(2,2,0),(0,5,3)]),(8,[(2,0,0),(2,2,0),(0,5,4)]),(14,[(2,0,0),(2,2,0),(0,5,4)]),(8,[(2,0,0),(2,2,0),(1,5,4)]),(14,[(2,0,0),(2,2,0),(1,5,4)]),(8,[(2,0,0),(2,2,0),(1,5,3)]),(14,[(2,0,0),(2,2,0),(1,5,3)]),(8,[(2,0,0),(2,3,0),(1,5,2)]),(14,[(2,0,0),(2,3,0),(1,5,2)]),(8,[(2,0,0),(2,3,0),(1,5,4)]),(14,[(2,0,0),(2,3,0),(1,5,4)]),(8,[(2,2,0),(0,4,0),(2,3,0)]),(14,[(2,2,0),(0,4,0),(2,3,0)]),(8,[(2,2,0),(2,3,0),(1,5,0)]),(14,[(2,2,0),(2,3,0),(1,5,0)]),(8,[(2,3,0),(1,4,0),(0,5,2)]),(14,[(2,3,0),(1,4,0),(0,5,2)]),(8,[(0,0,2),(1,0,2)]),(14,[(0,0,2),(1,0,2)]),(8,[(0,0,2),(0,0,3)]),(14,[(0,0,2),(0,0,3)]),(8,[(0,0,2),(1,2,3)]),(14,[(0,0,2),(1,2,3)]),(14,[(0,0,2),(2,0,0)]),(14,[(2,2,0)]),(8,[(0,0,2),(2,3,0)]),(14,[(0,0,2),(2,3,0)]),(14,[(1,0,2),(0,0,3)]),(14,[(1,0,2),(0,4,3)]),(14,[(1,0,2),(2,0,0)]),(8,[(1,0,2),(2,3,0)]),(14,[(1,0,2),(2,3,0)]),(14,[(0,0,3),(1,4,2)]),(14,[(0,0,3),(2,4,0)]),(8,[(0,0,3),(2,2,0)]),(14,[(0,0,3),(2,2,0)]),(14,[(1,0,3),(2,0,0)]),(8,[(1,0,3),(2,2,0)]),(14,[(1,0,3),(2,2,0)]),(14,[(0,2,3),(1,0,4)]),(14,[(0,2,3),(2,0,0)]),(14,[(1,2,3),(2,0,0)]),(14,[(2,0,0),(0,4,3)]),(14,[(2,0,0),(1,4,3)]),(14,[(2,0,0),(0,4,2)]),(8,[(0,0,2)]),(14,[(0,0,2)]),(8,[(1,0,2)]),(14,[(1,0,2)]),(8,[(0,0,3)]),(14,[(0,0,3)]),(8,[(0,2,3)]),(14,[(0,2,3)]),(8,[(2,3,0)]),(14,[(2,3,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[],[0]],[7,9,10,13,14,15,17,18,23,25,26],[1,2,3,5,6,11,19,21,22,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [128,512,1024,8192,16384,32768,131072,262144,8388608,33554432,67108864]
def s12_QM : List Nat := [2,4,8,32,64,2048,524288,2097152,4194304,134217728,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 461 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,5,6,2,4,7,18,10,198,9,8,202,200,203,213,206],[15,16,11,12,209,319,199,1,208,43,197,214,17,59,201,20],[13,14,22,89,218,157,107,311,21,106,312,25,318,210,3,221],[109,301,24,71,115,125,351,142,293,285,110,352,135,196,207,19],[154,306,429,385,440,470,468,313,430,441,471,491,540,727,158,436],[466,467,469,472,519,542,550,596,626,756,57,75,111,217,446,463],[475,508,513,522,527,528,530,544,549,651,700,437,447,465,479,480],[481,492,514,516,523,529,532,541,555,576,594,595,605,615,643,656],[668,722,729,735,737,739,753,770,805,78,114,136,246,258,449,461],[462,473,477,488,497,506,515,517,520,521,524,526,531,537,546,553],[556,563,601,602,603,619,632,644,654,665,699,715,724,750,755,757],[766,767,771,777,778,787,788,789,804,826,827,830,835,850,45,48],[56,84,108,464,476,478,485,486,498,499,504,511,534,536,539,543],[547,552,557,561,565,566,572,579,581,587,592,593,597,604,608,614],[616,620,625,650,662,679,680,692,714,716,717,721,733,736,738,740],[744,745,752,761,765,768,769,786,795,798,800,801,815,818,820,821],[833,836,837,846,847,63,70,854,856,864,925,278,283,448,474,484],[489,490,493,495,503,507,510,512,518,533,535,538,545,559,560,564],[567,570,573,580,599,606,611,624,628,629,630,633,634,637,639,641],[642,645,652,653,655,660,663,664,674,678,691,696,698,701,702,703],[705,707,708,712,718,725,726,732,734,742,751,754,759,760,762,772],[779,782,785,791,796,806,807,809,810,816,817,819,839,840,843,845],[852,853,96,866,914,921,922,959,144,482,483,494,496,500,501,505],[525,551,554,558,562,568,569,571,577,578,582,588,598,600,607,610],[617,618,627,631,635,636,640,648,649,657,661,666,667,672,673,676],[688,689,690,693,694,695,697,706,713,720,723,731,741,743,746,747],[748,764,773,776,783,784,792,793,794,797,799,802,808,812,814,822],[829,832,834,848,849,851,865,869,871,872,873,881,891,909,912,913],[924,928,939,957,958,978,982,990,1046,1051,1092,116,1854,148,275,279],[281,298,487,502,509,575,583,584,585,586,589,590,591,609,612,613],[622,623,638,659,670,675,684,710,711,728,730,29,758,763,790,803],[811,813,828,831,838,841,842,66,73,859,860,862,863,868,880,888],[897,898,900,911,923,932,938,944]]
def s12_d_3 : List (List Nat) := decSt W_tab 524 [0x1161c3cb,0x1133adc4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_d_4_0 : List (List Nat) := decSt W_tab 524 [0x11336901,0x11336902,0x112b76d9,0x11331e130,0x169e2b78,0x112b41c2,0x8c5f116,0x112b3369,0x11336903,0x112b336f,0x1193d2ab,0x9b1e32df,0x112b06c8,0x1138a833,0x8a54176,0x112b175c,0x112c1476,0x1138a627,0x8a53f6a,0x112b07e4,0x112c1681,0x113477a3,0x8a110e6,0x112b04bd,0x11347597,0x8a10eda,0x8c9e78f,0x123ca250b,0x112b073b,0x112b073c,0x112b33b6,0x9acaa2fb,0x13ac0646,0x112b158f,0x112b4edf,0x112b3443,0x112b4e3e,0x11940bfb,0x900a53e,0x112b3444,0x112d023a,0x112d01eb,0x11559bef,0x8c23532,0xdf26940e,0x8c9f4f1,0x8a44001,0x74528984b,0x112d0413,0x745289867,0xcbbb040,0x1573e8d8b,0xcbbb042,0x1573e9bda,0x112b14ee,0x123a47e67,0x11b6fedc,0x16a6a10b,0x11617cd5,0x1164293b,0x112b0533,0x112d0a13,0x112b429b,0x112bd5fb,0x112b179f,0x112bd522,0x1159eb33,0x8c68476,0x112b17a0,0x112d0a36,0x112d0a31,0x11b15ddf,0x91df722,0x677321ee,0x1161ea18,0x2393892056,0x11618e93,0x11591b30,0x155ba6a3,0x1163c4f1,0x78aabbe5,0x112b1709,0x112c7f06,0x7c4895ea,0x11336905,0x8a00246,0x11336907,0x8a00248,0x8a00249,0x157c8ce0a,0x232411196b,0x112b0b7a,0x1162e5d4,0x1133690a,0x112c6e86,0x1139e369,0x11351f7a,0x11395009,0x19ccb6ce,0x19cb3671,0x784e7f6f,0x25852518f,0x11bda937,0x1136c938,0x1161ee29,0x121e0508,0x7906d5de,0x1161802e,0x11348a3c,0x112b33b1,0x112b41f6,0x1193ffb3,0x90098f6,0x8a0024c,0x11336c44,0x784e9ff5,0x11379ac8,0x155b9645,0x78c01717,0x944df33,0x78d8c5cd,0x781c3cf2,0x11f4255d,0x78aaaf9d,0x654d7189d,0xd5ad12a,0x78aaa989,0x78aaada1,0x78206b5b,0x1a4477746,0x8a434e9,0x8a434ea,0x112b07ef,0x12098ee7,0x976282a,0x126ad944,0x11336910,0xe815d65a3,0x8a63b29,0x19cd08ab,0x1683b7567,0x14c0958d,0x14c14dc4,0x75ebd1986,0x8a433a3,0x11f4dd94,0x11b60524,0x8c9eaa7,0xe89f0cb83,0x6f8d9bbb,0x943b250,0x943b252,0x11f46d00,0x93ffc90,0x13d525e40,0x138f0420,0x19ba7c880,0x138f0422,0x19ba7c882,0x1140b773,0x11f421a1,0xa3a9821,0x13d5212e1,0x8d24bc7,0x9d0b8d078,0x9d0b8d285,0x9d0b8d2cf,0x65da5236f,0x1442e4ad,0x1442e4f7,0x1140929b,0x13d5212cf,0x65e014fcf,0x11383327,0x92b1813,0x92a90fb,0x11f462c5,0x11bda888,0x13d525405,0xa57e9e7,0x654d75605,0x11b58a55,0x113c497b,0x8a8e2be,0x13690187,0x94364c7,0x19ba77af7,0x11ce6a67,0x112b0929,0x112cc47d,0x1248f0f75,0x11336c37,0x1134aee6,0x113916b9,0x1c6c0874,0x1c6958ba,0x12055417,0x9b5470e1,0x19fd45ed,0x15f69908,0x9c21bc6a,0x15f6990a,0x9b5547c3,0x1220587b,0x9a661369,0xa57ebb5,0x39e3bf2e7,0x11cedcc7,0x158cc90ea,0xa57efcd,0x8a0060d,0x39e3bf6ff,0x122ecd3d,0x121e7fa9,0x158001c43,0x98b7505,0x98a9f69,0x1fbbd312b,0x121e08f3,0x98aa236,0x112b088f,0x27adec8cd,0x8a001f6,0x94364f6,0x9e1dfa41d,0x8a0066c,0x112b05e9,0x112b33f3,0x112c0052,0x1206a1bb,0x11361d48,0x9dff5c91,0x8a00564,0x19cc5697,0x9b118ec5,0x9a6bdf66,0x15714ba52,0x8a00535,0x123a03fdd,0x19cbf663]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelNA s12_T 4 s12_d_4_0 := levelStepA_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 5 [0x76d876d876d]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := decSt W_tab 524 [0x157645500,0x1573e8d85,0x138f9367,0x138ebc7d,0x4ecb09e42,0x158d922a1,0x11cf4737,0x15ff004d,0x9436aad,0x1683b797f,0x157645502,0x157b80bca,0x158a2bfc2,0x15716b3e6,0x15714ac1b,0x1573e919d,0x19f0b873,0x123a051d2,0x123a0439b,0x123ca291d,0x123a0402d,0x123a4af69,0x19cb3e87,0x11f61ef0,0x272d5b2f0,0x6f8d049f,0x4f53b9db8,0x1e8d619f6,0x4f53b9fc5,0x19ba780dd,0x13d52169d,0x123d28a3d,0x124827bb8,0x9f3066d94,0x124827dc5,0x123a4725a,0x19bafde3d,0x11dd57ab,0x19bafe255,0x9b2660cd,0x9a69d7f2,0x11ce704d,0x11b54ced,0x1683b75fc,0x21c52e387,0x1683b75df,0x1683fa803,0x19cbc95b,0x8bf10e2e8,0x19bb46261,0x13d5a73cd,0x13d5ef821,0x19bb083b2,0x8a433b6,0x8be545bbb,0x3a6d3b949,0x19cb2ea3,0x1b60516f5,0x15718da86,0x1a44348c2,0x272d5a49d,0x113ffb9b,0x1a44fd866,0x272217a63,0x113ffbb8,0x8ac94c3,0x61050d363,0x12a41cfd,0x30c7eb3e6,0x19d3666e,0x19d494ee,0x16936d531,0x16936db3d,0x1683b7a14,0x21c52e79f,0x21c5f76e6,0x1683b79f7,0x168480923,0x19d42a7b,0x19d45b9e,0x8bf10e2ea,0x19bbcc381,0x19d3b436,0x13d5a77e5,0x13d675941,0x157d1354d,0x15714ac72,0x19bbc71a3,0x8ac94d6,0x19d45283,0xeac36095d,0x8be545fd3,0x1b6051b0d,0x113ffbb7,0x157213ba6,0x3a6dc1a69,0x19d38fc3,0x185620bd,0x14d157cd,0x113ffbfb,0x113ffc48,0x27b00472a,0x8a00517,0x1b5ebf18a,0x123a04382,0xa68b20d,0x5427f3163,0x3c09621a3,0x127a375d,0x2b6bcb066,0x8a491ca5d,0x14b403dd,0x27b004d4d,0x27ab4e123,0x8ac953d,0x1242eb69d,0x13d670763,0x8ac94bb,0x1b5ebf7ad,0x113ffb7f,0x123acd326,0x11415301,0x9c82dd0ff,0x19d36653,0x19d4224e,0x27214e71f,0x1a443456e,0x1a4434507,0xd03dbb68,0x27aac8033,0x13d52f5b9,0x13d52eb7c,0x12579ace8,0x125ffbee8,0x22629c83,0x2263587e,0x272d5d5bc,0x2721919bb,0x1a447780a,0x1a44777a3,0x226391ce,0x226360ab,0xd03dbd75,0x13d537ac4,0x123a4725b,0x13eb201c5,0x2263516f,0x12579aef5,0x125ffc0f5,0x1b56e451f,0x22629c9e,0x2263cb1e,0xa15609c46]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelNA s12_T 4 s12_d_4_1 := levelStepA_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 0 []) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := (LevelNA_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 393 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := decSt W_tab 524 [0x24ae8e124d,0x2335386aa0,0x3391e44a652,0x23246d0e4a,0x13c665ec2ea,0x2325f2a3eb,0x23938dd38d,0x233538697c,0x2325ab6e6d,0x24ae8103c0,0x723255fa3d8,0x24b421f778,0x72800a22eb8,0x24aeaee6cb,0x2324329317,0x24ae80e513,0x24ae80b609,0x24ae80dcdb,0x24af996ba8,0x2328f158c8,0x24aeaecc34,0x231c8b5da08,0x24aeaf5133,0x232434b9ab,0x24aebb7043,0x24ae80c865,0x24ae80b61a,0x3390d3e92ae,0x24ae8d80f9,0x3391e4414fe,0x24ae811e5c,0x1954eb002d8,0x24b094cd68,0x19a29f28db8,0x31d8c972b8,0x24af1359b4,0x24ae898bc4,0x24ae8931b6,0x24ae891970,0x24aebf9075,0x3391e76247a,0x24ae80e50b,0x2334a18dbd8,0x24b038a108,0x238255b66b8,0x2e4bc0e738,0x24aebb5dda,0x24aebb5fe5,0x24ae89197e,0x33985287e2a,0x2989fde8ba,0x2989fdeac5,0x24ae80bc1d,0x3390d18e3c2,0x24ae80ba21,0x3390d1d1246,0x7219ab583a5,0x721abdc5127,0x23246d0e1c,0x23259246fb,0x193c405e2a5,0x193d52cb027,0x232496e35c,0x2324133739,0x23353a04bb,0x2324eab48d,0x233611820f,0x11a85b3112,0x2325924728,0x233ea4e6c3,0x11b0ee95c6,0x34cc5b3bde,0x7219b6510db,0x232b37b90b,0x7219b115807,0x7219adace67,0x7219adadc9a,0x7219ab527a7,0x722019df88b,0x23246d4b57,0x2324abd827,0x2324abe65a,0x232410e1e5,0x247b18ef8b,0x2393aea80b,0x193c4270f27,0x23243284c3,0x23240ca329,0x2324326621,0x2324328cf3,0x23240ca328,0x2324c1021f,0x13c082b05bf,0x23248200da,0x2382d76afb,0x11f52119fe,0x193c4b56fdb,0x193c42752b3,0x193c4339ecb,0x232618695b,0x193cc8c5dc7,0x193cc8c5bba,0x193ccba71cb,0x23246d5593,0x13c0025dadb,0x2324c0caf7,0x2324c0d92a,0x232410e229,0x24a5f9f14b,0x131843a04e,0x28441cbaa4,0x2548de01eb,0x232728ad8b,0x2324325839,0x112b06c9,0x2324111afa,0x238266851b,0x11f4b0341e,0x2324326631,0x23242e2b5e,0x238283957f,0x11f4cd4482,0x2324325838,0x232411e186,0x232411e16b,0x112b06c8,0x23247dd04a,0x232410e266,0x233de8a0ff,0x11b0325002,0x232432fd87,0x2383b9a95b,0xd2c7078b8e,0x2326b78e5b,0x171d5bca4e,0x232432931c,0x13c082ae70b,0x2324327067,0x2324326654,0x232443286a,0x238298928b,0x11f4e2418e,0x231bf9c77cb,0x2325bc3cfb,0x231c7f536c7,0x231c8234acb,0x28441cbaa3,0x232432fb7b,0x232728ab7f,0x23240cb17d,0x2324329f71,0x23240ceacd,0x232432562d,0x112b04bd,0x2324329f59,0x23240cea6a,0x238262548b,0x11f4ac038e,0x2382839373,0x11f4cd4276,0x23240db0db,0x112b04bc,0x2335553a3f,0x11a79ee942,0x2383d6fd4b,0xd2be7424ce,0x2327b720ab,0x232410e246,0x260595660b,0x1477df150e,0x2327bb513b,0x23246d36df,0x13c665eeb7f,0x239380a653,0x23240ca45a,0x23240ca45b,0x232410e23a,0x24ea95274b,0x135cded64e,0x23246d1e4f,0x193c461b707,0x193c42b2d67,0x193c42b3b9a,0x193c40586a7,0x1942aee578b,0x23240ca3ef,0x232410e1d3,0x232496e345,0x232496e34b,0x232496f389,0x23240cb137,0x245033bd3b,0x12c27d6c3e,0x2325e1df9f,0x23246d182b,0x13c6690fafb,0x23ad3ada93,0x23240ca45c,0x23240ca45d,0x23246cfdab,0x23246d0de9,0x23240cb14e,0x23fa71b9bb,0x126cbb68be,0x23245c4fc7,0x23243696a9,0x11fd436198,0x130742798b,0x23246cffb7,0x23246d0dea,0x232410e1de,0x23fa75ea4b,0x126cbf994e,0x23246d723b,0x24e1f54d93,0x13bffd22207,0x23246d1223,0x23246d0e07,0x23243696ee,0x23fa9b9f5b,0x126ce54e5e,0x23246f0fb3,0x2a0aa11d13,0x23243f1673,0x23246d0e0b,0x112b336f,0x23246d0e3e,0x112b14ee,0x23246d0deb,0x1193d2ab,0x9006bee,0x232437613c,0x2325e1f417,0x13c674953bb,0x28441cbcb0,0x13bff9b9867,0x13bff9ba69a,0x13bff75f1a7,0x13c665ec28b,0x232410e1dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelNA s12_T 5 s12_d_5_0 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 114 [0xd2b8b9de1d33380bb9df98b9d08876d,0xed396d60d8d1d88d1db2db2d60d8d1d6,0x48b9d92df982d8d9d888a6d38886ed86,0x2aaf260d60d18e9d8e9d488884d8884d,0xd8834f60d894d8888b6d60de1df9aaf8,0x60d0b3b0ad60d84bc6d60d88888c6d60,0x60d58bb894d160d1532d83b1ad]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := decSt W_tab 524 [0x11fd436232,0x232436cff9,0x2324111b2c,0x11fd439b82,0x232436cfea,0x2324111af7,0x238af9ebdb,0x11fd439ade,0x11fd43619f,0x23242e2b90,0x2325d131d7,0x11fd60ab53,0x23242e2b5b,0x238b16fc3f,0x11fd60ab42,0x232436973b,0x2326dd436b,0x23242e673b,0x11b03249e8,0x233de89adb,0x11b03249de,0x11fd4361cb,0xe454bddccb,0xe454bddc8e,0x11fd448e73,0x11fe25919b,0x5593656944b,0x23240ca45e,0x28441ca83a,0x28441caa45,0x2844250b67,0x23240ca45f,0xa8f484cbaaa,0x120e6a2f18,0x120f11b73b,0x2324129fc1,0x2335396d43,0x2326037479,0x23372a41fb,0x2326bfed6f,0x2326bfef7b,0x2326c0933b,0x2325600057,0x2325600e8a,0x232410e23b,0x25ebdb31cb,0x23240ca460,0x23240cb151,0x232410e1fa,0x2335551773,0x11a79ec676,0x233de88e93,0x11b0323d96,0x2a606b54ab,0x23247dc1f7,0x23240cd5e1,0x2324a37901,0x2335ca6733,0x11a8141636,0x233e5dde53,0x11b0a78d56,0x2a606b54c7,0x23240dfe9e,0x2324122f2d,0x233538fcaf,0x2335ca487f,0x11a813f782,0x2324111ae8,0x233e5dad33,0x11b0a75c36,0x34cc14024e,0x2324b869d7,0x13071d0c1e,0x232713b8a8,0x2328283dc8,0x24728149eb,0x23247dd02a,0x23d8241ebb,0x124a6dcdbe,0x23245c3b61,0x2379db6b03,0x11ec251a06,0x232713b8aa,0x2328283dca,0x247281583a,0x23242e2b4c,0x2379db39e3,0x11ec24e8e6,0x3507918efe,0x23240dddde,0x2324b8780a,0x11aa068a72,0x13073a1c82,0x23240f5eac,0x28983f9b5ab,0x23240e58ac,0x243f0ce16b,0x23247dd039,0x2325a739cb,0x241cc3854b,0x128f0d344e,0x24bfb42589,0x50171a15889,0x23247dc1e5,0x2379d72a13,0x11ec20d916,0x2329a9b395,0x512ff57a989,0x232607a509,0x28983fdf489,0x2327916b95,0x243f112049,0x2327916ba4,0x2327916b9b,0x2325a3093b,0x243f112058,0x233de87c27,0x11b0322b2a,0x23270306c9,0x469543af6e,0x2324120e6d,0x11b299ef26,0x23240df467,0x154e3fdeeb,0x1ec9a68f1e0b,0x23353a081b,0x294e02bb8b,0xc694bb2520b,0x2337eafbdb,0xac4029aba0b,0x7ae198e7d0b,0x23353b319f,0x2a1340f6cb,0x233538dbef,0x2494d323cb,0x34ce06953e,0x3047dd1ab8e,0x233537b060,0x23353852cf,0x23367a3c0b,0x249615b0cb,0x34cba16c8a,0x34ccede7be,0x375fd74e8e,0x307120a478e,0x232432932b,0x13d815ac27f,0x23240ca463,0x23241037a4,0x232432931f,0x193cc8c5dc1,0x19433afd683,0x239594a113,0x2324329951,0x2324c10630,0x2324329312,0x2324325819,0x23248a53a6,0x2382dfbdc7,0x11f5296cca,0x2394992cea,0x2394992ef5,0x2562a08714,0x23938089b6,0x23938089b5,0x2393ae8da0,0x2393aecadc,0x2393ae8db4,0x2393aea805,0x239388f316,0x23826225a4,0xf626edf17a,0x2324326a3d,0x231c7f536c1,0x232432560d,0x2324329311,0x23240cde22,0x2382624843,0x11f4abf746,0x2393af1291,0x2393bb31a1,0x2573bf03c1,0x2393808a09,0x239380b4c2,0xf5c8be5f16,0x23243293ab,0x1208a7784dc1,0x232432dad1,0x232432adc9,0xa378c483bc1,0x23243ef9e1,0x2324329375,0x112b1709,0x2324329332,0x112b41c2,0x115957d3,0x2324329316,0x8c5f116,0x2322f18af83,0x23953874b3,0x2acfdf3ba3,0x2393b1519f,0x2393af1275,0x2393ae8e95,0x2394992d0a,0x2383725f98,0xf627fe2b6e,0x2324c10c53,0x2324329935,0x23243255e7,0x232496e34a,0x2382ec4d6b,0x11f535fc6e,0x239380bac5,0x2393807777,0xa37f36bb483,0x239936bdf3,0x2bf372e123,0x2526c6c7b8,0x2526c6e460,0x2393bb3185,0x2393bb1f3a,0x2393ae8dc2,0x239c41f458,0xf640cdc02e,0x2393e0e695,0x2393808a2b,0x27cc0d1c25,0x2393807b72,0x2393ae9183,0x23243259f0,0xf5c8be25c6,0x2393809e3e,0x2397d28bda,0x27cc0d09da,0x2393891fff,0x23240ce86c,0xf5c898b442,0xf626eddf0e,0x11f4ac1e2a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelNA s12_T 5 s12_d_5_1 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 128 [0x60d19788a3d198ab80ad29eedd1d893d,0xa9eed7ed493d5050d6d221b2474f1b4d,0x6d277a4d3a3d5b3197fed33ad50c9d08,0xde1db2d9b20fd0289b4f6df6d6b488ab,0x8888837df988c4df954df9888c2d6be1,0xf982df983bd3df90b3bc3df984b37df9,0x99d2d8989881b5ad8882fd54d00f992d,0x181fd7e4d82d87ad]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := decSt W_tab 524 [0xf85d14096e,0x23240ca465,0x2324103bbc,0x25daa81000,0x232432a372,0x2324325811,0x2324abd826,0x2383014247,0x19b786734f8,0x193c4b56dca,0x193c4b56fd5,0x193c4014845,0x19545ea5767,0x25db3a65f4,0x2324333ae7,0x2324327080,0x25dab03df6,0x25dab025b0,0x59f7e63377a,0x13d815adaf4,0x232432c847,0x2324325636,0x23240ca3f1,0x2329882d08,0x2324c0c904,0x2324325675,0x23826287b7,0x11f4ac36ba,0x23ae53612a,0x2324325616,0x23240ca467,0x232b768f68,0x23243256ae,0x2382630cc3,0x231c01e46ca,0x231bf6a2145,0x23341533067,0x2324325631,0x25db3aeaf3,0x25dbc077ea,0x25dab02691,0x5a1ab99d6ea,0x2d5cba5fe8,0x13d826b14e8,0x23251cfb4d,0x2ad8728ffa,0x2ad8729205,0x25daa7c85d,0x59f6d05f6c2,0x59f6d0a2546,0xa3784714bca,0xa3783bd2645,0xa3905a63567,0x2324c0cae5,0x2324c0efac,0x13c0025d8ca,0x13c0025dad5,0x13bff71b345,0x13d815ac267,0x2324c0efae,0x23240ca710,0x13183f6593,0x2324c0ceed,0x23240ca75d,0x24a5f5b67f,0x13183f6582,0x232410d5e1,0x24a5f9e503,0x1318439406,0x233538ea43,0x327908d931b,0x327908d92de,0x23243330ac,0x25279c7468,0x2324325612,0x2548de024e,0x2548de01e5,0x2548ddef9a,0x25490c05ab,0x2324325654,0x475041044ae,0x25269066e6,0x2526be6cb7,0x42ecd3702ba,0x29a3b81cfa,0x29a3c08027,0xd5efa7fb3aa,0x27dd33e9a3,0x250442cbe4,0x326a934578,0x47edc9dd2da6,0x23243256d7,0x2324325853,0x23240ca46a,0x232728ab7a,0x232728ad85,0x23240ca46b,0x299299b2a7,0x2382b1a797,0x11f4fb569a,0x23290a7c28,0x34a9af4e3a8,0x2472a6fce8,0x2324327ca5,0x2324328ae1,0x23240cd5f2,0x2382624013,0x11f4abef16,0x23835d6c9a,0x11f54f1fca,0x23245c418e,0x2382b1abaf,0x11f4fb5ab2,0x232433599e,0x23290a7c2a,0x34a9af4e3aa,0x2324325619,0x232434c5f3,0x248c332d65,0x248c331b1a,0x2f2d6654eae,0x232433181e,0x2472a6fcea,0x232b8751aa,0x26c261aeaa,0x23826ea0a3,0x11f4b84fa6,0x23240ca79a,0x233540476f,0x11a789f672,0xd2be5f31fe,0x2326b78c4a,0x171d578f82,0x238262421f,0x11f4abf122,0x2328bae178,0x289841f68a8,0x2382666043,0x11f4b00f46,0x2382d32e23,0x11f51cdd26,0x2328bae385,0x289841f6ab5,0x2328240f45,0x233dcf7d9f,0x11b0192ca2,0x23243259fe,0x23826a7466,0xd2c6ee682e,0x171d5bbe06,0x11b0da8355a8,0x23245c728c,0x2335a4d4ef,0x11a7ee83f2,0x23d828868f,0x124a723592,0x11b0da5da2c6,0x233539671f,0x23240ce87a,0x2335c61a36,0x34cc0fd1be,0x11f4ac3ad2,0x232432586a,0xc6998dcafe7,0x61a55bb43a6,0xd2be63db52,0x238267b1ff,0xac44fc517e7,0x238263b28f,0xd6651559e7,0x1f9c984547e7,0x2edd931e55,0x1fae25fb98e7,0x238264273b,0x329e101127,0x28ab0ddc67,0xb61fe038ade,0x232432582e,0x2382620d3b,0x11f4b0e632,0xd2be577cce,0x11f4ace6c2,0xd2bf99660a,0xe22fc2a1ea,0x23256ccd40,0x2393812329,0x23938077f6,0x2327b71e9a,0x2327b720a5,0x23256c95fd,0x23240ca77a,0x2605912b3f,0x1477dada42,0x26059559c3,0x1477df08c6,0x233539259f,0x11a782d4a2,0x232774159a,0x112cadfa,0x112b0762,0x23938e0ee9,0x233538a4d8,0x232624eebd,0x23240e0ae4,0x2326f23635,0x112c6e84,0x239388db48,0x239388db83,0x11336883,0x23938e2779,0x233538bd68,0x2393fe2e3d,0x2335a8c42c,0xf5da349002,0x239389c5c8,0x23956edba5,0x233e3c28e0,0xf5e2c7f4b6,0x23353958e3,0x1133683b,0x34cbf2d9ea,0x25afd38b79,0x2327bb4f2a,0x2327bb5135,0x23240ca471,0x24e1fdb8ea,0x24e201e979,0x13c10c29d0a,0x13c109ce817,0x13c665eeb79,0x233537d851,0x2335a8c455,0x13c087a6d3d,0x13c080604c8,0x13c09eb1aa5,0x23240ca7a0,0x232412a5e5,0x232657357d,0x2ee61e20b8,0x24255f92c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelNA s12_T 5 s12_d_5_2 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 105 [0xdb000e2d3a988867d33608c2d504fd4,0x9e2d3319736f950cb85ad94f22fd6036,0xf3d96df9ab4f4d442d88abf92805077a,0x99977d8877d8899ad0779ad08f99b220,0x3b285fd88aad08887d187d328db005d9,0xbb223b]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := decSt W_tab 524 [0x2ee61e20ba,0x247281812a,0x23240d8e0a,0x23241937bd,0x2325f2a7fd,0x24255f40e3,0x1297a8efe6,0x2337197167,0x11a963206a,0x23240f6f0c,0x2325f2a3f5,0x232411c8d5,0x232ba07715,0x27180231c3,0x158a4be0c6,0x24bfb44e79,0x28983fe1d79,0x2329cb3815,0x243f114939,0x2324e28ab0,0x193c40284e8,0x193c42b68a0,0x2324ac1360,0x239380a671,0x2324acb0fc,0x2a0aa13bc0,0x239380c502,0x23938079a1,0x2324abd834,0x19433afc41a,0x19433afc625,0x1943c10e654,0x2395948eaa,0x23959490b5,0x27652c9c14,0x19613b3963a,0x19613b39845,0x193c4014864,0x239380798f,0x239380e9d7,0x2394133585,0x239388f333,0x245033c7a4,0x2393894d06,0x239477aa75,0x2336224064,0x2393e93554,0x23947377e4,0x1161ee27,0x2393d87314,0x239388dec8,0x2393bf55cd,0x233569ebbc,0xf5d9f5b792,0x11617c16,0x239388dc33,0x23938da685,0x2335383c74,0x239388f305,0x2393bf53d1,0x23a4b3dab0,0xf6493fa686,0x233ab345b4,0x35326a8bba,0x239380a669,0x29b4df27e0,0x232496e3c3,0x232496f7bd,0x232496e38d,0x2324972091,0x23240cde3f,0x245033ea43,0x12c27d9946,0x2325e1dfb5,0x12089eee74e8,0x231bf6b5de8,0x23240ddfea,0x23269a3a65,0x2337c107e7,0x12089f1758a0,0x23246cfda5,0x23246d3af0,0x23246d121d,0x112b3369,0x232436c3a2,0x23243688a9,0x23248a53a3,0x238b732487,0x11fdbcd38a,0x25269091e0,0x23248a539d,0x23245c3b65,0x23248a57b5,0x23240ca721,0x23248a579d,0x2335b1251f,0x11a7fad422,0x23240cde11,0x23240d7171,0x232411a1f1,0x2335386f73,0x11a7821e76,0x23248a55a1,0x23248a88bc,0x23248a5394,0x24367dad43,0x12a8c75c46,0x35c434025e,0x2324b8a510,0x13079644ca,0x2393e93580,0x2393eb476b,0x23246de2c7,0x2393bb4e2b,0x239380a64d,0x239380778e,0x2393e9354b,0x23246cfdb8,0xf5c8f8c98e,0x2a0aa9c3c4,0x2393815447,0x2393809e25,0x23938077db,0x23240ca474,0x2393808bc1,0x23243688cb,0x232bad06b8,0x2327d05670,0x2322f189d1a,0x2322f189f25,0x2323779bf54,0x239538624a,0x2395386455,0x26a881c794,0x2340f1c6f3a,0x2340f1c7145,0x231bf6a2164,0x2acfdf293a,0x2acfdf2b45,0x23240ca476,0xf640a80d3b,0x2393bb45fb,0xf640a81153,0x2393bb253d,0x239388ded6,0x239c1c456c,0xf640a81142,0x2393bb1f29,0x23946b16b8,0xf640a80d34,0x2393bb2341,0x23946b18c5,0xf640ac3fd0,0x23938d0d5a,0x239c2073f0,0xf640ac3fc6,0x239388db03,0x239388db2c,0x1133682c,0x233538591c,0x2bb7a5a758,0x155b9438,0x107677a1ffa,0xf640a87bac,0xf64153d228,0x29b4deea7a,0x29b4e74da7,0xd8215ec55aa,0x4ccc87a2ad3,0x2573bef75d,0x2573c7587f,0x23240ca77c,0x4ccc87a2ac2,0x2effd854f8,0x2effd85705,0x4ccc87e5950,0x2573cb8703,0x232410d600,0x4ccc87e5946,0x233537a798,0x23240ca477,0xf5c93bd288,0x2394843a1a,0xf5c93bd28a,0x2393d8edd7,0x23245db5f3,0x239381f1e3,0xf5c8e8571b,0x2393809e1d,0x2393d8730b,0x23245c3b78,0xf5c8e8074e,0x239389c1b2,0x23944561aa,0x78d8bfaa,0x23943074fd,0xf730c74e42,0x239544f3fa,0x32eb364aba,0x23240ca743,0x2393e0da4d,0x23241936e7,0x27cc0d0fdd,0x2393956e23,0x2324193690,0xf5c8a50266,0xf5d9cbd3fe,0x2327d041fa,0x11a78a131a,0xf85cee5a82,0x1541a3661ac2,0x2393e0d439,0x27cc0d09c9,0x2394499249,0x501e110ee49,0x239388fd33,0x23240cc5a0,0xf5c8989176,0xf6fd52e1a5,0x233538b50b,0x11a782640e,0xcf5a839cda5,0x501e110f045,0x2394499661,0x501e110f261,0x2393e0d851,0x27cc0d0de1,0x2393809a15,0x2393915e53,0x23241526c0,0xf5c8a0f296,0x23247dc25b,0x2396448855,0x23265b61f5,0x5136ec74145,0x23938e0095,0x11f42145,0x2394174d85,0x78aaab85,0xf68ddadc86]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelNA s12_T 5 s12_d_5_3 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 196 [0xdbad32d1132d5e1df9449b48b27a3a9,0x8dad0cad73037fd397d308badc4f00d0,0xd2df9197d42df98d4f018d4f31388cad,0x20b9fd198889fdf932d0b80cb8092df9,0x4ad187b2898c3dd2d8082d73aa805afd,0xddaf32e32cfb48206afd08f4f8b132d,0xaf8113fd1157d8815d0eb915d2222fd0,0xe4b2300d00d015fdb200d00d6ad10bd,0xba980bd2a97b337b3317898fad08fad3,0x1bd01bd1980bf7aeaf8eaf5b33190bd6,0xaf2b9b935f9bb9fb28915d35f4a61f4d,0x3bfb93bf]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := decSt W_tab 524 [0x206f4def8045,0x233dd04c5b,0x11b019fb5e,0x297043b685,0x654d71485,0x99988587f46,0x239381e9b5,0x23956249f5,0x32fc5d1a45,0xf5e25b0a2e,0x11b019494a,0xf85cf28906,0x1541a36a4946,0xd5ad128,0x195beb6faa,0x23240f7324,0x11ad4415ba,0x11af36a8aa,0x2a3582581c,0x2324113e56,0x24ea958367,0x2324e3dc6c,0x2324e290d3,0x112b6cd8,0x23ad3b13de,0x23ae18bb57,0x12a72910e5a,0x24e1f586dc,0x2324e261c2,0x23243688f6,0x24eabace07,0x2548de57db,0x2324e2536d,0x23240ca76e,0x24ea90ec7f,0x135cda9b82,0x23e942e31c,0x24ea951b03,0x135cdeca06,0x2335390d0f,0x11a782bc12,0x2324e24f87,0x24ea951f4b,0x3b3fe401ade,0x232410f306,0x25afd45829,0x233538a609,0x2326f23643,0x25afcf3c36,0x25b0059af5,0x232496e3ea,0x23240e2fbe,0x23240ca47c,0x23273da055,0x11aaae1cda,0x25afc6ef8b,0x25b001685a,0x25b0016a65,0x25afc6c69d,0x547a87661c2,0x547a87a9046,0x193c4014840,0x8a001a3,0x193c4060989,0x193d52cd70b,0x193c44454bd,0x193d56b223f,0x193c40203f4,0x193c586ebf5,0x193ddfe86f3,0x232862e5aa,0x232862e7b5,0x23240ca47d,0x232496e36f,0x23249703e9,0x23240cc197,0x232412f1a1,0x233539bf23,0x2324502675,0x233576f3f7,0x11a7c0a2fa,0x23ad3aae20,0x23240ca47e,0x23240cc1c6,0x23ad3b69d4,0x2324106ee8,0x23240e31d7,0x23246d1e49,0x23240cc1ae,0x23fa71ca1b,0x2324374494,0x2548de1039,0x23240cc204,0x11b053bdf9,0x34cbc05ffb,0x11a7817f64,0x23240ca758,0x2324121285,0x233538e007,0x11a7828f0a,0x2d868b0f27,0x11a781802a,0x11b13e5d79,0x34ccaaff7b,0x23253a4f3d,0x2336611cbf,0x233ef48173,0x11b13e3076,0x34ccaad68e,0x11a863acca,0x247281689a,0x2be3e868353,0x1230c04be9,0x354c2cedeb,0x23240d5ef6,0x2324193717,0x2325924b0d,0x23be766fe3,0x1230c01ee6,0x354c2cc4fe,0x233539174b,0x2336b91477,0x11a902c37a,0x2a7a29d829,0x23259247ab,0x14c09175,0x233dd0ae9b,0x11b01a5d9e,0x2325924705,0x23e9433914,0x2325924704,0x2325a739c5,0x2652c3f683,0x14c50da586,0x24bfb435e9,0x232bdb1ef5,0x232413a9d9,0x28983fe04e9,0x2325a327e9,0x243f1130a9,0x46d9dee56e,0x137f2c81a9,0x23240f7b54,0x233b0b28f7,0x369a9923ab,0x2324abd840,0x23ad3af942,0x23ad3aade1,0x2324abd848,0x1960b202f7a,0x1960b203185,0x193c4014837,0x2c26e7373a,0x2c26e73945,0x23240ca481,0x193c450f4c0,0x193c450f4c2,0x193c4014bdb,0x193c42b315d,0x193d551fedf,0x11a7a70629,0x11a781908d,0x193d52c852b,0x193c42b2d55,0x8c9e68f,0x1942aee4b43,0x2324abd81d,0x23245c8910,0x2324abdc35,0x23245c8912,0x23240ca719,0x2324abdc1d,0x2335d2a99f,0x2335385f13,0x2324abd815,0x2324ac0d3c,0x23e942c880,0x247b18e343,0x23246d4b52,0x23246cfff1,0x2324abd85a,0x23fb10e0c7,0x2c2f7aebc2,0x2c2f7aa061,0x2324abd9e2,0x2324abd858,0x248c3368c0,0x232410d7a9,0x247b18e54f,0x2324abdc70,0x248c3368c2,0x2324abdc79,0x112b0ab9,0x11d2a0df,0x2324ad3608,0x2f3be07200,0x247b199f93,0x23241191a1,0x2326dd43c1,0x2f3be026a1,0x11385653,0x193c433927d,0x195a4375e78,0x120e65f06f,0x195a4376085,0x120e6a230b,0x8d247af,0x2f44738afa,0x2326185d0d,0x2f4d06f1b8,0x2f4d06f3c5,0x193c4a4ab88,0x1955708c1b8,0x232410d797,0x193c4a4ab8a,0x1955708c1ba,0x23240ca707,0x23241936ab,0x112b0aa7,0x193cca14223,0x193cd556638,0x193c4020e30,0x194f8b35778,0x2f559a5878,0x2335383a3b,0x193cd556845,0x23247dc21f,0x193c59bdec5,0x23e9427d0f,0x194f8b35985,0x2f559a5a85,0x1442e095,0x233dcfd18b,0x2325a3097f,0x2978d71d8f,0x1442e0df,0x1138317b,0x23249755c7,0x232496e364,0x23246d4113]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelNA s12_T 5 s12_d_5_4 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 208 [0x6054b641bf2b4292bdb90bf23bf4bf99,0x5f1bb3f2d8f2d6635d025d3825d433bd,0xba9a7d20435d525d240898cfd8cfd354,0x90b5bd45d895bdb9b7d2c7dc7d0b7d76,0xd6bd0b3ad3b42565fb96b49b4dfd65f8,0xbf73efd1aa75f75f296bd5ab4545bfa0,0xd1197a9bd29198888bd22de6d87bd586,0xbd8ffd999bd12988bf6b294b87bd179b,0xfd4b29999ffd5bad8a5fb903d03d8b2a,0x19ffd7a20f7a10f6bd3a9a95b6bf24be,0x6b44e7de7d475f1022887bfb5f7ab5f4,0xd2b20f430f42b00f889bbb910f26b44,0xe1d3c5f099b5f840e993]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := decSt W_tab 524 [0x232745ff6a,0x2327460175,0x232496e341,0x2324970a0b,0x232496e33f,0x232496e94d,0x23240ca6fb,0x245033b2ff,0x12c27d6202,0x232496e339,0x232496e342,0x232496e751,0x2324971a6d,0x232410d57f,0x245037e183,0x12c2819086,0x23353821ab,0x11a781d0ae,0x23adcd69c5,0x23ad432773,0x245033c7b8,0x23e942be45,0x2324431c3f,0x2324f74057,0x232499472b,0x23ad3aef05,0x23ad3aabb7,0x2326c030f3,0x232496e347,0x232496f7a1,0x23240cb54f,0x2324987665,0x232496e507,0x232745ffa7,0x232496e338,0x23240ca4ef,0x245033b0f3,0x12c27d5ff6,0x27cc0d4d45,0x232496e750,0x232496e77f,0x112b088f,0x11bdac03,0x92a4546,0x232496e492,0x2450342fdb,0x12c27ddede,0x23240d2578,0x23245c3b87,0x248c331b37,0x23240d2502,0x1133e85b,0x8a0819e,0x2325e1df9a,0x2325e1e1a5,0x23240ca37d,0x2325e1e002,0x2325e1df99,0x112be979,0x2325e1e071,0x112b0511,0x112cc47b,0x11a86bf363,0x2324fb76cd,0x1390533290,0x23ad3b1e17,0x233569e7e2,0x23ae2dac24,0x233569ebfa,0x23ad431308,0x23ad798a0d,0x233569ebd0,0x12a8318aa92,0x23ad430f5f,0x1133681f,0x23ad47dac5,0x2335383c88,0x12af2629986,0x23356b7698,0x2337d61344,0x1134aee4,0x35326ab4aa,0x24e1fd9a36,0x24e233f8f5,0x13c10c27e56,0x13c10cef793,0x13c6690faf5,0x2324f74021,0x13c08efb6d8,0x233569e7cd,0x13c08efb6da,0x9a661367,0x233569ebe5,0x13c083b94cd,0x152bf25c74,0xa57e9a8,0x2324f74225,0x251571ea27,0x1387bb992a,0x12f5f1def4,0x232a01ad58,0x23241ac791,0x152bf25c76,0x2324f74031,0x2324f7402f,0x23240d89f2,0x122ec71a,0x2325c48baa,0xa57e9aa,0x2324f7463d,0x251571ee3f,0x1387bb9d42,0x1389738234,0x2324f75ab5,0x2324f74089,0x121e7fa7,0x2324f81703,0x98b7503,0x2324f74019,0x112b76d9,0x121e04db,0x98a9e1e,0x27baeeb7f6,0x12f5f1def6,0x27765381f6,0x23a4bc8d81,0x34a9acf4936,0x232a01ad5a,0x2472816276,0x232419cfe5,0x23a4bc3bce,0x23a4bc3ba3,0x121705eaa6,0x232410d5ce,0x23240ca53e,0x112b08de,0x2c380e04b8,0x24bfe65df5,0x28984302cf5,0x23a6fe6735,0x27adec4b5,0x2c380e06c5,0x243f4358b5,0x29095ae3b4,0x23246cfdc4,0x2548ddefb4,0x23241276d1,0x2335394453,0x11a782f356,0x23240d1d8b,0x23250c390d,0x233633068f,0x11a87cb592,0x233ec66b43,0x11b1101a46,0x34cc7cc05e,0x23240d1168,0x11a86408ea,0x23aef2968a,0x2340689087a,0x231bf6a2137,0x23ad3b867c,0x29095b3140,0x29095ae37a,0x29095ae585,0x29096346a7,0x23240ca485,0xc2303ae01aa,0x23240ca89e,0x4bb3ac3d9d3,0x256b2b909d,0x256b33f1bf,0x23240ca74f,0x4bb3ac3d9c2,0x256b382043,0x232410d5d3,0x4bb3ac80846,0x233537a76b,0x232411b45d,0x23353881df,0x11a78230e2,0x23240e31ca,0x23245c3bb6,0x23ae3e6e5a,0x232620b80a,0x12a725ec58a,0x23240cd226,0x23241a157d,0x233540e2ff,0x11a78a9202,0x2cfd4c3ffa,0x9e1df9dfa,0x2d8f1618dd,0x1564bed2bcc2,0x23aeff283a,0x336bd94ffa,0x23ad9b0e8d,0x23ad4fa263,0x23241936a4,0x12a71c7f566,0x12a82eec6fe,0x11a78a3c0a,0x100b91460ec2,0x12b36fdcf86,0x2f6f548ec5,0x12a8b7dfd2e,0x232741d0e5,0x11b019723a,0x100b914a3d46,0x11aab24d6a,0x23240ca411,0x11a7843ad6,0x11a7852e6a,0x2a35821ecb,0x23246d4b84,0x23246d6a05,0x23240d0d6a,0x23fa7215d7,0x13cd5d72e04,0x23246cfe6f,0x2a0ee670c8,0x2548de1e8b,0x252690838c,0x23246d246c,0x23246cfda1,0x23246d246e,0x248c334a0b,0x23246d03ad,0x23240ca712,0x23fa71af7f,0x126cbb5e82,0x23246cfda2,0x23246cffa5,0x23246d34cd,0x232410d596,0x23fa75de03,0x126cbf8d06,0x23240e00fe,0x23245c3daa,0x23353850bf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelNA s12_T 5 s12_d_5_5 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 259 [0xe5f773d8abf49950ffb1f9f9d5f0f989,0x99f7d1899965d089865d789870ff91f9,0x88906f07f7d17765d0788682c7790ff9,0xba0f818814db9bbd3770bbd7337706f0,0xf67816f88875d75d40b0ffbabf08d10,0x36f3636c5f1bcbd770883b292c88d0fd,0x10c03385d332d5f18fd5836f4cad46f6,0x956fdadcbf888cbf3d92c3326f7b377a,0xb01f11f3876f3abe0f85d70701f3781,0x371ebd31e70dbd311f7dad8dbdbb318d,0xd4fd4f298dbdaa2c71dbb85d37b3366f,0x4889aa2c0899b40b50f228db073d9999,0x9ebf3ebf3a92b5119ba2c260d7b80f6b,0x4dfa2c6049afb319da2cea2ca9da2c21,0xf2b4aa60d197d1d60b560d186f032d19,0xcede6d96]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := decSt W_tab 524 [0x11a781ffc2,0x23246cfdc6,0x23fa71b1c6,0x1c87e4f3ede,0x2325e1f47a,0x2325e1f411,0x23240cb5e9,0x24e1fdf446,0x24e2ec51b5,0x2336224141,0x13c10c2d866,0x13c674953b5,0x2327a22bd1,0x250442cdf0,0x232412ac09,0x11a783288e,0x24e22fc65a,0x24e22fc865,0x23240ca412,0x23240ca82a,0x24e1f5249d,0x3a25f5ec9c2,0x3a25f62f846,0x11a7a7054d,0x11a7a70965,0x231bf6a24db,0x231bf940a5d,0x231d0bad7df,0x11a7a7056c,0x11a7818fd0,0x8a0014c,0x231d0955e2b,0x23226572443,0x23243688eb,0x25269068f2,0x23243688e1,0x13bffc15fc0,0x11a7a7051d,0x13bffc15fc2,0x13d67a0a092,0x11a7a70935,0x13bff71b6db,0x13bff9b9c5d,0x13c10c269df,0x11a7a7053d,0x11a7818fa1,0x8a0011d,0x13c109cf02b,0x13bff9b9855,0x13cc4d9d385,0x13c665eb643,0x28081d3c26,0x23245c3da8,0x2324117f25,0x2335384ca7,0x2325d11f65,0x26d362c927,0x1545ac782a,0x124a97a51b,0x23d91f8490,0x124b1137c0,0x23245c3d73,0x23d84df607,0x124a97a50a,0x2be3e6d5bc6,0x15714ba50,0x11fd438249,0x3518b0244b,0x23240e00aa,0x2324368c6d,0x11a7a7734e,0x28081d4e92,0x2325d11dac,0x28081d4090,0x138eb65a,0x23245c41c0,0x232419e045,0x233540adc7,0x11a78a5cca,0x1545ac8aa7,0x2d05e81c52,0x12f5f1d8d2,0x2325d11d71,0x2325d11d6f,0x15fefa2a,0x2325d1237d,0x26d362cd3f,0x1545ac7c42,0x2537bf9792,0x248c3341e5,0x124a97a933,0x23d91f8492,0x124b1137c2,0x23245c418b,0x23d84dfa1f,0x124a97a922,0x232c00d1fa,0x232620cc82,0x23240eaea6,0x34a9acf4312,0x23259aba82,0x2472815c52,0x12f5f1ca93,0x14d65a2a33,0x14d63052d2,0x2be3e6d5ff3,0x2be2d1cbb12,0x15714ba52,0x11a789e007,0x11fd4be369,0x3518b8856b,0x11a7a708ec,0x11a789f058,0x23241973c9,0x233540414b,0x11a789f04e,0x11fd4bb670,0x238b020763,0x11fd4bb666,0x11a7a7091f,0x3518b85cbb,0x3518b85c7e,0x130718a652,0x559362cc112,0x2d30c91e10,0x11a7a7c944,0x123a051d0,0x3518b015f7,0x2d30c90bc3,0x232410d5e3,0x233538ee5b,0x11a7829d5e,0x2326dd4365,0x23380410e7,0x11a781713d,0x11a91385d3,0x254dad6c2c3,0x123a03f83,0x11b0969a00,0x34cc035aa7,0x23241112b9,0x233e4ceaf3,0x34cc03404b,0x34cc03400e,0x24bfaff910,0x24bfd9cc45,0x2328240f55,0x24bfd9cc55,0x50171c6ff55,0x238af9c703,0x11fd437606,0x11fed9b9c5,0x28984239b45,0x243f36c705,0x11fed58935,0x254db00a845,0x123ca2505,0xe454a4d3c7,0x11fd435583,0xe454a4b96b,0xe454a4b92e,0x11fe259195,0x55936569445,0x232a126f98,0x2f89172427,0x3519923397,0x30475469fc7,0x232412eb7d,0x233539b8ff,0x23261c8d9d,0x2337435b1f,0x233fd6bfd3,0x120e65f0ad,0x120e65f4c5,0x231bf9c6b7d,0x2339fa03778,0x2339fa03985,0x2bf372ceba,0x2bf372d0c5,0x23240ca48a,0x2325bc30ad,0x23352719ab8,0x2f91a227b8,0x232411eba1,0x233538b923,0x23245c3bd1,0x231c00d848a,0x23259aa60a,0x23352719aba,0x2f91a227ba,0x23241a4cc1,0x2335411a43,0x231c80a1b23,0x232f41c3078,0x232f41c3285,0x2548ddf01f,0x2526912f7c,0x29a3b8f7fc,0x23240d7b9e,0x23240ca48b,0x2325cceed5,0x2336f3bc57,0x11a93d6b5a,0x2548de165b,0x2548ddf59d,0x2548e656bf,0x23240ca768,0x47503ea95c2,0x2548ddef89,0x2f9a358e78,0x2548ddf3a1,0x2f9a359085,0x2548ea8543,0x232410d5ec,0x47503eec446,0x233537a784,0x23240ca48c,0x11a782afca,0x2324122909,0x233538f68b,0x11a782a58e,0x252690569d,0x23240ca416,0x2526905ab5,0x23240ca82e,0x2526905a9d,0x252698bbbf,0x23240ca759,0x42ecd1151c2,0x2526908bbc,0x25269cea43,0x42ecd158046,0x233537a775,0x2324108b90,0x11a7829116,0x120e65f07d,0x120e65f495,0x13bffa3fd7d,0x13ddfa7c978,0x120e65f096]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelNA s12_T 5 s12_d_5_6 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 198 [0x5b6f3b230d0ba6f30d88a6f32d1182ad,0x48e6f88d6fd6fd6d686f1c6fc6f29b6f,0xdb06b424d24d2941f5bbf6fdded28d66,0xf4a0d61f67b6fed6a4d51f551f1a7d24,0x81f70c2c81fa90c2c271f71f197a7d61,0xf7b3319ebd6f7fbfa98a1f77a1f03388,0x8838d61b3bf6f8b1f83b91fb10c3a931,0xc1f6b6d7717f71d8c1f3fbf5b5c2c38d,0xd28d5b6293cd3cd0b2894a60ab0a0d46,0x30d4441d1f848d48d2995d81bfc2c4b4,0xda0d259b48a2b0b17f414d30d4414d44,0x2d52d2ba9604b26060db0033724b27a0,0x25]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_7 : List (List Nat) := decSt W_tab 524 [0x13ddfa7cb85,0x120e6a2332,0x2fab5c5bf8,0x23240f9c14,0x27dd33d945,0x27dd3c3a67,0x9bca3c0eeaa,0x1076779ecf1,0x120ff3f388,0x120e6a4fc9,0x1076779eccb,0x120e665eae,0x2fab5c5bfa,0x120f09540a,0x232c15c4ca,0x23241b0f35,0x9bca3f3336f,0x34a9b01755a,0x27dd33d74f,0x23240f9c16,0x24b7141cba,0x19ba77aba,0x27dd33dd5d,0x27dd3c3e7f,0x9bca3c0f2c2,0x10767824e11,0x239c2926c1,0x2472b38e9a,0x120ff3f38a,0x34a9acf34d3,0x2bea52c4b53,0x120e72b0e9,0x11a789e042,0x10767824deb,0x250442b97a,0x120e65f44c,0x2324193795,0x250442bf9d,0x120e7283f0,0x23241936ba,0x239c28d4e3,0x120e7283e6,0x23240ca75b,0x120f11b52a,0x2d0e730d78,0x3e8963809b4,0x3e9caea1978,0x25044b1ca7,0x3e8963809aa,0x25552e66125,0x120e66b4a4,0x1076779de77,0x232410d5df,0x120f11b735,0x2d0e730f85,0x24bfe22d65,0x120e6a4185,0x250442f0bc,0x1210008745,0x232c19f765,0x3e8966a5074,0x289842bfc65,0x3e8963c3c50,0x250442bb94,0x232414c245,0x3e9caea1b85,0x25044f4f43,0x3e8963c3c46,0x243f3f2825,0x120ffc56b5,0x28983fde850,0x25552ea93d0,0x123d28625,0x11b019081e,0x107701175c7,0x232410d66f,0x120f4c5f15,0x23241093c0,0x23287c090a,0x2c493d3567,0x23240ca492,0x2324134dbd,0x23353a1b3f,0x23240d9651,0x2326036a3d,0x23372a37bf,0x23240f9e20,0x23240cd853,0x232a2b9505,0x23247eb569,0x233fbd9c73,0x2326bfee49,0x2326bfed6a,0x2326bfef75,0x23240ca493,0x28bc34a9e7,0x23240ca41a,0x23245ce114,0x23240ca832,0x23245ce116,0x23240ca76f,0x232560044d,0x233686d1cf,0x23241099e4,0x2335390f1b,0x2325600045,0x25ebdb2583,0x13c00151688,0x2328e09688,0x248c3b7e7d,0x13d92818fe6,0x24728149e6,0x2472814a3d,0x2324118961,0x23353856e3,0x23240d58e9,0x13c08acd4bb,0x13c0015168a,0x2328e0968a,0x248c3b8295,0x13c080600b2,0x9b265aaa,0x11ce6a2a,0x13c08acb3fd,0x232c3318ba,0x2472814e55,0x232419ea81,0x233540b803,0x23240ca72e,0x13c085d194d,0x23241936d2,0x13c0811ad23,0x23240fa238,0x23240fa444,0x2335388a0f,0x232a33f625,0x13c080a3f95,0x232a3826b5,0x233dd0215f,0x27baee9f8d,0x2537bf853d,0x12f5f1c67d,0x23d8287423,0x124a722326,0x232620ba2d,0x34a9acf30bd,0x23259aa82d,0x24728149fd,0x26c23bfbbd,0x27baeea029,0x28081d3c3d,0x12db437903f8,0x2324799361,0x233e33c793,0x11b07d7696,0x34cbea1cae,0x12f5f1c68d,0x2472d0e288,0x2537bf853b,0x2537c3b9cd,0x233537a564,0x451f9a8f1d2,0x12f5f5fb0d,0x11a781542f,0x2e159b44ccf,0x23245c728e,0x233537a547,0x12f6ed2618,0x2484a37718,0x16936d518,0x23d82410fc,0x18449fdd92a,0x122ec925,0x124a6dbfc7,0x18395e66b67,0x2324b00895,0x2483a81767,0x1a1ff199f188,0x9436695,0x8a00107,0x12f5f1c667,0x1683b7567,0x23d8284303,0x124a71f206,0x23d82416c6,0x23d82410df,0x1824775fade,0x124b19867a,0x124a6dc02e,0x34a9acf30cd,0x233711106d,0x24b71c800d,0x19bafde0d,0x248c4002a1,0x2f2e76aeda6,0x2472814a0d,0x23240ca38d,0x23e94ade0d,0x232412b021,0x23e94f6261,0x2bfc02c85e6,0x34a9ad3654d,0x34aabfa32cf,0x11a7815442,0x248c3c23f2,0x23240ca38e,0x2325ea42c5,0x11a95abf4a,0x24b7141ec5,0x159afafd25b8,0x34a9acf30a5,0x19ba77cc5,0x8a0011a,0x248c331f21,0x2f2d643ce46,0x757924882fb,0x2472857e8d,0x233537a563,0x2be3e47aad2,0x11aaecf55b,0x153485aabb,0x3a6cf59bb,0x75643d83b49,0x75654ff08cb,0x23353852ca,0x2335396306,0x24740f4d48,0x2663e69167,0x14d630406a,0x247285a989,0x233537d05f,0x24728149e5,0x11ce6c35,0x15714a7ea,0x23240ca38f,0x232412b439,0x37f43f68349,0x233e2b6673,0x11b0751576,0x233539631b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_7 : LevelNA s12_T 5 s12_d_5_7 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 239 [0x7b3a97b3328b33822b291cfb9a5d81cf,0xa92cfa9a97a33319a92cf7afba9c10c2,0xb4402f2214d4cd24cd4cd82837f37f1e,0xd0e2b29b9b5d4489b5d0eb98915d02f2,0xdc5d30823b221b2b95cdb92bf1f2b9b5,0x5d31f7d5d336cd6cd7d6f19b9c5da9c5,0x3190b7cd8ba93cf2a93cfa987cd231fd,0xf51f84df99b407a57f57f19a91bd5d3,0x10c08b18cd288cd43fad3fada6dd0f6d,0x387f45d020c377f45df10c389cd5889e,0xd8b4b15ab167f6b2977fb9877f120c,0xbd58da9c5d822f358d158d32de2c2a9,0x4a632fb9220c21eab0e5daad25f1e5d2,0xb6613d813d3568d51968d1b132f320c2,0xfdb24a00d42fb9420c2b94cf61f00d0d,0x42f894cf142]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_8 : List (List Nat) := decSt W_tab 524 [0x61a5e2d56cb,0x34cbe1bb8e,0x26c240304d,0x233537a5a7,0x233537a5f4,0x24bfafeabd,0x501719d1dbd,0x11f41f3a,0x23354024a3,0x11a789d3a6,0x23240d6932,0x2335a4936f,0x11a7ee4272,0x23240dc136,0x23240ca390,0x28983f9b5a6,0x23240d6726,0x243f0ce166,0x2324195742,0x23247e097a,0x24bfb41b4d,0x50171a14e4d,0x23247dc5fd,0x24bfbc7a71,0x24bfa7899d,0x11f4255d,0x50171a9ad71,0x2720c899d,0x2324195525,0x234ef62853,0x11c13fd756,0x2326c854ad,0x2325a73ddd,0x241ccbda23,0x128f158926,0x23241351d5,0x23265b660d,0x512ff579f4d,0x232412b645,0x2326079acd,0x28983fdea4d,0x23241353e1,0x2325a30d4d,0x243f11160d,0x232413d8ed,0x232702fc8d,0x232419369e,0x23256434dd,0x234ef60be6,0x25f476ed63,0x466a62adae,0x2324f315ad,0x137f34c626,0x23270726fa,0x11a78a2fc2,0x23240e172e,0x23240df462,0x23240ca391,0x154e3fdee6,0xc694bb247cf,0x23368b029a,0x294dfe80bf,0x6104443bf,0x61a559594ba,0x34dcb53692,0x23368b028f,0x2338322b2f,0x23353a236f,0x2337eaf19f,0xac4029aafcf,0x23353985d3,0x233896b8af,0x7ae198e72cf,0x23353aa87b,0x23398588bf,0x233619e32f,0x369aa16c3e,0x23240d9c5e,0x23361a912a,0x1134197a,0x23240ca392,0x23367a3c06,0x11a8641f6a,0x34cceddd82,0x11a9807872,0x369c058a02,0x1b3783c2,0x11a78336e2,0x11a9e505f2,0x375fd74452,0x27baeea441,0x27bae6631b,0x27baeea3a5,0x33ec7c553a,0x27bae6425d,0x9766ce7aec2,0x28081d4055,0x12db43790810,0x2537bf8955,0x12f5f1ca95,0x23d830d543,0x124a7a8446,0x23d91f7031,0x124b112361,0x23245c7081,0x23d8244393,0x124a6df296,0x232620be45,0x34a9acf34d5,0x23259aac45,0x2472814e15,0x26c23bffd5,0x2324799372,0x234f5a9513,0x11c1a44416,0x34dd10ea2e,0x23240ca7f7,0x11a78c359e,0x12f5f1caa5,0x23245c3bb9,0x248c3341dd,0x248c8b16cb,0x2f2d68f344e,0x2472d0e28a,0x2537bf8953,0x12f6ed261a,0x2484a3771a,0x16936d51a,0x23d91f763d,0x23d8241514,0x18449fddd42,0x232508087d,0x27774ec91a,0x2537bf893d,0x122ecd3d,0x11336c14,0x21c52e742,0x124b11296d,0x124a6dc3df,0x18395e66f7f,0x2324b00cad,0x23240ca71f,0x2483a81b7f,0x12f5f1ca82,0x14d6d3a44a,0x12fe209d9a,0x1a1ff199f18a,0x12f5f1ca7d,0x9436aad,0x12f5f1cadf,0x8a0051f,0x12f5f1ca7f,0x1683b797f,0x23245c84f9,0x23245c417c,0x23d830a423,0x124a7a5326,0x23d82416b8,0x23d82414f7,0x11336bf7,0x182477e5bfe,0x23245c8f36,0x124b198a92,0x124a6dc446,0x1bf8d4c242,0x248c341eeb,0x232c3faa6a,0x232620be2d,0x23240ca7f8,0x2776536d7f,0x15e89d1c82,0x34a9acf34e5,0x2337111485,0x24b71c8425,0x19bafe225,0x248c4863c1,0x2f2e7734ec6,0x248c3370f1,0x2472814e25,0x23240e7f92,0x23e94ae225,0x2324193855,0x2327e10a5d,0x23e957c381,0x234f9d9e13,0x11c1e74d16,0x23354055f3,0x34a9ad017f2,0x23240ca7a6,0x2325ea46dd,0x233711145f,0x11a95ac362,0x2f469471bdd,0x2f2d63fa032,0x2da8d046fa,0x24733dd12a,0x24b71422dd,0x24b71c83ff,0x23240ca732,0x34a9acf34c2,0x34a9ad13ca6,0x159afafd25ba,0x157d12f2a,0x34a9acf34bd,0x19ba780dd,0x19bafe1ff,0x34a9acf3532,0x8a00532,0x23240ca7f9,0x248c331f32,0x232419379d,0x340ec9f65d,0x248c4811e3,0x2f2d64c2f66,0x2f2e77300fe,0x2f2d63fa1b3,0x22d53e68c0c2,0x28081d4053,0x23259aac80,0x2472814e50,0x24740f4d4a,0x23259aac2d,0x23240ca7fa,0x2663e6957f,0x14d6304482,0x2472814ee4,0x75792488713,0x2bfc02c8a13,0x247281b86e,0x24728e0aa9,0x233540317f,0x2be3e5036ee,0x23240fac76,0x247278ecdd,0x2be2d1cacc2,0x24728453b6,0x2472814dfd,0x11ce704d,0x11336c13,0x15714ac02]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_8 : LevelNA s12_T 5 s12_d_5_8 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 230 [0x22f52f020c7752fa9520c2778d7a13d1,0xcd7a7a97f437abcd862f43bcd71d6ba9,0x320c8898d0e7afafacd520c5cf0b97fc,0x5ecd7680b57dcd70a8d8702f5d798d23,0x33cbdb1fcbd0cf7773d71d72f72fa92b,0xbccd4301f73d7603ca9a7f88a7f3372f,0x88d4330b703c19a7f7b7f1377ccd0379,0x8b7f7aeb62f71d8c8d120c3bb88d63ab,0x3c00d9b7e10c781919c03c7c03c62f23,0xb3197773d3a2f7ad7f392f892f3e5dd0,0xcdd5d0cd7b300d00d47f00d7cd420c7,0xdf5de8d238ba98e8d8b32b92fa98fcd2,0xf07f877ae8db2ff5df8d63c7f1bd8d00,0xd0cd85d00d220c7b377e7f0bf10cb1,0xda8d08f2a92cda9808f8a9fcdf7f1cd,0xa8d0dd6a900d0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_9 : List (List Nat) := decSt W_tab 524 [0x11aaecf973,0x153485aed3,0x3a6cf5dd3,0x75643e09c69,0x756550769eb,0x2336a425d3,0x23240e83aa,0x232419373e,0x2327e96b7d,0x37f43fee469,0x234f5233f3,0x11c19be2f6,0x2338d160a3,0x113529b6,0x61a5e35b7eb,0x34dd08890e,0x23240ca8b5,0x23277c7cdd,0x2338a34a5f,0x30011e5f7a,0x2325c8c25d,0x3002e2dc3a,0x26c23bffbd,0x12ef871d,0x11336c57,0x23240ca83a,0x23241937de,0x7564c73d623,0x11336ca4,0x512ff536ebd,0x23e94ae22a,0x28983f9b9bd,0x23240ca7a8,0x2458beb27a,0x13d52107a,0x1a551b79cc2,0x243f0ce57d,0x37f43f227cc,0x243f0ce58c,0x11b546ca,0x2335402297,0x11a789d19a,0x2324193693,0x23258188cd,0x234ef60bdb,0x26307ebca3,0x34dcac5cae,0x2324b86dcd,0x13072527a6,0x2bfc063b9d,0x2324a37912,0x2324a37b1e,0x234ef64b1f,0x11c13ffa22,0x2324a37b0c,0x2329495abd,0x2326d916ed,0x2469fa76e3,0x12dc4425e6,0x23292c06cd,0x512ff5ffe8e,0x27a9ff05d,0x23e95771ce,0x23e942810a,0x234ef663af,0x11c14012b2,0x23241b1765,0x1a68669ae9d,0x2458beb89d,0x13d52169d,0x23e95771a3,0x1a551c42c66,0x232930375d,0x243f197530,0x243f04845d,0x11b54ced,0x37f43feb770,0x234ef62647,0x11c13fd54a,0x23241c3a0d,0x2325e6164d,0x37f4c921e23,0x23241936a3,0x11c13fbaae,0x234ef60bec,0x23503041c3,0x234ef60bd8,0x27e5dc34e3,0x234ef60beb,0x61a55a22423,0x234ef60bae,0x338969ae,0x25b85a2d5d,0x11c1bd6776,0x1410fe98e6,0x55936394266,0x11a78a193e,0x23240ca7a9,0xa68abea,0x2ae9a1c4bf,0x23377e032c,0x34dcb519ea,0x233541d487,0x233a5b356f,0x54272a1bf,0x2630722d2f,0x61a559594af,0x34dcb5200e,0x233541e6f3,0x3c08991ff,0x233543099b,0x23388e578f,0x2494cee8ff,0x372c6b3efe,0x304752951fe,0x23240ca7aa,0x2494cf8282,0x11340502,0x11a78af02a,0x11a78b9802,0x30476638a22,0x1b0d9e22,0x24bfb01bdc,0x37f4d464238,0x233537a33b,0x35c39b081c6,0x501719d4edc,0x50236d2f1b8,0x50182c819c3,0x2335a4b223,0x11a7ee6126,0x28983f9b5b5,0x233537a358,0x11a7815223,0x5030d37fa78,0x5017af13838,0x272d59e78,0x233537c3fb,0x35c39b0a286,0x24bfafe6aa,0x1a44344aa,0x50182c83a83,0x11a781734a,0x233538d7e5,0x23357ee0a6,0x34cbc8982e,0x11a7821a69,0x13071ce746,0x512ff539fdc,0x23240cd854,0x23e94c31ac,0x28983f9eadc,0x243f0d169c,0x23240cd890,0x37f43f2ea30,0x27cc16c0ac,0xcf5a83a02dc,0x12ecd1301b30,0x2336ce0747,0x35aa79ce1e,0x23e94bfc74,0x513c48942b8,0x27b004728,0x513107e6ac3,0x28983f9b5d2,0x1a686720bd2,0x1a562e2f4e2,0x233dcf965f,0x11a781529d,0x23eb244b68,0x38078a43378,0x28984e885b5,0x2560f9135a5,0x2899524b5c3,0x11a781521b,0x11a782455a,0x2c62ef0678,0x12ff9397b578,0x8a000ff,0x37f43f2e824,0x3805ee9ff38,0x1b5ebf188,0x233537a31f,0x254ec01c2c6,0x15708d79f4,0x37f551d4277,0x233538faa1,0x243f0da5e4,0x2336c9d6b7,0x11a91385ba,0x233537c1d3,0x123a03f6a,0x233538fab0,0x61a5e2d4877,0x34cbc4679e,0x23241247bd,0x2326c42005,0x11b0194f6e,0x23241278dd,0xa68adf5,0x23353cf3ef,0x2335397faf,0x294e02af43,0xc694bb245c3,0x25f46e8c73,0x23353a2787,0x2340c58fe3,0xac4029aadc3,0x2630765bb3,0x28c4cc4343,0x54276d043,0x61a5599c333,0x4661d80a4e,0x7ae198e70c3,0x23412a1d63,0x3c08dc083,0x233539d18f,0x2a1340ea83,0x2494d31783,0x3047db8882e,0x232411cced,0x23353852c9,0x232411fe0d,0x127a3345,0x13071d03e9,0x11a783daa2,0x11b213dd26,0x34cceddb76,0x375fd74246,0x11b2786aa6,0x307120a3b46,0x2b6b44f46,0x5030d37fc85,0x5017af13a45,0x272d5a085,0x24c02105e5,0x233dcf5b4b,0x35c424839d6,0x3012452f05,0x35c2889b446]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_9 : LevelNA s12_T 5 s12_d_5_9 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 251 [0x728f700dd4bf7f1dda9c2f8c2f319e7f,0xf73dd233dd72dd0318f7a2dd4b3c2f37,0xf09d197cfa9620c2a9d7fa938faa2c38,0x888d2f7a06d706da9720c2a9c1f09d17,0x3f8a913fa2f720c889cf7a68f4198888,0x1b33f86dd4a913f33f620cf1f7a23f82,0x9733c877d2f07cf4b77a820c65d7a7dd,0xf2f7019933c877748f07833c7e2f219a,0x819d43d1f3d1f1bdabd2abd03f768197,0xbdacf187f0129d614a920c52f20b19d0,0x8d88f52d39d030d0438f88fdb052d897,0x7cf24a6298f24a14d4cd14dbcf4439d0,0xb6e1f130d8409da8f30d452d8dd1a20c,0x99d2f0a20c1130d06d24a30d08dd52d5,0xf09ddb9eb09948f0449d99e2f26b0089,0xadd8ccfbcd34add449903f6469a889f2,0x40bccf89]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_10 : List (List Nat) := decSt W_tab 524 [0x24c02105d5,0x37f4d464445,0x24bfb50cd5,0x24c5f8bea5,0x11379a7b,0x24bfb41946,0x1a4477746,0x501720e38e5,0x5018b5fd1d3,0x11b0190a9a,0x501720e38d5,0x50236d2f3c5,0x272191943,0x241cc7ca53,0x128f117956,0x2325a739d5,0x241cc399c3,0x128f0d48c6,0x28983fde851,0x2325a30945,0x233e0e3343,0x11b057e246,0x23241526ce,0x233dd06f35,0x11379a98,0x2346a5ae26,0x4662124fee,0x232410d5a3,0x11b019b1ae,0x11b019b1b9,0x8a433a3,0x11b096bab6,0x512ffc489d5,0x23247eb775,0x23ec068bd5,0x289846ad4d5,0x243f7e0095,0x23247f3245,0x37f458cbac5,0x27ced11ad5,0xcf5a8aaecd5,0x12ecd2c9ebc5,0x23241357f9,0x267da4f843,0x14efeea746,0x20ebdc01a2e,0x176a8a5ac6,0x51301a229f5,0x23eb999d35,0x232c58cfd5,0x232412b851,0x27ee673a83,0x1660b0e986,0x513c48944c5,0x27b004935,0x27aac8003,0x28983fde86e,0x1a686763e6e,0x1a56b7a8c32,0x8a4341d,0x23eb244d75,0x38078a43585,0x28983fedbd5,0x23241355ed,0x233fc1cd03,0x11b20b7c06,0x1a551bbcb9b,0x2c62ef0885,0x243f9b5485,0x2458cb4843,0x232410d59b,0x28983fde846,0x2898400bcd9,0x12ff9397b785,0x1242eb285,0x13d5ea643,0x28983fde89b,0x8a4339b,0x23eaa26c05,0x1a56b7a342e,0x1a551bbccc0,0x1aac5ead4846,0x2440a347f5,0x37f45888a35,0x232412ba5d,0x2675119183,0x14e75b4086,0x2560f956850,0x233dcf5923,0x254f49978ca,0x3805eea0145,0x232413e94d,0x254dadaf546,0x1b5ebf395,0x243f14280d,0x11379a5f,0x123a47206,0x157091ac90,0x37f5db4d9c7,0x23408f18a0,0x1138f1e1,0x61a66c4dfc7,0x46620e1f5e,0x232414e0f9,0x2340bd2ec3,0x34423e5ac5,0x232412b22d,0x11b01965f2,0x29c6124dc3,0x233f097484,0x4661d82d1a,0x233dd05aaf,0x113ceb2f,0x23419f6d23,0x610487243,0x25f46e8c7e,0x61a5599c33e,0x4661d820d2,0x233dd1bed7,0x233dd168df,0x234218ed73,0x250ce2b603,0x476315516e,0x3fa3db0f62e,0x250ce36609,0x11384a09,0x137f2ca269,0x55936311ea9,0x11b01a34ae,0x11b01b71f2,0x3fa3f194276,0x23cae876,0x17c0482baa,0x11aa349c8a,0x344ada22a7,0x23353a2993,0xcaf828b8dde,0x19cb054e,0x2335397da3,0x233d905f97,0x23353983c7,0x3a5282985e,0x19cb0533,0x23353a1f57,0x345c00f027,0x23353bb8b7,0x2e5cf017e7,0x23353ab8db,0x233619dfab,0x2335389a6f,0x2494cee543,0x233538cb8f,0x369a9a3a0e,0x19cc33ce,0x34cd80833e,0x3047521ad2e,0x19cbc12e,0x34cde510be,0x2335385342,0x23367a3c96,0x34cceed322,0x11a78330be,0x375fd86b12,0x11a783d066,0x256d4e89c75,0x2368be4a39,0x3a2d2157b4,0x3a27b68b7a,0x35327f24ed,0x11a7964c06,0x233ac3f9a4,0x34f6747457,0x254ec16bc2d,0x34f6741423,0x254ec16bc7d,0x2551f872ae9,0x34f6735c47,0xe47f9248df,0xa25f606dee4,0x3e8965135a6,0xa25f6200035,0x256bb1546e4,0x256bb2e6835,0x2551f86edda,0x1aa3e5ba324,0x513440395b3,0x258b50df524,0x259c77acd24,0x9e40191083,0x9e4019cc7e,0x1aa3e74c475,0x2551f86eddb,0x9e4019c56f,0x258b5271675,0x259c793ee75,0x37f88a24edf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_10 : LevelNA s12_T 5 s12_d_5_10 := levelStepA_fast (nl := 393) (nx := s12_x_4) (decHints s12_P 219 [0x903d43f45d99adddcf5cfbb4dcf62f24,0x99ccd048985b299935f03db99997f849,0xfb9cf463fa5d99ecf88d6453f99ecf89,0xcb96b44994dd6463fa5d9968f048930d,0x13f2b9b5db9e7db9c43c0ebb6b429920,0x92bf0b73f30d49d23f2b930dbddb973f,0xf30d4a5db8f95d5b29ab4999bfb5dd6b,0x6430d95deb6dd2459db930d59d33f4c8,0x898988932f890e9978f40b8fa5ddb7dd,0x83fb988989d8f9998d22989eb0dbd898,0x4aecd9968945d93f45d9945d99dcddb0,0x6814aa0d00fd9b833c6814ad8ff5d681,0x6bba2c1b881b14d9b933c6814a83fa8d,0xb5b8881b888f80b2b8881b883cd83b1b,0x8880b0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (((s12_d_5_0 ++ s12_d_5_1) ++ (s12_d_5_2 ++ (s12_d_5_3 ++ s12_d_5_4))) ++ ((s12_d_5_5 ++ (s12_d_5_6 ++ s12_d_5_7)) ++ (s12_d_5_8 ++ (s12_d_5_9 ++ s12_d_5_10))))
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := (LevelNA_append (LevelNA_append (LevelNA_append s12_l_5_0 s12_l_5_1) (LevelNA_append s12_l_5_2 (LevelNA_append s12_l_5_3 s12_l_5_4))) (LevelNA_append (LevelNA_append s12_l_5_5 (LevelNA_append s12_l_5_6 s12_l_5_7)) (LevelNA_append s12_l_5_8 (LevelNA_append s12_l_5_9 s12_l_5_10))))
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 2596 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := decSt W_tab 524 [0x4b152f747806,0x24ae891986,0x47ee1707629a,0x47ee1f9ef9ea,0x286e06a70076a,0x47edd28e6afd,0x4810edfb0cff,0x2422dccd4102,0x47ee17075446,0x239388dac6,0x23240d6b3e,0x47edc9ddb04d,0x2324119bcd,0x4b152f7477d8,0xe98dba91b95f8,0x4b152f9a2cbb,0x4b152f9a2aaf,0x4b1540d1bc7b,0x47edca56680b,0x4b152f9e5d4b,0x4b15a784162b,0x550673b858ab,0x4b152f7477c7,0x4b152f7485fa,0x4b152f78b689,0x4b15409f840b,0x47edc9dcf75c,0x698c6cee9d20e,0x4b152f9a2aa8,0x24ae80c863,0x24ae89193f,0x4b152f7477b3,0x33a88399e09f8,0x24ae8931b4,0x4b152f748a10,0x47de6d43a35f8,0x24aebb5dd8,0x2989fde8b8,0x4b152f7477a6,0x24ae80b5fa,0x4b152f7477a5,0x24ae80b805,0x4b152f7477aa,0x3390d18dfaa,0x566585f6acab,0x7219ab0e8d8,0x47ee1707626c,0x47ee1f9ef9bc,0x47edd28e0cd5,0x4810edfaaed7,0x2422dccce2da,0x566585f6acd8,0x47ee17075418,0x48d1eaf406d8,0x193c40147d8,0x47edca0f2ea8,0x49069416f9d8,0x23240ca3cf,0x23240d0d16,0x47edc9dd5225,0x2324113da5,0x47edc9dd5227,0x2335380b27,0x11a781ba2a,0xe98da1ecd37bb,0xe98da1ecd35af,0xe98c8a241e4cb,0x7219adace4b,0x47edca77ec8b,0x2324abd80b,0xe98c90900d02b,0x47f93ec3fbab,0xe98da1ea782c7,0xe98da1ea790fa,0xe98da1eabc189,0xe98da2fd28f0b,0x47ee17078b2f,0x48d1eb19b9af,0x47ee1707729f,0x33a86af4fa9af,0x47ee173dcb3b,0x4906943caebb,0x47ee1731398b,0x47de549ebd7bb,0x47eff745cdeb,0x4d7b8f618aab,0x47ef3a9af96b,0x47ee17075407,0x47ee1707623a,0x47ee170b92c9,0x47edc9dcf62a,0x48aee0b2710b,0x24c0cf84a50e,0x2324328eff,0x48d1eb19bbbb,0x33a86af4fabbb,0x193cc8c5dab,0x47ee1817a87b,0x4d7b8f873fbb,0x47ee17bb7c1b,0x2324c0cadb,0x14e9b323da13bb,0x47ee30e73d3b,0x286e0596aafbb,0x23243257d7,0x232432660a,0x47ee170b92ea,0x232410e1aa,0x47ee170b92cb,0x2382664bcb,0x47ee170b92ce,0x11f4afface,0x47ee17076c7b,0x232432704b,0x47ee17076657,0x231c7f536ab,0x47ee1817a66f,0x47ee17bb7a0f,0x47ee30e73b2f,0x286e0596aadaf,0x47ee1707625b,0x23243255cb,0x2324326609,0x23240cb11a,0x47ee1707623b,0x2382621b3b,0x47ee1707623e,0x11f4abca3e,0x47f09a366e2b,0x23256c91eb,0x48d1eaf43def,0x47ee1f9f227f,0x286e06a702fff,0x47edd2e17bf9,0x4810ee4e1dfb,0x2422dd2051fe,0x48d1fc514b7b,0x48d1eb1dec4b,0x48d26303a52b,0x4ca8ead5beab,0x48d1eaf406c7,0x48d1eaf414fa,0x48d1eaf84589,0x48d1fc1f130b,0x47edc9dcf638,0x1f7169802860e,0x47ef7f362f6b,0x2324e24f5b,0x4d23cad1f5ab,0x47ee1f9f09ef,0x47edd2af3539,0x4810ee1bd73b,0x2422dcee0b3e,0x33a7532c458cb,0x193c42b2d4b,0x33a759983442b,0x47f1f9d1e2eb,0x33a86af29f6c7,0x33a86af2a04fa,0x33a86af2e3589,0x33a86c055030b,0x47edca568094,0x47eee4d8f5eb,0x47eee4d90e7b,0x232496e32f,0x47edcac7873b,0x4906a5743e7b,0x4906944d70fb,0x47ee1fd131fb,0x286e06aa23f7b,0x47edca0f2e97,0x47edca0f3cca,0x47edc9dcf654,0x47ee39592dc9,0x481154c5cfcb,0x2423439803ce,0x49069440df4b,0x4c975d1f6dab,0x49069416f9c7,0x4906941707fa,0x4906941b3889,0x4906a542060b,0x47edc9dcf64c,0x262e0cb8bea0e,0x47ee8f16f26b,0x47ee8f1704d7,0x23246cfd8f,0x4b7e81ba5dab,0x47dd3cd6084cb,0x286cedcdf5ccb,0x47edca029ce7,0x47edca02ab1a,0x47edc9dcf627,0x47ee1f9ef989,0x48113b0b9b8b,0x242329ddcf8e,0x47ef0fe3dd4b,0x47ee8f40d80b,0x23246cff9b,0x23246d1207,0x112b3353,0x47ee20898abb,0x4b7e81e4434b,0x47ee30eb6dcb,0x13bff9b984b,0x47ee1f9ef9ab,0x2324368867,0x47ee1f9ef98a,0x232436969a,0x47ee1f9ef9a7,0x232410e1a7,0x47ee1f9ef98b,0x238af9b28b,0x11fd43618e,0x47dd4341f702b,0x47f13d270e6b,0x47de549c622c7,0x47de549c630fa,0x47de549ca6189,0x47de55af12f0b,0x526b6aa852ab,0x526b6ada9758,0x28441ca838,0x4c51264629ab,0x4c0aef6ce5ab,0x286cf439e482b,0x47ee30c18847,0x47ee30c1967a,0x47ee30c5c709,0x47edc9dcf662,0x48e389d5640b,0x24f578a7980e,0x23240ca385,0x23240d963f,0x47edcb2c14bb,0x232560003b,0x286e05944fac7,0x286e0594508fa,0x286e059493989,0x286e06a70070b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelNA s12_T 6 s12_d_6_0 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1152 [0x73d076d854d18b9d11a1a8876d33103,0x69d69d77a2d3085b33c20c331892d301,0x5e20c888d1d3889a2ddb09992d298989,0x20c322d31a4bd1d83df20c6ed386ed33,0x2864d79df94886d0276d3d9d022b96de,0x3033b6df9f98888814f79df979df984d,0x4d44f3588894dd1d3323389ed28ed332,0xed14f5130c26c6d864f2880ad20c6d08,0x4f03eed288ded824b3b94d03e9d5888c,0xad373d9d7b3320266283ad22574f063,0x9d202a6da4da9a9a3d2192bdeda9230c,0x292b93db9430c8ed6b4b9e6d4330ccbf,0x530c0bb6d658b56eed282b4db9b9a3d2,0x8f6d331a332334a4a0ba4d81630c64f1,0xc4d2201a817d331a30368f6d8c2d1a1a,0xd8837d337b1e36827d3336320730c333,0x3d02200282b0b27d317db989d4d89d89,0x481fd60d81bd3d634a1e60b1b0b84f3b,0x42d23d51ad1d1cb1a8885ad1a1a2fd53,0x3b5ad65b2de20c022d31a888f4d1a23d,0x44f20c83d4fd43b6ad8f6da30c3b57d3,0xc64d74d0367d8ad5a334fd79d23d67d,0x89ad8338e2d338422c31a23d5a5a33f2,0xfd23d60d8ad60db4f323daad388a4f33,0x23d7fd23d1fd4ad9b8ad360d60d88885,0x336bcad377d5fd8888888cad60d3b9ad,0x8fd3fad04d3338815d333bbad38e32c3,0x5d36ba4f35fc30c888fafe2d888bfd33,0x25d32b6b2b05f34b97d2bd05d887b2b1,0x484d79d1b6b2b15f387d35d60d9fd60d,0x7d4414f888884bd80bf96ed79df2d83d,0x7d4e9d65f44d30c24f7ed860ddfd488c,0xd45b45ff9886bfe30c875f04d89b4bdc,0xd62c48d7d455d4f9d60d434e2d488855,0xabdf9a7df94f989bf48bd4455faaf348,0x2b0b95f4b7db6d0e60d1b2b0b85f4dfd,0x77d208e7d1ab5f128800f33a5f31040b,0x9ed530c105d10f2008ed430c8982d30f,0x40cc5f2ddd113101a40f14fd087d20f,0x850f33140c8343332d441e1dd5f292d3,0xf11340c2929fcf07de5f140c55532338,0xfd94d31a88880f1a70f567d360f566ab,0xd2d65d3f4d80fbad682c56fdaedbed05,0x4ff5f032f2d0f5ff3d90f97d817d782c,0x408d1c6d440c0888806f41c4d80d30c4,0x5f06f02075d4bd2075d1a1ac0f1130c2,0xbbd54f330c89cfd1ad3020ad230c334,0xc1a11316f1b7db0f64f630c1a7da0f20,0xd23d0bc0f8ad442d6baf631a8ad8292,0x95b318d3d0f65675d511a2318888d0f6,0x5d6e0f11340c26f2929fcf836f4b3651,0xbe7d1a70fc2deb1a23d42d51af0f568,0xf801f2fd42dc2d8888d92c140c60d4b,0xf60d7fd8aa2c60dc2dabb9d8888876f7,0x1c6f01fb6f1821f60d88888da2c60deb,0x6f1a1a30f76f1a54d51aebfd6f51adbf,0xf540cfbda2c5adf4d824d36f1a8880bc,0xdd88881f1a31f80f7b6bd92c50c2c571,0x1919d2d88fbf18dedd65dcbf197b24de,0xd2911f2946f1cd5886b81f1ae6f1957d,0x5b5bf6f1a41ff7d293fda30c0b2cd82c,0x1a90f8b6b56f16ad11f3d27f8b96f188,0xb6b66f551a52d85d1a8d1f52b4b5b91f,0xd1cf5bd2add6d0c7dced1b4b5ba1f1a8,0xd8225d6f0440c0365ff4f82dfda30c45,0xcf8902f19deda5d36030824ead8888a5,0x320eed4cd6b5d6137f001caf032993d2,0xd7cd531a86cd331a43825531a85cd335,0xf31f3577f21a88857f1a847f82551a6b,0xd2c5d26cd295cd993b8cde6f5b373b57,0x67f28dd5]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := decSt W_tab 524 [0x23240cb109,0x47edc9dcf621,0x232410e1a1,0x47edc9dcf747,0x47edc9dcf6b2,0x47edd28dea09,0x4810edfa8c0b,0x2422dcccc00e,0x23240cea59,0x47edc9dd2f71,0x2324111af1,0x47edc9dd3097,0x47edc9dd3002,0x23240ca34e,0x23240cea4a,0x47edc9dd2f59,0x2324111ad9,0x47edc9dd2f5b,0x233537e85b,0x47edc9dd2f5e,0x11a781975e,0x47edc9dcf631,0x47edc9dcf61f,0x47edd28da67d,0x4810edfa487f,0x2422dccc7c82,0x23245c3b4f,0x47edc9fa3fd5,0x23242e2b55,0x47edc9fa3fe5,0x47edc9fa3fd3,0x47edc9fa3fbd,0x23242e2b3d,0x47edc9fa3fbf,0x233554f8bf,0x47edc9fa3fc2,0x11a79ea7c2,0x47edca49d65b,0x47edc9dcf636,0x4981741330ab,0x47edc9dcf618,0x4810edfa4673,0x2422dccc7a76,0x47eeb168cc49,0x23247dc1db,0x47edd28da481,0x23242e2941,0x47edd28da49e,0x498174176f89,0x47edd28da480,0x232410e198,0x7289090308589,0x47edd28da473,0x233de85d73,0x47edd28da476,0x11b0320c76,0x47edc9df4dcb,0x47edcb30454b,0x47edc9dcf63b,0x47f0c5176feb,0x47edc9dcf64b,0x2422dccc7e8e,0x4810edfa4bdf,0x4810f2c5e78b,0x4810edfa4ac6,0x4813a480818b,0x4810edfa4abb,0x4e2b29abc10b,0x4810edfa4acb,0xc7de72e239b0b,0x4810edfa4a8e,0x34cb9eb28e,0x47edc9de22f3,0x23240ca33e,0x47edcabf261b,0x47ef29742beb,0x2324b869bb,0x4d35588846ab,0x2422df34696e,0x11a7828af2,0x2424abc6df4e,0x26f2864ec50e,0x13071cd2ce,0xaf29ae375860e,0x47ee17075463,0x48d2494970ff,0x48d1eb19b9c3,0x47ef3a9af97f,0x286e0b79a64ff,0x47ee1707546f,0x47ee17078b2a,0x47ee170bbbb9,0x47edc9dd1f1a,0x48aee0b299fb,0x24c0cf84cdfe,0x48d1eb19b9b7,0x33a871e9ddda3,0x48d249498974,0x47ee17078f40,0x48d1eb19f710,0x2324329310,0x48d24a59c368,0x2394992ce8,0x47ee17919468,0x48d1eb7e4728,0x48d1eba82cc8,0x48d263295828,0x4ca8eafb71a8,0x48d1eb19b9aa,0x48d1eb19bbb5,0x48d1eaf406c6,0x48d2494970e7,0x47ee17075414,0x1f716e52ce3ea,0x48d1eb19b9b4,0x2393ae8d74,0x48d1eb19b9c5,0x23243255c5,0x23938089c1,0x112b16c1,0x48d1eb19b9b1,0x47de5b93a09a3,0x48d1eb1a3eb3,0x2393af1273,0x48d1eb19fd33,0x2324329933,0x239380bac3,0x48d1eb1a11ab,0x14e9b3932845a3,0x48d1eb265dc3,0x2393bb3183,0x48d43aa667a3,0x48d1eb19b9a9,0x23938089a5,0x48d1eb19b9ca,0x239380775a,0x2393ae8d6b,0x23243255d8,0x48d1eb19b9ae,0xf5c8be21ae,0x4d23caf7a8a8,0x33a757fc90ff3,0x4d7b8f618ab3,0x47ee1707542b,0x47ee1707729a,0x47ee170ba329,0x47edc9dd068a,0x48aee0b2816b,0x24c0cf84b56e,0x33a757fc92250,0x47ee17079fa0,0x232432a370,0x33a8965c51638,0x33a75807d3608,0x193c4b56dc8,0x47ee1767aec8,0x33a7599a8f728,0x47f1f9f795e8,0x33a86af4fa9aa,0x33a86af4fabb5,0x33a86af29f6c6,0x33a870d7f60e7,0x47ee17919474,0x47ee1707c684,0x4906943cc744,0x25dab03df4,0x47ef3a9b11f4,0x286e0b79a7d74,0x47ee17076c76,0x47ee17075430,0x47ee173dcb35,0x47edca0f2e96,0x48aee0e4a977,0x24c0cfb6dd7a,0x47ee17075420,0x23243255e4,0x23ae536128,0x490694cb1fc8,0x4c975d4520a8,0x4906943cacaa,0x4906f26c63e7,0x262e118b647ea,0x4b7e81e010a8,0x4d7b8f619d10,0x286cf29e42650,0x47ee17076652,0x47ee17075403,0x47ee17313985,0x47edca029ce6,0x48aee0d817c7,0x24c0cfaa4bca,0x47ee17075461,0x2324325625,0x231c01e46c8,0x47dd434452328,0x47f13d4cc168,0x47de549ebd5aa,0x47de5a81b8ce7,0x47ee17921973,0x47ee1cb0f478,0x4d7b9071dd28,0x25dbc077e8,0x47ef3bab4be8,0x286e0b8aab768,0x47ee1817a66a,0x47ee1817a875,0x47ee17075511,0x47eff745ce06,0x48b10e1b48e7,0x24c2fced7cea,0x47eff745cde6,0x23251cf52a,0x47eff745cde5,0x23251cf735,0x4d7b9015b0c8,0x57b30aa462a8,0x4d7b8f873daa,0x4d7bedb6f4e7,0xb8253755713ea,0x2ad8728ff8,0x4d7b8f618aa6,0x25daa7c23a,0x25daa7c445,0x4d7b8f618aaa,0x59f6d05f2aa,0x5cd78f0e1da8,0xa3784714bc8,0x286cf2a983a08,0x47ee17bb7a0a,0x47ee17bb7c15,0x47ee17075485,0x47ef3a9af986,0x48b051707467,0x24c24042a86a,0x47ee8fcb1888,0x47ef7fea5588,0x5cd78f9c90c8,0x13c0025d8c8,0x47ef3a9af966,0x2324c0c8ca]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelNA s12_T 6 s12_d_6_1 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1255 [0xdaa3b0d04d4858d43336fa6d3343aa33,0x68d51f332f24d5028acd33c30c24d304,0x878d3361f313d333840c30b22f0b58d4,0x1f3852f3368d3371f3efdefd13d840c8,0xd3336885cf6663226056530c2c362f7,0x8d78d55da40c3888d0df3381f35cf37b,0x220028ecd0df33d32997fb99b478dbb6,0x16d391f85f05f1ccdd40c52fc40c4cf0,0xbcdf40c42fa7f65a1f5672f350b1b88d,0x703cfad01b81b98d1a395f15fab1050c,0x50c0bdacd250c4b8d150c5c2c3b7f24d,0xf99d3b0d388c8d3433318dd9d25fe5d3,0xc4b1f3a2ffbfd7f388d03c33b8d33fb,0x37abba3da2d4650c7bb8d550cbfd4455,0xc3dc8d1bc8d250c7a987738d8d0df33d,0xf1938d19d3d86cf30bd8d88d16d30cd7,0xe2d8e8d98d1a3a4d782f1b82f350c8e7,0x850cd7d58d750c46f880dd320241a08f,0xb33d41dd88882dd3b8d68d81dd9bd22f,0x8f2fb91bb988806d78d34e6d41dd444c,0x9fcf29823ffcddcd1a02f298889cf488,0x3dfb2dd3b2dd750c1bb9b9891bb933f2,0x47d5dd7dd29a50c6ddd8decd1b33d99e,0x1a33db4d993dd3b3dd850c78f293cd29,0xd812833c421a733c024bf006dde8df5d,0x88f022bd20829d0219d8933cab114a95,0x1e4d8a8f18dd098f1227f012bcfabd08,0x66ddf8da8d1a16d03d3bd14a89dd148d,0x66bb7dd6cf1e636200651a53d1fccf1a,0x2fb5d1a85ddcf25d553f85de1f43f25d,0xa51e1aecf1a1a52d2321a49da30cb2f7,0x3f35d1a5863f35d5cb78fe7f66611651,0x9ad5a5a00bdd4614aadd5ddf7fa7f1a7,0x8f159d88a4fc8ff93b8ff9cdd77dcdd2,0xd83d3283dd50c424fdc50c883fb50c1d,0x104000e50c488888753c2859df9bddfd,0x1083f5a260753cb50c079d14df08d53c,0x3f3df4e8fa9f50c3b0edf91ed846c50c,0x2dab112df4df024201df2f9a53c2024a,0xf2df9f5ff9363c160c88885df08b3f0f,0x373cf9839ff9fddbb363c88888829ff9,0x3cf988973cf988673cf9f2d573cf9f98,0xdf88383c1a63c15bb3f88083cf9888c7,0xe50cfddf98888783c0683c6df160c07,0xf5f0f9888859f1c83c80f979dfdd79d8,0x8493c1a73c4bbb973c1808c3f11000f9,0x3ff9493c01b383c39f893cb3f8049f88,0xddda3f5bf8ff9f9ddd260c1273c8888d,0x1a3cf9d3fa3f3b59f89783c88e93ce8f,0x6a3c0040c5a3c4b9be73cf9f91ed888,0xf9f9885b1a3cf9e3f9b5b5b663c7a3c,0xef9a9ff94b2a3c800eb083cf9e63c0e8,0x8dff9ca3cf94b3a3cf989ff9a83c09f3,0x884bddff91179f17bbb4b5b19feb2ed1,0xa8881b3c55afdf134567d8ea3c3811f9,0x886b3c5a845a55aad4b4f5360c3bfdf5,0x1b3c4093fc50c6fd5183f5fd5a8ad5a8,0xc97d3b3cc4f5454560c7b3c419460c3b,0xc0cb3c1b3f8ab3c160cf2d1660c3b4b3,0x3c4bd0c3c25a5a0c83cf3f248b9f2ab3,0xc3c4f8f59fc9f5dfcfd83bb9f1c3c20c,0x3f3f19fb7d79fa7d69f0663c55fbdf04,0x49c3c404087c3c4485c3c24cb3cf9433,0xc2a9760c9c3cac3c4464426445c3c840,0x4540c29bc3c0b518811ab118c3c207c3,0x84545aec3c44dc3c51f943484eddcc3c,0x4adf693c5bd51383cc7d480d3c4fc3c4,0xdf1960c1bec3cdfd19860cfc3cd9f440,0x44d3c423d3cf984683cbb3c3d3ce50c7,0xd3cf948d3c87d3c5a5a0c83ce9f45d3c,0x9f0983cbdf025d3c883c2f94783c59f4,0x60c7f97f937d53cf50c3020e9fb83c86,0xb4ea4448ba3f0207779d3c081979c3c7,0x64889899d3c06b2989893dfa3f89a3f9,0x8ad3c2254455b3c360c5e9f28bac3c44,0xd3ca9a9cd3c219ad3cb9fa9a9da9d662,0x3c2f3f655625f9f4b9cd3c24bd3c444d,0x8d3c480e3c4fd3c41825a7d3c4a4a8dd,0x465a5a67fd41e3c451b0e3c541bfd3c4,0x3e3c5a8884e3c0640c3c55acddcad5a6,0xc860c19ae3c388e3c6b3c460c38fd656,0x888be3c64e3c87fc3]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := decSt W_tab 524 [0x47ef3a9af965,0x2324c0cad5,0x23240ca345,0x47ef3a9af967,0x24a5f5b267,0x13183f616a,0x14e9a20e335f28,0x47f969cab068,0x14e9b323da11aa,0x14e9b38209c8e7,0x4c51266bdca8,0x4c51267880c3,0x2548de01e3,0x4c0aef9f3cc4,0x25269066e4,0x553b1d0d9058,0x29a3b81cf8,0x286cf43c3fb28,0x47ee30e73b2a,0x47ee30e73d35,0x47ee30c18846,0x47ee1707543e,0x48e3d6ffc1e7,0x24f5c5d1f5ea,0x47ee1707545b,0x47ee1707f7a4,0x47ee1a235cb8,0x232728ab78,0x286e0596aadaa,0x286e0596aafb5,0x286e05944fac6,0x286e0b79a64e7,0x47ee170753fd,0x2324327c8c,0x47ee1707540d,0x4acef8c0e6a8,0x47ee170753fb,0x47ee170b888d,0x47edc9dcebee,0x48aee0b266cf,0x24c0cf849ad2,0x47ee17075815,0x23243255c1,0x47ee1756ec8a,0x2324327c8e,0x47ee17075825,0x4acef8c0e6aa,0x248c332d63,0x47ee17075813,0xf04a4525699aa,0x47ee170757fd,0x2324325bcd,0x47ee1707581e,0x23240ca6de,0x47ee170757ff,0x23826210ff,0x47ee17075802,0x11f4abc002,0x47ee1707891c,0x23243255c2,0x49817438e3a8,0x48aee0b264c3,0x24c0cf8498c6,0x23243257c5,0x47ee17787315,0x2324328ced,0x49817438e5b5,0x728909051fbb5,0x232410d562,0x47ee170b8683,0x2382663f83,0x47ee170b8686,0x11f4afee86,0x5a07dcdb24a8,0x48aee0b2a84f,0x24c0cf84dc52,0x47edca49d676,0x23240cd7fe,0x23245c3d76,0x5a07dcb571c6,0x23240ca382,0x488febd5899ec6,0x47edc9dd2d4f,0x233537e64f,0x47edc9dd2d52,0x11a7819552,0x47ee17075422,0x23243255e6,0x47ee1707f9b0,0x47ee17075417,0x47ee17075515,0x47ee17075427,0x24c0cf849cde,0x48aee0b26916,0x2382621346,0x48aee205c047,0x48aee0b2690b,0x48b1dbeceae7,0x48aee0b26a09,0x5fedd64a11e7,0x48aee0b2691b,0xc7de77b4df8e7,0x48aee0b268de,0xd2be56d0de,0x47ee1707c26c,0x2326b78c48,0x4d3558adf9a8,0x24c0d066d51a,0x24c22f1bdaea,0x2f505c5bbcea,0x171d578b6a,0xaf29b309fe3ea,0x48d4cc788b3f,0x47f09a36a56a,0x47f09a3ad5f9,0x47edc9dd1fb6,0x47f09a366e60,0x48d1ec53f3d8,0x2393812327,0x47f09a366e33,0x47f09a368090,0x47f09de0ea18,0x2327b71e98,0x47f09a366e26,0x23256c8fda,0x23256c91e5,0x23240ca362,0x2605912727,0x1477dad62a,0x2327741598,0x112cadf8,0x239388dae3,0x23240da69a,0x47edc9ddeba9,0x232411d729,0x47edca56681f,0x48d1eaf43dea,0x48d1eaf86e79,0x48d1fc98851f,0x48d1fc44b9df,0x48d43aaeb87f,0x239388daef,0x23938911aa,0x48d1fc1f3bf9,0x23938d4239,0x233537d828,0xf5d9c3a3fe,0x48d1eaf43de9,0x239380b089,0x47ef7f362f7f,0x25afcf23bf,0x47edd2af5e29,0x4906941730ea,0x4906941b6179,0x47f553661850,0x2327bb4f28,0x47ee8f16f27f,0x4b7e930b10df,0x24e1fd81bf,0x13c10c265df,0x47edca02d40a,0x47edc9dd1f17,0x47ee1f9f2279,0x286e06a702ffa,0x13c080550aa,0x286e06a702ff9,0x13c08098139,0x23240ca388,0x23240dbf2a,0x47edc9de0439,0x232411efb9,0x47edc9dd1f11,0x47edc9dd1f0f,0x47edd2e171bd,0x4810ee4e13bf,0x2422dd2047c2,0x47edca4e0b15,0x2335a8c425,0x47edca4e0b13,0x47edca4e0afd,0x232481f67d,0x2335a8c3ff,0x11a7f27302,0x47edcbbeb865,0x47edcbbeb87f,0x23240d8e08,0x47edca49d66f,0x47edc9dd1f08,0x4810ee4e11b3,0x2422dd2045b6,0x232410d69d,0x47f1aca7adf9,0x2325f2a3e5,0x47edd2e16fc1,0x47eeb168f539,0x498174179879,0x47edd2e16fc0,0x233e3c28b3,0x11b085d7b6,0x48d1ebc9b148,0x33b5953b5c2b3,0x48d1fc514b83,0x47edca566813,0x48d26303a533,0x48d1eaf406eb,0x48d1eaf4255a,0x48d1eaf855e9,0x48d1fc1f236b,0x47edc9dd0698,0x1f7169802966e,0x33a86af2a3200,0x33b5953b5d510,0x48d1eaf45260,0x239380c500,0x19433afc418,0x2395948ea8,0x33b5ba3681138,0x19613b39638,0x48d40fc55378,0x33a871e9dcb3a,0x33a871e9dcd45,0x33a86af29f6d4,0x48d1eaf41f36,0x48d1eb2a7df5,0x48d3171b2b74,0x2394131af4,0x2393894d04,0x48d1fc989d94,0x48d1fc44d254,0x48d43aaed0f4,0x48d1fc514b76,0x239388f2f6,0x239388dab0,0x48d1fc514b75,0x2393bf51b5,0x233569e7a4,0xf5d9f5b37a,0x48d1eb7e4745,0x48d1eaf543e8,0x48d1eb1e27a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelNA s12_T 6 s12_d_6_2 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1525 [0xcb9897b3c560c2b421d42e3c4480d453,0xc0d3c8b3cd4f46203565882bbe3c65e3,0x1e4f3f3c027e3c2060261b1bce3c66e3,0x46460b0b1bde3c61d3c960c19b3c660c,0x3c1493c4f3c61bee3c84a65a55a59fd6,0xc006f3c405f3cead0bbbd9f440593c69,0x3c6f3c88889f3cf9600bb3c087f3c260,0x255004c4ff3c4ef3c6004043793c0089,0x4c7ef3c404c500f9304c4204c4104c82,0x3faf3c6604c02b489d3f9f3c504c1910,0xc61204c02bbf3c704c1cdf0888704c4e,0x45f95a55bfafd6bd3304c6004c2eddf3,0x5e3c5b19b04c4e3c7f95a888b04c5620,0xa431ed3304d2e04c7e3c2f954824c04c,0x648114c80fad204f98f04c4333e3c33a,0x14c0bdd40cf04cbfd49ba40c336314c5,0x4cc03c414c888514c4f9414c25f050c0,0x878881af338e3c3399d43d33414c3891,0x8524cf9f98324c0ef9224cf988f14c37,0x355d514c3840c8824cae3c724c199e3c,0x70c443d7adb1b9d3ccb514ca40c3070c,0x443d7b3b0af19c24c8733b0af38a24c1,0x40c3b714c78bf987f978bf98d24c170c,0xe3c034c190b1ba24c1b43d7de3c714cd,0x3ddd3c7bb814c050c3b814c134c1919e,0x44e30cf9aa4c0d4e2d3e2d81bb24c5a4,0xc334cd7dc40c234c8434c2f9f98234c,0x4c0d4409d48634c4332e3ce8f339bdf4,0x34c48a34c40be93c8834c4514c499fba,0x4b988d34c170c441a3c442b46b4c0d4c,0x3c634cc40c0b634c1bb9044cb9892a3c,0x44c29291f3c4292bd34ca24c26d4990f,0x4cb24c5a4f9f99ddf734cf40c0b734c2,0xaf014c334cf04c234c344c02f9f91be3,0x2af48544c40af47a3c41bd44150c1bd2,0x944c86a3c48744c41af3445a3c4150c4,0x44c0246a44c4c24c46435f2240443af4,0x44c250c744c750c544cc44c028a3c20b,0xc644c655665ebebd24c26d49bf2bf1a,0xbebe24c5a4edfffd3bfab1350c844c85,0x2f44c4bfe44cf9abf34cf9802ef95ad,0xab1a9f14ae44c6f9422f95af92f95a80,0x54c2bd24bab044cf9f9154c0f9f9054c,0x4c8754cf9654c02554cabd20454c8023,0xf3cc54c10b54c1a54c2154c3f3c12885,0x44cf24c5a26d03d3bd14a254cd54c114,0x54c44034c6642004425d6f54c45fbab1,0xc5a364c65264c5164c65064c5681f96c,0x1da3c5d54c6fb134c4611635d5a5a464,0x64c80180274d0564cf92438969d08f96,0x64c12064060515a3a5f4405343418086,0x19864c8777f93b0d343d332b0d361688,0xc04964c489664c4430c10043888a64c0,0x4c0489764c00f542004c0d28e64c4a64,0x110b0bc64c011126d210f1e08074c4b6,0x4600434310b0bd64c01e14b530c20f65,0x4c4374c30046001300431044274c5600,0x74c3078274c3e318574c301300160047,0xb09999574ca74c89974c4489874c0777,0x4c2001200202bdd0564c74d0889774cd,0x8084c30733032318e74c30118c74c0b7,0x28784c283b0be74c099574c484c92d88,0xb2b284c101112b2b0bf74c0674ce1d10,0x2a84c33001e34042bb989db089664c01,0x88b84c562010515a2b5f5a84c29298b1,0x94c1130f16128e84c102611681e7d11,0x9c84c89194c6b0600be84c19b84c3188,0x7594c70094c77494c287394c21bf84c2,0x429999594ceb00e993b294c9b1694c7,0x37733894c33108894c69d110b74c3560,0x4c298891bb9899b44994c0477a94c307,0x84c1b8b32b94c114c889a94cdb0889e7,0x7c94c3071e3799d37f14c284c19b2720,0x94cb9570c80a4ca64ca2df94c338d94c,0x8777184c286ba94cbb3594c7a774cb9c,0x3d64c1e7670c781972a4c70377c64c72,0x86b5620089384c82dc0d2893b73a4c71,0xe64c894a4c026a4c084a4c69d07b694c,0x4c898890a4c045b292b44f64c995a4c1,0x9d794c299a4cea89484cc0d8a4c8897a,0xea4c44b7a4c992b8a4c48fb994c1a4c6,0xa4c0e6b29992a4cdb089889aa4c3e898,0xc13038100b4cf9993a4c9b18999684cb,0xc1b4cd8f11674c12574c3181059d10b4,0xf3b4c12440c0b50c581b4c182b4c5440,0x383f19b4c187b4c51185b4c1114b4cfd,0xb4c08db4c500093f1cb4c18ab4c881e1,0xb1b7b4c012c4c180c4c25111b4c8811f,0x4c82529870c1b1bbb4c3c4c19770c1b1,0x1885c4c01ab3c160c0c3f203b1b1b9b,0x20120bc4c363c0189c4c08c4c1e1b3f0,0x4c30888fc4c07b9f8c4c0788cc4c3303,0x427d4c184bfc4c01c9f5df14d4c0203d,0x2b3b0d4c0992b5c4c92d42b98d4c4f8f,0xb3b1d4c0ac4c09f7c4ce1d84bd4c2028,0xd00f9800bad4c12d4c0f3f19f1e11b1,0xa0d22dd4ca]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := decSt W_tab 524 [0x48d26303e080,0x4ca8ead5fa00,0x48d1eaf44202,0x48d1eaf40709,0x48d1eb71b785,0x1f716987bf80a,0x47eee4d93140,0x232496e345,0x47edca57a548,0x23240ddfe8,0x24e9b6ca197200,0x47edca02d820,0x232436c3a0,0x47de549c65e00,0x47ee30c1c380,0x47edca566806,0x23240cde02,0x47edca566869,0x23240ca309,0x47edca566805,0x23248a5385,0x2335b12107,0x47edca56680a,0x11a7fad00a,0x48d1eb546188,0x48d1eb546191,0x239380a64b,0x48d1fc452c64,0x560dc1672a10,0x47eb7ee520110,0x48d26303b790,0x48d1eaf41912,0x48d1eaf406c3,0x48d1eb1dec45,0x48d1fc44b9c7,0x47edca029cf4,0x1f71698282cca,0x48d1eaf40721,0x2322f189d18,0x2395386248,0x47eba3e043d38,0x2340f1c6f38,0x48d996c68d38,0x2acfdf2938,0x47de5b939f73a,0x47de5b939f945,0x47de549c622d4,0x4c0b5ee0ba38,0x48d1eb264b5a,0x48d1eb264d65,0x48d40ffffb58,0x4c0b5f1b6218,0x48d43ae0fd18,0x48d26303a526,0x2393bb1f1a,0x48d26303a525,0x2393bb2125,0x239388dabe,0x239c1c4154,0xf640a80d2a,0x555ea7bbc238,0x48d43aa6553a,0x48d43aa65745,0x48d1eaf40764,0x1fbd1b8fb4eaa,0x4c5375f87838,0x556087fa3c38,0x29b4deea78,0x4ca8ead5bea6,0x2573bef13a,0x4ca8ead5bea5,0x2573bef345,0x2573c75467,0x23240ca364,0x4ccc87a26aa,0x48d1eaf406bd,0x48d1eb439f48,0x48d1eaf406bb,0x48d1eaf83b4d,0x48d1fc1f08cf,0x47edc9dcebfc,0x1f71698027bd2,0x48d1eaf40ad5,0x48d1eb439f4a,0x2393809e1b,0x48d1eaf40ae5,0x2394306eda,0x48d1eaf40ad3,0xf04a4c1a4bb3a,0x48d1eaf40abd,0x2393807d5d,0x239388de7f,0x23240ca6ec,0x48d1eaf40ac2,0xf5c89872c2,0x48d1eaf408c1,0x48d1eaf406b5,0x2393807749,0x48d1eaf43bdc,0x48d2b03241e5,0x48d1eaf4072b,0x23240ca32b,0x5175aaafe4a5,0x48d1eaf406b4,0x48d1fc1f06c3,0x47edc9dce9f0,0x1f716980279c6,0x48d1eaf83951,0x2393807b61,0x48d1eb6525d5,0x48d1eaf8396e,0x2393e0d635,0x48d1eaf839c7,0x232410d5c7,0x27cc0d0bc5,0x48d1eaf83950,0x72890ffa01d45,0x23938d0d03,0x232410d570,0x48d1eaf83946,0xf5c89ca146,0xf5d9c372de,0x2327d041f8,0x47edc9dd49fa,0x11a781b1fa,0x48d1eaf4752c,0x48d1eb9fcba8,0x1f71698e4b61a,0x1f717f799bbea,0xf85cee566a,0x1541a36616aa,0x566585f6acb3,0x47ef7f362f98,0x2324e24f88,0x4d23cad1f5d8,0x47edd2af9155,0x4810ee1c3357,0x47ef7f362fe3,0x4d23cba7a048,0x33a76e7f7eb73,0x490694eca663,0x6b60e9e37eb3,0x47ef7f362fab,0x47ef7f364e1a,0x47ef7f3a7ea9,0x47edc9dd071a,0x4b90209bcb6b,0x27a20f6dff6e,0x47ef7f362fe1,0x47ef7f3647f4,0x23ad3b13dc,0x47ef7f3641d0,0x2324e261c0,0x47ef87a80f98,0x47ee319732c8,0x47ef7f362f66,0x2324e24d4a,0x2324e24f55,0x23240ca356,0x47ef7f362f67,0x24ea90e867,0x135cda976a,0x47f4c19c3333,0x23277417b3,0x25afcf2423,0x47edd2b02ad9,0x33fab3393b1b3,0x4d23dc2f3a83,0x47edcd09b4e3,0x4d23cad1f5eb,0x4d23cad2145a,0x4d23cad644e9,0x4d23dbfd126b,0x47edc9dd07c9,0xaceacd247ca6e,0x25afcf3c34,0x23240e2fbc,0x4d23cad20810,0x25b0016858,0x4d23cad1f5a6,0x25afc6c07a,0x4d23cad1f5a5,0x25afc6c285,0x547a8765daa,0x33b8dfcd8b5b3,0x193c40147eb,0x193c401665a,0x33a75329ec269,0x193c40596e9,0x193d52c646b,0x47f6aa6e13f3,0x232862e5a8,0x47eee4d8f5f3,0x232496e337,0x4906a5743e83,0x47edca0f2ebb,0x47edca0f4d2a,0x47ee39593e29,0x49069416faad,0x23240ca3ad,0x490694171894,0x23240cc194,0x49069416f9eb,0x49069417185a,0x4906941b48e9,0x4906a542166b,0x47edc9dd06ac,0x262e0cb8bfa6e,0x47ee8f16f273,0x23246cfd97,0x4b7e81ba5db3,0x47edca02bb7a,0x47ee1f9f09e9,0x48113b0babeb,0x4c51264629b3,0x2548ddef87,0x4c0aef6ce5b3,0x47ee30c1a6da,0x47ee30c5d769,0x47edc9dd0704,0x11a7816e7f,0x47edd2afb839,0x4810ee1c5a3b,0x47edc9dd79a4,0x23240ca340,0x2329170dd8,0x47edc9dd7a6a,0x11a781e11f,0x23240d33fa,0x47edc9dd7909,0x2324116489,0x47edc9dd790b,0x233538320b,0x11a781e10e,0x47edc9dd0681,0x47edd2af2afd,0x4810ee1bccff,0x2422dcee0102,0x47edca1bc455,0x47edca1bc465]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelNA s12_T 6 s12_d_6_3 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1672 [0xddda9970c040ced4c116273c181039f0,0xfddf20cab1573c1a70cc3f22b9373c42,0xc8888880e4cf979dfdd79d1fd4c8079d,0x9e4ca0d8e4c201b4c06037e4c673cfd4,0x1a55629fde4c123b7e4c773c168ae4c6,0x88881f4ca0d25ce4c5822b4c88cb0e4c,0xc37f4c3026f4c82d6d049f08e4ca63c1,0x21f4c0b199e4c878f4c88f4c370edf50,0x3c56202ab03ff4cc73c1e4c28888af4c,0x3f2ef4c884baf4c22f4cb9d73cb63c95,0xba3f2e4ca3f33d505c22b98305cc63ca,0xf04e4c016d20284b3bbf4c229ae4cb98,0x650b3b3bcf4c24f4c1be4c083ce63c1d,0xc2df15e4c11aa05c655f4c568df1905c,0x200ee4c140f83b3bdf4c24aab19dff63,0xf4cdd4cde4cbc4cf94b4c6fe4c6b05c,0xc17bb05c8888f05c6e05c00d05c0c05c,0x99e4c8c4c8515c820e05c58e4c155415,0xf05c8915c293f4c2815c2715c191f4ca,0xc814f4c2be4c115ca0d229b9ae4c9c4c,0x3c05f4c4a61315c6a0dac4c215c68b15,0x5c08025c50400adf1f15c18d15c81138,0x2051583c01525c18325c258e4c181122,0x15c191b1b1bd15c1825c18625c822584,0xb02d6d06f4c793c1bf15c82541b1b1be,0xc073a25cab4c3925c031893c1291b199,0xc4cd3f888888c25c019a9d15c8c4cb25,0x888bc25c029b9bb4c574c88335ce15c9,0x20814b7bd25c01e1cdf208a35c0935c3,0xb7be25c0f15ccbcb4c674c89f828d35c,0x10ed4cf35c17bf25c0112ed2881881b3,0xc822564516161228b82b9c70ca9b70c8,0xc545c370c4c770c3650445c4345c4245,0xc6a45c4888645c2a90b19325c245c9e4,0x2b9b9d0d1c4c870c298b45c4425c4ae4,0x1b4b745c81345cbe4c101202885b645c,0x60b4b845c24a525c2c4c26254155c051,0x7f4c202f9614b945c815445c61826266,0x7030084c1bb96925c502255c603c01ed,0x455cc7f355c39f4c87a9284c14a184c2,0x955ca25c88655c00555c615c8f4cec4c,0x98e55c399d7b3d55c7b33a988a55cddd,0xc8265c545cb25c197a9165c7b3065c2a,0xc1a3ccd3cbf4c0d4c955ca9465ca9e70,0x5c8a97a645cc25c89f70c065c8988565,0x87745ca9cf4c07a55c7b3a97b308886,0xd4c87b55c197b3a9c65ca9b65ca9865c,0x945cf25c0b19a9d65ca9965c2a9e25c1,0xcdf4c2d4c17165c1c55cf65c19e65c19,0x12305c8d4c8075c080c0b8a65c1a9dd3,0xc035c915cef4c7d4c8275c0f9e8fe8f,0x4a70ce93c4075c405c20088475cddd04,0x5c4445544224024034f93c12ddd775c4,0xc242a75c330c99f175c8875c4465c2a1,0x80c2b9605c2a3c22b475cab06235c505,0xddf4a975c4a675c9d4c3a3c2575c4b91,0xc335c8888c75c89b75cb9f9f705cad4c,0x5c6b4e75c785c1bb988888185cddd955,0xc85cb9b9565c2b98a85cb9985c0eb988,0x292b44985c6b44685c4b9b9d85cb9ddd,0x298095cb9f75c8e85c665c4446b4485c,0xcc45c535c4085c6b4b9295cb9b9765c2,0xb9bb185c0eb91bb95d4c29595c298395,0xeb91bb9005c4695cb9865c0b999d45c,0x9795cb9965c2b9735cb9584cb9285c29,0xb7b385c995c29895c29f45c835c2b29b,0xab1ab1ab1118695ca65c1b999684c1b1,0x4c15c240344a695cb65c104a805ca9f,0x4a65f35c56265b95c244c65c5a95c642,0xcd65c12cd4c7984cca3c4a4ab95cab17,0x65156145c2c95c0905c6045c2504a795,0x95ce65c2515111da3c1516d95c1a05c5,0x95c233f95c61995cf65c26e95c11ab18,0xc353338112a5c41a5cd4d3680a5c336f,0x4044a5c4323a5c43680a5c89d33730,0xaa5c69a5c58a5c5357a5c46a5c45a5c6,0x3b0d343d335b0d35404ca5c4443a5c68,0x2b41b5c343888da5c419280c872b5a5c,0xf542034c0d582b5c4da5c44380c49b4,0x27b5c206a5c02884b5c4ea5c4aa5c45,0xf6562b0b1bfa5c41480cba5c26d1abf,0x63104343431b0b1b0b5c4ab17a5c5a56,0x333ab5ccb5c68ab5c3303033619b5c33,0xc1db5c0260136bb5c02ab5c30812a5c1,0x26683c5c2880c5c256200fb5c0312eb5,0x1bdb5c3737b3350262685c5c88161038,0xeb5c2428c5ca9a97c5c219580c5c5ca9,0xb97c5c28680c6c5c2b29a84c6b46b42b,0xc533ab188c5c24a3c5c11516569c5cb9,0x355b336353198cc5c3519bc5c5b31ac5,0x92b0bcc5c56b291d5c17d0d5c198ec5c,0xd5c562084810105111b0bdc5c51b3d12,0x36d5c030811886d5c5103a5cc4d11883,0x3320003307d5ceb5c4d5c89db5c3d5c3,0x8888bd5c3324a5c4353582242689d5c3,0x5c6a5cbd5c49d5c1e5c7b35a5c0e5c32,0xc655e5fdd5c4a67a5c482e5c2cd5c2ad,0xc9a5c280c332368a5c6884e5c655a4c5,0xc56e5cba5c480c340c4e5c380cfcf7e5,0xc895c5c580c3343469e5c18e5c650ca5,0x298ae5c33533656db56348e5c6c5c680,0x9d6ed5cac5c3562045ce5c3be5c1ae5c,0x2f5c361f5c34336d63200333888de5c8,0x35b3373de5c3383f5c3364bce5c33636,0xc3f5cb95b297a27d44ee5c341985f5c3,0xbfe5c1702200280b5f5c4b37acc5c980,0x6160f5c56660b86f5c137dc5ca80c1b0,0xc5fc5cbe5c1ec5cae5c295a88f5c0b53,0x3365c824c5af5]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := decSt W_tab 524 [0x47edca1bc453,0x11a7c02c53,0x47edca1bc43d,0x23244fafbd,0x47edca1bc43f,0x2335767d3f,0x11a7c02c42,0x23240ca35b,0x47edcb5e5b75,0x47edcb5e5b83,0x23240d5ef4,0x47edca49d663,0x4981741330b3,0x4810ee1bcaf3,0x2422dcedfef6,0x47edd2af29a7,0x232410d5f7,0x47f0e7695a29,0x23259246f5,0x47edd2af2901,0x47eeb168dca9,0x47edd2af291e,0x498174177fe9,0x47edd2af2900,0x47edd2af28f3,0x233e09e1f3,0x11b05390f6,0x47edc9dd069b,0x4810ee1bd10c,0x4810ee1bcf46,0x4810ee1bcf3b,0x34cbc0370e,0x11a8638e23,0x33a86af29f6e0,0x33b8dfcd8c810,0x490694174560,0x23ad3af940,0x33b9043f79d78,0x1960b202f78,0x490f96f18e38,0x2c26e73738,0x33a873857ff7a,0x33a8738580185,0x33a86af29f6e8,0x33a7532c458f8,0x33a75f7d8c0d0,0x33e05ea7c2c10,0x33a7532c458c6,0x193c4015a12,0x33a7532c458e3,0x193c40147c3,0x33a7532c458c5,0x193c42b2d45,0x193d551fac7,0x47ee8f173e20,0x5a712efba360,0x47edca77ec86,0x23240cee62,0x47edca77ece1,0x23240ca301,0x47edca77ec85,0x2324abd805,0x2335d2a587,0x23246d4b50,0x2c2f7aebc0,0x2324abd806,0x112b5202,0x2324abd861,0x112b06a1,0x11d29cc7,0x33a7599834426,0x193c4338c5a,0x33a7599834425,0x193c4338e65,0x2f44738af8,0x47f1f9d1e2e6,0x23261856ea,0x47f1f9d1e2e5,0x23261858f5,0x33a86af29f6bd,0x33a86af798f48,0x33a8817506ef8,0x33a86af2e2b4d,0x33a86c054f8cf,0x33a86af29fad5,0x33a86af798f4a,0x33a8817506efa,0x33a86af29fabd,0x193cc8c515d,0x193cc94b27f,0x33a86af29f6b5,0x33a86af2a2bdc,0x33a87745fceb8,0x23240ca2ef,0x33a86c054f6c3,0x33a86af2e2951,0x33a86af9b15d5,0x33a87745fd0c5,0x232410d58b,0x112b068f,0x193cc98e103,0x4907c03e1e74,0x47eee4d90e76,0x47eee50f6d35,0x47edca0f2eb3,0x490694a13a28,0x47eee4d90850,0x47eee81252a8,0x232745ff68,0x47eee4d8f5e6,0x232496e32a,0x47eee4d8f5e5,0x232496e535,0x47eee4d8f623,0x23240ca2e3,0x245033aee7,0x12c27d5dea,0x47eee4d9314c,0x23adcd4f34,0x47eee4d90e75,0x232496fdc5,0x47eee4d90eb3,0x23240cbb73,0x23ad3aef03,0x232496e331,0x2324987663,0x232496e329,0x112b47c5,0x232496e367,0x112b0477,0x11bda7eb,0x92a412e,0x2325e1df98,0x112be977,0x47edcac78736,0x23240d1546,0x47edcac78735,0x2324fb72b5,0x47edca0f2eb0,0x490694171236,0x4906944d70f5,0x4906a5743eb0,0x4906a567c554,0x4908db3e5d34,0x4906a5743e76,0x23ad432736,0x23ad430ef0,0x23ad7985f5,0x233569e7b8,0x12a8318a67a,0x4906944d70f6,0x23ad3ac616,0x47ee8f170af4,0x4b7e930b2954,0x24e1fd9a34,0x13c10c27e54,0x47edca02b556,0x47edca0f2e93,0x47ee1fd131f5,0x286e06aa23f76,0x13c080531f6,0x286e06aa23f75,0x13c083b90b5,0x47edc9dcec91,0x47efaa1749b4,0x2324f74018,0x47edca0f2e8d,0x47ee6cc96ff4,0x481154c5c5b5,0x47edca0f2e8b,0x47edc9dcec18,0x47ee3959238d,0x481154c5c58f,0x24234397f992,0x23240ca781,0x47efaa1749b6,0x2324f7401a,0x2324f74024,0x112b76d7,0x47edca0f32a5,0x47ee6cc96ff6,0x233569ebb5,0x4acef89b4c36,0x47edca0f32a3,0x23240ca708,0x47edca0f328d,0x2324431e0d,0x233569eb8f,0x11a7b39a92,0x23240ca332,0x112b04c6,0x47edc9dd8345,0x2324116ec5,0x47edca0f2e85,0x47edca0f63ac,0x47edca0f2e84,0x481154c5c383,0x24234397f786,0x47ee39592191,0x47ee39c60e15,0x49817449a7f5,0x23a4b3daae,0x47ee39592190,0x23a4b3da83,0x1216fd8986,0x4c975d1f6de0,0x49069416fa71,0x490694177476,0x4906941ba505,0x262e0cb8c568a,0x491fa41a40cee0,0x47edca029d00,0x47de549c622e0,0x47ee30c18860,0x23240ca371,0x23240d1d76,0x47edc9dd6285,0x2324114e05,0x2335381b87,0x47edc9dd628a,0x11a781ca8a,0x490694775488,0x490694170c12,0x49069416f9c3,0x49069440df45,0x4906a567acc7,0x47edca029d08,0x262e0cbb190ca,0x49069416fa21,0x23aef29688,0x23406890878,0x47de5d2f42b7a,0x4908b8e84678,0x490694493e5a,0x490694494065,0x53ffaf37a278,0x4908db35e17a,0x4908db35e385,0x49069416fa37,0x2678a5ece61aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelNA s12_T 6 s12_d_6_4 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1903 [0x38df5c33af5c1e3cf5c99d35b319bf5c,0x5c774c29df5c297a8006cda5c37dff5c,0xa5cc3d1ef5c177a987738bb5f5c4b37c,0xc70b5cd3d519af5c190b50bab6f5c13f,0xd4dfcf6506c4332230438306c0b538c5,0x30cff5c4b1e5c56203d4d0d5c07dc0d5,0x706c62b5ce3d8506c62321b5c8606c87,0x6c89b006c34a06c6b448806c3b5c47d,0x106c89d21d016cb9891d5cc0d29882b9,0x6c29416c4d06c29316c2b48116cee5c,0x9891bb9f06c85b016c4616cb9516cb9e,0x29916c9b7f5c129992d5c4bb06c1bb9b,0xc9b8f5c5299c5c994bc06ca16c29a16c,0xc17b5c01c16c20108126b5c5b16c2916,0x1e6916c9b9f5c518b5ce4d11d16c1d16,0x8f16c510fdfe16c5e16c31ba16c3af5c,0x11360c811426c18226c25415381126c1,0x6c4191b1bf16c1726c18526c82250515,0x26c365d36826c351570f126c82541b32,0x6c154b3d26c51988a26c50e1976b80c9,0x9036c44529f26c29a26c50e29f7d29e2,0xd1129236c29b26c5299917d136c2b452,0xc3615115a42d23d11b1bc26c51190fb3,0x1919878536c39e3c1b3cd2d460c38336,0xc7ad54205296351988736c51919f16c8,0x8b36c529a36c29736c52929026c992b3,0x836c52980db989560c33d529d36c1529,0x6c51e14b3cf3d660c16d110229e36c29,0x36c55a6b4c15a4b4c23d42d23d12b893,0x6c1546c18346c51e16b4ce16c15a888f,0x6c19197b4c7f36cd2d519746c1436c64,0x52e19346c81919b46c7636ca46c19884,0xad529056c1f46cb36c1919e46c78c46c,0x6c998256c293bc46c2929446c99046c7,0x929556c993b846c52e298b4c6b292945,0xc3613112b1b3b946c52e1246cf3d3e12,0x9998756c1977656c51e1976c80c73ab4,0x99999656c52929bb4c99b56c298956c2,0x7737db4c770c30208404c56c82050422,0x89f56c4489e56c01977d56c50e19c56c,0x36c565298989d56c52929d0deb4c870c,0x66cb94c166c2746c703c066c1ab826c3,0x199e3c19946cfc5ca80c1ec5c980c292,0xd94c466ca9b46cd7f366c7bb926c536c,0xe7a766c7a666c7a7abbb26c19566c19,0x80c2e77a7a866c29197a5b656c7a980c,0x36c5966c77866c1197e46c7bbc26c7a,0x2240543af358b66c28c36c53afa66c9b,0x6c4566c5856c4136c2b44ab4782c5544,0xaf8f66c429e66c99ab236c1d66c129d6,0x2b44476c6b443af4298276cb9176c293,0xc429db666c44a56c2b44176c4f66c429,0x5429b56c0e293c4c6b292b48776c4676,0x76c99576c889996b2929976c993b266c,0xc0a76c02ab3c9999866c129992d5c999,0x2f9b76c6c4cd80c703a70c5c4c89970,0x4661060511015130c5a61c76cc4d274d,0xd230c1186c80078f76c06168d76c1208,0x330c59fbbd2388888286c019d76c8743,0xc029e76cb989997d5cc3f1b6b48886c4,0x8d5c393c7e83c14d562032070886b286,0x86c01126d81169fa0f1e081b5b386c07,0xb586c0113b630c1179fb0f651110b5b4,0xbf86c0f9188f86c01ab3c0f2d44f10b5,0xc0a76c889396cdb0995c4c8cbf9cbf91,0xf977396c7077096c777c20c7496c6c4,0x4c10896cfd4c1808696c110f9596c010,0x88c96c1e1013a5cfd4c1188996c1e10e,0x992b696c8959f2e4c1f96c80f9686c11,0xcc3f89994a6c296c893a6c886c880a6c,0xcf98a6c997a6c8985a6c0a3f88999c96,0x5a6c7e96c393c7e83c3e4c19a6c80086,0xb0a6c0d80c7772b796c778ea6c78883b,0x4b1a6c001e169f4e4c3e01b6c70b6c74,0x8d114b1b4b2a6c02e179f5e4c5e14b1b,0x3c5b6c10882b6c56004440c1600bb3c0,0x2b6c3603016008886b6c0016001600bb,0x6f0d77cb6c70777bb6c7ab6c73778c4c,0x99c4c7b6c893b6c89db6c89f0d996b6c,0xeb6ccb3cb76c2074d088989cb6c08899,0x2008882c6c0780c6cb9ffb6c24696c20,0x6c044f86c0424184b2c6c01c9f86c6c0,0xc43b4c6c0196c1028cc6c28ac6c43b3c,0xfc76c7877072bac6c15c6c0f3f11ec6,0xd11120d6c1fc6c00681116815a0bc4cc,0xbfc6c191974d6c182d6c11d6c8460175,0xb1b0d6c292989a96c2d6c29996c0250,0xc41277ad6c7071d6c7788d6c77d6c778,0xc3f50c0e99ad6c08890eab48b26b43d6,0x332737b4c4c33301c3c3bd6c0cc4ca76,0xf76c2208ed6c0dd6c35d6c5cd6c63200,0xd80c6186c21e6c0333970c0e6c0ec4c8,0x6c0720d4c286ca2d89dd6c89fc4c0730,0x72e6c081972d4c586c71fd6c1486c7ed,0xe6c337e6c7336e6c35e6c373383e6c2e,0x77de6c770c6c778be6c3ae6c37d6c388,0x1f6c30f6c774d6ceb6c73fe6c770ee6c,0xfb6e6c76f6c75f6c70383f6c8d6c7738,0xaf6c70777379f6c77e6c778f6c734e6c,0x873d80c386c7bb6c5e6c8cf6c7bf6c37,0xc3c6c3f6c7877ef6c07772c6c819777,0xad6c7acb6c4b4b2b6b2e6ca9ff6ca9f8,0x707775f6c7be6c3e71d4c80bef6c10d7,0x107c71775c6c76f6c7ce6c778197007c,0x207c331133d4c0302c3c35533030427,0x8307cc20c310011001133d4c002c3c31,0xab489890b207c0e898c6cb9307c01100,0xd4c686c12434c889ef6c10d0995d4c29,0x2a6c14a1a6c2426f96c2507c020786c7,0x1bb989986c8d4c886c99607ca34cac6c,0xc04899b4907cab4ba10d48707c296c89,0xb2b99b4899b42db6c4a6c8a07c889ff6,0xf996b29889007c010d8897a6c89b86c7,0x9999107c110dad4c8a6c99c86c1e9904,0xd07c51a13e16c233bb42a9a9dc07c113,0x3a96c3c56200b0d23e07c82bed034534,0x17c325b37b3760c3217c232388f07c32,0x5c2b299d5cb99b4c0d44433d3c0d0883,0xcd5c7c3c1ad5c016d20281b2bf07c2bd,0x11aa17c65dd5c56917c650b0b2b017c2,0x11b811d07c16f80b2b117c24a8c3cab1,0x84c17c25548404b17c5043234441841b,0x7c291b2bedebe07c19190c8b17c4d17c,0x28b543b811c0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_5 : List (List Nat) := decSt W_tab 524 [0x54016d288178,0x29095ae378,0x4c0d368bcd78,0x4c975d1f6da6,0x256b2b8a7a,0x4c975d1f6da5,0x256b2b8c85,0x256b33eda7,0x23240ca337,0x4bb3ac3d5aa,0x49069416f9bd,0x47edc9dcec3a,0x49069416fa12,0x23240ca312,0x49069416f9bb,0x4906941b2e4d,0x4906a541fbcf,0x47edc9dcec10,0x262e0cb8bdfd2,0x49069416fdd5,0x49069466924a,0x49069416fde5,0x49069416fe2a,0x23240ca72a,0x2d8f1612ba,0x49069416fdd3,0xf04a4db5eef7a,0x49069416fdbd,0x23ad3ab19d,0x23ad4312bf,0x23240ca700,0x49069416fdc2,0x12a71bb65c2,0x490694172edc,0x4906a541f9c3,0x262e0cb8bddc6,0x4906948818d5,0x23ad9b0a75,0x72891195a5185,0x23ad474143,0x232410d584,0x4906941b2c46,0x12a71bf9446,0x12a82e665de,0x23240e31c8,0x47edc9dd72ea,0x11a781daea,0x49069417682c,0x262e0cc6e1a1a,0x262e22b231fea,0x100b91460aaa,0x566585f6bf10,0x47ee8f16f298,0x23246cfdbc,0x4b7e81ba5dd8,0x47dd3cd6084f8,0x286cedcdf5cf8,0x47edca030736,0x47ee1f9f55a5,0x48113b0bf7a7,0x47ee8f176504,0x4b7e821ab888,0x47ee8fb63a30,0x47dd49274ecd0,0x286cfa1f3c4d0,0x47ee8f1704d2,0x47ee8f16f283,0x47ee8f40d805,0x47edca029d1a,0x49a4a0d085c7,0x25b68fa2b9ca,0x47ee93541208,0x560dc1c77288,0x47ee3121e308,0x47ee8f16f266,0x23246cfd8a,0x47ee8f16f265,0x23246cff95,0x47ee8f16f2ba,0x23240ca2fa,0x47ee8f16f267,0x23fa71ab67,0x126cbb5a6a,0x47f18a55bd90,0x2325e1dfa1,0x24e1fdf444,0x13c10c2d864,0x47edca030f66,0x47ee20898ab5,0x47edca029dab,0x4816485185810,0x4b7e81ba7012,0x4b7e81ba5dc3,0x4b7e81e44345,0x4b7e930b10c7,0x47edca029dd1,0x7705b362240ca,0x23240ca38b,0x24e22fc658,0x4b7e81ba5da6,0x24e1f51e7a,0x4b7e81ba5da5,0x24e1f52085,0x3a25f5ec5aa,0x47dd3cd6084c6,0x231bf6a3312,0x47dd3cd6084e3,0x231bf6a20c3,0x231bf940645,0x231d0bad3c7,0x4c5126463c10,0x4c0aef6cf810,0x25269068f0,0x47ee30c19a92,0x47ee30eb6dc5,0x286cedcdf5cc6,0x13bff71c512,0x286cedcdf5ce3,0x13bff71b2c3,0x286cedcdf5cc5,0x13bff9b9845,0x13c10c265c7,0x47edc9dcec20,0x23240ca2f8,0x47f168082290,0x2325d11d58,0x47edca029cdd,0x47ee6cf33d06,0x47ee6cc969d0,0x23245c4fc0,0x4acef89b4610,0x242329ddc563,0x11a7a704db,0x47edc9dcebeb,0x47ee1f9eef4d,0x48113b0b914f,0x242329ddc552,0x47edca02a130,0x23240ca710,0x47f168082292,0x2325d11d5a,0x47edca02a0f5,0x47ee6cc969d2,0x23245c4fc2,0x47edca02a105,0x4acef89b4612,0x47edca02a0f3,0x11a7a708f3,0x47edca02a0fb,0x23240ca6db,0x47edca02a0dd,0x2324368c5d,0x47edca02a0df,0x23355d59df,0x11a7a708e2,0x47edca029d67,0x11a7a704d4,0x47ee1f9f2aa9,0x48113b0bccab,0x47edc9dd27cb,0x23240ca347,0x23240e00a8,0x47edc9dd27f1,0x11a7818f38,0x47edc9dd2729,0x23241112a9,0x47edc9dd272b,0x233537e02b,0x11a7818f2e,0x47edca029cd5,0x47edca02d1fc,0x498174134310,0x48113b0b8f43,0x242329ddc346,0x47ee1f9eed51,0x2324368855,0x47ee200bd9d5,0x47ee1f9eed6e,0x4981743d1645,0x47ee1f9eed50,0x11fd435550,0x47ee1f9eed43,0x238af9a643,0x11fd435546,0x47edca029d02,0x47edca029cf7,0x11a7a70507,0x48113b0b9396,0x48113b0b94dc,0x48113b0b938b,0x3518affb9b,0x3518affb5e,0x11a7a7734c,0x130718a650,0x559362cc110,0x6ba720bcc321,0x23240ca3aa,0x23240da282,0x47edc9dde791,0x232411d311,0x233538a093,0x47dd4341f7026,0x231bf9c655a,0x47dd4341f7025,0x231bf9c6765,0x2bf372ceb8,0x47f13d270e66,0x2325bc2a8a,0x47f13d270e65,0x2325bc2c95,0x47de549c622bd,0x47de6b1ec9af8,0x47edc9dcec55,0x23240ca32d,0x47de549ca574d,0x47de55af124cf,0x47de549c626d5,0x47de54a15bb4a,0x47de6b1ec9afa,0x23240ca745,0x47de549c626bd,0x231c7f52a5d,0x231c7fd8b7f,0x47de549c657dc,0x47de60efbfab8,0x47de55af122c3,0x47de54a3741d5,0x47de60efbfcc5,0x231c801ba03,0x4c0d143e3278,0x47ee30c2611c,0x4c5126786e5a,0x4c5126787065,0x47ee30c188d0,0x4c512647029c,0x23240d7b9c,0x553d41ac9878,0x4c51264629a6,0x2548ddef7a,0x4c51264629a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_5 : LevelNA s12_T 6 s12_d_6_5 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1841 [0x27c3636468888027c822545f17c56116,0xc2a90b19c17c190c19627c3527c226c0,0xd326c127c9d5c421d44480d450888727,0xc81011227cad5c202882b727c2b9b9d0,0xb927c24ad17c426c2625056311b1b827,0x20ea9611ba27c81515427c62624660b1,0x88f27ca9d2fb6c0e5ca9ac3c56200b0d,0xa9417c2037ccd3c317c4f27c6217c262,0x637c388337cdd3c517c4a137c237c332,0xc1c6c737ca9337c19527c87537cb0da9,0xa94af3a9d37c238b37c388837ca9d237,0x147c73c6c77b38f37c627c737ca9527c,0xa987a988247c4a97a727c3b837c7290c,0xe877b3a9547ca9247c087827ca9937c,0x919a27c0b19647ca9347c2a9a94c6c19,0xb0ab008f88447c1875c6c2ba37c747c1,0x847c4b9147c24b9ba4ea444e2fac6c1f,0xc0499b27cb9617c01bb9b98c6c0947c4,0x7cb9347c24442b4ea4b47c4a47cb9247,0xf9f717c199847c1d47c2929d27c429c4,0x3b547c104a817cab11ab110b4b447c84,0x7c2b47ca9d237cbc6c5620033e5c244a,0x47c1299ec6c4aab199e47c4a655665e4,0x165156057c1a17c562f47c0917c4a4b6,0x57c31ac2d8266257c614b747c26157c1,0xc01fd05c0b457c7e5c366688457c6682,0x523d357c8111857cdbf757c1415c1b05,0x7c540c292911f36191966515757c76f5,0x9a2c64611ebd657cdbd557c4edd32945,0x957c5a6b4cba2c957c1c05cd05caa2c5,0xbf6c57c5a82360c0b57c5e05ca57cebf,0xc8743d19f36c196f57c69e3c8d57c19c,0x67c48567c42926f538888067c5a19280,0x6885b067c5a29380cb9894e5cf05c295,0xdf92c54203b67c56a67c146cfa2cc57c,0x5c96f02883b4b167c5a5e5c015c86fcb,0x6d1246c16e5ca6fe0f56f02f67c20111,0x5c21ff0f66f6562b2b4b267c5a1480c2,0x1b6fd05c61b2b4b367c5aab15a55a531,0x66618277c61161177c10d05c65fbd5a6,0x6777c1c6f757c6668577c6477c01415c,0x57c5131b1b277c1b1b477c977c1877c6,0x3646677c4016229577c6b0219477c58,0x7c26268d77c56126c77c2b77c3325320,0x90cd77c0b19fc6c3087ca97b3e84c2f7,0xc2b46b4290d6c502287ca9a9187c2193,0x387cb9b9187c241d5afe77cb9b77cf84,0x587c19487cab18287c81514ac77c1656,0x9b87c29a87c1529987c51988687c5197,0xc29787c54ab4445429c87c29687c5292,0x7c55fbd360c6a57c182b887c51184d87,0xf87cd77c390c76097c16f87c50e87cb5,0xce6f297ca0d197c29e77c5af89a77c19,0x51988697c5191d6c7777c88397c19094,0x6c29194c41fb97c29a97c605296997c6,0x29d97c43d6c4fb529c97c29697c5292d,0xb29f97c29797c589877c29294c4e97c5,0x80a7c460c11b2b897c51128d61a0d06e,0x1edd0cf3682a7c590c624d22605a6fbf,0x5a7c34a7c3536d6320033533515c3336,0xc6118d926c690ce57c4b1a7cd57c5568,0xa7cedd197c588a7c826c615c18d1ac57,0xa7c3da7c3196a0d262f57c8ba7c540ca,0x80c565c2c63ea7c4b64636d6656b1f37,0x90ca26c07f6aa7c1b7c33790c8fa7c6b,0x4b0b3a7cb26c067c37d9b0b2a7c2b7c8,0xcd3d4b6a7c63b7c5c26c0cd267cc3d3b,0x9b7c61b7c87b7ca96b7c784b7c38d367,0x1c7c733190c7c3388db7cedd5b5b7c88,0xfb7c1919590c83c7c32c7c3336d36d33,0x2b7cac7cedd397c19888cb8b7ceb7c4b,0x7c497c3fc7ca96c7c38198dc7c78bc7c,0xd7c36deb7c3d7c0c7c81d7c36d590c0d,0xd7c19889d7c63b7cbb6c9bcb7c388884,0x7a687cdbac7c990cdd7c88197a3167cc,0x7c197a81f787ccd7c1988ed7c619697c,0xc80d19797c187ccb6cad7c7b9b7c191e,0x7bab7c5e7c7a9897c874e7c7a982bed7,0x7c197e7c19192b1bfd7c1197887ceb6b,0x7c55a1b1b0e7c519287c76b7bbb7c87e,0x7c5646fbe7ca0d454db54ae7c1cd359e,0x3045c1f629de7c29ce7c8429ce7c46cd,0xc6620061a62cd88ee7c1e3715c353322,0x7c29685f7c629683f7c629681f7c61b7,0x297f7c9f7c2929687f7cdd7c46fc2c3f,0x9af7ced7c80d6292b47f7cb9891bee7c,0x81d8f7c1991bfe7cbf7c02c97c206022,0xf7c1e60baf7cfd7c1699c87cf26c17f,0x7c36f5df7c5acf7c290e7c563cd61566,0xf7cc34c545d87cce7c16fb50261a5346,0x97c036c915c567c558008c5aff7c429e,0x947c408c29fcf667c87b9f7c2b7ceddd,0x4ba80d4708c29298508ce97c291b2b29,0xc1bb9a08c7f7c1e7c44db6c2b448808c,0xd1a08c199208cc08c1bb9f97cb989b08,0xe08c45d08caf7c2e7c180d236c867ce3,0xc580d387c99967c47d529308cf08c429,0x1a0d2582a0d2e67c5018c2d08c293e7,0x1118c81b08c64e7c560a0d95d564606,0xbbf7c5e7c6127f10111010101081f67c,0x7c5148d077ce4d11318c1318c1218c1f,0x2be08c663b7c6664646e1f66fbcf7c6e,0x7c4641e6a0d52d318c4467e7c446485d,0x5195b3dc3c56203b0d5353361f08c68e,0x618c35195b37b3860c351353198418c3,0x296b2929b95b2b4c0d44433d3c0d3198,0x8c511ec3c11960c16d102290b0b418c5,0x77b18c5197a18c819d15c918c1180b51,0x9b18c52929e15c6b90cd18c996c18c19,0x30301028c08e18c82054810693c29999,0x977128c50e19b17c190c7737025ce18c,0xc52929d0d125cf18c9b4ea44410d0201,0x7d9f56204b0d5190b58228c298989128,0xc7a618c4428c198428c0b5918c487c19,0x28cb0d38928c38728c7628c7718c1528,0x98b28c1919a18c587c197628c1919878,0xbb18c7ab28c7a990c7a7a787c990c191,0x8c1197887c7c28c7777a7ad28c4197a4,0xf28c48cfd87c81d1507ce28c2c2f77d2,0x99d28c8499818c9981d998899999a07c,0xc600138c82e20c004e20c8038c6f3c99,0x5b6c03238c8f3c0725329c70c4b19b70,0xc0238c8888338cfbde17c56200b5f3c0,0x88938c019580c0b19104c338c6070838,0x4538c9f3ce38c488]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_6 : List (List Nat) := decSt W_tab 524 [0x2548ddf185,0x2548e652a7,0x4c5126462a50,0x23240ca350,0x47503ea91aa,0x47ee30c188cb,0x4c0aef9f2a5a,0x4c0aef9f2c65,0x47ee30c188c1,0x4c0aef6ce64b,0x23240ca34b,0x4c0aef6ce5a6,0x252690547a,0x2526905685,0x252698b7a7,0x23240ca341,0x42ecd114daa,0x286cf439e4826,0x13bffa3f75a,0x286cf439e4825,0x13bffa3f965,0x47ee30c1883d,0x47ee311120c8,0x47edc9dcecb4,0x5198c64ecb58,0x27dd33d738,0x48e389d559f5,0x24f578a78de3,0x120e65f03b,0x47ee30c5bccd,0x47edc9dcec26,0x48e389d559cf,0x24f578a78dd2,0x47ee30c18c55,0x47ee311120ca,0x23240ca7a4,0x5198c64ecb5a,0x27dd33d73a,0x239c1c4565,0x4acef8cd785a,0x47ee30c18c53,0x120e65f453,0x47ee30c18c3d,0x23243eed7d,0x23240ca716,0x239c1c453f,0x120e65f442,0x47ee30c18835,0x47ee30c1bd5c,0x4bc4b893a1a5,0x4bc4b8c5e658,0x250442b978,0x24f578a78bd0,0x120e65f034,0x47edc9dcea1a,0x48e389d557c3,0x24f578a78bc6,0x47ee30c5bad1,0x47ee3132a755,0x232410d675,0x4bc4b8c5e865,0x250442bb85,0x498174457765,0x47ee30c5bad0,0x120e6a22d0,0x232410d59a,0x239c2073c3,0x120e6a22c6,0x23240ca3d3,0x23240ca343,0x120e665eac,0x120f11b528,0x47f6dde27cdb,0x23287c0908,0x23240ca3da,0x23240d963a,0x47edc9dddb49,0x232411c6c9,0x233538944b,0x47edcb2c1595,0x47f350da94a4,0x2326bfed68,0x47edcb2c14b6,0x23240d4666,0x47edcb2c1567,0x23240ca357,0x47edcb2c14b5,0x2325600035,0x233686cdb7,0x286e05944fabd,0x286e059949348,0x286e1c173d626,0x47edc9dcec25,0x23240ca2fd,0x286e059492f4d,0x286e06a6ffccf,0x286e05944fed5,0x286e05994934a,0x13c08acadda,0x23240ca715,0x286e05944febd,0x13c07fcbc5d,0x13c08051d7f,0x286e05944fab5,0x286e059452fdc,0x286e11e8335e5,0x23240ca316,0x286e06a6ffac3,0x286e059492d51,0x286e059b619d5,0x13c085d1535,0x232410d5b2,0x13c08094c03,0x51528f4342a6,0x47ee6cc9577d,0x23245c3d6d,0x47edc9dd3bb9,0x4acef89b33bd,0x47edc9dd16e1,0xf04a45230e6bd,0x47edca49d656,0x47edd278e2c1,0x4810ede584c3,0x2422dcb7b8c6,0x47edc9dd1ba5,0x51528f4342bd,0x47edc9dd1b34,0x2698df983ec6bd,0x47edca49d66d,0x47edc9dd1ae1,0x2324110661,0x47edc9dd1ae3,0x233537d3e3,0x47edc9dd1ae6,0x11a78182e6,0x47ee6cc9578d,0x47ee6cc9577b,0x47efcc64cc26,0x2537bf8526,0x47ef184d5e66,0x12f5f1c666,0x47ee6ccd8c0d,0x495e69d190cf,0x257058a3c4d2,0x47ee6dc4b718,0x23d91f7018,0x122ec718,0x47ee6d6cbb48,0x124b112348,0x2324b00688,0x9436488,0x23245c3d55,0x47ee6cc95767,0x23d8241067,0x47ee6cc9576a,0x124a6dbf6a,0x47f20af8b066,0x4acef89b33cd,0x248c3b7e4d,0x47edc9dd16f1,0x47edcb304546,0x47edd2790381,0x4810ede5a583,0x2422dcb7d986,0x232620b808,0x47edc9dd3ba1,0x2324112721,0x4acef89b33bb,0x47edcbb65746,0x4b26bd2ac8a6,0x34a9acf30a6,0x4acef89f684d,0x4acf09c635cf,0x6090e8a3297d2,0x23240d89f0,0x24b7141cb8,0x19ba77ab8,0x4acef89b33a5,0x248c331d05,0x4acef89b33aa,0x2f2d63f9baa,0x47f0f88bd866,0x4a9a60a342e3,0x4a9a4f7840a6,0x24728149e6,0x75643d3dbbb,0x47edcabf2616,0x47edd278dea9,0x4810ede580ab,0x2422dcb7b4ae,0x47f0f88bd87b,0x23259aa608,0x4a9a4f7840bb,0x24728149fb,0x11ce6a28,0x47edc9dd16c9,0x2324110249,0x47edc9dd16cb,0x233537cfcb,0x11a7817ece,0x47edcd488d46,0x47f156e142a6,0x26c23bfba6,0xf04a452351b4d,0xf04a4635be8cf,0x47edc9e54af1,0x23240ca6cd,0x47edca49da6d,0x23240cd7de,0x47edc9dcebfa,0x4981741330a6,0x47edc9dcebdc,0x4810ede553a3,0x2422dcb787a6,0x47edd278b1c2,0x47edd302f63d,0x47edd278b1b1,0x2324193671,0x47eeb168c20d,0x23247dc5ed,0x47edd278b1ce,0x49817417654d,0x47edd278b1b0,0x7289090307b4d,0x47edd278b1a3,0x233dd36aa3,0x47edd278b1a6,0x11b01d19a6,0x23240ca6fa,0x23240d4872,0x47edc9dcebff,0x47f0c5176fe6,0x47edc9dcec0f,0x2422dcb78bbe,0x4810ede557e8,0x4810f02352bf,0x4810ede557f6,0x2335400836,0x4813a480774f,0x23368b025f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_6 : LevelNA s12_T 6 s12_d_6_6 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 2228 [0x6b938c029680c2b298e5c89048c4f38c,0x7011b5ba38c012204c638c1bf3c00088,0x560b0b5bb38c09e5c7cf3c82254548c0,0xc00648c15bc38c015304c738c1df3c6,0x532000334407b2f0d2960197038c82e2,0x38c48c104c3ef3c38888748c33e87c43,0x748c40408888e48c019390c0b19f87c7,0xc848cff3c000458c43be48c045af42b4,0x7c9b4822504658c310b2bf48c0181204,0x151304c948c004c6560b558c4058c009,0xc51977958c819a9858c0758c11b158c0,0xe58cb9d58c298989c58c2b58c1977a58,0x25c838ca48c5f58c0298989a58c529b9,0xb25353068c333033404c253770c6030a,0x331973468c33b70c368c08168c38223d,0xc80c56925c6326226568c56b25c3468c,0x25c938c774c668c89168c89768c6668c,0x38c73b268c0727d25c60730c90c656cc,0x48c19968c7f25cc38c71368c6868c57a,0x68c19d68c1e7c68c07b68c7a68c7373c,0x378c338178c300d35b35b38f68c3733e,0x8c77778c0777678c7319819197578c38,0xc3a97b2be68c8978c19f68c5b178c7e6,0x8ccb6c8f78c788c78c6868cbb6c7bd68,0xd197aa58c3b2b5bc68c88188cb18ce4,0x19777d78c7781977788c3b38c88488cd,0x197f48c78b478c8198197e25c77488c0,0x19158c77578c7819819888c1977588c0,0x258c6e38c0035cd38c82988c077688c5,0x756ce38c3135c504c289dad18c89a88c,0x78c822b88c30db58c25c18ca77cdb089,0x88cdb6ca88ce88cda29d88c0c88cf0df,0x98c6b90c088c566235c02f22622656f,0xc6298c599358c892bc88c09964198c04,0x98c335cf38c598c298398c4458c99d88,0x8998c89889188c04898c4798c048c896,0xcea29956c048cd98c435c8b98c89698c,0x198cf98c288cf0d21ddadae98c30dd58,0x4a8cdaa98c84bc98c1a8cda4a98cb9db,0xa8c388c6298c535c998c4b598c5a8cb9,0xd88999635c6a8c85b2989898a8c9b486,0x8c896bf98c5b295b298989889488c0d0,0xc996b296b299a8c29889588c0d0d9914,0x32035439999688c5d0d835c348c990a8,0x904c51205aa8c3108a8c3313330804c5,0x26266045c66108b788cf0d101601935c,0x8b888c262666145c6b5d169a8c6868c6,0x535aca8c44ba8c5620f9454543533166,0x3820b8c53198ea8c35197b356203da8c,0x6cd45cd83b8c31981b8c355b37b3ba8c,0x202294b1bea8c5292b2929b98985b8c4,0xf8b8c8b8c13b1bfa8c51d5d01ca8cc5d,0xc5a8889b8c5620455a55af97cd47f512,0xb1919870c8c3fb8c8cd9b8c3eb8c3db8,0x29b99cd54205294c8c3519881c8c5190,0xdab8c5cd825296c8c5295c8c291c8c5,0xfcb8cc5d202297c8c292c8c52980db91,0xb8c197c0b8c5db8c810b0b3c8c510167,0x94cac8ccc8c198bc8c87ac8c588c8c0e,0xd6c19a9394c87f5622dc8c04db8c5194,0x94c29ec8c1b198ec8c0b519858c297c6,0x80d8c19fb8c872b8c2fc8c9b07a1b8c5,0x9497c5d8ca91b1d8c382d8c70c8c397c,0x8cfb8ca98ba98d8c27d8ca9a96d8c8ba,0xc9d6c19a92b0d8c19197d8ca9ad8c79d,0xad6c19dd8c190b198bd8c0e19958c597,0x8c7a1b8d8c7afd8c7aed8c7a2c8c797c,0xc897c7cd8c1e7877a7a0e8c41d197aa5,0x8c04b8c6c8cd97c5382770e8c01973c8,0x2c55442240542e8c344e97cab430d51e,0x7c23e8c1ab0293e8c4dd8c5c58c1e4de,0xb4fb294e8c996b8c42b429b9997c8cf9,0x8c4b9bbb9ed8c262db9b9bbb9b95e8c6,0xfd8c44e58c2b46b44292b4462d6b446e,0xc041d997b8c997e8c0e8892bb96b296b,0x4c89e8c414c37b33b2a9d8e8c99990e8,0xf93b8e8ca9d08be8c332af1e31a7c341,0xe8c8f90c33b8d2af488fe8c19196ee8c,0x7c2f8cf92f8cf76c92fce8c1a0cd03cb,0x4c35f8c30df514c13d3344f8c83f8cd5,0x200286f8ca40cc0db0d292a7cb99b451,0x8cd40cebb0d714cacd13a7c26d714c02,0xcfbb0d814ce5dab15a814c6556650b6f,0xf8c7a7caf8c1a7c9f8c0040c87f8c050,0x3914c33bf8c3039e8c355c37b330306b,0xc363ae8c366c35b3363688cf8c73355c,0xc209c488ff8c455c3366c3a14c339f8,0xce8c19109c3a0cc14cbe8c2b1bcf8c2a,0x3555c33409c3555c040cef8c4a0cd14c,0x1300043809c3709c4338509c38a7c3,0x2e3509c9a7cedd1100909c4a10c30041,0x6c353b09c3a09c4330b409c39a7c855c,0x66c3436d09c6c09c36d8c8c620464506,0x19c6f09c436d3e09c640e6c46255c30,0x1bc09c44909c9b4955c433d4442af488,0x619c22b119c20a55c0238319c4650c34,0x50c313b0bb09cba7cc8d16df04cc8d02,0x919c5819c561ca7c354719cc40c319c2,0xc350c3ab11809cc55c82f1a014c82f65,0x9c7b337b3e14c3a9dde8c719cf40c419,0xb0f19c0e19c328c19c3b19c30db2a9a1,0xc7b30c94ce19c5a0c722468c029c197,0x129c010447a0c561e010002347f19c6a,0x9f70cdb00e5b291bb9898329c49b4898,0x5c3636c19cd55c343d3b19c33b0d6288,0x621ba19c33ee8cbc8ccc8c466c35b3e5,0x5ce19c888529c466c3f55c7b33024c33,0x7165cf19c19729c7929c2629c8a0c06,0x2c29c28a29c9a0c2256202124c3124c4,0x4c3662d29cc10c4e25228c646166c350,0x228f29cc10c3222e29c622166c322221,0xb91b0e6b41bf29c4b29c324c243139c6,0x589b2500d339cb9b9570c2291bd29c0e,0xa339c670c24ac29c715b7524c658b5cb,0x29ccf5c439c00d35b3624c319fe8c14,0xca2f1b62dc8c8b0f8c35b3a9e94c21b2,0xc51988eb529cda7c00dbf5ca9e94c724,0x39caf5c5538b39c35a39c38839c33439,0x9c5b33ef5cc39c7e39cdf5c4b539c7ad,0x44aa0c568c536d64206453466f39c673,0x14cb7f68249c9b2e6f39c61b1e68049c,0x228449c3cf3cf22200dea7c6221b6223,0xa8849c4fa7c449c42a7c19749c4649c6,0x980c296668c7aae5c549cb9249c5b297,0x3a7c17d49c0c49c02768c207b028a49c,0x95b36362ba49ca80c160b7c7be5c049c,0xc33b0d1bb49c0b56649c4a66149c6561,0x1f8c19265c37b3939c30305b343d3839,0x8f49c195b33265c3924c35a39c5b3303,0xcf90cca0c7c39c0bf49cba0c7ab39c19,0x3d3195b33459c7b3343d3335f8c38259,0x209c4170c2a0c448559c070c332b7c31,0x59c3308859ccbb0dc0d19759c873b8d4,0xcd48d59c334c59c7b33b2b59c229c19a,0x8fa0ca24cd8d319c6f8c1b559c8da0cf,0xf59c15d550cb24ce8d419c7f8c1b659c,0x4c0df78d369c48169c0df070c069c15d,0x69c78df59c869c7a769c006c88469c0a,0x70c069c44369c68d8a69c43650c239c9,0x8e69ca40cc0d550c7ad69c765cc69c41,0x479c565cb9379c429c8179c0a4c079c4,0x49c969cdcd8779c006c679c4579c765c,0x2a4cb9898b79c1bb97aa79cab29979c9,0x99a49c2ba69cecdd34c8d79c1bb9865c,0xc089c7a2b0c29f79c1b0c71d866c206c,0x9cf5de34c189c7a8f5c297a306c29b49,0x9c330f79c1971da65c3a4c339c992bb6,0xc2a9389ca9b79c039b033195b337b328,0x9589c33277c79c7078197377489c2929,0xb17389c14b9b07332789c730689c9b01,0x870989c2889c087f74ca9f74c7b65c7a,0xd79c03a9519cc89c0a9b89c7a9a9a89c,0x7e79c701e7f89c287e89c722989c0eb]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_7 : List (List Nat) := decSt W_tab 524 [0x4810ede557eb,0x4e2b29abb6cf,0x4810ede557fb,0xc7de72e2390cf,0x4810ede557be,0x34cb89bfbe,0x23240d112e,0x47ef29742be6,0x4d35588846a6,0x2422ddd8a082,0x2424abc6d512,0x11a8639232,0x26f2864ebad2,0xaf29ae3757bd2,0x47edc9e57cc5,0x51528f4346d5,0x27bae63c3a,0x47edc9e57c54,0x2698df983ecad5,0x47ee6cc95b95,0x23245c4185,0x23245c3b61,0x47edc9e59cd9,0x4acef89b37d5,0x47edc9e57801,0xf04a45230ead5,0x47edca49da85,0x47edc9e57c01,0x2324196781,0x47edc9e57c03,0x2335403503,0x47edc9e57c06,0x11a789e406,0x47ee6cc95ba5,0x248c3341db,0x47ee6cc95b93,0x47ee6dc4b71a,0x23d91f701a,0x232508025a,0x122ec71a,0x47ee6d6cbb4a,0x124b11234a,0x2324b0068a,0x943648a,0x47ee6cc95b7d,0x23245c416d,0x47ee6cc95b7f,0x23d824147f,0x47ee6cc95b82,0x124a6dc382,0x47f20af8b4a5,0x232620b80a,0x4acef89b37e5,0x248c3b8265,0x248c331b21,0x47edc9e57811,0x47edc9e59cc1,0x2324198841,0x23354055c3,0x11a78a04c6,0x4acef89b37d3,0x4acef89c1af2,0x23240d89f2,0x4ad08ba2adba,0x2f4694715ba,0x24b7141cba,0x19ba77aba,0x4acef89b37bd,0x248c33211d,0x248c3b823f,0x4acef89b37c2,0x2f2d63f9fc2,0x47edc9e5783c,0x47f0f88bdc93,0x23259aa60a,0x47edc9e578d0,0x4a9a4f7844d3,0x2472814e13,0x247278e6ba,0x11ce6a2a,0x75643d3dfd3,0x47edcabf2a43,0x47edc9e577e9,0x2324196369,0x47edc9e577eb,0x23354030eb,0x11a789dfee,0x23240e4e72,0x2325c8bc3a,0x12ef80fa,0xf04a45230eabd,0x7564c5ee55d,0x7564c67467f,0x47edc9e54b02,0x47edca6f8f7d,0x47edc9e54b0e,0x23240ca6ea,0x4981741334bd,0x23e9427aba,0x47edc9e54af0,0x23240ca6cc,0x72890902c4abd,0x47edc9e54ae3,0x23354003e3,0x47edc9e54ae6,0x11a789b2e6,0x2324193682,0x2324a37afd,0x232419368e,0x23e94280dd,0x2324193670,0x37f4c7d2d5d,0x2324193663,0x113ffb23,0x2324193666,0x8ac9466,0x23240ca6ef,0x23258182aa,0x23240ca6ff,0x11a789b6fe,0x2335400828,0x23377e02ff,0x233540082b,0x2630722cff,0x233540083b,0x61a5595947f,0x23354007fe,0x19d365fe,0x2324b867aa,0x25b85a273a,0x11a8aacbc2,0x1307189802,0x559362cb2c2,0x4b384ae119a5,0x24bfafe6a5,0x501719d19a5,0x47edca49d665,0x23240cd7ed,0x4981741330b5,0x72890902c46b5,0x4810ede143d3,0x2422dcb377d6,0x4b384ae119b5,0x24bfafe6b5,0x11f41f38,0xa3f060a1bceb5,0x501719d19b5,0x47edc9dd0a83,0x233537c383,0x47edc9dd0a86,0x11a7817286,0x47edca49d682,0x4981741365dc,0x47edca49d664,0x72890902c7bdc,0x47edcc946515,0x47edcb734e45,0x4811ccd56203,0x2423bba79606,0x47edca4b2a1c,0x5175aab019dc,0x47edca4a9ce0,0x23240d6930,0x26bccda96cc7dc,0x47edca49d657,0x2335a48f57,0x47edca49d65a,0x11a7ee3e5a,0x47edcc277675,0x512ff536aa5,0x4981741330d2,0x23e94ade12,0x4810ede17f2f,0x2422dcb3b332,0x23240dc134,0x4981741330b4,0x7289155621eb8,0x47edc9dddd55,0x360db2044d5a5,0x4a65a6554da5,0x28983f9b5a5,0x4981853e30c3,0x47edc9dce9f3,0x35e6343cc71c6,0x23240ca31c,0x2458beb278,0x13d521078,0x4981741330aa,0x1a551b798aa,0x47edcb6f1db5,0x4a30fd325aa5,0x243f0ce165,0x37f43f223b4,0x4810ede141c7,0x2422dcb375ca,0x47edcb6f1dc4,0x23240d6724,0x4a30fd325ab4,0x243f0ce174,0x11b546c8,0x47edc9dd0877,0x233537c177,0x11a781707a,0x47edc9de5825,0x47f192e911e5,0x72890a15746c3,0x47edc9dce9fe,0x47edcb304545,0x232410d573,0x23258184b5,0x47edc9dcea03,0x2422dcb35b2e,0x4810ede1276c,0x4810ef1b5d43,0x4810ede12766,0x4813a4807543,0x4810ede1275b,0x233dcf3e5b,0x4e2b29abb4c3,0x2630765b83,0x4810ede1276b,0xc7de72e238ec3,0x4810ede1272e,0x34cb858f2e,0x47edcabf2615,0x2324b869b5,0x4d35588846a5,0x2422dd3107f6,0x2424abc6d306,0x26f2864eb8c6,0x13071cc686,0xaf29ae37579c6,0x4b384ae54c51,0x24bfb41951,0x24bfa78585,0x11f42145,0xa3f060a200151,0x50171a14c51,0x2720c8585,0x47eeb168c011]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_7 : LevelNA s12_T 6 s12_d_6_7 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 2353 [0xb12599c7499c03be89c28199ca9099c2,0x9c73b0c17799c70699cd49cc89c07274,0x8c7d89c14a999c79f5c17406c1e49c89,0x99c50b519f79c191b0cf24cf8d719c8f,0xb5868c3b7c3af5ca9c99c7b99c034ca,0xb811e99c034c3b2f3d99c419899c089c,0x9c50e19f99c50a9c519619f99c197b33,0x999c189c0b519f65c3a9c72a9c134c1a,0x7e65c6116a9c134c5a9cf7f64a9c819c,0x9ca9a99a0c7f6c3a9d887a9c7a9cf65c,0xc338b7c88ea9c88ca9ca9a9ba9c219aa,0xd786b9c13d5b9c489b8a9c81b9c33209,0xc0af330af88ab9c1919590c8db9a9ca9,0xccbb0d7a9b7cba9c2e6c3db9c30df5b9,0x9cb0d3b1b9c7ab7c7a9877a98eb9ca40,0xc72c9c1919bb7c1c9c190beb9cd40c85,0x7c383c9c78fb9c050c959cb0d3b4bca9,0x7c7c9c36c9c35c9c31d8c3c20c33736c,0xc33b9c3ac9c3333d7c9c9c7c7c8c9c8b,0x7737c20c737fc9c38dc9c338bc9c38c7,0xf6c373fa9c7770d9c078197437c77a0c,0xc74d9c782d9c037775c7c1d9c739c9c0,0xbac9c39c7c34b9c33bc9c9c7cedd5d9,0x8ceb7caa0c5b33d7c3198d9c386d9c33,0x9c33d7c30b9c8889d9c62d8ca68c8772,0xe9c36d38ed9c637c8f6cdd9ceb7c33c,0xf170c6e9c1afcb2d9c5b9c170c388888,0x437a6b1b6d9cd37c1b1b6b5c9c7e9c1a,0x9ca94b4e9c876c9c3a9b55c88e9c070c,0x8e9c250c378b1b8d9cbc7c3b1b9c78be,0xf9c19fe9c19cd9c7cc7c3198de9c559c,0x9c350c34af5d9c76beb3b2b9c1f9c190,0x7c79f6c2f9c3a9d8b9c777de9c659c9e,0xf9c00d88884f9c0193f9ca9eb71d9cec,0xef9c2a92f9cdf9c3cf9c3929c8af9c39,0x6c4f9c2e6c800ac7678cff9c19197707,0xc89c79c7778c0bcf9c7ac68c8820acaf,0x77819750ac01e76f9c7770ac3737850a,0xc3b0d80ac333a78c8760ac11e74b7f9c,0xc25d8c0b19fc7c879f9c4c9c3c20cfe6,0xaca9d0ac27b380ac7b333a9a988890a,0x19928c0d7cf0acfc7c3a78c319af9c3e,0xb9c88811ac26d8c8ba9e68c3cf01ac0b,0xca9e68c851aca9bf6c3a78c31b8f9c39,0xc5c9c3d1ac424c88a1aca9881ac2371a,0xb2bd0ac8d8c0bcf9c884b81acd37ca0a,0xac6c9c8ba987a922acb79c12ac8b37a6,0xd31900d32aca912ac2376b21aca9a9b0,0xc7df9c7c9c52ac1942ac19ab1941ac00,0x7c0b72ac8862ac389c822acdb34afc0a,0x6d36ddd9c871d7c5d7c319ab9c3d7c4d,0x82aca78cb78ce2ac8888a2ac4978c193,0xc319a9ff9c8823ac6803ac6d7c00d4b8,0x9c10cfba9a9878ca97d7ca953aca9df6,0xd3cfa9ad8cbbbb9c73aca9a963ac21,0x893ac23cfa95b01ac00d4b2d7ca983ac,0x4ac319f3ac38cbf2acc3ac00db3aca9,0xba2ac9b7c1934acc24c324ac1913ac38,0x9c78c7a4b2b2b23acc68c8844acad7cd,0x94ac7a9e78c88197a9874ac980c089c1,0x4aca80c899c19bd7c714acc2acab7c88,0x193b1b43ac7d2acbb7c195b35b3193b7,0x988d4ac50e1987d3ac33b0d2b84ac619,0x197715ac51e19f37c705ac7e3ac37381,0xc7835ac531e1925ac73f3ac5b373cb9c,0x7a04ac7a2b35ac7ae4ac365ac191955a,0xac795ac777a7a85ac4b37a45ac7a15ac,0x9c8bddb9c8bd650c7785ac137f4ac714,0x7781919778737ff6c8a5ac4b0ca40c6e,0x3d5ac10acc5ac5b0c147cb5ac77290c0,0xac7a06aca9a9f80c2198e5ac0e87a97b,0xc7e9c46aca936ac8197a3c24c1e7c816,0x96b0c7a26ac856ac990c419088c7acd7,0x88dd24c896ac7a9247c007c87876ac7a,0x19b6ac8a71dd28c2e7c8e9ceb9c756ac,0xac7a0e7c197a3e7c1966acc6ac7a7b0c,0x1d447c107c9e9cfb9c06ac798de24cd6,0xce1ac8f6ac7a44ace6ac20acb6ac9a7,0xf37a57ac02ac81b8f6ac817ac4170cf9,0x7ac7a97ac188c87ac20ac867ac2a0c0d,0xc02acf7ac40ac8b7ac8d7ac4786ac88a,0xc44ac48ac76ac38aceaa97a8808aced8,0xcc6ac388c7a98ac37ac8868ac188c58a,0xad8ac7a7ac8ac64ac7a98ac8a8ac4990,0xaca94c965cef6c347c7a7ae8ac21d197,0x9ac1b70e8c588c12ac50ac4bd7ac7af8,0x71d820cfb74ac2ba8ac3b17ac8888880,0xa5f5c7aed7c7a879ac8a820c1b0c820c,0xa79ac3b197a688c7a84ac7ab8ac99ac7,0xc60ac4b5b3b27acc9ac7ab9ac7aa9ac7,0xe7b3a96b09ac9a8b0c198b0c71d7a22a,0x9ac3e738d9aca976ac00e8770ac19191,0x8ac019774e7c819777b3877786ac019f,0xac17547c732ac77d9ac7d65c7781977f,0x9ac2a9a9ae9ca9a91aac77a90aaca909,0x9a94aac8749ac7037773aac71aac7db3,0x6aac78aac96ac0a9a986aac7a95aac7a,0x775e7c778787877a6ac077aaac7771b,0xac0197caac77baacb4ac777aac7759ac,0x9ac11976e7c7c4ac77daac76f5c2e769,0x7de9c0c9c78aac72aacfaac7eaac7777,0xe7c30bacee9c89acb6ac19b0c1971b0c,0x90cc6ac5888c197e7ca92bac71bac197,0xe197799ac51981978e7c8737819daac9,0x9c0e19eaacb9ac196352ac71f9c3bac0,0xacd6ac519747c6bac75bac1f9c4bacfe,0x2477c9ac519747c752ac780e19faac66,0x4607c438f8bac4247bac3410d4607c24,0xab47cf54cbac4bbac389bac259c4ef7c,0x5c31dd2e41dd2b7bac29dbac359c42b4,0xc58bac0cac8075ccbac28ebac413d417,0xbabacbb0c2cac06d8dbacab0c1cac540,0xc275c3384cac3343ddd275c3cac3d2f3,0x9c3224df7c22966c3224386cac433008,0xc3343540c108c34cac88cac22710c445,0x75c1203028acac433108c375c330b3ca,0x58d11acac506c26d634cdcac0ccac024,0x8cac465ecacc40c559c250c3208c634c,0xa7cac15a734c0dac019cfcac65308c56,0xcacf40c659c350c3675c734c22f9cac4,0xc69d0589d86daca30c84dac269d881be,0x834cebac408c4fcf7dac89d49b4893da,0x9dac405c8dac8dacdb0c934cfbaccb0c,0xb0c6759c662053a66c28f3af5adac28f,0x6d2dd234c2dd022002c36cadac6bdace,0x3dd655665cdac8bd40c859cc0d1bdac1,0xd44cdac6b050c959cc0dab11a3dd334c,0x48f548edac401dac4807c433d4ddacc0,0xeac489edac290eaca5ac42b4907c9b44,0xeac04b5ac22eacdb0fdac30d424ddac1,0x56002304993eacfb0c3b0eacb94eac03,0x69d35f0d86eac5b68100c0c689ca59c0,0x897eac6f0d4707cb92eacf2f44892dac,0x34c03fb88c62bb4dac0cac4f28c508c4,0x8aeacc5ac9eacf28c8eacb9707c775cb,0x22204099847c3eac29ab06b0aeac9b42,0xc650b66c6deac32ceac21c0c33222353,0x2eeac6222534c0dd662dae5ac3e25e28,0x530dfeac622dadaf5acc59c222e28c62,0x6ac29b18994aceac4a658b530d589b2,0x1fac2424708c433d40facc0d4414a04f,0xc30d44245dac4dae88c808c410d4b07c,0x3fac16ac9eac41b608c44b07c458f2fa,0x296fac426ac55fac2b481fac4540fac8,0xa30c8fac44fac29296a08c6fac997fac,0xafd99cd59cf88cae7c5620534dd644dd,0xbfac436ac464413f448fac466489fac3,0x2d446ace59c2224be7c6225b622418f6,0x6cefac0dfac02098c206b02cfac6226,0x66ffac81d56ac8499ce7c23f1999fac5,0xc2966ac545ddcfac4a6656afac629296,0x489db6eacf0d033f44fcf6dac89d3ffa,0x4f34c32b4b9a29c22c0c996fac4299b,0x4eac2929b96b4b910bcb9db09b400bc2,0x410d4430bc242420bcb976ac0eab9ab0,0xbc14ab08c845b1289b486ac0440bcab,0xb950bc899c6cb99c6c89a47c99ab1992,0x9b0bc0890bc0044cdcac870bcb960bc2,0xb9f0bc2bb9b9e0bcb9db0d0bc2c0bc08,0xb221bc2d0bc011bc96ac0b9b95b90bc0,0x5b12889a6ac048941bc8898931bc2b97,0xc18961bceb051bcefac01bc0c08c12b,0x4a81bc99cf7c199d08c1ffac71bc993c,0xbc564b6ac88a144c6ddcbecac9911bc1,0xd44c1bc9b44b1bc54544e08ca1bc491,0x1bc29f08c47b8242971bc4c6ac5298c8,0x512bc529602bc244cf1bc6e1bc29629d,0xc42bc9932bc244c22bc5290dac29d1bc,0xc52bc4d47c996129681bc29d6ac54d47,0x2bc469c34c75c482bc4862bc44dddc75,0x29b2bcb9498cb91c0cb9ca4cea46b489,0x16cb98e2bc46b4d2bc4c2bcb9b9569c2,0x462bc8813bcb93b169c24b903bce66c3,0xbc4853bc769c34d75c443bc40b52bc2e,0x994b269c541e29b75c6b292b483bc473,0x8bd2bc292993bc]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_8 : List (List Nat) := decSt W_tab 524 [0x23247dc3f1,0x23247dc1e5,0x498174176351,0x232410f405,0x7289090307951,0x47edd274a1d3,0x233dcf5ad3,0x47edd274a1d6,0x11b01909d6,0x47eeb168c02e,0x498174844fd5,0x47eeb168c010,0x72890909d65d5,0x47eeb4203b55,0x2326c85095,0x5175ab2103d5,0x47eeb2ff2485,0x2325a739c5,0x26bccda9ddb1d5,0x47eeb168f121,0x47eeb168c003,0x241cc37903,0x47eeb168c006,0x128f0d2806,0x47f2830c81ae,0x23265b61f5,0x512ff579d6e,0x27a9fec45,0x49817417636e,0x23e94f10ae,0x23e9427cf2,0x233dcf962f,0x11b0194532,0x498174176350,0x72891556220c5,0x4981741856d5,0x232411c8d5,0x4982a8c54285,0x1a68669aa85,0x2458beb485,0x13d521285,0x23e94f1083,0x498174176346,0x1a551bbcb46,0x47f109b6d890,0x2325a30935,0x4a30fd368d50,0x243f111410,0x243f048045,0x11b548d5,0x37f43f65650,0x47edd2749fc7,0x233dcf58c7,0x11b01907ca,0x23241243a5,0x2325e61235,0x37f4c89bd03,0x232410d57e,0x23256430c5,0x232410d583,0x11b018ed2e,0x233dcf3e6c,0x233f097443,0x233dcf3e66,0x25f46e8c43,0x233dcf3e6b,0x61a5599c303,0x233dcf3e2e,0x22629c2e,0x2324f31195,0x25b85a2945,0x11b09699f6,0x137f2c6506,0x5593630e146,0x23270726f8,0x11a781cea2,0x23240ca35a,0x23240df460,0x11a781b81e,0x23240ca372,0xa68abe8,0x294dfe7ca7,0x610443fa7,0x23368afe82,0x61a559590a2,0x34cb8e6912,0x23368afe77,0x233539153f,0x2337eaed87,0x542729da7,0x2630722917,0x61a55959097,0x34cb8e528e,0x233539465f,0x3c0898de7,0x233539bb0b,0x23388e5377,0x233619df17,0x2494cee4e7,0x369a990b1e,0x3047520f0de,0x47edcabf268e,0x23240ca31e,0x233619df6b,0x113367bb,0x47ef29742c76,0x23240ca336,0x2494cf8280,0x11340500,0x2424abc7cab2,0x11a7824972,0x369a99b70e,0x19cbb0ce,0x26f2864fe192,0x11a7827a92,0x3047663860a,0x1b0d9a0a,0x280b9538f390,0x4906a556f36f,0x23354c9c6f,0x4906d8c7be05,0x481118cf5048,0x263e84cbfc786,0x48164a2f7974,0x2337d604f4,0x6ce35c3f28aa,0x4b7f02768e75,0x286f267b77c93,0x287a1f0d6a675,0x47edc9f1dd7f,0x232425c8ff,0x5a82bcb1b2e4,0x5317a92b0fe75,0x513800f9b75,0x5a82bccad435,0x4a317dee8b75,0x47dd3cd4fcb47,0x4c97a1cf9883,0x47edfd621513,0x9af3c7c5e7886,0x481118cebb2b,0x26474ba724f86,0x6117e1293435,0x2636d64239c2e,0x248c5147613a,0x20d7ad8ee2f486,0x4b807bcc3775,0x4812ce306681,0x287a36a2c4f75,0x4bc4b8bd9184,0x4b7ef9e327b5,0x7705b6981b886,0x242329f2bcdc,0x242307a12890,0x11a7964b5c,0x47df71c2cdbeb,0x47ea6a54bc883,0x47ee1fb3e6d1,0x242329f2bcad,0x242307a12861,0x11a7964b2d,0x286f22babb3eb,0x28862edf1ed35,0x287a1b4caa083,0x254ec278004,0x6caeb31bcb37,0x242307a109fd,0x4c5afefab62d3,0x254ec16bbd3,0x248c51c48900,0x6c6874203fa7,0x487a62f254f3,0x6c687420254b,0x6c687420250e,0x5317a78f6ca35,0x4a3164345735,0x4c5b0456d6635,0x25541d8bf35,0x1d3b51f6c86c7,0x24d290c014c3,0x1d3b51f6c6c6b,0x1d3b51f6c6c2e,0xaf29b394c7635,0x62d200ca40037,0x481aabbf193e4,0x481aabc0ab535,0x4804ba9b33fe4,0x4804ba9cc6135,0x4c0b341d1083,0x88fcbf2f01886,0x481118cebb35,0x242307a229d6,0x28aa5cb706be4,0x24f578bc8526,0x28aa5cb898d35,0x24f5ac2cb6f2,0x800137ac8b6c4,0x5317a2334c6b5,0x8028b572c2be4,0x4bc4c9d39ab7,0x800137ac8b6ba,0x4c6a5afa3d0b5,0x21b27f8223137,0x47edfd62151f,0x24f6d857f975,0x80013e1b187c4,0x5317a8a1d97b5,0x80013ae38e890,0x4bc4b8accd44,0x8028b57454d35,0x4a65a66e7935,0x2898412e135,0x4bc4fd43cc83,0x80013ae38e886,0x4a31755b24b5,0x5317a56a4f890,0x4c6a5e3140290,0x25552ff8cb5,0x248c5146f71e,0x21b9141c81ec7,0x481118d022db,0x4d9eef7e5783,0x481118cf9dcf,0x243f260cf5,0x487a62758b5f,0xa647648f49ae4,0x513c491b024,0xa6305edb01683,0x5317a2334c6e2,0x360db3184cee2,0x35e8692be9aa2,0x487a6275005f,0x242307a0eb5d,0x49854e4a6324,0x72af6f01963e4,0x5317c0c06a775,0x4c827dd4ec6b5,0x5319d72119a83,0x242307a0eadb,0x11a7964b0f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_8 : LevelNA s12_T 6 s12_d_6_8 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 1682 [0x369c2af6bab82bc8a3bc5f8c44f75c44,0xbc42b442b44f3bc8e75c83bcb98d3bc3,0xc9b429e2bc814bc969c44598c085c404,0x953bcb06c8844bc1bb9185c2bb98934b,0x84bc474bca69cc40c319c42b1b893bc9,0x2bc9988894bc2924bc29c06c23bc9f7c,0x4b74bcb69cf40c419c4385c1b6b5b0ba,0x9f4bc69d445bc2989d88805bcb969d88,0xc8845bc88989c69c06b2989585c0c0c8,0x69c6798cb989076c3af2935bc89d4c3b,0xba3bc1bb9b9891b6b468d65bc8875bcd,0x1f7c29a5bc6f8ce69c750cc0d9985bc1,0xc850cc0d295c991bb3bcb5bc292995bc,0xcb98989d5bcc0d44c5bc4a5bc7f8cf69,0x8997ac049b4c5bc488f5bc179c029e5b,0xc279c541e29785c5b2b4826bc4d4bc48,0xb36bc30d4d5bc1b26bc292946bc89a7a,0xe89eb089c7ac2b98976bc4eacb7ac441,0xbc996b2999d7ac09b446bc8898906bc2,0xc30d3a8cb999e7ac1ab4994b16bc9986,0x9f2bc89e4bc69d4b6bc0e2b29f0d896b,0xd6bc479cc6bc25e8cb9885c29516c9bb,0xf6bcb908ac2b9b9b6bcb9b966bc0eb98,0x6c616c07bc516ca85ca6bc3a8cf0d4b9,0x827bc18ac2bbb9a98c62d17bcb9d0d27,0xcb85cb9da4ce98c3a8cb956bcfbf3bc8,0x887bcb928ac579c2da77bcb9a98c857b,0xea994b27bcb9b9d6bc30d4b9b7bc9b48,0xbc29fb2947bcbb2b2930dc7bcb938ac2,0xac4aea295ce6bcc85c9976bce7bc29d7,0xc0d29676c404bc444f7bc420bcc7bc48,0x8bc779c3af2a8c29eb0cb989716c08bc,0x68ac4448bc30d44f7bc43a8c4a8c4881,0xa8cb9b988bcb9fa4c78bcea46b4858bc,0x15bc498bcb9b978ac241ddadab9b92b1,0xc24b94b17bc30d816cb98a8bc30d46b4,0xb1b78bc408bcd8bc30dc8bcb988ac879,0xbc1bb97a8cb95b299b429f8bc98ac442,0xac81d71bc499f8bc14bc28bcb06c8809,0xbc9938bcc06c297f7c297f7c2939bca8,0x2925bc89d439bcb8ac62b424bc2b1b68,0x42959bca79c49bc52929395c1e29b95b,0xc52e29d0d29495c69bc89e8bc96bcf0d,0x21d9959bc9999f8bc89996b298989d8a,0xeb98934bc29291eb979bc49999e8ac1,0xc79c05b2981e89b7bc9b489bcb9b79c0,0x9f8ac02981bb99941d992bb9ab488989,0x95c99c7bc999989bc99c47c0e6b29999,0x19ac24b9a9bc892bb999bcb909ac18a6,0x9acdb089898898c9bc0e89a9bc89b9bc,0xb964bc80abc89f9bc2bb9b9e9bcb9992,0x89898893abc990abc89892abcd79c0b9,0x899959ac01e889992bb92bb9889e79c0,0x969ac029895abc8894abc29bc8891abc,0x9916c9939bc99996abc99af7c8898899,0x2abc99b9bc8abc997abc0e9979ac19a9,0xc489acf79c151d9a1b8a99a5bc74bc99,0xa8c29a16cb9aabc899abc29a16c291f7,0xb292bb92b2b296b4296abc980c089c59,0xbcdabcc4bc8babc0e29999999ac5d0d6,0xceabc0e292b7abca9ac29629e7bc99b5,0x8abcb49c189c529995c0bbc99fabcb5b,0x999c9ac529995c99895ce7bc6b29292b,0xcab1139c4a651bbc244289c562024039,0xc560023189bc389cfb0ab1e44c14a1bb,0x9c5620402733c1000bc489c129c10f44,0x4a2bbcab1feac4a652bbc210bcb59c58,0x30bc3304530023120bcd9acfb0ab1ab1,0x1640bc4f9ac789c1e04600164833c10,0xe284bbc70bca89c813bbc26d029d0220,0x22811f9bc80bc1b889c881e1054cacf3,0x11abcc89c8101154c22810abc0989c20,0xbcd89c1fb0254c115bbcab16bbcab110,0x1354c11216d000190bc0e89c2002222a,0x9c818bbc26d088f0281b0bcf89c7bbc0,0x99c881e1454c39d3e2abbce0bc9bbc19,0x122810d0bc6aac20008111bc0bc5aac2,0x111abbcab1bbbcab110101bc7aac2010,0x9ccbbc0554c11216d00011bc8aac1fb0,0xbcaaac599c001e1654cbcf3e0131bc49,0xcebbc511a54c2811dbbc98f000110b21,0xaac511281118ddfbbc98f1e015abc799,0xcc54c2cbc1d16c1021cbc8161bc0cbcc,0x9d1023cbc816abca80c899c5218c1d16,0x181d71bcdaac51318c1318cc54c4cbc4,0xe18abce49c999c51d54c7cbc185cbc3e,0xffac81bcfaac51d54cacbcadd188cbc1,0xbc91bca99c749c6e54c5320536bcbc66,0xc43f3e069abc6b99c11e6bcbc6661a2c,0xbc41a16aabca1bcc99cd39c001616f54,0x464ccbcdcf1a4cbcb1bc3334532053cc,0x2bace99c461e016453f0064411bac644,0xbc1a064cab151a665dcbc6516c1bc400,0xbc62a9c166dcbc11617cbcf1bc1a9cec,0x2bc1b0a9c1106164c63f1e1616161fa,0xa9c0dbc3264cab151a665fcbc61a0bbc,0x1632bc15bac46fcbc73f161acbc22bc5,0x2bc116bac6a9c0611364cc43c1161616,0xdbce90497c6ce90097bdb6c1dbc2a1b1,0x6a23dbcdc6c6a26a20b888c6c2dbc092,0xc0c307c82d6c5dbc0bec6c4dbc4dbc88,0xda707c4949507c7981b3910d79407c8c,0x59a07c79790a4390a4907c0a41b5961d,0x7cc9847c888cbd17c3b1dbc0a4b07c2a,0xb877c50d677c7dbc577c80ba47c5994,0xbcc983d0c69b87c83d0c84b3be77c50d,0xc9dbca97c3a3a997c591b8c87c8dbc8d,0xc980b695dbc8d0c87d0c7d0cb97c87d0,0x4b0a4be7c0a4f97c590bc97cadbcadbc,0xcc9bdbc3f7cbdbcc9ce7c39cb594b0a4,0x8cdbcca659ca66f7cca69dbc50d3a5f7,0x91dbc0b608c5b59597b880b87f7ccdbc,0x8c790bcdbc0a4591dbc908c0a45b0e5,0xad18c497b318c53d0b8c08c79b08c59a,0xc58c49fdbcfdbc792b0b88358c8e28c2,0x8c2ebce58c0ebc2a1ebc1ebcd58c0ebc,0xbce88c2ebcd88c49c88c2ebcb88cdaa8,0xda3ebc0b8b98c3ebc2a85b88098c491d,0xc2a80a8c2af98cda2adada1b2a0eda59,0xebc8bd0c495a8c8bd0c3ebc4a8c2a3a8,0x4593e8c390b5c8c7a8c2a6a8c4ebc2a4,0xfdbc79edac7e8c79bb2a0a41b2a62d0a,0xac6ebc396b39590a45ebc2b39fdac0a4,0x84eac6ebc2dbc82eac5ebc1eacfdbc0e,0x1dbc9eacfb1dbc61dda8eac597eac598,0x9a20cca649feacca6098aeac]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_9 : List (List Nat) := decSt W_tab 524 [0x72ac246f670e4,0x3805ef26ca4,0x481118ceb6df,0x4c5d33e883686,0x2be261aa79c4,0x728a26292e137,0x481118d00e61,0x481118ced593,0x254ec16bbba,0x481118d00e70,0xc7df8ef5f2937,0x6c6873e14c9e,0x248c51473e6e,0x154e590a75,0x481118c40bfb,0x1609357f893a83,0x4e2b5d30dfb3,0xac4361fd883,0xc7de761a8b9b3,0x143eb334d7a4e,0xfb85c7a7c5e83,0x7ae4d139b83,0x481118d0e54f,0x561f93cd9383,0x4ae0cb01af83,0x62d8933f8202e,0x25d235ea35,0x26f2b9d420e9,0x715857893086,0x6327917dedc86,0x58e23ffcc86,0xa6476490dbc35,0x513c4aad175,0x51344039583,0x5317a56a4f8ae,0x360db64f500ae,0x35eefdc648832,0x11db067d5d,0x49854e638475,0x72af6f0328535,0x35e6377519cdb,0x4a323205f935,0x4a65eb057883,0x47edfd6214db,0x5317a56a4f886,0x2560faa6135,0x289c8a9e083,0x5317a56a4f8db,0x11db067cdb,0x35eefdc64302e,0x35e6377519e00,0x3698d1f59d7886,0x4c82810bef890,0x487a6274c323,0x4c63c882e42ca,0x72ac2470f9235,0x4c5b0231b9486,0x3805f0b8df5,0x2368bccddf,0x2551f86ed86,0x2be2951aab90,0x7290bac38cec7,0x487a653482a0,0x2368be2561,0xc7e62390516c7,0x143eb33838f5e,0x487a63aede84,0x143eb334d9d1a,0x2368b222fb,0x487a6276d2df,0x143ec348ac16e,0xaf29b16fae1e9,0x34f67322f3,0x481118d1cc9b,0x4ae097917e13,0x62d1fea52eeee,0x34f673deee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6_9 : LevelNA s12_T 6 s12_d_6_9 := levelStepA_fast (nl := 2596) (nx := s12_x_5) (decHints s12_P 276 [0x590a48ebc5b592fac0a4fdbc7ebc1fac,0xfac6bfdbc4fac50d3aedbc3fac09ab09,0xc0950dca649cfacca69b50dbfac39885,0x790a43940bc0a420bca20cffac098dfa,0x1bc798ed0c49c9f0bc8ed0c85b50bc79,0xe0c0b395941bc0e0ccc0c811bc9ebc0,0xc1bc0a481bcaebc71bc2a79851bc3979,0x95942bc81e0c0b2bd1bc1b79790a439,0xc0a459bebc36bc0a41ebc26bc7981e0c,0x793e0c0b395946bc3e0ccc0c7950d6eb,0xc095986bc84e0c866bcbebc56bc1ebc,0x27bc50d0bf6bc4b59a6bc5996bc7984e,0xc86e0c4977bc86e0c3ebc50d47bc50d8,0x50d9ebc88e0c1b2a87bc88e0cbb2aceb,0xae0ca20c82aa7bcae0ca20c8cebc97bc,0xebc868bccdbc58bc794b88c7bc799ebc,0xfbc0a459febca8bc0a498bc50d1ebce,0xcaebc8be0c4959c8bc8be0c0fbc2a50d,0x1ebcaebc8de0c9b59d8bc8de0c50dcdb,0xbc79fe0c883919bcfe0ccc0c88e8bcbb,0x91f0c79d9bc0f0ccc0c7985b39bc7929,0xbbc82f0c70dcabc791b4abc79790f0c3,0x970d8cbc53d1b0cbc9ebc82f0c0949b,0xaebc84f0ccb499cbc84f0c]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (((s12_d_6_0 ++ s12_d_6_1) ++ (s12_d_6_2 ++ (s12_d_6_3 ++ s12_d_6_4))) ++ ((s12_d_6_5 ++ s12_d_6_6) ++ (s12_d_6_7 ++ (s12_d_6_8 ++ s12_d_6_9))))
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s12_l_6_0 s12_l_6_1) (LevelNA_append s12_l_6_2 (LevelNA_append s12_l_6_3 s12_l_6_4))) (LevelNA_append (LevelNA_append s12_l_6_5 s12_l_6_6) (LevelNA_append s12_l_6_7 (LevelNA_append s12_l_6_8 s12_l_6_9))))
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_6 : 2237 = s12_d_6.length := by decide +kernel
def s12_d_7_0 : List (List Nat) := decSt W_tab 524 [0x47edc9dcf66a,0x23240ca306,0x4b152f7477ab,0x24ae80b5f8,0x47edc9dcf63c,0x23240ca2d8,0xe98da1ea782ab,0x47ee170753eb,0x23243257bb,0x23243255af,0x47edc9dd1eff,0x48d1eaf406ab,0x47edc9dd066f,0x33a86af29f6ab,0x47edca0f2e7b,0x49069416f9ab,0x47edca029ccb,0x232436884b,0x47de549c622ab,0x47ee30c1882b,0x286e05944faab,0x47edc9dcf62b,0x23240ca2c7,0x47edc9dcf60a,0x23240cb0fa,0x47edc9dcf609,0x232410e189,0x47edc9dcf60b,0x233537af0b,0x47edc9dcf60e,0x11a7815e0e,0x47ee170753ff,0x48d1eb19b9a8,0x23938089a3,0x47ee170753f3,0x33a86af4fa9a8,0x47ee17076c74,0x4906943caca8,0x47ee17076650,0x47de549ebd5a8,0x47ee1817a668,0x23251cf528,0x4d7b8f873da8,0x25daa7c238,0x47ee17bb7a08,0x2324c0c8c8,0x14e9b323da11a8,0x47ee30e73b28,0x286e0596aada8,0x47ee170753e6,0x23243255aa,0x47ee170753e5,0x23243257b5,0x47ee17075406,0x23240ca2c6,0x47ee170753e7,0x2382620ce7,0x47ee170753ea,0x11f4abbbea,0x47f09a366e3f,0x23256c8fd8,0x23240ca323,0x48d1eaf406bf,0x239388da7f,0x2393807753,0x47edc9dd0683,0x49069416f9bf,0x47edca029cdf,0x13c0805197f,0x23240ca32f,0x47edc9dd1efa,0x23240cd9ea,0x47edc9dd1ef9,0x2324110a79,0x233537d7fb,0x11a78186fe,0x48d1eaf406b3,0x33a871e9dcb38,0x48d1eaf41f34,0x239388f2f4,0x48d1eaf44200,0x23240cde00,0x48d1eaf41910,0x47de5b939f738,0x48d1eb264b58,0x2393bb1f18,0x48d43aa65538,0x2573bef138,0x48d1eaf406a6,0x239380773a,0x48d1eaf406a5,0x2393807945,0x239388da67,0x23240ca2d4,0x48d1eaf406aa,0xf5c8986eaa,0x47edc9dd069c,0x47ef7f362f73,0x2324e24d48,0x47edc9dd06e7,0x4d23cad1f5b3,0x25afc6c078,0x193c40147b3,0x47edca0f2e83,0x49069416f9b3,0x47edca029cd3,0x47ee30c18833,0x47edc9dd06af,0x23240ca2eb,0x47edc9dd066a,0x23240cc15a,0x47edc9dd0669,0x232410f1e9,0x47edc9dd066b,0x233537bf6b,0x11a7816e6e,0x33a873857ff78,0x193c4015a10,0x23240cee60,0x112b5200,0x193c4338c58,0x23261856e8,0x33a86af29f6a6,0x193cc8c4b3a,0x33a86af29f6a5,0x193cc8c4d45,0x193cc94ae67,0x47eee4d90e74,0x232496e328,0x232496e334,0x112b47c3,0x23240d1544,0x490694171234,0x23ad432734,0x23ad3ac614,0x47edca02b554,0x13c080531f4,0x47edca0f2e76,0x23240cbb36,0x23240ca2f0,0x47edca0f2e75,0x23244319f5,0x233569e777,0x11a7b3967a,0x49069416f9e0,0x23240ca2e0,0x490694170c10,0x47de5d2f42b78,0x490694493e58,0x4908db35e178,0x256b2b8a78,0x49069416f9a6,0x23ad3aab7a,0x49069416f9a5,0x23ad3aad85,0x23ad430ea7,0x23240ca2e8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_0 : LevelNA s12_T 7 s12_d_7_0 := levelStepA_fast (nl := 2237) (nx := s12_x_6) (decHints s12_P 4602 [0x350008882d3338b9d373d313876d31a3,0x6d311008822d300100110013d1d00a2d,0x8824f1a8874d7f0c8d9d46d33888ab87,0x234f2894d229f0c2232d288ed8f0c888,0xd1e28881ad820ad22c6d28bed22af0c2,0x8caf33393d3ded3d6d1a36ed374f38ce,0xfd31a61a688e6d1a3a4d3a3d32fed038,0xd1a33884fd6d1a383d127d68888c2d30,0xd1a1a8881fd1a847d1ae3d1a8d3d1ac3,0x888422c1a888888888857d5aa3d8eda2,0x3cad38888888887d38a4f384f3c9d388,0x5d4daf48afd37dfbbbcb73d888888dad,0xc330038888faf4eaf4888fad415f481,0xbd34bf3fb57d31a382bf331332d2309f,0x4b4bf33fd05d1a4d2d1d038825d33382,0xd3553bf0c3388888a7d1a8845f67d64d,0xfd33375f1a336ad35bf3865f33553394,0x5d1a7bd1a3fb42d87d5e6d1a3aed188e,0x4d0031a1a88895f1a88bd1ae3d1ad4d5,0xafdf4d889bf31b4d34f2d9d0af0c8bf6,0x34d2d1f6d20888888888a5f1a03d4bd8,0x155d4dbf0c638888860f1a87b8a5f67d,0x10ff5fab7bddaf7ad8890f355c3d6bed,0xdebb9d55e3d16f93d888888bbd1aab6b,0xbd55d1aab4b2bd888292c93d5d3d1a93,0x4f3d51a44f101f1a8888888818d1a88c,0xc0031a1a8885a2c1a8dbf1a06f1a315d,0xbcfdebf3eb97d5547d6c6d284d0889a2,0xa81054d88888fa2c1a9b9bf0fda2c8bf,0xbd20f1ac6f1a3bbeb7fd551ab6f1a351,0x1a1a888e6f1aea2c1a31f1ad6f18d1ab,0x336f0bd31fd324f3381f38861f351f33,0x3807f230b1fb0d8fbfcf0c5c2c388f6f,0x8b8b8bebab6bbb95f3a7d3fbfb422c35,0x7f395d3861f3df0c3388888838d346d3,0x8848d385dd7d3b7d3fb04d35b31ad332,0x2d3ebbb22d3337f31b52d38852ddf0c3,0x88fb38d346d38b8b7bfbab6be7d19dbc,0xd64fb2d1a8886cd51f34c0d6cdc0d888,0xd888beb1cddbdbb5b40feaf4e2d2907,0x9cbab5bfbab5b82d88881b88cd889cdc,0x5d7b5b9bf6f46d33d8b96f7b6b7b25d2,0xd22f9d0092d1a8884cf3078d0232888e,0x5debc1f7b21f56f5bc5f7b8bebe4f1b3,0xb9fd9ad1bbbbeed88888ccd097f287be,0xb5b8b4bab91f46d16d5b66fc0f7b6bfe,0xd1c8d1a8b7f1a1a703c38a7f65358fba,0x1a01f1a75d1a7bfebf4f551a27d66bce,0x2f1ad03c1a882f51aeb68deb17f1afbd,0xbd5f8b6bebead77debb6d1e1dd7f1a89,0x5aa2f4a2d8b4bbb4b9b3bbba1f46d1a6,0xd3fd05d888888f8d1e8d208fcdfb57d3,0x2f224ef0c809d27cf038f4888887b8fc,0x87ddf988823ff98888888f2f5a8e2f1d,0x8ddf998ff9888acff9ef0c88933c8088,0xc2f6ad3dcfa2f4a3d88ccff9addf9888,0xf18ffb42d87d88888c43c5663f15aecf,0xc5a0ed5753c5a893f8483f5a859d5aec,0x4df09da2d5a5a8881df5a8953c554ff0,0x8b3f240e8f45a1ed8fb1dd8afdf4d19d,0x44e8f44c63c4b63cf94d2d8888885df1,0x9f446df4f63c4e63c224001c442d63c0,0xa4373ccb59d7dddaf7ad0eda3d273c43,0x3c78f15d4f3d888888573c5546473c15,0xc554101c445e73c5a4415a444d73c4c7,0x383c09d56d05fb4f45a9df448df48f73,0x3c188583c45aadf44301c8733c38f19d,0x7cf00ef0c0ef0c000401c4fd88888888,0x888bdf100500011d63c00001c000110,0xc44593c4493c4bb8583c44f945fd111e,0x2224473c2b3f28b63f22467d793c4693,0xd501c15f6fd889f1e2cdf48d3f82893c,0x3c5a4ab783ce93cadf44601cfddacf0e,0xfe8dff0c7a3c56701ccb8ad8888888f9,0xe73c5a69b363c101c8a3c56753c5a6d2,0xc4f2b3c688fa3c68888edf5a629a3c06,0x5a6b3c445b3c483b3cf93c5a448488f4,0xb3c45b953c839de2f887b3ca2feb97d4,0x3f5ac9f553b3c6208cb3c4003bf73c8a,0x46c3cfb5df5a5c3cf9f8deb7fd88888f,0xc9f5548c3c5a7c3c5edf5a99f810883c,0xddc3cb0dec3c43dc3c5a5a8889c3c5a,0xf8bbdfcb73ff2fb2ffb04d35a88fc3cb,0x8f88881b7d3cb0de9f8888888d9f19a9,0xd43d8bf3f197b9b5b3b3b5b6b9b4b9bf,0x49e3c4cf0c4487e3c448888888fd3c56,0xd3c4da3c479f47df409f8ddeaf4e2d5a,0xf3c4fe3c4ce3ccf0c488ce3c48ae3c4f,0xc2b4ab5bcdf46ba83ccbaba8f03fe7f0,0xc4487e3c488881f3c4cbd9f56d48b0c3,0x41e3c4ddf4c83c49d48fd5a46f3c4ec3,0x8df3c42cf3c04df0cbf3c4c0d8887f3c,0x3c4973c49bcb9b9dd8cff7f4ebfb94f5,0x88304cf9888cb1f3c4db3d3c56d48b1c,0xddf958f08febe4f5a804c0402704c248,0xb3e3c7b3c3c1fdf22693c0059f6b29fa,0x8feb9fd9ad8114c0014c28888888bbbd,0x4beb4d3c56d26d13bab5a3c6ba73ccbb,0xc5a0af4655a545a514c5a8314c7b2b7b,0xa2b3c68b89f15a49f5a8b43febf4f714,0x14c5a814c5a314cbbdb5e3c5a4c3c555,0x53f68f0ddebead77dc14c5a8a14c55a9,0x8b3bfb5d3c56d5a4b793c1e83c6ba63c,0x4c011100100d14c56d3311e09b5b8b1b,0x188224c056d49f0c124c482bf1088e1,0x4a24c48824c10548624c240084524c40,0x34c00a2f38e24c1e0d24c1c24c0b24c,0xbf10224c0160088134c3001001600113,0x4cd1d01208534c081202434c2011d8d4,0xc012934c1834c2734c13fcd31034c0d1,0x1221e0324c00f34c1e34c288b34c3a34,0x533424c35530301122008044c0022001,0x81040112af333113133344c230244c35,0x6524c18744c10601208544c081200230,0x4c1e1b44c2a44c011834c2bd944c3551,0x44c118111f8d3bd1101101188d44c1c4,0x35013e0454c02001811888054c10811c,0x110088554c3001001100130a34c006cf,0x4c3b2f35b3824c33954c20033854c223,0x54c73d54c2801c388a54c3054c734b53,0xb544c8197134c39be14c22d33f54c23e,0xc004364c7264c789b554c303154c7776,0xa24c4f14c8b2d8b1864c20764c388464,0x2b254c997b644c892bc34ce7f25d296b,0x99334c89998074c898888b64c8987b8b,0x754cdb0901c354c889991b2b5b634c29,0x8f35d1000c24cce0374c99274c895b1b,0xdf2dd24c9e151117b5b5bb54c1e01e10,0x474ca4d117b5b5bc54c1101e1f34c10d,0xc56874c63f8674c1574c13c2f2034c03,0x18084c93ff74c11574c1118f88888974,0x784c5684c1584c2484c10384c111284c,0x4dd29d006d011a84c18884c582a01c1,0x84cd1d0120c84c0b84c812028bf08100,0x4cb3f2094c1f84c01674c13f1dd4bd8d,0xd994c1894c288594c08394c12294c119,0x1c0094c2734c0bfb2dd29da94c06d46,0xa4c2288f94c288c94c1e2094c1b94c2b,0xb0b28f64def0c4a4cef0c3a4c46d64d2,0x228bf5885a4c2208bf6b774c2434c0bf,0x85b4ca4d882b4c288888ca4c28888a4c,0xbb94c62f84c08b4c084c1834c7dd45f8,0x4c1ab4c473cbbc94c8a4c194c229b4c9,0x4c112c4c1178f88888cb4c554b6a0dbb,0xc56c4c15c4c24c4c103c4c111ab4c4aa,0x784c039d11bc4c189c4c5828c4c17c4,0xd12008dc4c582622012ba4c20cc4c010,0xcf84c0384c1874cfc4c034c0bcfe2fcf,0x4c08882d4c822cb3c4c1bb4c2d94c0d4,0x584c784cc01c2934c98f8d4c17d4c26d,0x21d4c2d01c1d4c05c4c2e94c9d4c7bbb,0xced4c568148f55fdd4c2cd4c28ad4c1e,0x622566c4c168fd4c6a4c681684c16a01,0x1c2230887e4c66e4c65e4c28881e4c22,0x4c9bcba74c4b534c3f2fb7d1ae4c00e0,0xc3f4c9b08888888be4c19db2d4cd3fca,0xe3fa9cbf94ca97bb84c84f4c0e01c2f4,0x86f4c2f01c19a96bad4ca94b2bbbcb4c,0x88105c422005c08888889f4ca98f4ca9,0xbc84c694c2bc34c88dd03fc7d1405c22,0xc29db8babeb4ccdf6b4eb1a4c0b4cb99,0xb634c88f05cb988c05cb9888888db6f4,0x2011c29b97bbd4cb95bec4ccbb74c2b5,0xd02e2022002288315cb9215cb9abbe4c,0x225e4c81fb4c222b4c81c74cadd58f5b,0x3e2715c222022615c122bbbbabce4c20,0xc4c2894c2bbd74c22e34c2ccf9cf45d8,0x15c18815c22bbbbabde4c2227d4c29b0,0xf3b4c11e74c1143f2265182810b15c1a,0x5caf4c5517e4c6dd4c18d4c1111c4c89,0xdf15c8b51e15c11d15c1c15c1815c141,0xd4a4b4c2a4c4a994c11f34c153f68fdf,0xc3025c3915c4a615c1cbabbbee4c812e,0xc5382b8125c368425c33363325c38125,0x5f88888b25c56a25c16925c5a825c501,0xc4235c5a101c474c244c56d45135c486,0x35c5a735c54701c8a3c240635c488335,0x625c38f35c33e35c5a88b35c4a35c488,0x3145c132b325c61245c3336633145c13,0xf88888645c566a25c8445c1345cc01c5,0x2d45c22c45c81111c22822344c2dcf5b,0x5c11e2888055c82211c22f45c81e45c2,0xe5555c1574c3ecf3345c13825ce6d345,0xc55c1b55c00355a55c188755c3655c32,0x1674ce55c1d55c3c45c2445c0235cb4d,0x35c4925cf6d11265c18065c11f55c561,0x55c1555c63f8565c322a25c8365c3203,0x8435c66701c66bf0c6388888765c561f,0x75c6555f65c65575fe65c6d65c3e45c6,0x5c3f45c260211c66003735c658175c60,0x535168675c6555575c655874c475c637,0x8a75c363645c3b25c3975c63313875c5,0xc43c36af085c62308e75c38c75c55b36,0x85c3531961965b065c19655c5b3974c3,0x835c35975c63313785c553685c688881,0x55b388885c3755c5b3a74c373f3055c3,0x134c3bbc25cc2d3538d85c3c85c3b85c,0x888cb185c35319675c196b5beb8b745c,0xd425c56995c1895c3888495c34395c19,0x29855cbddefd255c234ca35c4d25c807,0x5c2988888888889bbb285c296b5b265c,0x9775c29955c29b74c2af9b845c334c24,0x102327a5c2985a5c6b3b7ba75c5411c2,0x1c74c122945c001c35cb3d5618a5c130,0xc1aa5c0129a5c15a5cbb485c11a65c11,0xc1a55c1b8f6bfcbf25cc4d525c111ba5,0x5da5c55ca5c1ab6b7b2b8bb75c511275,0x8f7bf7bb45c16cb035c27d61e5da5c55,0xbca5c1ab6b7b2b685c655c65c1e74c1c,0x5c12b5c20841b5c18fa5c111555c93f0,0xd9b5c118b5c186b5c5825b5c14b5c53b,0x4e5fa5c1bb5c11084c159d87bdab5ce6,0x4dff0c3c5c46dd4d552c5c188888cb5c,0xe580b5c111e824c5c0155184c18d8f8d,0x155284c1cc5ce3d55bc5c1888885c5c3,0xc2e1953c8bd552d5c1888ec5c1e5dc5c,0xc000a53c85f551e18883d5c5e52e1384,0xe08888d5c6e5007d5c00055484c00a01,0x1dfd7d6af196af55319ed5c18cd5c551,0x3b3d5c19ec5c197bcb5c755c5b3884c7,0xc8196af2e193e5c781e5c19198fd5c19,0x94d5c0e19fc5c196c5c1919db5c196b5,0x187e5c1e196e5c784e5c50e199d5c191,0x9855c2df9bd5529ae5c2b45529299e5c,0x292b4ac5c299c5c291c5c297b7b5c6b2,0xe29ee5c998ce5c29295b4e5c293b5d5c,0xc2929955c29984c6b29290f5c29fe5c1,0x1e291f5c994bfd5c50e29bd5c29296d5,0xc1bc5c112c5c11a55c13dfd62c0185e1,0x4c04dfffd0001e14b3b4b0e5c51112d5,0x1c0d84c002f5c301c8bf1011e84c0d8,0x6d0019d09d0b9bf1084f5c03f5c111b,0x186f5c056d09daf0c3a4c118d55c29d,0x6c1006c088888af5c105188f5c206d0,0x10011e84c00110306c04df206c10001,0x6c29d018806c019d4a4c1100888406c0,0x6c0116c000016c1f06c0888b06c101a0,0x8316c100011600116f84c001ed03d21,0x716c20e8f00f806c06f5c016008516c0,0x4a5ffb2f5c0120916c0816c812011102,0x8d16c12c16c4b16c101f55cb3f2a16c,0xc221e011222e0226c1126c2026c4f16c,0xc10f526cb4d906c17f5c111221e08326,0xc2e1b16c726c2626c055165510601194,0x11100181115df20f1110118a26c18826,0xc300036c18118e26c108c26c1811826c,0x7d6b3f5caf5c22d731636c2008888136,0x4bd16c19316c7165c7bb84c394c7f8fe,0x7416c7788246c7888888b36c78889b7b,0x788546c70511cd26c7773b4b4b816c19,0x63c30f5011e021e08a46c00946c7846c,0x85bcb736c00100110f16c0011594c006,0xb6bcf5cb2d1056c200422ea8e46c1100,0xe26c999b5b916c429516c694c09f40f5,0x99756c2556c656c7b2ea88883b4b646c,0xc8999265c9bc84c895b6b7b4f5c96d89,0x89d46c89db836c010df26c85b2999616,0x1129fc5ff06c0006cde0956c99856c,0x1106c7e152e15b156c00db936c001110,0x1dba36c011226c1994c11a63cd5f016c,0x16c565c1e241365c2047f0c115b256c1,0x3001c124c46d3e56c2288b56c2a56c2a,0xcea5c665c32238b63c35f56c465c3220,0x6d88766c288466c3366c3288066c2716,0xa0d841b16c20fa5c473c066c50fa66cf,0xc40184844176c4166c488888b66c5546,0x76c048484476c5823ed445376c842276,0x365c12008676c5826201004012266c25,0x8976c2e20447af2c16c2b5c2a56c876c,0xc168d76c465c681f63cabfc76c2b76c2,0x8086c2262256376c163edf76c56813b5,0x6c22388886c2048686c6586c6486c288,0x5ce3fa9d3f6bc56c3a9544c6dfe5f1b8,0x6ca9888888c86c19086c4bd16c6b5c86,0x76ca90b7bb66c4b4b816c88596ca9839,0x488b96ca9a96ca98896c2811c19a96b9,0x66c5b916c44566c470f840042240e96c,0x42a6cab041a6c40a6c45b896c4286c4d,0xb5c965ccdf47bd56cb9644c3a6c408af,0xc44a6cb9bbc86c242b47ba76cb9776c7,0xa65c22766c239f80f01e2002202885a6,0x8a6c1223b3bbbd86c2022486c81e66c1,0x26c28b5cb65c22465d83e20229a6c222,0x8aa6c225a6c4bbe86c1e24f66c221]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_1 : List (List Nat) := decSt W_tab 524 [0x49069416f9aa,0x12a71bb61aa,0x47edca029cf8,0x47ee8f1704d0,0x23246cfd88,0x47edca030f64,0x4b7e81ba7010,0x24e1f51e78,0x231bf6a3310,0x47ee30c19a90,0x13bff71c510,0x47edca029cc6,0x23240cb512,0x47edca029ce3,0x23240ca2c3,0x47edca029cc5,0x2324368845,0x47edca029cc7,0x23355d55c7,0x11a7a704ca,0x23240ca321,0x231bf9c6558,0x2325bc2a88,0x47de549c622a6,0x231c7f5243a,0x47de549c622a5,0x231c7f52645,0x231c7fd8767,0x4c5126786e58,0x2548ddef78,0x4c0aef9f2a58,0x2526905478,0x13bffa3f758,0x47ee30c18826,0x23243ee75a,0x47ee30c18825,0x23243ee965,0x23240ca2fe,0x239c1c4127,0x120e65f02a,0x23240ca31b,0x23240d4664,0x286e05944faa6,0x13c07fcb63a,0x286e05944faa5,0x13c07fcb845,0x13c08051967,0x47edc9dcebe5,0x23240ca2bd,0x47ee6cc95766,0x23245c3b48,0x47edc9dcebf5,0x23240ca2cd,0x4acef89b33a6,0x248c331af8,0x47edc9dcebe3,0x23240ca2bb,0xf04a45230e6a6,0x47edc9dcebcd,0x232410d74d,0x47edc9dcebcf,0x233537a4cf,0x47edc9dcebd2,0x11a78153d2,0x23240ca6d5,0x23245c3b4a,0x23240ca6e5,0x248c331afa,0x23240ca6d3,0x7564c5edf3a,0x23240ca6bd,0x112b0a5d,0x23240ca6bf,0x11336b7f,0x23240ca6c2,0x8a004c2,0x47edc9dce9d1,0x23240ca2b5,0x47edca49d655,0x23240cd7dc,0x47edc9dce9ee,0x23240ca2d2,0x4981741330a5,0x23e9427ab8,0x47edc9dce9d0,0x23240ca2b4,0x72890902c46a5,0x47edc9dce9c3,0x233537a2c3,0x47edc9dce9c6,0x11a78151c6,0x232410d551,0x23247dc1d5,0x232410d56e,0x23e9427cc5,0x232410d550,0x37f4c7d2945,0x232410d543,0x11379a03,0x232410d546,0x8a43346,0x23240ca2e2,0x23240d4870,0x23240ca2d7,0x23258182a8,0x23240ca2e7,0x11a78155de,0x233537a716,0x23368afe47,0x233537a70b,0x26307228e7,0x233537a71b,0x61a55959067,0x233537a6de,0x19cb04de,0x23240d112c,0x2324b867a8,0x25b85a2738,0x11a8638e1a,0x13071893ea,0x559362caeaa,0x933abb107db975,0x47efb2c3c375,0x9579778e982e75,0x95799a9067f234,0x957e20c3a6d0b4,0x4906a556f300,0x490714d32a75,0x481154dabcb8,0x263045689b07a,0x9a8714fad8a234,0x4b7e9317acb4,0x286f24e1a9e34,0x933ab997281093,0x933b6920473a75,0x52c135a442edc75,0x286e0da012b75,0x23240cadcf,0x933ab95b1ca405,0x47edfd62ae05,0x933ab997281084,0x938379afb9bf83,0x49f82e85fc2f86,0x9674fa06d8c275,0x48f54b10d3ae,0x933b9d8d5e2790,0x48f54b10d383,0x250739e30786,0x9579771f1bf6d3,0x95797774ddfa35,0x95799a904a9c37,0x933ab97d6ddc78,0x4e26420ef894c3a,0x490a188c28a4,0x4827d607d5fe4,0x9579778604c7b5,0x957e20b262ad35,0x9579771f1bf747,0x4ebef3a0e84d6ba,0x9bab0ba6289be4,0x9cc5d29c6966b5,0x4c975d389935,0x4c976e5f66b7,0x47edc9f1e347,0x9af3c48ee46ba,0x95799a6df8ca83,0x4e26420cd377a86,0x4907596e6075,0xea708ffe4f3d535,0x4906d8c72483,0x47edfd6214c4,0x957977528c2886,0x262e0ff110886,0x263041a7dae9e,0x933ab95b1c93aa,0x242307a173aa,0x4e266f04bfa41ba,0x20d7ad5b72c2ba,0x4b7e93d00574,0x286f24ed2f6f4,0x933b6a999ce375,0x938d9c06dd44b04,0x9a86f1898ca6d3,0x9a86f1df4eaa35,0x9a8714fabb4c37,0x933ab97d6ddd41,0xf39fab2ce318c3a,0x4b7ef9ca0664]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_1 : LevelNA s12_T 7 s12_d_7_1 := levelStepA_fast (nl := 2237) (nx := s12_x_6) (decHints s12_P 4563 [0x76c111c65c89f866c2265182041ca6c1,0xda6c1aa6c18bc96c551686c6c76c1110,0xa9be56cab1273cf7dfa6c8b5111ea6c1,0xa6c4a8a6c15b1bcbf86c811226c12ed4,0xc65b6c683b6c69b5c93d2b6c680b6c6b,0xb4ccb682c292c2b6c61b6c687b6c66b6,0x9b4c15acb6c601c5bb6c589b6cab5c66,0xc0edcb782ccb90f888888db6c55ab5c6,0x56d0ed5cc5c53c5c5a8d65c0b5b4c944,0x701c7a3c25c6c04c6c5aff0ca66c526c,0x60d6c6fc6c5a88888887c6c5a6c6c55a,0x83d6c61612d6c1618b4ccbd9b6c61d6c,0xb5c9b4c6d6ca44ce0f5b3b6c615d6c66,0x8d6c554b64b617d6c7af5626c2d6c16b,0xc81f65c22ed6c22b44c2373cf5f88888,0x8880e6c824ed22fd6c81a11c22822726,0x7d6c11555ab4c8406f6b4b6c4e6c11e2,0xf0f6c6c655ae6c19e6c48885e6c55541,0xc6ce6c6fd6c2604ed660065bb4cbe6c6,0x73cdbbbd6b5b6c516fe6c6ee6c2e5de6,0x555a0d826c1a0d03d6c1555a0dc44c15,0x889f6c38f6c67f6c556f6c1888880f6c,0xbeb6c7c6cc2d6b6c35107c68ff6c1888,0xc19cb5c075ccb4cd44c673cfba0f85d8,0x888888888207c0f6c193b0e6c316cdb5,0xc19b66c926c7b8d6c416c4d6c1988888,0xc1988888117c5c11c1f6c19ee6c196e6,0xd6c6eb5ccbffb6c6917c666155668717,0xc52929e17c68c17c687b117c2f6c6cb9,0xb4ce44c773cf92cb0f11d027c6260f17,0x3f6c296298e6c296c66ca26cfb5c296d,0x64827c15521d88527c6888dbeb207c56,0x6c2e6c516c0c5c7df08d9c6c07d5917c,0x21d2988886bcb317c9b9e6c2b4d66cb2,0xeb4cf44c8b0c6c17d7b6c529888e27c5,0x5f6c29ab7bad6c616c5d6c1c5c29175c,0xc01026818437c298eb6b4bfb307c580d,0x6c0011fb4c156fdc6cb3d5737c611637,0x7c1837c1dbcb517c6f6c2e1e66c122bd,0xc0fab2c6cc4d8b6c1b37c11a37c01293,0x617c407c511ae6c12c5c1275ca73c66f,0x554af5554af55d37c55c37c18b3b7b3b,0x6c161c4c149f01f75dab3c6c27d6f37c,0x37c18b3b527c6717c507c55076c15bdd,0xc138c73c31e82047c03101c135c46d3c,0x5547c188247c3147c32e5176c15552c4,0x1888647c5552e15553c4c1e1f73cdbf5,0x3ed000554c4c00a47c000083c76f551e,0x9057c84f47c551e0888b47c6e5276c00,0xb319199c4c78df11f553257c19157c51,0x19198357c193b647c195e6c0e19247c5,0xe6c19476c81919857c0e19757c78557c,0xb57c78957c50e19c47c1919747c19196,0x4347c4dbd11d445544d57c4c57c41e19,0x4f57c44293b957c43b847c9e6c2b44ab,0x2b4447c0e29ac4c6b2911d40e2b4067c,0x9167c995b357c542b4e47c2929947c29,0xae6c111547c1119dfebd0185e12b4292,0x7c016fc4c1e08b3c1e11b1b5b457c511,0xc008467c551610d01cfc4c051cb3c826,0x7c576c018375c784c000b7b3cebf1667,0xc51211ced4c102784c501be6cb9f8876,0xc0d4c267c0ab3c177c188e67c0888a67,0x577c008377c55161005161e01cb3c277,0x4001575cb9f48677ccc4c0bb3c4da2c1,0xa77c48877c544edf76c10245048ce6c,0x53e055821e0c9fea2cd77c1c77c4b77c,0x20088587c30088287c551e0888e77c55,0x5b467ca67c134c73f3f86f5987c6887c,0x77c316c4d5c193d5c675c4bdc4c2d4c7,0x397c788097c788888a87c19e77c647c8,0x9747c19ee6c676c74b377c416c819888,0x97c19a97c7997c78797c5e11c19f77c1,0xc0c3c96f52a7c61a7c2088e97c00488b,0x4b477c4616c89516c5d5c4d4cc67c234,0xab797c29087c947c29847cfe6c776c89,0x567c334c5b2988ba7c89888a7c898888,0x5d0d29187c296d5c29775c5bec4c896b,0x1b7c00b7c29fa7c89ea7c89cba87c,0x116001166d4c002c3ca6f20051e02b7c,0xc21f500054e016009b8bcbb87c501000,0xbcbc87c50111b77c000111e67c0003c3,0xc3cfbd25582554b7c553b7c5511009b8,0xbcbd87c5511d77c1168d4c11177c1164,0x35c3cc6f31e8220385b7cb6f311169b8,0xb7c55bb7c2888b7c37b7c31e88155822,0x82811e8220158816c3c8d6f8db7cb6fc,0x1b228c7c086c7c555c7c288888fb7c2e,0xa9154c7054c9c3c41f553ac7c199c7c5,0x77c19fb7c0f6cc26c0e198b7c5b31919,0x90d7c0e19fc7c878dc7c19198bc7c19e,0xf77c0e190c7c19191f6c19a9d26c8191,0xb226d7c084d7c1e193d7c781d7c51919,0x99b7c254cac3c28d55297d7c2b455290,0xc293c7c295f6c294f6cb9f26c99e26c2,0x99989d7c29295b1d7c29087c292b44c7,0xb7c0e29b9354c6b2929cd7c1e29bd7cb,0x21e29dd7c995bbc7c541d29187c0e29a,0xf6c122bb7c811cc3c24d222002202202,0xd43de9f28113b3b5bcc7c50225c7c816,0xf81cf388888fd7c3197f6ced7c036c43,0xd8bdc3c8885e7c1e5cb85cfe4cd54ce9,0xc3c861f5ce7c8f6cbe7c2ae7c09e7c56,0xcbf6c786c336ccd5c785c8e4c854c8bd,0x8888ee7cb0db0dc0dde7c6c7c287cf47,0xc3f11c3388d3c3335f7c34f7c8fd7c38,0xc3af7c388f7c3386f7c3cf6c2e5c30f4,0xdd5c36b9e4c352d46d3ec3c452d38bf7,0x53888008c23ff7c08df7c48df6c4436c,0x4c888508ccf0c3408c4df0c37c7c387c,0x4f7c1e7c19487c908c036cf01cf01c2f,0x6c7c85c2f4ce54c73ad3c2cf188a08c3,0x3c95d5000118c000200888d08c787c53,0x11008218ce01ce01c2e011000111e0fc,0x21c333f4c7b33bd3c337b8a08c332e7c,0xa18c38818c38618c38c7c3518c3e5c30,0x7cff6c22b18c222ed5c3202e2ab0d3c3,0x198028c1e28e18c801c3828c18c2e205,0xc08c5f7c3e7c88328c487c228c7f6c0e,0x198d85c34f4cf54cdd3c37f628c5b36b,0x68b28c8f6c651919888728c887c007c,0x19975c6ae4c954c1d3c27ff28c28d28c,0x6af6af5619987c619107c6b86c636c19,0xc3f9f3628c5b33134e7c438c6888038c,0x8c3738c3638c3538c121c33195b335f4,0xb38c3a38c321c31cd221c3d3c4319883,0xabcb408c49b86b6e7c19888d38c5e7c8,0x5cf85c6f4c064c8bbd9f86b48d29038c,0x448c1f3c88148c357c307cc86c836c4e,0x295b7b7b5b3b3be08c8888888548c2cd,0xbc7ca87c4bfd5c6b885cabbe4c5ba54c,0x8c7158c39b0302de4c2888d48c99d71d,0x38c22918c008b508c0f7c19888258cd0,0x195c8f4ca9ce4c264c7b54c3e3c02f12,0x8c0858c287bd48ccc7cc87cd86c936c7,0xbd1f14b8b928c9b8b8b7e7c888888895,0xd1b0c457c407c4b0e5c7b985ceb4d3c8,0x8c195b319421c3650b58168cbb148c99,0xb028c1708c2f7c568c19468c19368c72,0x395c19a85caf4c75e3c5cd5519438c68,0xc668c519168cf48c19d87c19507c0e19,0x7b9b8e7ca68c19968c198768c1919685,0xee4c5bc54cfb5d3c9be1f5ba18c16bab,0xcb36c7bab4bcb248c99d19f86ca36cbb,0x96c046c888888078c19f68c707c88c68,0xcb0db0dd38c778cdc7ce87c557ca07c0,0xc196c146c38f78c3ab88078c88888878,0x7c5b3888588c596c3888188c657c8b07,0x36c7888b88cb38c38988cdf0c3ec7cf8,0x46c77888198c9b378c197097c78f88cb,0x78598c0e01c258c77397c77d07c296c2,0x9346c34b88198cf78c3478c898c7798c,0x98cfc7ca9497c757ce07c596c38a98ca,0xc883a8c158c32a8ca980a8c235b3888c,0x3b498c9b578c8889a8c097c886a8c707,0x8c198597c198f07c696c446c19da8c19,0x373678c3b8c19888fa8c6af6af368cea,0x195b8c1e5b34b8c0e19796c819da8c5b,0x3cab8c5b319199b8c787b8c535b36b8c,0xb9b8eb8878c19888888cb8c38dbb8c2e,0xd7c797c8957c8317c8896c8646c6bdb9,0x97c6bdb9b698c8888888883c8cba71d1,0x4c79f4ca9888dc8cba71d99d71d2d7c8,0x798c7fba78c1973d8c72d8c71d8ca955,0xc7a97c77517ca96ca9846c77db2a8ca9,0xcfbb78c8888884d8c78b3c8c01b0c3d7,0xb4c8c01d1b0c99d1b0cb57c617c5b2b8,0xc78ced8c0e19dd8c0e19185c0e198bb8,0xe19717c19c96c819193b8c193a8c7fb,0xe8c19fd8c19bd8c78b5c8c50e19b97c,0x21c99d19d96c946cab8bfbd78c1e8c19,0xe8c2b4482e8c44721c446b2b8b6c8c56,0x56ccf4c477f467f8e8c47e8c485e8c44,0x8be8c0356dce3c489e8ca38c44b27c43,0x8df4c3ce3c451f3558ee8c495c3de8c2,0xc3df0c34d7cc97c44b627c4e46c7e5c3,0xe3c8cd888cb85e8c48880f8ccf0c4b38,0x56c299f8c305c8f8c33d33d8cdee3c4d,0xc5b6cd8af8cee7cc38cf57cd27c1a6c4,0xcf8c46d5b6cd8e5c895cff4c764c87e3,0x97cc57c727ce96cf46c588ef8c2df8c0,0x4888109cc0dc0db0dde7cd38ceb5d7cd,0xf848709c44f8c4609c2b44821c44509c,0x9c0008909ccb8c44e27c4656c9b4487,0xb8ce38c1e0411e011004d5d551e0200b,0xfe3cde2c82b8709c4cb7e8c11008af4d,0xd556c10d2a6c6b4556c305ce09c005c,0xd88219ceb8c2988f09c6d7c067cf27c1,0x827c202e29e5c995c22519c1e29e3c7c,0x19c1e2eaeafb8cf38c828619c2e2d57c,0xb4c09c46f8c48b19c44921c44a19c488,0x9c0c8c41a7c48037c44756c458dd19c2,0x47f429c28229c0452b48029c495c48e1,0x2a7c62b4917c64056c296405c864c48b,0xdb8e8c729c68529c11d41c8c048c5429,0xa6c6b29829c290f3cacdd19c2b4d09c1,0xa29c2c8c29929c2980d2980d292b4293,0xc489d29c319cb98b29c0c46c02422929,0x3ce5d1529c22219c006bfb0f8c298e29,0x7c4a6cb9f96c856c89156c505c964c2f,0x8339c0239c28039c3c8c8d7c4a7c9923,0x3cab12f12b6be19c6b7b6b9e8c888888,0x148cba8a1be57c8b927cbe5ca95c7bae,0xc41e29d39c299af127c65458b39c4c8c,0xd5529729c65b819c1fb2f8cf39c29e39,0xe29437c29a27c6a6c6b29b95c4f3c68,0x9149c29527c049c529b39c5c8c295a7c,0xb419c14b7b6b7bae8c449c298249c292,0x5b0a6c5b256c705ca64c8bbe3cbb57f3,0xc4888549cb64c4ab039c6c8c248cba9a,0xe64c8059c4f49c4888b49c298949cd95,0xccf0c4408c49d7c6a7cce5c0a5c8805c,0x5ca05cf64c8886b88c49c888259c8548,0xad7c7a7c2988d59cf05c88a59cde5c1a,0xcb64c4888169cfe7c069c8748cc0dc0d,0x88969c659c4869c29769c998a7c48569,0xc8c948c04e29c4889992a5cb05c89ab4,0x74c81b88969c6bf49cd69c99c69c899,0xcb9ba7cee5c3a5cf05cb98079cc05cb9,0x9679cb9ac8ca48c2ea29b9888279cbd7,0x888b79c8a7c48979cd95c48779cd29cb,0x4a5c015c174c29f79c29e69c46b059c4,0x98089cbc8cb48c11d4e39c4298ca7c29,0x9115c6b29f79c29f69c996b159c289c2,0x9cc8cc48c521d2929489c3e29389c1e2,0x89c89689cb9d46c895a6c2b1e29589c9,0x98b679cb9c69c89db259c2989889c997,0xadd7c99fa7c89995a5c215cb9274c899,0x189cdb359c888888989c99dc8cd48c08,0x8099cec8ce48c01d8aba8a1f5c6a5c2b,0x99db459c399c0e29299c0e29227c0e29,0x7c0e297a5c29415c6b2929289c29779c,0xc29499c29099c99fc8cf48c54b29290b,0xaba9a515c374c9b7bdb559c699c29599,0x4c3584e2799c2226b989c0d8c058c59,0x689cb29c158c31e201537c2013220083,0x5013e0999c0111e0504c4cf899c120,0xc2281100789cc29c00258cd08c000110,0x1637c220018a5c220604c42f584e2a99,0x452fb99c120d29c319c1d8c358c1e20,0x8c458c0050d99c12e0411e0111e0c99c,0x20804cbcd82812281228111e0e29c42d,0x89cf29c3d8c558c8222001737c620162,0x11904c62f11b99c111899c8e15116208,0x22989c039c4d8c658c018a6c111615c1,0x4cccd1a9c02020a9c00f99c11e2e99c2,0xc1c89c339c8958c20281837c1aa5c8a0,0x4a9c011c04c88d01003a9c00a9c002a9,0x9c22811d89c439c008b58c0011001000,0xc98d8a9c027a9c003a9c026a9c11e25a,0xc18539c7d8cd58c20281a37c1ba5cd04,0x1001e100aa9c0e04cdcd007a9c1e09a9,0x1228122811008739c8d8ce58c1e0ba9c,0xcf58c20281b37c111114cecd10008108,0xcf5d10008a9c001a9c011e89c939c9d8,0xd8c068c5000da9c011100ca9c0111214,0x1fa9c111ea9c11101810011f89ca39ca,0xd8c168c5111c37c111ca5c1314ca8d5e,0xf19a9c12a9c1b9c10b9c111099cb39cb,0x703c199cc39ccd8c268c5101d1414c72,0xc04b9c10af682b9c55da5c5a15c1514c,0x728c53b7c55d37c5ca6c15da5c8265b9,0x6b9c48b7f55ea9c1299cd39c6af6368c,0x249b9c08b9c1554af54155b15c10af48,0xa9c111d4e39c4dd8c468c54b7c554af8,0x255f37c8281222582811e2714cc8d55f,0xcd03c8e81e2399cf39ced8c568c82558,0xf15c6db9c1cb9c11af68ab9cc15c1814,0xe50b9c1599c149c438c68768c55da6c1,0xc9c1ea6c1d15c11af68eb9c914c892f5,0x1729c68249c0e8c968c55fa6c61c9c10,0xc61e1f15c611e15c11c14cd7f5e51b9c,0x6c3af0d1611699c449c1e8ca68c55fa6,0xba79479616c8b21c2c9c79f0d790a451,0x916c49390e798b21c39797990d790b79,0xce9083c9c0b490e0b49c16c09b16c0a4,0x26c0a4391b493b0985c9ce902b09f16,0x90b4988c9c497c9c595c9c0a439590a4,0x8e21c09ac9c596c9c6a286a2126c6a20,0x20909626c1b7c9c098e21c2b0909226c,0xc0949bc9c096a2392b096a6a22726c6a,0x1c0e0939131c0909031c0909826c8031,0xccc9cc9ca6a26c0b49db098cc9c09803,0xce26c3b09490bbc9cc91b7991d80db26,0x331c393e79f26c8331c594b1b2a59dc9,0xe9391be9e9003939000b46ce9000e798,0x939398ec9ce9e90009392b0909391be9,0x31c0e795c9cc46c2ab821efec9c2b090,0x531c1b1b59790ac821ef631c794fc9c5,0x4056c490d9c79798531c10d3979d46c8,0x20d9a256c0970dfa8a156c491b494b0a,0x9c1b59ba10d591d9cf1dea556c797c9c,0x83d9c79790a439590a4656c0a41b592d,0x31c1f0c1b2a1b591b1b492c9c0a4756c,0xc3910d7979fa79fa798a798a79856ca,0x956c8b31c0e7904f79791b7979a31c1f,0x79798b31c0910d20d7920d799a799a79,0x6c59f66c3b0909e66c59d66cc9c66c09,0x69376c0a4098392be909b39276ce9007,0xc8b59a76cc9776c095d9c09590a44969,0x59c9286c599b2b09091bc76c4970db76,0x2a2a80ad31c45af386cd31c5af594b0e,0x6a02486c6a2490b49886d9cd31c5af1b,0x396940d3aa3091b6d9c6a20b092b09e9,0xb7d9cca64970d5d9c586cca649cb499b,0x9db0969d93a53a686cca60b0949593a0,0xa6c0970df96c3b2a39eb098d9cca60b0,0xa0a4494b2aba59ea2a6c0a459597c9c0,0xc397b2a2a5c9c39bd9c593a6cad9c4b2,0x1c3959796d9c2a141c2a041c4a6c8041,0xc0a459594b59ea593b59459cd9c2a804,0xc9c98d9c6a6c59c9dd9c2a0a449595a6,0x9afb0c7a6c241cfb0c0979ad9c09ed9c,0x970d09098cd9c241cfb0c095920d241c,0x93970d441c70d341c8a6c8341c70d090,0xd55b869aa6c693a86970dcd9c8341c0,0x94979ac9cba6c8541c70d70d0979d97,0xa6cca60e09db09ea6c6970ddd9c8541c,0xb1e092d6cca6eb09ed9cca649d9ca56f,0x6ca0909609093d6cca6098fd9c09ca62,0xbfd9c91d80d5d6c2e9c091e9ceb09ca,0x6ccb49c9fd9cad6cc99d6c0b49697d6c,0xfd6c6a209dd6c593a0e9ccd6c82b09bd,0x90b093e9c6a2db096a2]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7_2 : List (List Nat) := decSt W_tab 524 [0x9a86f1898ca6b5,0x4b7e81d38935,0x7705b361186ba,0x9318d8861a4bc53,0x47dd3cd4fcad3,0x47dd42311ce35,0x47df73e7e7037,0x9ba662130bcb04,0x4c0aef96d584,0x933b8c21f9a835,0x52bef6c1946dc53,0x286cedccea2d3,0x52bef6c1946dc35,0x286cf3290a635,0x286f24dfd4837,0x242329f2bc44,0x933b68e43b71e9,0x938345069709eb,0x933ab95b1c48b1,0x242307a127f8,0x933ab95b1c47e9,0x47edfd6251e9,0x933ab95b1c47eb,0x481118cef3eb,0x242307a127ee,0x9674f9976d4f04,0x9383450696cc83,0x49f7f9dcd93c86,0x933b68e43b34ae,0x9674f9ed1e8e35,0x933b68e43b3490,0x24d290c01490,0x933b68e43b3483,0x48c0a1ede083,0x24d290c01486,0x933ab97d6ddc67,0x242329f2bc77,0x9383450696d21c,0x9383450696d0cb,0x6caeb31bb0db,0x6caeb31bb09e,0x26f286747604,0xaf29ae39b3704,0x9318e5ab06e84b5,0x47dd434389bb5,0x9341c92c066fb5,0x47f13d4039f5,0x931b2e6abc53ae4,0x931b1765080b683,0x931b2e6abde5c35,0x47de58e764d83,0x9ba66279e3d7b5,0x933b8bcc37a551,0x4c0aef861135,0x4c0b00acdeb7,0x47edc9f1e351,0x88fcbbf7fe6ba,0x52bf03e6810a4b5,0x286cf43b773b5,0x9b16a9ce43d6b5,0x9b16aa35138664,0x4bc4b893abe4,0x4ba67321dfa290,0x24f578bc84c4,0x933ab95b1c0ada,0x9531be4b9d3283,0x4ba67321dfa286,0x47edfd6215b5,0x9b16aa352ca7b5,0x4bc4b8accd35,0x9674f9fe455bb5,0x933b8bffa7d690,0x24f5ac2cb690,0x47edfd6214da,0x48e3bd5a8283,0x24f5ac2cb686,0x47edc9f1e353,0x24f6d83ed824,0x933abbde4f5c27,0x47edc9f1e367,0x933abbde4f5b75,0x47f080956575,0x48139c020777,0x52c14ca74a749b5,0x47edc9f1e326,0x52c135a0822d683,0x286e11e9c6175,0x47edfd6214f2,0x286e09df52583,0xa62e29ed342b5,0x9674f9975c8ae2,0x4981855329e2,0x9382fec71dec2f,0x49f7b39d605c32,0x9674f9975c8ac4,0xea7097ac4d6eae4,0x6ea40860cfa46b5,0x98481076afe6b5,0x5317a2334c6b5,0x96751ce6395e83,0x933ab95b1c0ab3,0x6e5332ef1666a86,0x4a65a65557e4,0x28983f9bfe4,0x9674f9975c8aba,0x35e6343e16aba,0x97dc46432682b5,0x4a310e7253b5,0x7287f13b5eec4,0x9382fec71daec7,0x49f7b39d601eca,0x97dc46432682c4,0x4a310e7253c4,0x243f0ceba4,0x933ab95b1c2937,0x481118ced537,0x242307a1093a,0x934278b52599b5,0xea7080a69926683,0x47edfd6214b3,0x47f0c5309b75,0x933ab95b1c0ac3,0x49f7b39d60042e,0x9382fec71d946c,0x9382fec857ca43,0x9382fec71d945b,0x487a6274a85b,0xa0005976638e83,0x4e2b5d30df83,0x9382fec71d946b,0x1991b5329bb5c683,0x9382fec71d942e,0x6c6873a2742e,0x47ef298d5775,0x9e0931370592b5,0x49f7b39dddb0f6,0x4fb86b140fbe86,0x26f2b9d3e386,0x16689509bf62ca86,0xa62e2d24374ae,0x512ff6c9635,0x9674f9caccbcae,0x4981b8c35bae,0x4981742c5c62,0x487a6275002f,0x248c51473432,0x9674f9caccbc90,0xea7097ac4f00c35,0x96777173d92135,0x360db205e0135,0x4a65a66e7935,0x2898412e135,0x4981b8c35b83,0x9674f9caccbc86,0x35e6377519c86,0x97dc467696b490,0x4a3141e28590,0x4a30fd4b8635,0x243f260cf5,0x7287f47262090,0x933b22a4c216c7,0x487a6274c2c7,0x248c5146f6ca,0x47f193023d75,0x72890d4dc7183,0x47edfd6214c3,0x248c5146dc2e,0x487a6274a86c,0x487a63aede43,0x487a6274a86b,0xc7de761a8b983,0x487a6274a82e,0x9e4019102e,0x4d3558a17235,0x248c51c488f6,0xaf29b16faa486,0x242307a150de,0x154e3fe924,0xac402afa6b7,0x4e2b29c0ade7,0xc7de72e3887e7,0x6c6873ab378e,0x7ae19a369b7,0x4817c367cc77,0x4ae097917db7,0x62d1fea52329e,0x4ae098bf2844,0x23367a4644,0x62d2253cb4b3a,0x375fec3b3a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7_2 : LevelNA s12_T 7 s12_d_7_2 := levelStepA_fast (nl := 2237) (nx := s12_x_6) (decHints s12_P 2722 [0xe6c8741c4b4b2a59c9bc9c2e6c9b0b49,0xc49c95af3e9c0a841c841c4741c741c3,0x41c094e6c8941c09db094e9c2a2a8741,0x70d094e9c8941c0b09db09d9a41c0959,0xc8b41c7e9cc96e9c092bc97e6c5e9c69,0xc0a459598b59c98e9cc98b41c2bc98e6,0xae6c8d41c0909599e9c80a48b59799e6,0x39ca6de6cca669ce6c0988e9c8d41c69,0x3e9c5af79fe6c2e9c09ae9c093aca69b,0xe9cc9ce9cab392bc93a2f6cbe9c82bc9,0xc2bc9cc9c051c8f41cf41c3f6c8f41cd,0x151c59dc9c4f6c592b2bc9ee9cc98f41,0xb791e9c8151c5f6c8151c59fe9c2bc98,0x51c0909db393a53d6bc90f9cc98151c5,0x8b3b090bee9c8351cdb098351c6f6c83,0xb0a4694b0a4917c0a41f9ccb598b59aa,0xf9c3bc9b17c2f9c09a17c59c92f9c594,0x6027cca63f9cc93a84f9c3bc93af17c3,0xf9c8551cc9127cc93a86f9cca6593aca,0x27c8551c596f9c2a790a651c4551cc96,0x327c4939ab0b49c98f9c8551cc93bc92,0xd7f9c095be9751c03c0c9f9c0b49ee9c,0x96b798e9c751c3c0c427c751c3c0c81,0xeb09693ad9ca560e3a0b8f9c751c3c0c,0xb0b49827caf9cc9ca6693aca6527cca6,0xd9ca27c8b59699e9c927c2f9c093a2b9,0xb59037cc9c98abfe9c1b7b2a8e27cc9b,0x459592c9c137c0a44b0e598df9c59ba4,0x7b2a0f9c2a79237c00ac7b2a7b6f9c0a,0x7c851c2c0c09ff9c0979851c2c0c10ac,0x8b8f9c851c2c0c09c9fa851c8a2c0c33,0x1c437c8951c2bc98951c30ac594b5969,0x20acc98951c2bc94e9c7920da51c9a95,0x37cca6db0e092b0939fb49637c69bb49,0x90b49937c090900ac3aca669ab39ca67,0x1cb37c8b51c092b09092b0939a37c2b0,0x40ac0940ac09096b9f9c8b51c09098b5,0x9e51c0b8d51c0bd51cc37c8d51c0909,0xad95593b09d954afd956baf9c8d51cdb,0x53b093b09eb09d95f37cd9540ac59593,0xb90c60ac79847c3a50ac090930ac3ad9,0xb49391b79798161c2bc9947c8161c3a,0x80b79479e47c8361c59ea0e5910dd47c,0xd090d9c70ac49d57c1b79798361c2b0e,0x981d2e793d9c80ac59067c9e9ce57c81,0x98561c095979661c79561c167c8561c7,0xa483983979577c49f0dc9477cab39797,0x5990ac0a439595af594b593b594a77c0,0xe902b090b09e9e900b77ce900e39a0ac,0xa4bb49499b395940d59aa3b090b90ac,0x761c09db098b0ac590a439ae9c79c77c,0xac8761c2b09db09d9861c5761cd77c8,0xac2af0ac1b7979087ce0ac498c0ac09a,0xe97c11ac1b79798961c69187c8961c01,0xd3aa30a7cb61cf0d4979f97cab60ac79,0x931ac50dd0ac496950ac2e9c2b397940,0xb21acc951ac3941acf0db61cf0dbb494,0xcca64949cb49498693a2c9c1a7c11ac2,0x1ac395971ac3ab90cca6693a3aca62a7,0xb7990ac794a7c1b41ac39793a7c9b598,0xc0a43b59459a0ac795a7c51ac0991ac5,0xc1ac79b1ac9a7ca1ac0e790a439598a7,0x50df0acea80ab61c4f0daa7cb61cf0d8,0xba7c8b81ac12acb61cf0df0dc988e1ac,0x3bb1ac42acca7cd1ac2bf1ac59b1ac2a,0xc61cb90ca1acc1acc61cb90c62ac2a3b,0x4d61c1b59872acc61cb90c3a91acda7c,0xb7979ea7c8d61c72ac79791b790ae61c,0xc8f61c5b12ac791b791b0e798d61c391,0x1b79c91b79798f61c39c9fa798a79fa7,0x1c2bc920d799a790b7c8171c22ac7979,0x2b7ce90db0949396940de9aa07979817,0x54b7cd95093981ace90f0d092b090939,0x31c7cdb09093a91acd950b090b0e09d9,0x8371c2c7c8371c8b1b49392bc940d3aa,0xc98571c3c7c2bc992acc98371c2bab2a,0xb2a10d0a671c4571c4c7c8571cbb492b,0x25c7c6a2490b49c9a2acc98571c2bc9a,0x7c59ab09892ac6a2db092b090be96a20,0x1b49498398b5940d59aa0e59fe9c796d,0xc590a469e0ac1e590a47d7c0a4698b59,0x2b79a2ac0f9c8d7c49b2ac82a39c9b2a,0x49c2ac2a2abb2a8771cbd7c8771c2a59,0x5959c2ac2a59593b5944b2abb2a8771c,0xa4595901accd7c0a44b4b2a0e59c94b,0xcdd7c8971c79d2ac2e7b2a2a79c9d2ac,0x9d95955979798971c391b79a71c79971,0xd9c1b59593b594609c0a48b598e2ac83,0x13ac5979709ce2acc903ac0a4594b592,0xa44923ac2b39809c0a4f2ac5b1b4959,0xfb0c53ac909c03ac2a43ac3933ac3959,0xd863ac50dd09c3ac09c4979a09c33ac,0x19c73ac3af0d591d9c2af09c23ac69f,0x31accb4913ac6a61d2da59bbbf9c5979,0xac83ac2a1d9c61d61ddada119c61dda,0xb39a3ac79219c1b498a3ac61dda93ac8,0x619c6a279ad9c419c33acab2a319c395,0xa6a23e496970ac89b86a6a40d6a22eb2,0x49496a6a224949222719c6a22eb0949d,0xb4949dada6a6a220e4970accb49496a8,0x696b1b50d693a70d819c491b50dc3acc,0x496b09db79d9b71c504f919cb71c04f8,0xcb19cd3ac491b493b0970d04fb71c04f,0xb490b6a59259da61acdf9c5910d594d9,0xc59594d9c593b594c19c0a4e3ac5b591,0xa48d3ac598b598f3ac0a493ac590bcf9,0x7934acc924ac590a46914ac4b59d19c0,0x229c59f19c04acc9c93aff9ce19c24ac,0x99b59590a4329c0a4590b6a592593a3a,0xa6a224949222429c6a223a44ac590a45,0xb6a6a220e49591f9ccb49496a849496,0x971ac529c49395b0b4954accb494962d,0x1c81d095be9c71c081d74ac3964ac0b4,0x1dc71c81d0959792f9cc71c81d629cc7,0xac5beb09693ad93a53bc9c90e3a84ac8,0xacf0d3984acc9ca68b59ca6729cca654,0x2c0c79a29c24ac591b1b5979929c9b63,0x71c3943acc9ab2a2a4b2a9b2a42a2b6b,0x4491b495994ac2a8d71c39ea2ad29c8d,0xa43959a4ac1b5910d59593b594e29c0a,0xac0970d00acf29c094b2a0949791b590,0xc139c2a6c9c79cd9c79039c70d097994,0x4ac49c4ac39239c2a8031efb4ac796c9,0xc3b2ae4ac7b2a2afa2a8a2a2b39539cd,0x4ac3905ac8d71c3b2a2a639c8d71cf4a,0xf71c839c8f71c1b2a4b4915ac739c49d,0x94979798f71c39597925ac0e79081c79,0x39c39ab74acf4ac3910ac939c097b2a0,0xcb39c0984ac55ac9b3c0c097945ac79a,0xd51d7905ac0970d65ac79af9c097920a,0x8ab1db1d51d51dc39cb1d51d31db1de0,0x593b594e39c0a48b598b0e59b1d51dc9,0x9c955ac590a46991ac4b595975ac1b59,0x93a049cc985acc930ac5979f39cbb0b0,0x281c2bc98281cc985ac6995ac249c2bc,0xed9cb5ac79a5ac20d381c9a281c349c8,0xd9c79449ceb09c93a65acc98281c8b59,0x5979790a43959769c0a41b593b59459e,0x794869c8481c481c4b598c5ac593b594,0xc79581c0a481c48b59c980a80b794c94,0x9c0a4d5ac5b59f5ac969cc5acc9c9e5a,0xb69c8681c7916ac43ac0a4595906aca6,0xce5ac0e79fa798a3e2b39798681c1b2a,0x926ac79791b798881c391b59c69c8881,0x81c091b59d69c8a81c7916ac20d799a7,0xcc9f0d836ac50df69c42ace69c2a798a,0x2a2a8b2ada379c61dda2a06ac0e2a279,0x1dda46ac42acf0d4b2a56ac2a61dda1b,0x2d66ac2a0b61d61d861ddada4da479c6,0x61d61ddada8876ac61dda49bb2ab1ac6,0xa2adada579c61ddadae1ac42ac2af5ac,0xddada49daa6ac2ab1ac61d8b2a61ddad,0x679c8c81c5b4b2a1b5988b6ac2a61d61,0xa8c81c49ea792b76ac2a2ad81c2ac81c,0xf6acc98c996ac50d779c2ac950de6ac2,0xb71c9a04f879cb71c04f7916ac07acc9,0x2acb79c5994ace6acb71c04f70dea20d,0x95917acc79c0a45b0e593b5945942ac5,0xd79ce81c62d47acea4b2a59827ac0a45,0x2a2a1b32ac2a0ae81c0ae81c462d462d,0x593b5945957ac2a2ae81c62d49c9dada,0x62d462d4e79ce81c62d62d67ac5b4b2a,0xc0a62d4494b2a2b66ac0ae81c0ae81c4,0xcf79c0a40b47ac5987ac50d77ac2ae81,0xac089c2a791b1b59c9a7ac0a4595997a,0xacc71c81dfac71c8a81d88b7ac7b2a82,0xcc71c81d81d55ac59189cc71c81d79a7,0x7920d091c9af81cc96f9cc96f9cc9e7a,0xf81c3b4b59289c8f81c8f81c1b0b37ac,0x79479489c8191c97ac36acf0d59e7ac8,0x391c79a7ac0e791b79798191c2b3e80b,0x5979798391c091b79491c79391c589c8,0x391b7979889c8591c791b799b2a42a1b,0x979b1d8b51d79dd9c0e791b79798591c,0x51d0979b1d8b51d79989cb1d51de6ac7,0x2aa89c8791cf7ac797b2afa2a8a2ab1d,0x918ac991c7979f7ac7908ac8791c494b,0x2b3979b89c8991c0e79e331efa91c797,0x79e89c8591c1e7b2a7b2a7b2a798991c,0x1c793bd7ac79798b91c79798591c3979,0x2e798b91c391b79c91c79b91cf89c8b9,0x99cb1d51d79e7ac7979fa798a798f9c,0x1d7938ac0e79b1d51d091b79b1d8b51d,0xdb1d51d51d79b1d8b51d7908acb1d8b5,0xd0b51d1b798a8b51d199cb1d51d51db1,0xb79479399c8d91cab2a59b1db1d51d51,0xf91c48ac0e1b79798d91c2b1b791b790,0xbc9499c8f91c07ac7920d0a1c9af91c8,0x699c8d91c07ac79c9c9838ac8f91cc93,0x3ac70d095b79798d91c2bc920d799a79,0x970d09b99c81a1c0970dd970d570d09c,0xe939392e0d99ce9000994ac81a1c70d3,0x2b0909a4ac2be9e9001e2b0909391b1e,0xa22bb0b09091e6a2e26a9c6a225e4939,0xce904939397a9ce900b09090bc4ac6a6,0x9f4ace90492b098a9ce901e0b0939d4a,0x90931d70de0d70d0958ac70d09092b0,0x9005e3905ac81a1c0970d399a9c81a1c,0x9815ace9e900392b09091ee92e0ba9ce,0x909490b09090ee9000da9ce901e2b090,0x3a1c090b4978ac0b0945ac68ace90db0,0xac0940ace94a1c4a1c03a1c3a1cfa9c8,0xa1c09888ac2e0981d55ac83a1cdb0940,0xdb0931d4a1c4a1ce0d3a1c3a1c1b9c83,0xb09e90a0a0448b9c0a484ac65ac83a1c,0x393909b9ce90009593b090a4093b093,0x5ac8391be9e90009091e1b1ee939391e,0x5ac09ca6093aca2b3a660c9cca62e097,0x965a1c090961c9c85a1c5a1c5e093aa,0x5ac09096a1cca5a1c62b0e09ca6a1c09,0xb9]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_d_7 : List (List Nat) := (s12_d_7_0 ++ (s12_d_7_1 ++ s12_d_7_2))
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := (LevelNA_append s12_l_7_0 (LevelNA_append s12_l_7_1 s12_l_7_2))
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 535 = s12_d_7.length := by decide +kernel
def s12_d_8 : List (List Nat) := decSt W_tab 524 [0x23240ca2ab,0x23243255a8,0x23240ca2bf,0x2393807738,0x23240ca2b3,0x193cc8c4b38,0x23240cbb34,0x23ad3aab78,0x23240cb510,0x231c7f52438,0x23243ee758,0x13c07fcb638,0x23240ca2a6,0x112b043a,0x23240ca2a5,0x112b0645,0x23240ca2a7,0x11336767,0x23240ca2aa,0x8a000aa,0x47edcac79174,0x9579771f394cb4,0x4906a57448b4,0x4906944d7b34,0x933ab97d8b3234,0x286e06aa249b4,0x47edc9f1e300,0x933ab997281075,0x47ee396e1a75,0x481154dabc77,0x242343acf07a,0x9579771f2cbb04,0x931b26bcbc903e4,0x95797785eba664,0x957e20b2498be4,0x4c975d1f77e4,0x9579771f1bf6b5,0x490694302535,0x4906a556f2b7,0x47edc9f1e2f8,0x9579771f1bf6ba,0x262e0cba0d6ba,0x933ab97e438af4,0x9a86f1899d6b04,0x4b7e81ba67e4,0x47dd3cd608f04,0x933b8bcc486904,0x286cedcdf6704,0x933ab97d6ddc53,0x47edc9f1e2d3,0x933ab97d6ddc35,0x47ee1fb3e635,0x933ab97d6ddc37,0x48113b208837,0x242329f2bc3a,0x47dd4341f7a64,0x47f13d2718a4,0x931b15301a3e2b5,0x47de549df4e35,0x47de55b061bb7,0x9ba66279cab664,0x4c0aef6cefe4,0x286cf439e5264,0x933b8bcc37a4b5,0x47ee30dab3b5,0x47edc9f1e30e,0x48e389ea50b7,0x24f578bc84ba,0x47edcb2c1ef4,0x52c1336b94602b5,0x286e0595e2635,0x286e06a84f3b7,0x933ab95b1c0aae,0x47edc9f1e2e2,0x9674f9975c8ab5,0x498174133ae4,0x933ab95b1c0a90,0x47edc9f1e2c4,0xea707e71ab592b5,0x933ab95b1c0a83,0x481118ceb683,0x933ab95b1c0a86,0x242307a0ea86,0x47edfd6214ae,0x4981742c5c35,0x47edfd621490,0x7289090457235,0x47edfd621483,0x2368bccd83,0x47edfd621486,0x11db067c86,0x47edc9f1e2e7,0x47f0c5177a24,0x47edc9f1e2f7,0x242307a0ee9e,0x481118cebacb,0x4e2b29c0adb7,0x481118cebadb,0xc7de72e3887b7,0x481118ceba9e,0x34f673229e,0x47ef29743624,0x4d35588850e4,0x26f28663b1ba,0xaf29ae38a72ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelNA s12_T 8 s12_d_8 := levelStepA_fast (nl := 535) (nx := s12_x_7) (decHints s12_P 4148 [0x8888888888888888888e1d588888876d,0x893d588888888888888894d88e1d8888,0x4d94d22d51b3d0807d86d08888888888,0x5ad12fd08888e3d0d4d1018c3d01888c,0x8887ad2ad28f4d2888ab88c4d8aedb2d,0x88b4f82d888a4f277d288804d8288ad2,0x8fd5887fd597d59b37dbed96d8badb3d,0xf1597d53fd144f6ed15d58888888d4f5,0x8eaf5525f550bd555bfd5fad5515f505,0xfd86ad0c6d83d88835f86d01e51bd188,0xc7d08855f0884bd1018883bd512bd017,0xb88ebabcad2ad2845d2c3d0adc9d5bd1,0x2c82d88885f28bd28886bf82875f288a,0x8ffd2bd9bf15f5daddbd3d1ad8a6d8d6,0x64d50f58888888800f5a5f503d59bf2d,0x5f5560f5503d56bd155abf555f3d154f,0x8682cb3d093d74d1e590f188870f55e,0xd560f5a5f5bf08f5f2bd00bd58fd84fd,0x2d4d1caf84d16f575d0c0f088814d5bb,0xf5bbd555bbf5500f824bd155292c558,0xeed87ed5888888888818d1e5f0f2888d,0x888eb7b8babfbcbcb8ab89fd8fb847d8,0x88886faa99d7b8babfbcbcfd88888888,0xbead94f1fd8fed8f9d58888888888888,0x88888888fbabcb7b7b87b830f8ab8ebb,0x8838dab5a2caaba7b08dbbafd9ad4ad8,0xd0b4db6d5027f295d03cd217f0fc2c28,0xbf0f275d01c5f8bd2c7d01e32c77d22f,0xbd5fabdaff6d8ed88888848d18bdbabc,0x5502f5554cd5558db8bdbabdbdaa01d7,0xf55550f595f15515d505d10fd9edb5d5,0x32d6cd5c5d55cd537f18bdbabebd5516,0x6b4b8bdbab9a2cdb5db5bd87dfbc2d,0x940d0e3900393900aa39aa0e3902bde9,0x90e2b0e09391be9e9391be9e940d3,0x2390393bde90090939398d5d391be9e9,0x90b8e9491be9e96a1be90b490493900,0x7a1c7a1c09493947f1be900b09492b0e,0xa8a1ce93907a1c492047a1c039025d8,0xa1c0094957f0912f091be98a1c490be9,0xde90077f0967f499cd598cd398a1ce97,0x9491e1be9e949492e390049492e39035,0x9509f2d89a1c090949491e1be9e9004,0x939aa1ce9aa1cd909d9099a1c09a1c5,0x912fde2c4987f3969db090969db092b,0x4bd8ba1cba1c0909822f0989a1c58d2e,0xe9ca1c098090b4920090ba1c09009390,0x9ba1c0090b090958d0e09390b490b809,0xa3968d0392b090b09098e5d0939ca1ce,0x9b2b091e0b49393940d39a05ce93939a,0x391be9e9391be9e900393900055fe900,0x939813de9e900392b09392b0909398cd,0x94cf4939391b4949eae9a1d010d09093,0xa1d0aa1d10dfbba10d410da7da1d10d0,0xd10de5d795b2b47f59c9d5da1da1d90d,0x62f4b49eabcda1da1d10d10d81b13da1,0xafbba1e10db7da1d10d10d795cf49bcd,0xb797cd791ea1d90da1d90d0ea1d1efbb,0x7978d79a1da1d10d10d3910d32f79791,0xe001d3900e390c7de900be39ccd7997f,0xe900392b0e090e1b1ee902d1be90e391,0xbd8fa1cfa1c4e09db4e093b42f391be9,0xcd909d92e09fa1cfa1c50950e09fa1c5,0xb1c8fa1cfa1c2b090977f0e090b1c0b1,0xf7af07af65f1b1c7af09093b52f09090,0x93b0912f4939d91b1c1b1ce91b1c57a,0x46bd0a4888888d1b1c7af698b593a53d,0x1b49a8d092b09093b0909e90ad90a045,0x9093b09590a469bb493ed09596972f09,0x92b093939839d9e9e939500395bfe900,0x20275f6a209493939a7fe9069bb0b094,0x3c6a22e493959597af4957f490be9849,0x224ed2efd2b1c4ed4edb7f49703c4960,0xd6a2b1ccb496a6a2b1c23aeb24edcb49,0x9db0972f093a3edb8d69cb0b096a3a40,0xc3ac03c498c8d2b1c6a4ed2490b09494,0x409839391b494981be95905992f09d03,0xd5998d2b47f59593b593b5945947bd0a,0x9a2f2a39593b59459d7f59c7f0a459c8,0x44821c455d3b1c821c821cfcd8398af5,0x1c90d593b1c0a0a3b1c4821cba59821c,0x1c0a821c449594b593b603c2aa7f0a3b,0x49390b49490b490b4988e8d59d8d2a3b,0x94988e96a0249492490208bd6a220b1e,0xc7f0be920490b4949c03c0b09dcde984,0x490b494940d0e49aa0e49b2f0949492b,0x96a849496a6a22494922285f6a22bb3e,0x4949e8d0b6a6a221e4959ecd494967f4,0x2d490b09db09bb49393b098090098e7f,0xe09f5d0e0934dd934d0972d572d95f87,0x72d09e7f09f8d872d69db0992f09b7f0,0xdd7d872d72d0dd6bdb0e0908f0934d09,0x77f09d91e34d0934d34d51e72d090e72,0xf7f70db2f094bd7f34d872d72d0b0909,0x3acae93ad909d909603a5095099bfca6,0x1ca11c09091ddeb09ca618f1e09c2f09,0xad90e6b1c6a6b1c50ea11c2a11cffd6b,0xc69691b3a1beb0928f7af6987fc2f093,0x24949249222abd6a2288882dd6b1ca11,0xe2c496a6a40d49849498496a6a22aa49,0xb494ed494906d0b09a11c4949bb4949d,0x694e503dd95548f091e498d2f6a6a22b,0xfd9d9550e8b3b0928f090969693ed969,0x92ed92e5a5fd95696958f098cf598f2,0x6968f099cf0906d49ab394ed09ab392b,0xd969696e500fd955db09094dd3ad952e,0x9d9550e6953d58d09db3918f0969695e,0xeb0969693ad9ca5669696dd0988813fd,0x3f3a7b2dd3aca2b3a663ab5fca67dd0e,0x9c940d3a7b1ccaaa3a9af63a878fca61,0xd7b1c9afbb11d933ccb49ab39833c2bc,0xa7b1cca7b1c7b1c63a69af69af9af6e7,0xf6693a23fc93bc903fc93adb22f2b3ac,0x2bc9bb91d580d39d3a88819d7b1cca9a,0x80d480d30f91d80d697dd9b59bcf0969,0x8cf4b59dbacdd2fd5d91d91d0a91d80d,0x8f2bc9c90e91d0e80d84b19d91d80d5b,0xe80dba1e80d40f91d80d80d2bc9888a,0xfc96b4b3dd7cd1ddc90e3b90d0e91dc9,0x53fc989b3b78f91d91d80d80d6980d33,0x9ecf0e09dcf2b090b49cb49d912d5c1d,0x912d0912de98c1d09c1d0c1dc5f8c1d6,0xbacf8c1d6dd2e09dcd09494938f392b0,0x3f0909c43c2b094963f0912d09c1d098,0x90e12d091ec1d01ec1dd5f8c1dc1d097,0x33c12d8c1dc1ddb090958f09091e12de,0x8f6969cdd0e69cdd3e69bdd095b1b4b7,0x969f5d092b09d09096ed97e550fd955b,0x94e560fd955bdd095b1b39d3ad9d9556,0xe098c8fd9d9550edb2e0969693ed9696,0x9840d2ed9696955db3e5e5fd95569db1,0xd8fd9d9556e69a8d39393ed0e396969d,0x959698b595993f09d959559699b1e398,0x4b59591b593b593b59459465d0a411d5,0x53c593b5945959c9fdd0a4590bc8f8cf,0x794f7dab1c921c921cc911d590e4b597,0x990d59ab1c0a0a80b79ba59921c44c94,0x79ab1c0a921c48b594b5983fc9c959dc,0xf8bb1cbb1c2b090b7e094b59c9c90ed,0x1c0e09cb1ccb1c009bb1c0e090ebb1c9,0xfddcb1c8bb1cbb1cdb090958f09809cb,0x9091e39d9e9e93950039f5fe901e090b,0x9a53c3939953ce9069db0e093939db0,0xa03edaa03ed403904006fdb1c3ed3ed,0x89cf8391be9db1c40de9db1c7be91be9,0x1ce93ed0db094edb8d090b49599b2b09,0xe5bbdd9553df09d53c592df391df59db,0x984dfd9d9550e9b3e3969693ed969694,0xf493988e8f393959d963d5d0d699b1e3,0xd0a0e63d40ed0db0f63dd0d69f8f3a5d,0xb59dc9c8f4dda7f790b953c597cd79d5,0x29f7963d63dd0dd0d88663c63dd0dc9b,0xd0d79d0d08d63dd0dd0dc988c63c7988,0xd63d7990d63d63d79c9d0dd0d79bad0d,0x3c7963d63dd0dd0d69d0dc91edc9c963,0x3c3940d1be939aa3903939fc96df79f6,0xe9003939000c0fe9004939399b1e3927,0xe9009b2b090e2b0e09391be9e9391be9,0xe9009b0e399b5e2b090939397b663ce9,0x2df0e1b0ee90e1be9e90000e3900075d,0xc3edb090939397b09fe9e9009b2b0e09,0xe095ed96e516fd955490ebb496969373,0xfd9551e097b19fd9d95569db09093df0,0x2b0969692e840d0ed969692e5db1e5bb,0x9888473cd9d9552ebb490b091ebb4949,0xbc97b4949973c39d944d541d69697df4,0x41e41dcbd44d41d692bc9a73c4b59692,0x9673cc933fc95dd2a32f79e5d0a1e44d,0x41dc9c949f44d41dc94dfc94b59773cc,0x41dc9c9d73c1ec9c73c2a7944d44d41d,0x79bac941d0eab2a41d7941de0f44d41d,0xd41d2bc9c91edc990dc944d0eab2a44d,0x490b49490b49491ec9e73c7944d44d41,0x924902020f0f6a220e49390b49490b49,0x49497df0b096dd09494988e90be98494,0x593b5941b490b09091b49f0be9209b0b,0x598083c2be959059f73c4b5959821c59,0x45959a8f5962f1b59593b59441f0a409,0x99b1e0b49393940d0e39aa0e3989df0a,0xe1be9e9391be9e900393900028de9006,0xd2ea090939398af2be9e9001e2b09091,0xef1d40eea24df1dea81b8083c0b6af1,0x973c753c49d10dbcd10da2f2a59bcd0a,0x20e4922251f6a2288983cf1deac988bb,0x490b2e496a6a40d4980e496a6a22aa49,0xe49eaea6a6a22bb498c83c2e4993fbcf,0x59459869f59594b59593b594598e83c1,0x595cf593b59461f0a4c3f4b59adf593b,0xd59aa411d598393c0a4595df5989dd59,0xd11d793c498593c39592b4b5940d0a5e,0x5ed595ed0a43a411d5911d4471f5ed11,0x48b59c9f8f3b4b597dd9b594cf0a4b0a,0xd966d521de3f3a8893c11d595ed0a11d,0x66d40e21d0c2c66d21dc3f4b59583c09,0xc9cdfc980dc980dc94b59c9fcd790a0e,0xafa48a3913d0b491b49c9c989f66d21d,0x99dfe9fa08ac98e93c59792eda83c2a0,0x1efa1e8a81ffa8a09893c4949983c393,0xffa8a49f09f79ccfd8d2ac7f97f7942f,0xe8a888883a3cfafa8a8a392a3c49899,0xfa4e8af6ffa8a8a091b4b393ce90efa0,0x596989a3cfafa8a8aba8a0bdb5b98f3e,0x9aca3cc9a9f591e80ac94c99af19d88b,0x1f20d9a692bc9e3f3a4be83c095b20d5,0xf0ec953fc98ddf8d79c90e20dc90e9a9,0xdc99ac939dda3c2bc99a3c20d9ac919,0x9383c5b0e20d50e9afdfc98ea3cc9c92,0xf3b52f3e20d4e9aa1f20d9a9a2bb83c0,0x9ba48af598b99f20d20d9a9abac94bd7,0x594592b3cc91b3c7929f5990d0a2c1c5,0x8af47940cf2c1c8af8af1b59883b3c3b,0xc0a8af43959e93c5979790a2c1c0b794,0xb883b3cf1df1deaea7b3c796b3c792c1,0x1df1d2af1deaeaba3eeab1ff1deaea81,0xab2a888ab3cc73c2ac63cf1dab90d2af,0x1d598f3f2ed2ac9f2af1df1deaea49ea,0x411d598881c3c29f5990d0a5ed59ba41,0x7f5ed11d11dc95c3cc98b3c590a5ed59,0xa9f59c98d63c0a5ed0a5ed411d411d40,0xd21d21d8c3cc986c3c5ed0a11d411d59,0xd0cd66d21d21dc95c3cc99b3c7966d66,0xc966d0ec966d79bac921d0ec921d7921,0xc7966d66d21d21d2b0ec99c3c1ec990d,0xd79fa2aba798a2a78d79e8d2a1ec9ac3,0xbc9f2a6b3c79fafa8a8a1b79bc3c7990,0x2afa79798a8a2a8a798a38dfa8a8a796,0xc79fafa8a8a398ae73c796df7979fafa,0x1b7c3cfafa8a8a8fc3cfafa8a8a88cc3,0xfa8a8a01d8aba8afafa0e8a1cdfa8a8a,0xc0ec990d0ec9ba0ec929d0ec981d3cfa,0x9a9ac9c98c3cc9f3f7920d20d9a9a3d3,0xc920dc920d79c9c99ac99a799a2cd20d,0xd3cc91d3c7920d20d9a9a2b0ec939f0e,0x7b7b3c20d20d9a9a5d3cc920dc99ac94,0x9a9a699abac920d20d0e9ac1f20d9a9a,0x9bb4e4940d0e49aa0e494bcc3c20d20d,0x391be98491be96a0249390203cd6a226,0x49392eda83c0be9201e492b09dcf4949,0xe9e9003939aa3903900095de900e9f09,0xc092e2b09091e1be9e9393940d1be91b,0xb09091e39e93c2be9e90039399b397d3,0x27f6a22bb490b090e4940d0e49aa0e0,0x2b09ecf09491be98491be96a02493902,0xdb0e094939bc3cf93c0be920bb0e4939,0xde0d0909e9f09d90931d09509e0dae09,0xe0931d0e0931d8e0d0e090ee0d48d8e0,0x4900e49cc3c99f31d8e0de0d2b09b2f0,0xc0b499d3c0e0b490b498d3c091e8e90e,0x90b09c43ce90be96a0202052d6a22ad3,0x399d3c3e39bd3c0983a3c0be920490b4,0x91be91be9e90039390390001cfe90039,0xa3ce9e9001e39cd3c09392b0909e9e93,0x490b0b090e8e90e4900e0b0909393985,0x9e90be96a02020a5d6a22090e0b490b,0xb0909fc3c7a3c0be920490b490b0973f,0x2e02cfe900090e39ad3c391be9393902,0xe39dd3c2b0e09391be91b1ee93939039,0xb090b09392b09090d3c8a3ce9e9009b0,0x37f8e0de0d7e09f9f0e0980e0900e092,0xbdd0e0931d0931d31d0909e0d090ee0d,0x9e0d0e091d3c9a3c31d8e0de0ddb0e09,0xe0de0d09bd3c0931d09e0dfd3c0931d0,0x31d8e0de0ddb0901d0931d80ee0df1f8,0x840d3ed9696955db4e502fd955d9fedf,0x91e3c390e3c096969cdd8b3b096969d9,0xd59a9f59d9d95569373c6969cddbb495,0xd4ed96969db5e5b5dd9556969f9f0911,0x90ebb496969b8fbb490b090e49696940,0xc5dd9559ebb1e493d3cca3cd9d955bb4,0x9690dd3a3e3c092e3c0908f096ed97e5,0xdd9557e69fd3c09e3f3a8ea3cd9d9556,0xd3cfdfd9d95569690dd2e095ed96e56c,0x1e095]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
def s12_x_8 := toC16 s12_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_8 : 105 = s12_d_8.length := by decide +kernel
def s12_d_9 : List (List Nat) := decSt W_tab 524 [0x112b0438,0x47edca0f38b4,0x4906941703e4,0x47edca02a704,0x47de549c62ce4,0x47ee30c19264,0x286e0594504e4,0x47edc9f1e2b5,0x232425ce35,0x47edc9f1e2b7,0x23354c9bb7,0x47edc9f1e2ba,0x11a7964aba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_9 : LevelNA s12_T 9 s12_d_9 := levelStepA_fast (nl := 105) (nx := s12_x_8) (decHints s12_P 530 [0xb83c1c3c1c888888888888888888876d,0x3903c1c03903c1caa3c1caa03c1c390d,0xe94c1ce91be94c1c40d4c1c40de94c1c,0xce93c1c0f9d092b0988814fdb0984d1b,0x2cb85c1c5c1c32d099ed3988aaf394c1,0x496a6a6c1c25c1caa495c1c249225c1c,0x98bed49886b8814f6a6c1c40d496c1c8,0x1c8854f491ad498c6d6c1c6a5c1c2bb4,0x1c57c1c7c1cdb57c1c7c1c5bb87c1c7c,0xc1cd98c1c8c1c40dd98c1c8c1c69557c,0xded69d6d695be9d82ad84dced69d9d98,0x955e6d6988888caf8c1cd97c1c593d69,0x940d69d90e691ed9aa6950e692e5d1dd,0x9d9556969f6d6969b4d6969d6d69aed0,0x959c1c5bb89c1c9c1c1e6907d0980fdd,0x940dd9ac1c39d9ac1c695539db59c1c3,0x4d69b4d69bb34f39817d84d3969d9d93,0x3d69c3d3937d39827dac1cd99c1c569c,0x69d90e692ed9aa6950e693e5b2dd955d,0x569c4d0e69d4d696993dbb49f9d0940d,0xdfb0e90daa0eba1e69e4d498e3dd9d95,0xb6d5e90d6eba83d90dbaba698888881f,0xba88842d90d90dbaba4b3b84b8bb86b8,0xe90d2ebac9d90dbaba888f3d90d90dba,0x1d49888422c90d90dbabaaaba4b84f1,0xb39a4f4977d399ad4940d3902d49aa39,0x1d01d4901d39001d0a6d02d01d01d9,0xcb1ad499ed1be902d02d4902d1be902d,0xd05d096b42d02de901d0e4d49c3d2b09,0x1dd9d02d01d01d88887d02d02d01d01,0xf4d02d02d01d01daa01d4ba4d1e02d2e,0x97d0e69c4f0e6940d0e69aa0e6989b6b,0xf096969d9691ed969695692e564dd955,0xd096bd2dd9d9556969d3d0e69e6d6964,0x574d8bc1cbc1ccad697fd69d9695696f,0x5aa699b32dd9cc1cd9cc1c5bc1c5bc1c,0x4b2b6b7adcc1cd9bc1c]) s12_cfg s12_l_8 s12_n_8 rfl (by decide +kernel)
def s12_x_9 := toC16 s12_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_9 : 13 = s12_d_9.length := by decide +kernel
def s12_d_10 : List (List Nat) := decSt W_tab 524 [0x23240cace4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_10 : LevelNA s12_T 10 s12_d_10 := levelStepA_fast (nl := 13) (nx := s12_x_9) (decHints s12_P 24 [0xdaaaa8888886d3e40d4eaa76d40daaaa,0x88888e1d40d40]) s12_cfg s12_l_9 s12_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 11 := lowSearchA s12_B s12_l_10 (by decide +kernel)

def s13_T : Nat := 5136293538081240866
def s13_R : List Nat := [0,1,2,3,4,5]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,33,37),(3,0,8),(4,0,16),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (71777214294589695,11,[2,5,1,4,0]) := mkSliceA (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(71777214294589695,11,[2,5,1,4,0])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,8,14,16,28,38,42,47,56,62],[0,3,6,15,34,43,60,63])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,256,16384,65536,268435456,274877906944,4398046511104,140737488355328,72057594037927936,4611686018427387904]
def s13_QM : List Nat := [1,8,64,32768,17179869184,8796093022208,1152921504606846976,9223372036854775808]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_11 : List (List Nat) := decSt W_tab 524 [0x4967803c9c70e4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_11 : LevelNA s13_T 11 s13_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1dfe0]) s13_cfg (LevelNA_nil s13_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 12 := lowSearchA s13_B s13_l_11 (by decide +kernel)

def T_raw : Nat := 5136293538081240866
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s13_B (by change LowNA s13_R s13_T 12; exact s13_L) h hlt

end PEqualNP.Outside.V_meta_130272__k12

theorem PEqualNP.Outside.V_meta_130272__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5136293538081240866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5136293538081240866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130272__k12.upper, PEqualNP.Outside.V_meta_130272__k12.lower⟩
