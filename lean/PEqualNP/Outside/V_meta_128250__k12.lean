import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128250__k12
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0x5555555555555555,0xcc00cc00cc00cc00,0x3333333333333333,0xcc00cc00cc00cc,0xffffffff,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0x8888888888888888],[0xfffffffff0f0f0f0,0xf000f000f000f00,0xc0c0c0c0c0c0c0c,0xeeeeeeeeeeeeeeee,0xffffffffff00ff00,0xaaeeaaeeaaeeaaee,0xfafafafafafafafa,0xfff0fff0fff0fff0,0xaa00aa00aa00aa00,0xf000f000f000f000,0x33ff33ff33ff33ff,0xf0fff0fff0fff0ff,0xfffffffffff0fff0,0xf0f0f0f,0xff00ff,0xfefefefefefefefe],[0x303030303030303,0xffffffff00cc00cc,0xa0a0a0a0a0a0a0a,0xf5f5f5f5f5f5f5f5,0x505050505050505,0xdddddddddddddddd,0xcccccccccc00cc00,0xccccccccc0c0c0c0,0xf0fcf0fcf0fcf0fc,0xfc00fc00fc00fc00,0x3300330033003300,0xccffccffccffccff,0xff00ff00f000f000,0xa8a8a8a8a8a8a8a8,0xffffffffcc00cc00,0x4444444444444444],[0x33333333333f333f,0x5511551155115511,0xc0ffc0ffc0ffc0ff,0xc4c4c4c4c4c4c4c4,0xfcf0fcf0fcf0fcf0,0xeecceecceecceecc,0xcececececececece,0xfff0fff0fff0fff,0x5500550055005500,0xffff0000ffff,0x33ff33ff,0xccccccccccc0ccc0,0xffffffff00ff00ff,0xee00ee00ee00ee00,0xc0c0c0c,0xff00ff00f000f0],[0x55ff55ff55ff55ff,0x3ff03ff03ff03ff,0xecececececececec,0xfcccfcccfcccfccc,0xeeaaeeaaeeaaeeaa,0xffffffff0c0c0c0c,0xff00ff00ff0fff0f,0xc0ccc0ccc0ccc0cc,0x3333333333ff33ff,0xfffffffffcf0fcf0,0xafaaafaaafaaafaa,0xa0a0a0a0a0a0a0a0,0xc000c000c000c00,0xffaaffaaffaaffaa,0xfcfcfcfcfcf0fcf0,0xff0cff0cff0cff0c],[0xf000f,0xf0f0f0f0f0fff0ff,0xffccffccffc0ffc0,0x333333333f3f3f3f,0xeaeaeaeaeaeaeaea,0xfa00fa00fa00fa00,0xd5d5d5d5d5d5d5d5,0x5454545454545454,0xdd55dd55dd55dd55,0xffccffccffccffcc,0xffffccccffffcccc,0xf000f000f000f,0xc000c000c000c,0xfeaafeaafeaafeaa,0xdcdcdcdcdcdcdcdc,0xd0d0d0d0d0d0d0d],[0xf2f2f2f2f2f2f2f2,0xf4f4f4f4f4f4f4f4,0xfaaafaaafaaafaaa,0xa000a000a000a00,0xcfcccfcccfcccfcc,0xaaffaaffaaffaaff,0xffffaaaaffffaaaa,0xfffffffff0fcf0fc,0xcc00cc,0x1ff01ff01ff01ff,0xd4d4d4d4d4d4d4d4,0xab00ab00ab00ab00,0xfe00fe00fe00fe00,0x101010101010101,0xfeccfeccfeccfecc,0xfefcfefcfefcfefc],[0xcecccecccecccecc,0xc3c3c3c3c3c3c3c3,0xabababababababab,0x300030003000300,0xd0d0d0d0d0d0d0d0,0xf8f8f8f8f8f8f8f8,0xeca0eca0eca0eca0,0xc8c8c8c8c8c8c8c8,0xe0e0e0e0e0e0e0e,0x8800880088008800,0xfaf0faf0faf0faf0,0xfdfdfdfdfdfdfdfd,0x555055505550555,0xa888a888a888a888,0x30f030f030f030f,0xdd00dd00dd00dd00],[0xddccddccddccddcc,0x88aa88aa88aa88aa,0x1111111111111111,0xafafafafafafafaf,0xcfcfcfcfcfcfcfcf,0xffff2222ffff2222,0xffff5555ffff5555,0x2222222222222222,0xc0c0c0c0c0ccc0cc,0xcc00cc00cc0ccc0c,0xf3f3f3f3f3fff3ff,0x30f030f,0xf0f0f0f0f3fff3ff,0xcc00cc00cf0fcf0f,0xcc00cc00c000c000,0xf000f00],[0xffffffff0c000c00,0xffffffffc0ccc0cc,0xf030f030f030f03,0xff33ff33,0xccc0ccc0ccc0ccc0,0xcccccccc00cc00cc,0xc4ffc4ffc4ffc4ff,0x9999999999999999,0x8b8b8b8b8b8b8b8b,0xc5c5c5c5c5c5c5c5,0xf2f0f2f0f2f0f2f0,0xc444c444c444c444,0xf444f444f444f444,0xf222f222f222f222,0xce0ace0ace0ace0a,0xf400f400f400f400],[0xb0b0b0b0b0b0b0b,0x44ff44ff44ff44ff,0xf200f200f200f200,0xce00ce00ce00ce00,0x8c888c888c888c88,0xaeaaaeaaaeaaaeaa,0xec00ec00ec00ec00,0x707070707070707,0x5ff05ff05ff05ff,0xfeeefeeefeeefeee,0xfefafefafefafefa,0xcdcdcdcdcdcdcdcd,0x500050005000500,0x50f050f050f050f,0xeac0eac0eac0eac0,0xa800a800a800a800],[0xddffddffddffddff,0xea00ea00ea00ea00,0x1515151515151515,0x5757575757575757,0x202020202020202,0xaeaeaeaeaeaeaeae,0x3322332233223322,0x3330333033303330,0xbbaabbaabbaabbaa,0xe0e0e0e0e0e0e0e0,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xff0fff0fff0fff0f,0xffff4444ffff4444,0xffff8888ffff8888,0xffffeeeeffffeeee],[0x555500005555,0xaaaa8888aaaa8888,0x333300003333,0xff33ff33ff3fff3f,0xff00ff00f00ff00f,0xf3fff3ff,0xaaaeaaaeaaaeaaae,0x333f333f,0xffffffff000c000c,0x3030303030f030f,0xc0c0c0c0c000c00,0xffffffffff0cff0c,0xf0f0f0f0f0fcf0fc,0xf300f300f300f3,0xf3f3f3f3,0x3f333f333f333f33],[0x33333333ff33ff33,0xffffffffccc0ccc0]]

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,5,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 211 [0x2c822,0x2b953,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_2 : List (List Nat) := decSt W_tab 211 [0x3a1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelNA s1_T 2 s1_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := by decide +kernel
def s1_d_3 : List (List Nat) := decSt W_tab 211 [0x2c821,0x2c32f,0x2b953,0x2b882,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 1) (nx := s1_x_2) (decHints s1_P 1 [0]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 5 [0x88880]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 9331882296111890817
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[0],[1],[0,1]],[0,7],[1,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,128]
def s2_QM : List Nat := [2,4,8,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,5,8,9,12,13,14,15,10,11,3]]
def s2_d_3 : List (List Nat) := decSt W_tab 211 [0x2c830,0x2b94b,0xb701]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 3 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 211 [0x23eb8e1,0x24af407,0x23eb8d8,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 5 [0x23800]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 4 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 4) (nx := s2_x_4) (decHints s2_P 12 [0x8282988868480]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 6 := lowSearchA s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 9343422946253373866
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (18374966859414961920,6,[0,1,2]) := mkSliceA (w := 8) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(18374966859414961920,6,[0,1,2]),(1085102592571150095,5,[0,1,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2),(1,0,3)]),(1,[(0,1,2),(1,1,2)]),(0,[]),(1,[(2,1,0),(2,2,0)]),(1,[(2,2,0)]),(1,[]),(0,[(1,0,1)]),(0,[(0,1,2)]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(2,[]),(2,[(2,0,0)]),(1,[(2,0,0)]),(2,[(1,0,1)]),(1,[(0,1,2)]),(2,[(2,2,0)]),(2,[(0,1,2)]),(1,[(2,0,0),(2,2,0)]),(2,[(2,1,0)]),(1,[(0,0,1),(1,0,1)]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2)])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[1]],[1,3,5,7,8,15],[0,2,4,6,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,128,256,32768]
def s3_QM : List Nat := [1,4,16,64,512,1024,2048,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 25 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,11,5,13,4,8,9,12,22,24,6,10,18,16,17,3],[29,7,26,33,28,14,56,21,27,30,31,36,47,61,19,1],[34,38,42,55,15,71,80,98,32,35,37,39,40,41,43,45],[46,50,58,62,65,74,78,87,90,91,94,97,25,122,49,57],[59,60,63,101,68,69,152,82,85,86,88,95,72,77,111,100],[51,52,54,64,141,142,73,76,66,83,159,89,96,170,99,44],[67,70,112,118,120,121,128,130,140,143,149,157,158,177,204,119],[48,53,109,144,145,147,148,150,79,81,156,161,75,92,168,23],[102,104,316,105,106,110,114,115,113,124,125,127,129,131,132,133],[137,139,146,151,154,172,176,182,193,194,196,199,209,210,217,231],[248,254,0,84,164,165,346,352,353,327,103,107,108,329,373,123],[126,116,134,135,138,153,155,160,162,424,166,427,167,169,171,173],[174,175,181,184,189,190,192,187,198,200,201,205,207,208,213,211],[214,212,215,222,223,224,225,227,221,228,229,230,234,235,236,241],[242,244,245,246,250,251,252,247,253,259,264,265,269,270,271,273],[274,277,282,284,290,291,20,297,285,308,287,311,289,292,324,333],[335,293,331,338,326,341,343,344,295,349,348,354,355,360,366,362],[367,376,377,383,385,375,387,136,330,412,415,302,303,422,163,304],[417,430,178,179,180,306,419,436,307,437,309,443,185,186,447,448],[191,446,312,455,313,457,202,314,463,466,468,203,471,472,216,478],[479,220,462,481,484,485,226,483,319,357,491,492,233,206,497,498],[239,467,500,487,243,503,504,475,505,240,507,249,496,502,508,514],[255,256,517,258,260,261,262,263,518,522,525,266,267,268,272,275],[276,278,279,280,281,283,530,537,542,93,188,195,117,218]]
def s3_d_3 : List (List Nat) := decSt W_tab 211 [0x1b7891c,0x15e72a,0x261ed,0x261f5,0xa5ab9,0x9dbc3,0x22a65f,0x33422,0x640b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 9 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 211 [0x1b0be30,0x1ede40b,0x1b0be31,0x1f81ce1,0x1c3cdd4,0x1b78920,0x11f464f9,0x1f978b3,0x1afdfe2,0xce257d9,0x164acf36e,0x30289a69,0x22b87161,0x1bdcff5,0x1d1596d,0x1fa269c,0x1e3db909,0x11f91a4,0x12fb154,0x21752db,0x1fac9d4,0x151b606,0xa05bef,0x1edec3a,0x1ca98ee,0x1b788f4,0x1b87d7e,0x1b7890a,0x1b87d86,0x1b78fa2,0x1b78f6b,0x86fa3d6,0x1b893bf,0x1b7e6a9,0x1fb77d7,0x1b78926,0x7d78bbe,0xa5ab1,0x23ee210,0x1785a485,0x23f1103,0x1bfd9b0,0x1c02f68,0x218aeb5,0x1b4389a,0x2195c96,0x21a09b2,0x1c6c833,0x1fd81a1,0x1af6226,0x1efec19,0x1d369a2,0x1c6c83b,0x21ab870,0x1af68ff,0x36e0b57b,0x1fd8839,0x23ec00b,0x1d15fe7,0x260b6f3,0x1af68be,0x1b42b75,0x5118e33,0x21cc223,0x365157d8,0x11f7f82,0x1d36315,0x21d6f3f,0x1aebc7b,0x1ecc6713,0xac9305,0x1fac9df,0x1af3b1b,0x1afe9d7,0xd16c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 9) (nx := s3_x_3) (decHints s3_P 29 [0x897aa9888c980a0aa7d41da9841da7d,0xb987982bc980a0a8892a]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 75 = s3_d_4.length := by decide +kernel
def s3_d_5_0 : List (List Nat) := decSt W_tab 211 [0x164d91b3d,0x164acf332,0x164d92299,0x1651d0b05,0x164d91c09,0x1a481b5f1,0x164acf3ac,0x1fe181cd2,0x1745bd41a,0x164d5b5b0,0x1710aa868,0x164b939cc,0x1638dd4fb,0x16da1c22f,0x1e3c68041,0x16ad54075,0x164d04668,0x16ae5fe65,0x179f53a88,0x16ad718b5,0x16ad50ef8,0x164ac5199,0x6ee653a4c,0x164fc6f55,0x199df9cce,0x1888411a6,0x164fc75ed,0x199ee8ed4,0x1889303ac,0x170fe7a5c,0x1638da39a,0x164c5689c,0x164c568a4,0x16397ce4b,0x1d9bc8c5d,0x1638da374,0xece3b78a,0x16f5cadef,0x1745bd4de,0x17466bd52,0x1c3cdcc,0x19296df42,0x16f507395,0x163966bff,0xa9e754536,0x164b92e67,0x1745bdb76,0x164b934da,0x170fe6e1b,0x16da7d303,0x1745c3620,0x19f79032d,0x1745bd4e6,0x1745a783f,0x164acf372,0xec6d67af9,0x1a097b143,0x164d5b67c,0x19296d491,0x164acf3ad,0x18526ab89,0x1c1a0c0cc,0x1c2301e6f,0x16f51cc1b,0x16da263ec,0x16f55d824,0x164b26271,0x16f67829b,0x16f6782a3,0x16f506f74,0x164acf9c1,0x16da26a53,0x1e3c72865,0x16f5068f8,0x16f5068e7,0x16da1be10,0x1638d9c1c,0xa9e6c7553,0x165207092,0x17697d489,0x164acf3b1,0x164ac4d7e,0x1d9b272ca,0x164acf37d,0x1638d9c70,0x16da263c6,0x93bfe3b20,0x164d046d2,0x1a74e73d9,0x1a127084e,0x164d04734,0x1a74e6928,0x164acf3b2,0x180abf331,0x165227a4d,0x16addd782,0x164acf3b4,0x1d9b26917,0x16523d61f,0x1d9b28a0f,0x1638dcbcc,0x1d9c2a9bf,0x1639deb7c,0x164acf368,0x1d9b268f0,0x1638d9c5b,0xece9d4c5,0x11f70ac,0x1630e9617,0x165248408,0x164e5566b,0x164acf3b7,0x2082c3b98,0x16addd797,0x1746357c5,0x16af0e79d,0x1ca98e6,0x16addd772,0x1b8415b,0x16addd78a,0x1b788d3,0x86f9d3e,0x164e6b235,0x164e6b23d,0x1d9bb308b,0x23ee208,0x1745bd50b,0x164b2627a,0x164acf3b8,0x164ad1824,0x1638dbc23,0x1d9b27a35,0x16ad713c3,0x16adb1fcc,0x164b2626d,0x19712e988,0x179f53b54,0x179f3dead,0x164acf346,0x16aecca43,0x164acf35c,0x1a7df1cd2,0x16aecca4b,0x164acf9f4,0x1a7df1cda,0x16ad5b71c,0x164acf9bd,0x6ee65e270,0x16ad5b0a0,0x16ad5b08f,0x16ad50ad9,0x1638d9c18,0x6ed4684cb,0x164acf3b9,0x164ad50fb,0x164acf378,0x1d9b26f7e,0x164da77db,0x164acf381,0x189120cd6,0x164acf382,0x188841272,0x1801c9c26,0x164acf383,0x164e80e07,0x164c56f34,0x164e80e0f,0x164c56f3c,0x16393bad5,0x164da7e73,0x170fe6e73,0x189177c1e,0x170fe6e74,0x1801dff65,0x180220b6e,0x164b262cb,0x164e8149f,0x1769937a2,0x1638d9dd5,0x1680855fc,0x164e814a7,0x170fe74be,0x1769937aa,0x1af6896,0x164b268eb,0x1b4d7ad,0x164ac5a90,0x1aec952,0x164b2626f,0x168085472,0x164b92e42,0x1994ee917,0x164c567f8,0x164ceea8f,0x176995a40,0x165028c86,0x17697d46b,0x177b68281,0x1eddb4093,0x165033a6f,0x1638dc534,0x164acf329,0x164acf9bf,0x163930b62,0x1638d9daf,0x16303b787,0xecdef62b,0x164ec2185,0x1f09a02,0x164c56e90,0x163932d11,0x1d9b7eb23,0x176995a48,0x1b0e7aa,0x165028c8e,0x17697db03,0x177b68919,0x1eddb472b,0x165033a77,0x16393347c,0x1638d9da4,0x164acf9ae,0x163930e92,0x1d9b7c958,0x163930b64,0x163930b52,0x163930b51,0x1af6870,0x1b42b6a,0x124d114,0x164d0f464,0x164d0f515,0x1efec11,0x164ac4d7c,0x1d9b27124,0x164ad3003,0x164f034f3,0x164ac4d6b,0x164acf325,0x1638d9f55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_0 : LevelNA s3_T 5 s3_d_5_0 := levelStepA_fast (nl := 75) (nx := s3_x_4) (decHints s3_P 306 [0x298c92e0b482e12860a5a93b0072d082,0x83a328888910d22c929292a82b89881a,0xd02840d1b20dd9d91b3a39a229828b4,0xa2b8aa250d80d1170d1174d60d3aa124,0x895882d7a90d9961d1e9984d3b0051d4,0x7a5a6ba066691d68888ba5061d55894d,0x9a1d794d5182d05a39e902a7b7ab0d7b,0x4db1dfb854b6b08b0d4b39caca8aa4de,0x8a2d3575592d2010090d4b2d3361d228,0xd734b126487467380ba0dc0d29ab06b8,0x34949b4d13494b753c1dd2d06b8567c2,0x2dd4d5d4ddac4d79d1d407967949d1d4,0x55e1d7760d4f2df4d159d0d6129ae4de,0x3d55525deaf1d4b715de1d805d50e0d,0x12d4912d130e4b7723d0b13d73813d50,0xd0d2945d22d29f0d4874949f0d67535d,0x7901d66ad7d10c7d0db]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5_1 : List (List Nat) := decSt W_tab 211 [0xece051fd,0x1813aa161,0x1813b4a3c,0x1d3630a,0x1638da52b,0x163051029,0xecddb16d,0x164088cc9,0x1638da51b,0xecdda43d,0x163bfdc66,0x19afcee36,0x163051018,0x1638da56c,0x163bfdc71,0x1638da555,0x19afcee41,0x1aebc2d,0x163051027,0x96d5db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5_1 : LevelNA s3_T 5 s3_d_5_1 := levelStepA_fast (nl := 75) (nx := s3_x_4) (decHints s3_P 39 [0x2d416444121d611d421d65df2dd9811d,0x967912d1794a63d7953d4fa131d80d83,0xf0d486797]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_d_5 : List (List Nat) := (s3_d_5_0 ++ s3_d_5_1)
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := (LevelNA_append s3_l_5_0 s3_l_5_1)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 260 = s3_d_5.length := by decide +kernel
def s3_d_6 : List (List Nat) := decSt W_tab 211 [0x164d91c01,0x164b92d76,0x125fa8c8b00,0x12ec065c471,0x125fa8c60f7,0x16ad70c5f,0x12607fd2420,0x170fe6e06,0x125fa8c5985,0x164acff6a,0x125fa8c5983,0x1638da369,0x1d9b2617b,0x12ec071ff97,0x12604a119e7,0x16f50738d,0x12b0f4c0f0f,0x164b934d2,0x12ec0662677,0x132e7bcae30,0x1745bd4de,0x12604c9dd3e,0x164d5b674,0x12ec065cbcd,0x16f51cc13,0x12604a119d7,0x164b92e42,0x16f5068dc,0x12ec065c486,0x164acf329,0x12604a119d5,0x16da263bb,0x1e3c721cd,0x125fa8c6161,0x12617aaa95d,0x164d0472c,0x125fa95220d,0x12b0f3fd3f2,0x125fa8c6128,0x164acf345,0x125fa8c60f0,0x164ad06d5,0x125fa8c60ee,0x1638daad4,0x164e55663,0x1b84153,0x125fa9521fd,0x164acfdc4,0x1d9bb29f3,0x12b0f3fd407,0x164acf332,0x132edda8d19,0x16ad713bb,0x12b24881c21,0x179f53b4c,0x12b0f3fd3e2,0x16ad70d2b,0x16ad5b084,0x12b0f3fd3fa,0x164acf325,0x6ee65dbd8,0x164da77d3,0x18884126a,0x125fa926a59,0x164acfa78,0x125fa926a57,0x16393b43d,0x164da7e6b,0x1801dff5d,0x164b26255,0x1b0c50c,0x1af61fe,0x164b26253,0x1b4d115,0x125fa8c53e7,0x1260eb5389d,0x164c5689c,0x125fa8c53f0,0x164acf33d,0x125fa8c53be,0x1638d9da4,0x1d9b25bb6,0x164acf9cc,0x164c568a4,0x164acf9d5,0x164acf30d,0x164acf9a3,0x1af6865,0x23ebf71,0x164acf327,0x164acf316,0x125fa8c5564,0x1638d9f4a,0x1d9b25a10,0x1638d9c1a,0x1638d9c0a,0x1638d9c09,0x1af61d8,0x1aebc22,0x11f61cc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelNA s3_T 6 s3_d_6 := levelStepA_fast (nl := 260) (nx := s3_x_5) (decHints s3_P 1198 [0x8bbecd0000d18ccd8912c901eb10841d,0xe050d220b91db41d0dda9089afcd3a08,0xd1aa861d2dd11dd088873d087bb940d1,0x3a0e9f9ba99a2d99f9892d9910d2f93d,0xb1a10108a0d550a2d573d354dd1e571d,0xd5dd390eeb25a6a0d60669a4691d616d,0x911b0d120a1d01085a3981d6b04a3930,0xadb00a1d11088c1d291803d29c0d6dd2,0xddb98ddb2d45d109d0d7dd042dfb209d,0xb09088e0dbdd52d2f2dadd4bc0d6b299,0xeddf1d0909ddd10909cddfb2fb20902a,0x5d75df0d029690edda029e7d010902d8,0x2d18d0508d03a0f7d75d801d1ed22d27,0xe0d68fa12918843d83ed02ed33b52d74,0xda5d828d01755d18b1d5ed21d1413dab,0x48dd94bb1d9b32d1e2d11dc1d720d2b5,0xd2b43d049bd0d69ad5d1a4dd9e0d11b1,0x3b7ed31d0ea5958d39fb09fb20962d6e,0xf5d09fb209e5d10968d0250d2a3d862d,0xbe5dd3d10c3d206d68d74d009b3d89ed,0x2326dced324e316dbed178d02351d224,0x3d336deed321e3ded7f5d5288d23351d,0x26d81e4b3d666d456d1f3d498d146d1e,0xd00086d1fed0b8d12a8d110001044b0b,0x7a8b4d008d2d7a804d1e87ac3dc0d8c8,0x35575e4d5d2d383d18db8d510d4d0a6d,0x86d39cacaf4d398b224d75507514d753,0xc8db6d104b393924d0a6d4b39d1d58d,0x6d8e8d2fd8d8d1fde1d0fd93d2d3d011,0xd19844d034d21919000dae1d3fd096db,0xbb12192c2d8b99f8dd3d4fd60dbb1004,0xd88c7d19d19809d5fd35d19190219219,0x8fdcb14d758849d39dd2d52dc6d7fd73,0x4de0de8d70d89d011088853d9fd0335d,0xd2cfd0616a8afdb4d01883b53d042b4,0x219193be6dffd69d0efdcbc4d8b6dfd8,0x2b54d10fd6d0a6d4b39ea25d00f4a19,0xb9d30f0f6dfb209e7d10002020920f00,0x60f50f2bb110212bb11112d40f190d09,0xf5e9d580f542d5f6d5d9d0c9d01970f1,0x61644d6f9d1db010307d55233334d590,0xddb009a0f00046607d844d0d6b9d646b,0xf0dd0fc0f00927db0f017dfb209f0,0xf17d523e0f692ad019837d00ad21919,0xe30ad5334ad11f3ad5364d01f33322df,0xf3b31f212e433dba43e133847d21f521,0x40b47d4437d601dab84db0696ad44841,0xad449ad64b64d844427d64446b6698ad,0x81fd9d19d50f7d571f508d67d567d38a,0xd02388d338bad0b1f71da1f291f29d11,0xbd17fad1e1f3eadd1f3233351dc1f1da,0x936d43da0d41bbad62bd71bd15b21d70,0x2f31d81df1f59cad392e3283bd364d4,0x552f5554bd335542f32f5577d22f312f,0x2f382f59d72f762fe9d39d54bd85bd50,0x39bde2f3e3d2f7c2f587bdb2fa2fe99,0x75732d3abd03f1e3f2f7aad523a5d1e9,0xd7cbd7887d23f14b747d53d713f73bbd,0x94bfbd1abd8749fb07d491b4b5bd78db,0x4b63f2333d6d24d4b43f4b6bd5e397d4,0x5d16ad79dfa12e3d1faa3f883f04b87d,0xd146d63d184d3f0c3fe3d1cd1b3ffada,0x61899d661fb00f3f41ebbbd841114489,0xd1e423cdfbd079672d6414f604f2cd8b,0xd8834f624f87d154d5985d594b39591c,0xd1114664f685cd1bd15b8ad4cd1114f3,0x117cd14cd84f674ff3d8cd6cbd06667c,0x466d4d5d91d88894f49cddbd144456d1,0x6a3b9cd6a5cd6d4f44acdabebd2bd83e,0x4bcd790cd3bd160eb7976d63bf4f6e4f,0xbcd9b97d77d841462d5a598cd596cd5e]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 100 = s3_d_6.length := by decide +kernel
def s3_d_7 : List (List Nat) := decSt W_tab 211 [0x164acf314,0x164b92e3a,0x164acf31d,0x164acfdbc,0x16ad70d23,0x164acfa70,0x1b0c504,0x164acf30d,0x1b0be74,0x164acf30b,0x1af61cd,0x23eb8d9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelNA s3_T 7 s3_d_7 := levelStepA_fast (nl := 100) (nx := s3_x_6) (decHints s3_P 351 [0xf982a0001a00f9880a0a90200026d000,0xd04d00989ae3d0a90ebf9810d008b900,0xd0890d098e4d20988873d114d09aa050,0x6d8b89823d144d881d0871d098ba88e1,0xd00022883d849d888a1d5e285a2228b4,0x1100093d100221e0ca5a40d1104d00d1,0xd88d0d9bf3d19b1a0e2d2b111e08da1,0xea2198e0d1954d11952d093d10019fb7,0x4d56daa00012d00002d1988f1d1f6d08,0x22801d1e0822d3e252d000f9d000228,0x22831d27d0821d22215f02261d66d55d,0x876d8eb8b923885d81ad137d872d063d,0x895d864d34b25f34b6b7bda338c0d8eb,0x5d34bc9d34b6b7b42d3a4d84ad88c5d3,0xd21f5d1110111e5d106d3862d87ad2d,0x5b95d411145b6bf1d1114db92d111ba1,0x5b11d4abe93a18d3d1c3d18b3d467d3b,0xd34d86d71d20d5e216d44b3b5bb5d214,0x4bb3d4b55f5bc5d22abe2]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
def s3_x_7 := toC16 s3_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_7 : 12 = s3_d_7.length := by decide +kernel
def s3_d_8 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_8 : LevelNA s3_T 8 s3_d_8 := levelStepA_fast (nl := 12) (nx := s3_x_7) (decHints s3_P 22 [0xa288a8bb800d28aa2888c920a89b841d,3]) s3_cfg s3_l_7 s3_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 9 := lowSearchA s3_B s3_l_8 (by decide +kernel)

def s4_T : Nat := 9840928069329747952
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (1085102592571150095,9,[3,0,1,4]) := mkSliceA (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(1085102592571150095,9,[3,0,1,4])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[4,8,13,14,16,20,23,27,31],[0,17,18,19,24,28,29,30])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,256,8192,16384,65536,1048576,8388608,134217728,2147483648]
def s4_QM : List Nat := [1,131072,262144,524288,16777216,268435456,536870912,1073741824]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_9 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_9 : LevelNA s4_T 9 s4_d_9 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 2 [0xffe0]) s4_cfg (LevelNA_nil s4_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 10 := lowSearchA s4_B s4_l_9 (by decide +kernel)

def s5_T : Nat := 10055284024492657547
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,128]
def s5_QM : List Nat := [4,16,32,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10086528223656184826
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SlicePropA s6_R s6_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SlicePropA s6_R s6_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(6148914691236517205,5,[2,1,3]),(18374966859414961920,4,[0,1,2])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,0)]),(1,[]),(0,[(2,1,0)]),(2,[]),(0,[(2,0,0)]),(0,[(2,2,0)]),(1,[(2,0,0)]),(1,[(2,2,0)]),(1,[(0,1,2)]),(1,[(2,1,0)])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[1,3,4,5,6,7,8,9,11,15],[0,2,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,128,256,512,2048,32768]
def s6_QM : List Nat := [1,4,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 11 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,4,2,3,7,6,11,5,15,16,17,22,24,12,18,19],[21,23,29,8,13,25,28,30,31,32,34,14,20,26,27,35],[9,10,33,36,37,38,39,40,42,43,46,47,48,50,51,52],[53,54,55,56,57,58,59,61,62,63,64,68,74,75,1,41],[44,45,49,60,65,66,67,69,70,71,72,73,76,77,78,79],[80,81,82,83]]
def s6_d_3 : List (List Nat) := decSt W_tab 211 [0xd7185ef]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 211 [0x2baf3dfc,0x1b0be4f,0xd8cb2e9,0x164acf346,0x1b4d7ad,0x2442eb9,0x59a1a24,0x24f06d4,0x24f2a1b,0x1b0be50,0x1b0c45b,0x1b42b6a,0x2438276,0x124d114,0x1b0e112,0x25b47ab,0x1b1556b,0x1aed682,0x23e2d8e,0x96d5db,0x1cbea07,0x18a3a99a,0x1b0e18b,0x25b944b,0x25bab66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 2 [0x66]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 25 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 211 [0x16529f350,0x1745bd4de,0x164d5b674,0x164acf387,0x16da263bb,0x1e3c721cd,0x16ae3f56e,0x16f51cc13,0x16f60b781,0x192983130,0x16f51c4b2,0x16f5068dc,0x164acf329,0xa9f8bcc60,0x240180f0ab,0x1652aa139,0x2400e2a6d1,0x2400e14afb,0xb152a0907,0x179f53b4c,0x16ad70d2b,0x16ad5b084,0x164acf325,0x6ee65dbd8,0x164bd4848,0x1b0c50c,0x164b26253,0x1b4d115,0x2442821,0x298b39d977,0x1652b4f22,0x298a9b906e,0x298a9a33c7,0x199df9cbf,0x18884126a,0xb15c0d915,0x164bd41b8,0x164bd40e7,0x164acf33c,0x170fe6dfd,0x1e7232c0f,0xb1522900c,0xb15228f3b,0xb15213365,0x1b0c43b,0x164acf9a3,0x1af6865,0x164acf9a4,0x23ebf71,0x1b0bdc3,0x164ac4d60,0x1aebc22,0x164ac4d61,0x23e132e,0x164ad5efe,0x16505f213,0x164acf316,0x1d9b25a10,0x163e69547,0x1ace7cf96,0x1638d9c09,0x573acfb45a,0x164acf30b,0x1638d9bff,0x11f61cc,0x164ad4644,0x164c97c12,0x1b0e10a,0x1721e78b2,0x1d9f6f20b,0x1f1374ad5,0x25b4113,0xcee4382b5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 25) (nx := s6_x_4) (decHints s6_P 104 [0x551cb3db0388b70818bb0008b386880,0x28b1980bdb420983902893db7889b5eb,0xb99105a906bdb40e985bfb15b61b8991,0xa04b79051aa524b4914db290a3448205,0x1b1b5a17a12ab92a10]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 73 = s6_d_5.length := by decide +kernel
def s6_d_6 : List (List Nat) := decSt W_tab 211 [0x164b92e3a,0x16f51c57b,0x2400e2a79a,0x16ad70d23,0x1b0c504,0x298a9b9066,0x164bd41b0,0xb15229004,0x1b0be74,0x1b0bda3,0x164acf30b,0x1af61cd,0x164acf30c,0x23eb8d9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelNA s6_T 6 s6_d_6 := levelStepA_fast (nl := 73) (nx := s6_x_5) (decHints s6_P 233 [0x888921884bab0db1e288cb0218860022,0x8a90008b2fb01186a218d91010112228,0x8ca00ba3b17a00018a7b7b00881a00a1,0x1d04b7981d21110d000d18fa00121ea1,0x870d120d10101a912888830d14b3b7a9,0xd2e08888a0d7223b3b4bba70a73e2118,0xc1d28884ba0d6b203b40dfb9a9b8b0b1,0x2d3f1d45b3b0b2bbb3b1a3db418d1d0,0x42d28ab01d3c0d4232d3bda3e946b488,0x2d19b3bd0d160d1ea151b972d1852d10,0x21d5e0d4b212a5ebb96bb9b2d1892d18,0x5b2b]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 14 = s6_d_6.length := by decide +kernel
def s6_d_7 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelNA s6_T 7 s6_d_7 := levelStepA_fast (nl := 14) (nx := s6_x_6) (decHints s6_P 21 [0x88884a0fb2888db0cb09b28b262]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 8 := lowSearchA s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 9263904066290843562
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (14757395258967641292,8,[0,2,3,4]) := mkSliceA (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceDA := [(14757395258967641292,8,[0,2,3,4])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[1,8,11,12,13,16,19,23,31],[0,4,20,21,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,256,2048,4096,8192,65536,524288,8388608,2147483648]
def s7_QM : List Nat := [1,16,1048576,2097152,16777216,134217728,536870912,1073741824]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_8 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelNA s7_T 8 s7_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x10fe0]) s7_cfg (LevelNA_nil s7_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 9 := lowSearchA s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 12145641932177931516
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (3689348814741910323,9,[2,0,3,4]) := mkSliceA (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(3689348814741910323,9,[2,0,3,4])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[2,4,5,10,18,23,27,29],[0,20,21,22,25,26,28])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32,1024,262144,8388608,134217728,536870912]
def s8_QM : List Nat := [1,1048576,2097152,4194304,33554432,67108864,268435456]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 127 8 7 128 567382630219905 72057594037927935 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_9 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_9 : LevelNA s8_T 9 s8_d_9 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0xefe0]) s8_cfg (LevelNA_nil s8_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 10 := lowSearchA s8_B s8_l_9 (by decide +kernel)

def s9_T : Nat := 12514849900987264429
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[0,2,3,5,7],[1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,4,8,32,128]
def s9_QM : List Nat := [2,16,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_2 : List (List Nat) := decSt W_tab 211 [0x6143]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelNA s9_T 2 s9_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_2 : 1 = s9_d_2.length := by decide +kernel
def s9_d_3 : List (List Nat) := decSt W_tab 211 [0x2b887,0xa33f4,0x2b953,0x2b882,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 1 [0]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 5 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 5) (nx := s9_x_3) (decHints s9_P 5 [0x88880]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12145549096459806861
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (3689348814741910323,6,[0,2,3]) := mkSliceA (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceDA := [(3689348814741910323,6,[0,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,2,3,7,11,13,15],[1,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,4,8,128,2048,8192,32768]
def s10_QM : List Nat := [2,16,32,64,256,512,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x3fe0]) s10_cfg (LevelNA_nil s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 9840796819424118929
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (1085102592571150095,6,[0,1,3]) := mkSliceA (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceDA := [(1085102592571150095,6,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,4,7,11,15],[1,2,3,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,16,128,2048,32768]
def s11_QM : List Nat := [2,4,8,32,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5fe0]) s11_cfg (LevelNA_nil s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 7 := lowSearchA s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 16918030148870662856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 4 := lowSearchA s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9910603678816504201
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceDA := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [1,8,128]
def s13_QM : List Nat := [2,4,16,32,64]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,4,1,2]]
def s13_d_3 : List (List Nat) := decSt W_tab 211 [0xfa196,0x2b882,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 3 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 3) (nx := s13_x_3) (decHints s13_P 5 [0x83810]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 5 := lowSearchA s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12154556433155598509
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(3689348814741910323,5,[0,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,2,3,5,7,11,13,15],[1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,4,8,32,128,2048,8192,32768]
def s14_QM : List Nat := [2,16,64,256,512,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 9476562641788044163
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceDA := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [1,2,128]
def s15_QM : List Nat := [4,8,16,32,64]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,1,5,2]]
def s15_d_3 : List (List Nat) := decSt W_tab 211 [0x2b95a,0x2b953,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelNA s15_T 3 s15_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 3 = s15_d_3.length := by decide +kernel
def s15_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 3) (nx := s15_x_3) (decHints s15_P 5 [0x43210]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9850367114663397555
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,1,4,5,7,11,15],[2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,2,16,32,128,2048,32768]
def s16_QM : List Nat := [4,8,64,256,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x5e0]) s16_cfg (LevelNA_nil s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9263764312349966479
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s17_B s5_B s5_L (by decide +kernel)
def s17_Z : List SliceDA := [(12297829382473034410,4,[1,2,3])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[],[0,1,2,3,7,15],[4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1,2,4,8,128,32768]
def s17_QM : List Nat := [16,32,64,256,512,1024,2048,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 5 := lowSearchA s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12144151634360447377
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (4222189076152335,6,[0,1,4]) := mkSliceA (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SlicePropA s18_R s18_T (18374966859414961920,7,[0,2,1,4]) := mkSliceA (w := 8) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SlicePropA s18_R s18_T (280375465148160,4,[2,0,1]) := mkSliceA (w := 8) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SlicePropA s18_R s18_T (71777214294589695,7,[0,1,2,4]) := mkSliceA (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SlicePropA s18_R s18_T (12297829382473034410,4,[1,2,3,4]) := mkSliceA (w := 1) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SlicePropA s18_R s18_T (17361641481138401520,6,[0,3,1,4]) := mkSliceA (w := 4) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SlicePropA s18_R s18_T (1095216660735,5,[2,0,1]) := mkSliceA (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SlicePropA s18_R s18_T (281470681808895,6,[2,0,3,1]) := mkSliceA (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SlicePropA s18_R s18_T (3472328296227680304,4,[3,0,4]) := mkSliceA (w := 4) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SlicePropA s18_R s18_T (3674993371882992384,4,[2,0,4]) := mkSliceA (w := 8) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SlicePropA s18_R s18_T (264913582878960,5,[0,3,1]) := mkSliceA (w := 4) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SlicePropA s18_R s18_T (3689348814741910323,5,[2,3,0,4]) := mkSliceA (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(4222189076152335,6,[0,1,4]),(18374966859414961920,7,[0,2,1,4]),(280375465148160,4,[2,0,1]),(71777214294589695,7,[0,1,2,4]),(12297829382473034410,4,[1,2,3,4]),(17361641481138401520,6,[0,3,1,4]),(1095216660735,5,[2,0,1]),(281470681808895,6,[2,0,3,1]),(3472328296227680304,4,[3,0,4]),(3674993371882992384,4,[2,0,4]),(264913582878960,5,[0,3,1]),(3689348814741910323,5,[2,3,0,4])]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,0,1)]),(1,[(2,0,0)]),(2,[]),(0,[]),(3,[]),(4,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(5,[]),(1,[]),(0,[(2,2,0)]),(6,[]),(7,[]),(1,[(2,0,0),(1,4,1)]),(8,[]),(9,[]),(0,[(2,0,0),(2,1,0)]),(10,[]),(0,[(2,0,0),(2,2,0)]),(5,[(2,0,0)]),(7,[(2,1,0)]),(10,[(2,0,0)]),(1,[(2,0,0),(2,2,0)]),(11,[]),(1,[(2,0,0),(2,3,0)]),(1,[(2,2,0),(2,3,0)]),(3,[(2,1,0),(2,3,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(1,[(1,0,2)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(0,[(1,1,2)]),(1,[(1,2,3)]),(1,[(2,2,0)]),(7,[(2,3,0)]),(1,[(2,3,0)])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[]],[0,7,12,13,15,19,23,27,29],[1,2,3,5,6,9,11,14,16,18,21,25,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [1,128,4096,8192,32768,524288,8388608,134217728,536870912]
def s18_QM : List Nat := [2,4,8,32,64,512,2048,16384,65536,262144,2097152,33554432,67108864,268435456]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 38 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[6,12,4,1,23,3,7,17,11,9,14,8,15,29,16,40],[18,20,39,41,42,43,13,38,26,44,45,36,0,2,10,21],[22,24,25,27,28,46,47,31,48,49,52,53,58,59,64,65],[66,68,70,5,19,30,32,50,33,51,34,54,55,56,57,60],[61,62,63,67,35,69,37]]
def s18_d_5 : List (List Nat) := decSt W_tab 211 [0x57b0f5cf12,0x2507e37b0,0x164b1bcdb,0x3dd8ec3b52,0x3dd8ec3a89]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelNA_nil s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 5 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := decSt W_tab 211 [0x48a9269dcefe,0x1e846247585,0x229f8a3c2d0e,0x1e846184779,0x125fa8c59b6,0x490a86e67701,0x1e846247651,0x1e846247580,0x1e846183b96,0x12604a11a08,0x27300da40dfe,0x27300da40d2d,0x1e846183bd4,0x1e846183bd5,0x229f8a3c2dda,0x229f8a3c2d09,0x1e846183bd6,0x1e84630b0ab,0x1e858031c7c,0x335c16b90e56,0x1e8461793cd,0x125fa8c53f1,0x1e8461841db,0x1e84630b0b3,0x2507e31e9,0x335c16b90e5e,0x1e8461841b6,0x250687a90,0x164acf9d6,0x1e846183b9b,0x125fa8c5597,0x1e8461795f0,0x164ac4d93]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 5) (nx := s18_x_5) (decHints s18_P 82 [0x86b00811988680088886808888884a4a,0xb0db00a90b0e9e9993f93889eb5a8698,0x9897913899a1b7a79696943698aa969e,0xaaba79140a0a80ac96cb09b928]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 33 = s18_d_6.length := by decide +kernel
def s18_d_7 : List (List Nat) := decSt W_tab 211 [0x1e846183b23,0x1e846247649,0x27300da40df6,0x229f8a3c2dd2,0x1e846183b1c,0x2506874c9,0x1e846183b1e,0x2506873f8,0x164acf33e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelNA s18_T 7 s18_d_7 := levelStepA_fast (nl := 33) (nx := s18_x_6) (decHints s18_P 237 [0xc98294b9429fb4ca3b48f911919423b5,0x95988db59d913b22593b55598594b4a9,0xd3b25b23b5fa577d941e0d1809faea5,0x3b5771121dd911d80901d79f0d809780,0x196b32393951d541d431d8097820d3b2,0x8850d3040d0300d993032e01bb961d1,0xd23330030320d9933300a1d9933391d0,0x294662a4413b2243b54880d993300860,0xb46494294890d82960d2930d4c1d4944,0x95b40d246b65b65b66bb3a6b665b664b,0xd0909770e0976a73bc95e1a0d3a66b62,0x909770b0b5b50d21777e1]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_7 : 9 = s18_d_7.length := by decide +kernel
def s18_d_8 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelNA s18_T 8 s18_d_8 := levelStepA_fast (nl := 9) (nx := s18_x_7) (decHints s18_P 34 [0x88c92855222b913b28557912285558f9,0xda128558]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 9 := lowSearchA s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 9870352142957185274
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceDA := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s19_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := decSt W_tab 211 [0x23eb8d9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelNA s19_T 3 s19_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelNA_nil s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 1 = s19_d_3.length := by decide +kernel
def s19_d_4 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 1 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 5 := lowSearchA s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 16918047955805076218
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (3689348814741910323,5,[0,3,2,4]) := mkSliceA (w := 0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceDA := [(3689348814741910323,5,[0,3,2,4])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[1,19,25,30],[0,17,26,28])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,524288,33554432,1073741824]
def s20_QM : List Nat := [1,131072,67108864,268435456]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelNA s20_T 5 s20_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelNA_nil s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 6 := lowSearchA s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 3327647950551526958
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceDA := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32]
def s21_QM : List Nat := [1,16,64,128]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 0 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelNA s21_T 3 s21_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelNA_nil s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 4 := lowSearchA s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 11502087481254191007
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceDA := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [1,2,4,8,16,128]
def s22_QM : List Nat := [32,64]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 0 3 6 2 4 1365 4095 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,3,4,1,2]]
def s22_d_2 : List (List Nat) := decSt W_tab 211 [0xbd6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelNA s22_T 2 s22_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelNA_nil s22_T 1) rfl rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_2 : 1 = s22_d_2.length := by decide +kernel
def s22_d_3 : List (List Nat) := decSt W_tab 211 [0x2b996,0x2b882,0x15cac]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelNA s22_T 3 s22_d_3 := levelStepA_fast (nl := 1) (nx := s22_x_2) (decHints s22_P 1 [0]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 3 = s22_d_3.length := by decide +kernel
def s22_d_4 : List (List Nat) := decSt W_tab 211 [0x2b94b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 3) (nx := s22_x_3) (decHints s22_P 5 [0x83810]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 5 := lowSearchA s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 9487540333386040234
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SlicePropA s23_R s23_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SlicePropA s23_R s23_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SlicePropA s23_R s23_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SlicePropA s23_R s23_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceDA := [(3689348814741910323,4,[0,3,2]),(18374966859414961920,5,[0,1,2]),(1085102592571150095,4,[0,3,1]),(12297829382473034410,5,[1,2,3])]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,0)]),(1,[]),(2,[]),(1,[(2,2,0)]),(3,[]),(3,[(2,1,0)]),(3,[(0,0,2)]),(3,[(2,2,0)])]
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[[],[1]],[1,3,5,7,8,9,15],[0,2,4,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,128,256,512,32768]
def s23_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 9 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,0,5,3,4,1,10,11,13,17,9,12,19,21,6,23],[24,16,18,7,14,15,34,20,37,26,8,22,39,28,29,31],[33,35,36,41,47,32,48,53,55,49,60,63,25,66,50,30],[71,67,70,74,75,38,79,42,43,44,45,40,46,52,80,86],[27]]
def s23_d_3 : List (List Nat) := decSt W_tab 211 [0x1b788f4,0xa5ab1,0xd16c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelNA s23_T 3 s23_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 3 = s23_d_3.length := by decide +kernel
def s23_d_4 : List (List Nat) := decSt W_tab 211 [0x11f70ac,0x1ca98e6,0x1b8415b,0x1b788d3,0x86f9d3e,0x23ee208,0x164acf346,0x1af6896,0x1b4d7ad,0x1aec952,0x1af6870,0x1b42b6a,0x124d114,0x1af9ed6,0x1aebc2d,0x96d5db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 3) (nx := s23_x_3) (decHints s23_P 5 [0x7296829]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 16 = s23_d_4.length := by decide +kernel
def s23_d_5 : List (List Nat) := decSt W_tab 211 [0x164d91c01,0x16ad70c5f,0x170fe6e06,0x1638da369,0x1d9b2617b,0x164d0472c,0x164acf345,0x1638daad4,0x1b84153,0x164acfdc4,0x1d9bb29f3,0x164acf332,0x16ad713bb,0x179f53b4c,0x16ad70d2b,0x16ad5b084,0x164acf325,0x6ee65dbd8,0x18884126a,0x164acfa78,0x16393b43d,0x1801dff5d,0x1b0c50c,0x1af61fe,0x164b26253,0x1b4d115,0x164acf9a3,0x1af6865,0x23ebf71,0x164acf327,0x164acf316,0x1638d9f4a,0x1d9b25a10,0x1638d9c1a,0x1638d9c0a,0x1638d9c09,0x1af61d8,0x1aebc22,0x11f61cc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelNA s23_T 5 s23_d_5 := levelStepA_fast (nl := 16) (nx := s23_x_4) (decHints s23_P 77 [0x88103887bb0061091b758ab1861117b1,0x2558fb3219db48db044e9cb0483519da,0x42bfb31eb7942bfb04429eb1b32590a0,0x1b59034]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 39 = s23_d_5.length := by decide +kernel
def s23_d_6 : List (List Nat) := decSt W_tab 211 [0x164acf314,0x164acf31d,0x164acfdbc,0x16ad70d23,0x164acfa70,0x1b0c504,0x1b0be74,0x164acf30b,0x1af61cd,0x23eb8d9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelNA s23_T 6 s23_d_6 := levelStepA_fast (nl := 39) (nx := s23_x_5) (decHints s23_P 167 [0xd2bb1e022fa3cb18ab12171622201ea1,0x12f910d6eb311db31cb3100112109900,0x59150d15b121888930d7903a20d2bcb3,0x17a3b00070d100b960d5b106a115a000,0x8b0d2251b90d51b3b3bbb3e20088a80d,0x38bae0d9a837b8931b804a31280a589a,0x44b2baa82343b6a698b697b3811d301d,0xbba4b61d0a1b205b9b2a51d2a9b5e0ca,4]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 10 = s23_d_6.length := by decide +kernel
def s23_d_7 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelNA s23_T 7 s23_d_7 := levelStepA_fast (nl := 10) (nx := s23_x_6) (decHints s23_P 22 [0xeb089989b8b2087908887262cb229]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 8 := lowSearchA s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 9847881080217711530
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (1085102592571150095,8,[0,1,4,3]) := mkSliceA (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceDA := [(1085102592571150095,8,[0,1,4,3])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[1,3,8,13,15,21,27,31],[0,10,11,24,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,256,8192,32768,2097152,134217728,2147483648]
def s24_QM : List Nat := [1,1024,2048,16777216,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 63 8 6 64 4467856773185 281474976710655 s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_8 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_8 : LevelNA s24_T 8 s24_d_8 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x12fe0]) s24_cfg (LevelNA_nil s24_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 9 := lowSearchA s24_B s24_l_8 (by decide +kernel)

def s25_T : Nat := 9943818232882235903
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s25_B s22_B s22_L (by decide +kernel)
def s25_Z : List SliceDA := [(1085102592571150095,5,[0,1,3])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[0,1,2,3,4,5,6,7,8,11,15],[9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [1,2,4,8,16,32,64,128,256,2048,32768]
def s25_QM : List Nat := [512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 1 31 11 5 32 1162219258676257 36028797018963967 s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := decSt W_tab 211 [0x1b0be6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelNA s25_T 5 s25_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x6e0]) s25_cfg (LevelNA_nil s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 6 := lowSearchA s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 12154652442854555647
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,16,20),(3,16,24),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceDA := [(3689348814741910323,6,[0,2,3,4])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[1,8,14,16,18,19,21,27,29,31],[17,22,24,25,26,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,256,16384,65536,262144,524288,2097152,134217728,536870912,2147483648]
def s26_QM : List Nat := [131072,4194304,16777216,33554432,67108864,1073741824]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 63 10 6 64 18300341342965825 1152921504606846975 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := decSt W_tab 211 [0x2506874c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelNA s26_T 6 s26_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0xae0]) s26_cfg (LevelNA_nil s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 7 := lowSearchA s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 18101078730556219950
def s27_R : List Nat := [0,1,2,3,4,5]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,11,27),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (64424509455,5,[0,1,5]) := mkSliceA (w := 0) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SlicePropA s27_R s27_T (93823560602965,9,[5,2,3,1]) := mkSliceA (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SlicePropA s27_R s27_T (281470681808895,10,[2,3,0,5,1]) := mkSliceA (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SlicePropA s27_R s27_T (1085102592571150095,9,[0,4,3,5,1]) := mkSliceA (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SlicePropA s27_R s27_T (18446462603027742720,10,[3,0,5,2,1]) := mkSliceA (w := 16) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SlicePropA s27_R s27_T (2290649224,5,[3,4,2]) := mkSliceA (w := 3) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SlicePropA s27_R s27_T (14757395258967641292,9,[3,2,0,4,5]) := mkSliceA (w := 2) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SlicePropA s27_R s27_T (1085086035472220160,8,[0,3,5,1]) := mkSliceA (w := 16) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SlicePropA s27_R s27_T (365072220245,5,[5,2,1]) := mkSliceA (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SlicePropA s27_R s27_T (23925373025976320,5,[5,2,1]) := mkSliceA (w := 16) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SlicePropA s27_R s27_T (14757170082422194176,7,[3,0,2,5]) := mkSliceA (w := 18) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SlicePropA s27_R s27_T (225176545447116,7,[2,3,0,5]) := mkSliceA (w := 2) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SlicePropA s27_R s27_T (4222124651642880,5,[0,1,5]) := mkSliceA (w := 16) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_13 : SlicePropA s27_R s27_T (18374966859414961920,6,[0,2,5,4,1]) := mkSliceA (w := 8) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_14 : SlicePropA s27_R s27_T (150117696964744,5,[2,3,5]) := mkSliceA (w := 3) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_15 : SlicePropA s27_R s27_T (4294967295,9,[0,3,4,1,2]) := mkSliceA (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_16 : SlicePropA s27_R s27_T (5519032976645,5,[5,3,1]) := mkSliceA (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_17 : SlicePropA s27_R s27_T (12297829382473034410,7,[3,4,2,5,1]) := mkSliceA (w := 1) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_18 : SlicePropA s27_R s27_T (4919056694140731392,6,[2,3,5]) := mkSliceA (w := 18) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_19 : SlicePropA s27_R s27_T (75058848482372,6,[2,3,5]) := mkSliceA (w := 2) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_20 : SlicePropA s27_R s27_T (52428,5,[0,2,3]) := mkSliceA (w := 2) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_21 : SlicePropA s27_R s27_T (65535,8,[0,2,3,1]) := mkSliceA (w := 0) s27_B s23_B s23_L (by decide +kernel)
def s27_Z : List SliceDA := [(64424509455,5,[0,1,5]),(93823560602965,9,[5,2,3,1]),(281470681808895,10,[2,3,0,5,1]),(1085102592571150095,9,[0,4,3,5,1]),(18446462603027742720,10,[3,0,5,2,1]),(2290649224,5,[3,4,2]),(14757395258967641292,9,[3,2,0,4,5]),(1085086035472220160,8,[0,3,5,1]),(365072220245,5,[5,2,1]),(23925373025976320,5,[5,2,1]),(14757170082422194176,7,[3,0,2,5]),(225176545447116,7,[2,3,0,5]),(4222124651642880,5,[0,1,5]),(18374966859414961920,6,[0,2,5,4,1]),(150117696964744,5,[2,3,5]),(4294967295,9,[0,3,4,1,2]),(5519032976645,5,[5,3,1]),(12297829382473034410,7,[3,4,2,5,1]),(4919056694140731392,6,[2,3,5]),(75058848482372,6,[2,3,5]),(52428,5,[0,2,3]),(65535,8,[0,2,3,1])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_21
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,0),(0,4,3),(2,2,0),(0,6,3)]),(2,[(2,0,0),(0,5,4),(2,1,0),(0,7,4),(2,3,0)]),(3,[(2,2,0),(0,5,4),(1,6,0)]),(4,[(2,3,0),(0,5,4),(2,0,0),(0,7,4),(1,8,1)]),(4,[(2,3,0),(0,5,4),(2,0,0),(0,7,4),(2,2,0)]),(5,[(2,2,0)]),(5,[(2,0,0)]),(6,[(2,1,0),(2,4,0)]),(6,[(2,0,0),(2,4,0)]),(1,[(2,1,0),(0,4,3),(2,2,0),(0,6,3),(2,0,0)]),(4,[]),(7,[]),(8,[]),(9,[]),(10,[]),(6,[]),(2,[]),(11,[]),(12,[]),(13,[]),(14,[]),(0,[(1,1,0)]),(15,[(2,1,0),(0,5,3)]),(5,[]),(4,[(0,4,0),(2,0,0),(0,6,4),(2,2,0)]),(0,[(2,2,0)]),(1,[(0,3,2),(2,2,0),(0,5,3),(2,0,0)]),(6,[(2,0,0),(1,5,2)]),(4,[(0,4,0),(2,5,0),(0,6,4),(2,2,0)]),(1,[(0,3,2),(2,4,0),(0,5,3),(2,0,0)]),(6,[(2,1,0),(2,0,0),(2,4,0)]),(15,[(0,3,1),(2,5,0)]),(15,[(0,3,1),(2,4,0)]),(1,[(0,3,2),(2,4,0),(2,1,0),(2,0,0)]),(2,[(1,0,1),(1,5,3),(0,4,6),(2,7,0)]),(6,[(1,1,0),(1,5,4),(2,6,0)]),(13,[(2,4,0)]),(4,[(1,3,0),(1,5,2),(0,4,6),(2,7,0)]),(1,[(1,1,2),(1,4,0),(0,3,5),(2,6,0)]),(3,[(1,2,3),(0,4,5),(2,6,0)]),(0,[(2,1,0)]),(1,[(2,3,0),(2,2,0),(2,0,0)]),(4,[(2,4,0),(2,2,0)]),(2,[(2,1,0),(0,5,4),(2,3,0)]),(4,[(2,2,0)]),(15,[(0,3,4),(2,1,0)]),(15,[(2,3,0),(2,1,0)]),(4,[(2,4,0),(2,0,0)]),(15,[]),(3,[]),(15,[(0,3,1),(2,5,0),(0,6,3)]),(2,[(1,1,3),(0,4,5),(2,1,0),(0,7,4)]),(1,[(1,2,0),(0,3,4),(2,2,0),(0,6,3)]),(4,[(1,0,2),(0,4,5),(2,0,0),(0,7,4)]),(15,[(0,3,1),(2,1,0),(0,6,3)]),(4,[(2,4,0),(2,3,0)]),(16,[]),(4,[(2,4,0),(2,3,0),(2,2,0)]),(2,[(2,4,0),(2,0,0),(2,1,0),(2,3,0)]),(4,[(2,4,0),(2,3,0),(2,0,0),(2,2,0)]),(3,[(2,4,0),(2,2,0),(2,3,0)]),(15,[(2,3,0),(2,4,0)]),(1,[(2,3,0),(2,1,0),(2,2,0),(2,0,0)]),(4,[(2,4,0),(2,0,0),(2,2,0)]),(6,[(2,1,0),(0,5,0),(1,6,4)]),(1,[(2,1,0),(0,4,3),(0,5,2),(1,6,0)]),(15,[(2,4,0),(0,5,3)]),(1,[(2,1,0),(0,4,3),(2,0,0)]),(6,[(2,1,0),(2,0,0)]),(6,[(2,1,0)]),(6,[(2,0,0)]),(4,[(2,3,0),(0,5,4),(2,2,0)]),(2,[(2,0,0),(0,5,4),(2,1,0),(2,3,0)]),(3,[(2,2,0),(0,5,4)]),(4,[(2,3,0),(0,5,4),(2,0,0),(0,7,4)]),(15,[(2,4,0),(0,5,3),(2,1,0),(0,7,3)]),(4,[(2,3,0),(0,5,4),(2,0,0),(2,2,0)]),(3,[(2,3,0)]),(1,[(2,1,0),(0,4,3),(2,2,0),(2,0,0)]),(4,[(2,3,0),(2,0,0),(0,6,4),(1,7,1)]),(1,[(2,1,0),(2,2,0),(0,5,3)]),(17,[]),(4,[(2,3,0),(2,2,0)]),(2,[(2,0,0),(2,1,0),(0,6,4),(2,3,0)]),(6,[(2,1,0),(2,0,0),(1,6,2)]),(4,[(2,3,0),(2,0,0),(2,2,0)]),(4,[(2,3,0),(2,0,0),(0,6,4),(2,2,0)]),(3,[(2,2,0),(0,5,4),(2,3,0)]),(1,[(2,1,0),(2,2,0),(0,5,3),(2,0,0)]),(18,[]),(2,[(2,1,0),(0,5,4),(1,6,2),(2,7,0)]),(4,[(2,0,0),(0,5,4),(1,6,1),(2,2,0)]),(1,[(2,2,0),(0,4,3),(2,0,0)]),(1,[]),(4,[(2,0,0),(0,5,4),(1,6,1)]),(4,[(2,0,0),(0,5,4),(1,6,1),(2,7,0)]),(19,[]),(4,[(2,0,0),(2,2,0)]),(4,[(2,0,0),(0,5,4),(2,2,0)]),(6,[(1,0,4),(2,0,0)]),(1,[(0,3,1),(1,2,0),(2,2,0)]),(1,[(0,3,1),(2,2,0)]),(2,[(0,4,0),(1,1,3),(2,6,0)]),(3,[(1,2,3),(2,5,0)]),(6,[(1,0,4),(2,5,0)]),(4,[(0,4,3),(1,0,2),(2,6,0)]),(1,[(0,3,1),(1,2,0),(2,5,0)]),(1,[(0,3,1),(2,0,0)]),(20,[]),(4,[(0,4,3),(2,2,0)]),(1,[(0,3,1),(2,2,0),(2,0,0)]),(4,[(0,4,3),(2,0,0),(2,2,0)]),(3,[(2,2,0),(2,3,0)]),(1,[(0,3,2),(1,4,1),(1,5,0)]),(15,[(1,4,1),(0,3,5)]),(6,[(1,1,0),(1,5,4)]),(15,[(0,3,1),(1,5,4)]),(1,[(2,0,0)]),(3,[(0,4,2),(2,3,0)]),(15,[(1,4,1)]),(21,[]),(1,[(0,3,2),(1,4,1),(2,0,0)]),(6,[(1,1,0),(2,4,0)]),(2,[(0,4,1),(1,5,3),(2,6,0)]),(6,[(1,0,4),(2,1,0)]),(1,[(0,3,2),(1,4,0),(2,1,0)]),(15,[(0,3,1),(2,1,0)]),(15,[(2,1,0)]),(4,[(0,4,0),(1,5,2),(2,6,0)]),(1,[(0,3,2),(1,4,0),(2,5,0)]),(1,[(0,3,2),(1,1,2),(1,5,0)]),(15,[(0,3,1),(1,4,1)]),(1,[(0,3,2),(2,0,0)]),(1,[(0,3,2),(1,1,2),(2,0,0)]),(2,[(1,0,3),(2,5,0)]),(2,[(0,4,1),(1,0,3),(2,6,0)]),(2,[(1,1,3),(2,5,0)]),(2,[(0,4,1),(1,1,3),(2,6,0)]),(1,[(0,3,2),(1,2,0),(2,1,0)]),(1,[(0,3,2),(2,1,0)]),(4,[(0,4,0),(1,0,2),(2,6,0)]),(1,[(0,3,2),(1,2,0),(2,5,0)]),(2,[(0,4,1),(2,5,0),(2,3,0)]),(1,[(0,3,2),(2,4,0),(2,0,0)]),(15,[(2,4,0)]),(1,[(0,3,2),(2,1,0),(2,0,0)]),(1,[(2,1,0),(2,0,0)]),(4,[(0,4,0),(2,2,0)]),(1,[(2,2,0),(2,0,0)]),(1,[(0,3,2),(2,2,0),(2,0,0)]),(6,[(1,1,4),(2,0,0)]),(1,[(0,3,2),(1,1,0),(2,4,0)]),(6,[(1,1,4),(2,5,0)]),(1,[(0,3,2),(1,1,0),(2,5,0)]),(1,[(0,3,2),(2,4,0),(2,1,0)]),(15,[(0,3,1),(2,5,0),(2,4,0)]),(4,[(0,4,0),(2,5,0),(2,2,0)]),(1,[(1,1,2),(0,3,4),(1,5,0)]),(1,[(1,1,2),(0,3,4),(2,0,0)]),(3,[(2,4,0)]),(1,[(1,1,2),(2,3,0)]),(2,[(1,0,1),(1,5,3),(0,4,6)]),(2,[(1,0,1),(1,5,3),(2,4,0)]),(15,[(1,4,1),(2,3,0)]),(1,[(1,1,2),(1,4,0),(0,3,5)]),(3,[(1,2,3),(0,4,5)]),(1,[(1,1,2),(1,4,0),(2,3,0)]),(3,[(1,2,3),(2,4,0)]),(1,[(1,1,2),(1,4,0),(2,2,0)]),(15,[(1,4,1),(2,1,0)]),(2,[(1,0,1),(1,5,3),(2,6,0)]),(1,[(1,1,2),(1,4,0),(2,5,0)]),(15,[(1,4,1),(2,5,0)]),(6,[(1,1,0),(2,0,0)]),(1,[(2,3,0),(2,2,0)]),(6,[(1,1,0)]),(1,[(1,1,2),(2,3,0),(2,2,0)]),(6,[(1,1,0),(2,5,0)]),(1,[(1,1,2),(2,3,0),(2,4,0)]),(1,[(2,3,0),(2,0,0)]),(2,[(1,0,1),(2,4,0),(2,3,0)]),(3,[(2,4,0),(2,3,0)]),(1,[(1,1,2),(2,3,0),(2,0,0)]),(2,[(2,1,0),(0,5,4)]),(1,[(1,1,2),(2,2,0),(0,5,3)]),(1,[(1,1,2),(2,2,0),(2,0,0)]),(1,[(1,1,2),(2,4,0),(0,5,3)]),(1,[(1,1,2),(2,4,0),(2,0,0)]),(3,[(0,4,3)]),(2,[(1,0,3),(0,4,5),(1,6,1)]),(1,[(1,1,0),(0,3,4),(1,5,2)]),(4,[(1,3,2),(0,4,5),(1,6,0)]),(3,[(0,4,3),(1,5,2)]),(15,[(0,3,4),(1,5,1)]),(15,[(0,3,4),(2,5,0)]),(2,[(1,0,3),(0,4,5),(2,6,0)]),(1,[(1,1,0),(0,3,4),(2,5,0)]),(3,[(0,4,3),(2,5,0)]),(3,[(0,4,3),(2,2,0)]),(2,[(1,0,3),(0,4,5),(2,1,0)]),(4,[(1,3,2),(0,4,5),(2,0,0)]),(1,[(1,1,0),(0,3,4),(2,2,0)]),(1,[(1,1,0),(0,2,4),(1,2,4)]),(15,[(0,1,4),(1,1,4)]),(6,[(1,1,4),(0,0,5)]),(15,[(0,1,4),(2,3,0)]),(1,[(1,1,0),(0,2,4),(2,3,0)]),(15,[(2,1,0),(1,5,4)]),(4,[(1,3,2),(2,4,0)]),(3,[(2,4,0),(2,2,0)]),(2,[(1,0,3),(2,4,0),(2,1,0)]),(4,[(1,3,2),(2,4,0),(2,0,0)]),(1,[(1,1,0),(2,3,0),(2,2,0)]),(2,[(1,0,3),(2,4,0),(2,5,0)]),(1,[(1,1,0),(2,3,0),(2,4,0)]),(2,[(1,0,3),(2,1,0),(0,6,4)]),(1,[(1,1,0),(2,2,0),(1,5,1)]),(1,[(1,1,0),(2,2,0),(0,5,4)]),(15,[(2,1,0),(0,5,4)]),(4,[(1,3,2),(2,5,0)]),(2,[(1,0,3),(2,1,0),(2,5,0)]),(4,[(1,3,2),(2,0,0),(0,6,4)]),(1,[(1,1,0),(2,2,0),(0,5,3)]),(15,[(2,4,0),(2,1,0)]),(4,[(1,3,2),(2,0,0),(2,5,0)]),(1,[(1,1,0),(2,2,0),(2,4,0)]),(3,[(1,3,4)]),(3,[(2,3,0),(1,3,4)]),(2,[(1,0,3),(2,5,0),(0,6,4)]),(1,[(1,1,0),(2,4,0),(0,5,3)]),(3,[(2,3,0),(0,5,4)]),(15,[(2,4,0),(1,1,4)]),(3,[(2,3,0),(1,2,3)]),(2,[(1,0,3),(2,5,0),(1,6,1)]),(1,[(1,1,0),(2,4,0),(1,5,2)]),(3,[(2,3,0),(1,5,2)]),(2,[(1,1,3),(0,4,5),(1,6,0)]),(2,[(1,1,3),(0,4,5),(2,6,0)]),(2,[(1,1,3),(0,4,5),(2,0,0)]),(2,[(1,1,3),(0,4,5),(2,1,0)]),(4,[(1,0,2),(0,4,5)]),(1,[(1,2,0),(0,3,4),(1,5,1)]),(4,[(1,0,2),(0,4,5),(2,6,0)]),(1,[(1,2,0),(0,3,4),(2,5,0)]),(1,[(1,2,0),(0,3,4),(2,1,0)]),(4,[(1,0,2),(0,4,5),(2,0,0)]),(1,[(1,2,0),(0,3,4),(2,2,0)]),(2,[(1,1,3),(2,4,0),(2,0,0)]),(1,[(1,2,0),(2,3,0),(2,1,0)]),(1,[(2,3,0),(2,1,0)]),(4,[(1,0,2),(2,4,0)]),(2,[(1,1,3),(2,4,0),(2,1,0)]),(4,[(1,0,2),(2,4,0),(2,0,0)]),(1,[(1,2,0),(2,3,0),(2,2,0)]),(2,[(1,1,3),(2,4,0),(2,5,0)]),(4,[(1,0,2),(2,4,0),(2,5,0)]),(1,[(1,2,0),(2,3,0),(2,4,0)]),(2,[(1,1,3),(2,0,0),(0,6,4)]),(1,[(1,2,0),(2,1,0),(0,5,3)]),(1,[(2,1,0),(0,4,3)]),(1,[(1,2,0),(2,1,0),(2,2,0)]),(1,[(2,1,0),(2,2,0)]),(2,[(1,1,3),(2,0,0),(2,5,0)]),(4,[(1,0,2),(2,3,0),(2,5,0)]),(1,[(1,2,0),(2,1,0),(2,4,0)]),(2,[(1,1,3),(2,1,0),(0,6,4)]),(1,[(1,2,0),(2,2,0),(0,5,3)]),(4,[(1,0,2),(2,0,0),(0,6,4)]),(2,[(1,1,3),(2,5,0),(1,6,0)]),(2,[(1,1,3),(2,5,0),(0,6,4)]),(1,[(1,2,0),(2,4,0),(0,5,3)]),(4,[(1,0,2),(2,5,0),(0,6,4)]),(4,[(1,0,2),(2,5,0),(1,6,3)]),(4,[(1,0,2),(2,5,0)]),(1,[(1,2,0),(2,4,0),(1,5,1)]),(1,[(1,2,0),(2,4,0),(1,5,0)]),(1,[(2,3,0),(2,1,0),(2,2,0)]),(4,[(2,4,0),(2,3,0),(2,0,0)]),(15,[(2,3,0),(2,4,0),(2,1,0)]),(1,[(2,3,0),(2,1,0),(2,0,0)]),(6,[(2,0,0),(1,5,1)]),(1,[(2,3,0),(2,2,0),(1,5,1)]),(6,[(2,0,0),(1,5,4)]),(1,[(2,3,0),(2,2,0),(1,5,0)]),(6,[(2,1,0),(0,5,0)]),(1,[(2,1,0),(0,4,3),(0,5,2)]),(2,[(2,0,0),(0,5,4),(1,6,1)]),(6,[(2,1,0),(1,5,0)]),(1,[(2,1,0),(0,4,3),(1,5,2)]),(2,[(2,0,0),(0,5,4),(1,6,3)]),(6,[(2,1,0),(1,5,4)]),(1,[(2,1,0),(0,4,3),(1,5,0)]),(1,[(2,1,0),(0,4,3),(2,2,0)]),(4,[(2,3,0),(0,5,4),(2,0,0)]),(15,[(2,4,0),(0,5,3),(2,1,0)]),(1,[(2,1,0),(2,2,0),(2,0,0)]),(4,[(2,3,0),(2,0,0),(0,6,4)]),(15,[(2,4,0),(2,1,0),(0,6,3)]),(1,[(2,2,0),(0,4,3)]),(4,[(2,0,0),(0,5,4),(1,6,2)]),(2,[(2,1,0),(0,5,4),(1,6,3)]),(2,[(2,1,0),(0,5,4),(1,6,0)]),(1,[(2,2,0),(0,4,3),(1,5,1)]),(1,[(2,2,0),(0,4,3),(1,5,0)]),(1,[(2,2,0),(1,4,1),(2,0,0)]),(4,[(2,0,0),(0,5,4),(1,6,3)]),(4,[(2,0,0),(0,5,4)]),(2,[(0,4,0),(1,1,3)]),(1,[(0,3,1),(1,2,0)]),(3,[(1,2,3)]),(15,[(0,3,4)]),(6,[(1,0,4)]),(4,[(0,4,3),(2,0,0)]),(3,[(2,2,0)]),(6,[(2,4,0)]),(1,[(0,3,2),(1,4,1)]),(2,[(0,4,1),(1,5,3)]),(15,[(0,3,1)]),(1,[(0,3,2),(1,4,0)]),(4,[(0,4,0),(1,5,2)]),(1,[(0,3,2),(1,1,2)]),(1,[(0,3,2),(1,1,0)]),(6,[(1,1,4)]),(3,[(0,4,2)]),(2,[(0,4,1),(1,1,3)]),(1,[(0,3,2),(1,2,0)]),(4,[(0,4,0),(1,0,2)]),(2,[(0,4,1),(2,5,0)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(4,[(0,4,0),(2,5,0)]),(1,[(0,3,2),(2,4,0)]),(1,[(1,1,2),(0,3,4)]),(1,[(1,1,2),(1,2,0)]),(1,[(1,1,2),(1,4,0)]),(1,[(1,1,2),(2,2,0)]),(1,[(1,1,2),(2,4,0)]),(1,[(1,1,2),(2,0,0)]),(2,[(1,0,3),(0,4,5)]),(1,[(1,1,0),(0,3,4)]),(1,[(1,1,0),(0,2,4)]),(15,[(0,1,4)]),(2,[(1,0,3),(1,1,5)]),(1,[(1,1,0),(1,2,4)]),(1,[(1,1,0),(2,3,0)]),(15,[(2,3,0)]),(1,[(1,1,0),(2,2,0)]),(4,[(1,3,2),(2,0,0)]),(1,[(1,1,0),(2,4,0)]),(2,[(1,1,3),(0,4,5)]),(1,[(1,2,0),(0,3,4)]),(2,[(1,1,3),(1,0,5)]),(1,[(1,2,0),(1,1,4)]),(1,[(1,2,0),(2,3,0)]),(1,[(1,2,0),(2,1,0)]),(4,[(1,0,2)]),(2,[(1,1,3),(2,1,0)]),(4,[(1,0,2),(2,0,0)]),(1,[(1,2,0),(2,2,0)]),(1,[(1,2,0),(2,4,0)]),(4,[(2,3,0),(2,0,0)]),(4,[(2,0,0)]),(1,[(0,3,1)]),(1,[(0,3,2)]),(4,[(0,4,0)]),(1,[(1,1,2)]),(1,[(1,1,0)]),(1,[(1,2,0)]),(1,[(2,3,0)]),(4,[(2,4,0)])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[[]],[1,2,3,5,9,15,18,19,21,27,31,32,33,36,40,46,47,52,56,59,62],[0,4,6,7,8,11,14,16,23,24,26,30,34,35,39,43,51,54,55,58])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,512,32768,262144,524288,2097152,134217728,2147483648,4294967296,8589934592,68719476736,1099511627776,70368744177664,140737488355328,4503599627370496,72057594037927936,576460752303423488,4611686018427387904]
def s27_QM : List Nat := [1,16,64,128,256,2048,16384,65536,8388608,16777216,67108864,1073741824,17179869184,34359738368,549755813888,8796093022208,2251799813685248,18014398509481984,36028797018963968,288230376151711744]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 371 1048575 21 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,13,24,26,20,41,50,71,16,49,14,128,12,109,7,9],[17,121,78,23,11,318,18,69,145,21,15,19,70,160,299,32],[119,82,97,94,176,330,149,175,57,47,33,312,8,120,46,116],[6,105,74,81,310,67,307,323,133,224,153,62,99,100,161,283],[125,135,311,315,1,137,151,182,262,147,250,45,281,314,28,118],[140,335,347,364,104,64,68,166,260,31,102,350,355,95,113,293],[296,324,329,338,349,366,374,117,208,210,277,300,354,360,368,372],[93,123,146,189,371,373,42,379,380,385,392,98,124,127,168,180],[317,339,367,22,383,384,391,111,115,399,280,322,345,346,36,375],[48,378,381,388,92,184,414,423,340,351,376,44,377,387,393,394],[395,108,162,396,398,407,205,417,424,426,432,369,35,43,382,389],[390,88,96,126,163,164,397,400,174,401,178,402,403,408,418,420],[421,425,427,428,430,437,237,454,467,287,290,495,301,337,342,362],[3,61,138,406,410,412,413,415,416,419,422,429,431,434,435,436],[238,239,240,241,248,456,457,258,460,461,263,269,468,470,288,483],[491,494,496,498,500,509,510,511,517,525,325,343,357,359,363,2],[51,73,386,76,80,85,91,103,114,129,130,136,143,144,148,155],[173,181,405,409,411,217,218,221,433,438,236,446,449,450,451,452],[455,252,255,458,463,464,274,469,285,291,482,487,489,490,493,497],[501,502,513,514,515,519,521,523,528,308,316,319,328,333,336,52],[59,84,101,132,139,170,171,404,195,196,198,199,200,211,214,216],[439,440,441,229,443,234,444,445,447,448,453,251,459,462,261,465],[466,471,473,474,475,476,478,479,480,484,485,486,295,488,492,298],[499,503,504,302,303,505,304,507,508,512,306,516,520,522,524,526],[527,529,309,332,341,344,352,356,4,5,38,40,53,55,56,65],[75,83,86,87,90,107,122,131,141,142,152,154,157,158,165,167],[169,172,190,191,192,197,202,206,213,215,219,222,223,226,442,230],[231,235,242,243,244,245,246,247,249,253,254,256,257,259,265,266],[267,270,271,273,275,279,282,284,472,477,481,297,506,305,518,530],[320,321,326,331,334,353,358,531,538,540,548,549,550,554,556,365],[10,25,27,29,30,34,37,39,54,58,60,63,66,72,77,79],[89,106,110,112,134,150,156,159,177,179,183,185,186,187,188,193],[194,201,203,204,207,209,212,220]]
def s27_d_5 : List (List Nat) := decSt W_tab 211 [0x24a9276be3d,0x24a9306c331,0x2c7cb2ed4,0x25b162383]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelNA s27_T 5 s27_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelNA_nil s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 4 = s27_d_5.length := by decide +kernel
def s27_d_6 : List (List Nat) := decSt W_tab 211 [0x24a92aff6ef,0x1e8bfa6a2b8,0x24a92cb1062,0x1e8c6621cc9,0x1e376b8fe00e7,0x1e3cf7f1a64eb,0x24afebc5b29,0x24abcaa3b4f,0x24aa6429cce,0x7ffad9fad7a,0x1e844f8eeb0,0x24abd379775,0x1aa31b87d60d,0x24a9228ad43,0x1e84475cb89,0x24a9211944d,0x24a9cca1048,0x1e76238f52a,0x2c7b82958,0xcf1915035a1,0x24f53ff9c,0x24a91ac51cc,0x1e7da0b0727,0x24a91ac51d0,0x1e7da0b0a73]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelNA s27_T 6 s27_d_6 := levelStepA_fast (nl := 4) (nx := s27_x_5) (decHints s27_P 29 [0x3dc1dd4d83bc1dc1d06f888880008c4d,0x8d4d7dd886b07dd7dd16fe3de]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 25 = s27_d_6.length := by decide +kernel
def s27_d_7 : List (List Nat) := decSt W_tab 211 [0x1e3766d671a75,0x1e3766c47c317,0x1e376e26c81fb,0x1e376ba1e0b72,0x1e376e272997d,0x1e3766d678e21,0x1e395cf299dd9,0x1e376e26c9188,0x1e375fa9dbd42,0x1e39ae2bdc894,0x24a92afdfdb,0xaab1ac6c4129e,0x1e8bf985e9b,0x1e376e27299b8,0x1e375fa9dbd5e,0x1e3b61d35967f,0x1e376e26c9187,0x1e376e2cc4cbc,0x24a92b80ae6,0xaab1ac6be0adb,0x1e8ba9ff8e2,0x1e7ce5678a1,0x1e3766d671ab1,0x18e82989ceac23c,0x7804598afc47c49,0x18e7a9c2c2270c2,0x1e3766d671a1a,0x1e376e29490b6,0x919cefb51994a,0x1e3766d66748f,0x19a6eab65f39c,0x19271c5707099,0x19a6eabee82d9,0x3f0664b6ee8dd4,0x19271c5f8fd5d,0x1e39b6fd8cca2,0x1e3766d80eabe,0x1e39b58e2f444,0x1e3766d66b0a8,0x1e376e26cc06c,0x1e3767ad76317,0x1e381f5f8cc1a,0x1e389cf6e7955,0x919cf12488b8d,0x1e389cf6e4904,0x4667543e3c12785,0x556b2ac36d3eb,0x1e3766d66747e,0x556b2ba2404a6,0x1e376e1e3f60f,0x1e376e1e3f5ed,0x1e395ce9b9b3f,0x556b2ac3fa989,0x561593418e730,0x209d3fe61e25fb,0x556b2ac2564bc,0x1e3767ad7430f,0x556b2acb49298,0x556b2c16c15e0,0x5615934a6e19d,0x209d3fe6ac2068,0x556b2ba24aa55,0x556b2acb4929c,0x556b2c16c15e4,0x5615934a6e1a1,0x209d3fe6ac206c,0x1e376e26c852a,0x556b2ba24aa89,0x556b2abc560e9,0x1e381f5de5376,0x1e376e26c81ff,0x15f40d6605b868,0x1e395cf2996fd,0x1e3766d678ad5,0x1e3766d671ab3,0x1e399804f86fd,0x1e3766d66a7c1,0x1e376b8ff5d5c,0x1e3766c47f949,0x1e376e26cb75b,0x1e3760ada996a,0x24a92c381f1,0x56f100ad26cee71,0x697bc1a96882f,0x1e3766bbf370a,0x1e3769914fb20,0x1321b82b0ec45c,0x6b0142dd914ed,0x1e3766c47cd8b,0x3ff72bca94a0ac,0x697bc1b1f1e04,0x1e3766c47ccdf,0x697bc1b1f1424,0x1e3766c47c345,0x1e376ddf3ce32,0x1e3766d678a02,0x1927068989ff4,0x1e75dbd8b9d,0x1927cda893975,0x19bf42c8893a8,0x2d77e09d6266c9,0x3729d98e41e1,0x1e399f554f82a,0x15f46fb2088590,0x19270d92c5762,0x1e399f554f7e5,0x1e3766c47cd8e,0x1afbb45ae8b35,0x15f46fb1788f2d,0x1e3766c47cd8f,0x1e3766c47cd1d,0x24a921a6926,0x19270d92c1e83,0x1e375f59fe952,0x24a9107ec61,0x2c7a9e53b,0x1e7ce510a2c,0x1e3766c560705,0x24a921b1983,0xaab1ac62f4c46,0x19270d923fae3,0x1e3760159e5fc,0x24a91994c50,0xaab1ac59f4c45,0x1920f06134cfa,0x24a91994c54,0xaab1ac59f4c49,0x1e7ce48e68c,0x1e3766d674254,0x19271c606fb6b,0x1e37682200b3b,0xaab1ac630a8fa,0x1e3766d674258,0x19271c606feb7,0x19282da6785fd,0x2dc822f9463dd5,0x19271c628ed28,0x1e387f6db61c6,0xaab1ac6beb4a1,0x1e381f6fdbaed,0x13221a77a19f68,0x1e376e28dcb65,0x192d2452f74b6,0x24a92aa87a3,0x1e8bb2be714,0x1e376e26cf459,0x1a0e610c1a7c0,0x1e376e26c8254,0x19bf42d1122e5,0x1e387f6db61ca,0xaab1ac6beb4a5,0x24a92aa87a7,0x1e8bb2bea60,0x1e376e26cf45d,0x1a0e610c1ab0c,0x1e376e26c85a0,0x2dc822f9d43842,0x1e376e26d26a0,0x192d26129b031,0x1e376e26d2773]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelNA s27_T 7 s27_d_7 := levelStepA_fast (nl := 25) (nx := s27_x_6) (decHints s27_P 463 [0xc4d5b817b129842a3b298882bc9888c9,0x1b2a2b2a3331b211e888b974d74d17b1,0x37911e3bbfe3de3d1b5dd4d1cb811129,0xd848d48dc9313d887a03333b333b332b,0xf2b1e66d2b48d66dc926f876d0b48d66,0x47d60d28932d237d38e4d2a510448d26,0xc980960d04440402819e9810d10d2a22,0xb71f96d871f44140f4d298dd88c9196d,0xd02adb548d36f1b71ff4d8dd46f20,0x13d81cfc96c94b4b0f4d05dab005d00d,0x2d58d81f3cf310d31d581f13d9ad82cf,0xd4960068d8d0da6d0076f876f4e000dd,0x80068d03a0f9d5d64b80dab0c5de2d40,0x9dd13d5cf15d15d00c1d84a05d008000,0xf9000886f1e080a0d3a57d0a0d3aadd,0x8d886f3a078dc1dc1da0da0db6d0c1d7,0xf93a0c1dc1d3a80c5dbdd3a80c1dc1d8,0xdd6cfe5d13db6de5dbdd80c1dc1d7f98,0xb0db5dd5d5b9dd13d7cf79a9013d9dd9,0xd80db0db0d80d80d8b0d1e80db0d80d,0xdddb5db0db0d57dcddcdd91f315d96f8,0x6d8a6f67df967db0dddd25d180d0eb0d,0xdb0dddd77d480d0eb0d78dddd8adcddb,0xfdb6b013d91f98de5d13d8b6f3b88d87,0x4d74d8eddc4dc6fba298884b91f13d8c,0x3bc6dc6da8da8d153d4294332d2632d8,0xe69c6d0e69edd25d6918a8d0e69a8d69,0xdaa153d69835d79184d67d696921c6d0,0x4c6d1e69c6d69edd77d6948a8d1e69a8,0x35d60d8b10441d791184d87d69692]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7 := toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7 : 160 = s27_d_7.length := by decide +kernel
def s27_d_8 : List (List Nat) := decSt W_tab 211 [0x697bc1b27e403,0x56f100ad1566735,0x1e3766c5092de,0x19270e0674fb0,0x1e7d58c3b59,0x1735792193cbcd,0x1928864206ec9,0x18e7a9c2c00794a,0x132dedd9b01ac118,0xebe7970af846b,0xebe79713edb77,0xc26fe17e1c97b79,0x1e3766d671a24,0x919cefb524659,0x19a6eabf496f9,0x13248612eb9066ea,0x783b8d4ef11eadc,0x18e7a9c2c00792d,0x18e7a9c2c00792e,0x784f9de5e9bd4c0,0x697bc1c3e6b40,0x697bc1b252c5e,0x56f100b47786da2,0x1e376e272994b,0x19271c5f8c6f7,0x19270de29f2b1,0x24a92afce8c,0x192d23e729b87,0x1735792221cd9e,0x1a576942f9f50,0x132dedd9b0a8c2e9,0xebe79713edb8a,0xebe7970259ca8,0xc26fe1856d4fabc,0x1e376e2729967,0x13248612ec1e68bb,0x556b2acb4815c,0x466754458cca6b5,0x1e376e272994a,0x192d23e72ab30,0x24a92a9c6c9,0x24a918b18ae,0x1e8bb1db2a0,0x1e7d34ede5a,0x41d8b9f1e4dc15,0x19271c65d3c3d,0x18e82989ceae15e,0x56f101482e28a77,0x18e82989ceaf2ad,0x78045a2603a184f,0x7804598afc4acba,0x1e3766d674a8b,0x919cefac443bf,0x919cefb523ef5,0x1e3766d671a3a,0x1e3801e6a0bab,0x1e3766d66749a,0x19a6e36e8720b,0x1e3801e6ab15a,0x19a6eabee7f8d,0x1e3766d671a46,0x19271c5f8fc8a,0x4667568ceae923f,0x18e7aaf18fc48bc,0x7804598afc49c3e,0x4667543e3c127a8,0x466754458e107ed,0x18e7a9c2c14da7b,0x18e7a9c2c154f68,0x18e9909cda99ae2,0x1e39b585484d4,0x18e7a9c2c14dab1,0x1e3766d671a3d,0x18e7a9c2c14da65,0x1e376e286fa82,0x783b8d5060830d9,0x919cf12488c56,0x4667543fab773f4,0x18e7aaf18fc28b4,0x1e376845d6689,0x4667543e3c157f6,0x783b8d4ee83e842,0x783b8d4ef11e378,0x7804598afc47c36,0x4667543e3c127a5,0x4667543e3c081b1,0x556b2acb3db9e,0x4667543e3c081c7,0x1e3766d66745c,0x4667543e3c12760,0x556b2ac36d4b4,0x4667543e3c12794,0x1e3766d671a29,0x18e7a9c2bfa61c1,0x466754458c68f37,0x556b2acb4814d,0x556b2ba24aa51,0x466754458c68f6b,0x1e376e26c8200,0x466754458c68f49,0x1e376e26c81de,0x4667543e3c12793,0x466756344f5a973,0x18e7a9c2bfa7404,0x1e3766d671a28,0x18e7a9c2bfa7455,0x18e94794a419ab6,0x1e395ce9b9c08,0x56f100afc6ccb1f,0x7804598afc49b6b,0x56f100ad26cee89,0x56f100ad16762de,0x56f100b478c20f0,0x18e7a9c2c142c93,0x18e7abec9dd862b,0x1e3769766f6c8,0x18e7a9c2c142cbd,0x1e3766d671a32,0x1e3766c618e87,0x18e7a9c2c142c7c,0x1e376e2864c99,0x56f100ad26d1ee2,0x784f9de5e0dd226,0x697bc1bae6e76,0x56f100ad26c489d,0x697bc1c3dc582,0x56f100ad26c48b4,0x1e3766d66745d,0x697bc1baf142d,0x697bc1b1f1420,0x56f100ad14d9752,0x1e3766c47c2fb,0x697bc1c3e6b31,0x56f100afe1ad040,0x1e3766d671a52,0x18e7ac02c4ba12a,0x1e3769914fbe9,0x1321b82b0f6a07,0x1e3766bbf36f3,0x24a91027c42,0x1e844705822,0x1e3767ad89ece,0x13221a771392df,0x19271c5702b5d,0x1e381f6fd03ef,0x13221a77a0e86a,0x1e8ba951706,0x1e3766c47cd0d,0x1e399f5e4ee0e,0x15f46fb2088556,0x1e3766c47ccc8,0x24a918b1217,0x1e844f8edf7,0x1e3766c47c2e8,0x19270d923f797,0x1e375f597c215,0x24a918b0837,0x1e7ce48e340,0x1e3766d672b40,0x8cb07115a1b34c7,0x14bb3c62bff1484,0x1e3766d672b44,0x24a921c64e8,0x18e7aad4069305e,0x1e37682200b26,0x8cb07115a1b34cb,0xaab1ac630a8e5,0x19271c5f8ba9a,0x1e3766d67546f,0x1927cda89df20,0x1e3766d6794b9,0x1e376e27ac5e9,0x24a92aa708f,0x18e891076c35221,0x1e387f6db5077,0x8cb0711cf209ca2,0xaab1ac6bea352,0x1e381f6fda99e,0x13221a77a18e19,0x192d2396d50cf,0x24a92aa7093,0x1e387f6db507b,0xaab1ac6bea356,0x1e8bb1da643,0x1e376e29cb7a2,0x19bf42d111f99,0x1e376e2d1b4a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelNA s27_T 8 s27_d_8 := levelStepA_fast (nl := 160) (nx := s27_x_7) (decHints s27_P 3642 [0xd0a1f21e0751d1e0a1f8a1f02002051d,0x9260d098c2d61aaafdd03a260d60d051,0x260d60dfdd90d8c2d2bfdd0349499cfe,0xa9297d60d60d260d60dfdd60d8c2dd6f,0x3f5d03f5d333792e3f5d3acf33592793,0x797963d3bcf3337979333f5d7e60d379,0x3f5df5d260d060d7979363d33f5df5d3,0xeb1e00906d0009aba0ed0f5d3797963d,0x2d19f3dc4df3d0000b0edc9fb0fb0eb0,0x1332d9999350d221e8a33f3d28a8a327,0xd102007a45d7a45d2a209193338a8e6f,0xd4e04a20d20d00b8d00db8d0600081,0x2e12112151d74d20d0081db8d24900d0,0x92d4d55d1051d121e100029855d55d10,0x9c91ed89fbeb09e3d81949aba45d7a12,0xd27a7a45d7a1ed7a90d7a90d4b45d13c,0x900970d1e01aaaf6f07a45d874d90d2e,0x8a3201d2b1f76db1f0070d0f6f2ae90e,0x920338a94d3ccf13595938a328a8a3a9,0x1008d1d2a22fb8a91da947d127d15909,0xd7a1051d121e1002977a101e12119141,0xd0c1f21e04a20d000c1f8c1f1e081d96,0x5d00990d2691aaaaad1292f4d20d081,0xf207f90d90d39aad2baad132a2a07fe9,0xb93272d7a7afb7a55daadf4d90d96d17,0x2134ed4e3794b3369332d32d399233a9,0x4d30e8a40da98a20d20d0a5b333795ed,0x340d3a4d203a4d1e340d312d333a4d3a,0x4110084e108e168d4811000971a6d113,0xd7932323b855d255dc5d56f11001e109,0x793dcf211e3ea2e36936ed335938a2c5,0xd00ed2ae90e9000970d1e01aaa0ed033,0x8a328a8a38a8a3201d2f3dd5df3d0070,0xe12112151d1100338a94d3e6f1359593,0xe081d7a7a1051d121e10002977a7a101,0x81d0b8d21e04a20d20d1e0b8dcbb8d2,0xde9add00990d29b1aaa45d129215d20d,0xa1ed7a90d90d7a7a45d4b45d132a2a1e,0x7f01000e1d05907a45d15d90d7a2ed27,0xa0257d7a00e1d27f2810007e1d006912,0xfb8a37f3ed08a2ae92fb0921db6d11aa,0x20d3ed20d21d57d37f220d20d8a21d8a,0xe36936ed335938ac5d793201d7a6b27a,0x188d8dd8110078d1133795ed11e34ed2,0x7e0f92e0e5d8dd11001e1771100801fe,0xd001000f9f90007ed7ed000f9f92e0f9,0xb9e5d7935ed7e7a25decf00f9f97ed7e,0xf337979379793694ed3693797947f1e3,0x8a7e20d4ed325d379795ed6927a17a47,0x33a4d3a4da4d340d40da4d31e8a40d2e,0xd340d40d25d3a4da4d220d020d40d40d,0xeb0006060001906d06d0009aba57f0a4,0x72d19367d06d00070d57fc9fb0fb0eb0,0xe8a330e8a32d99993a9220bf3d228a32,0x70d22595a5900d4216338a94d3fcf030,0xda7d400061d8c8d77da7d400d401661d,0x7d4090970df3d6670d1ba7d70d9aba87,0xba7df2df2d06d70d40e70d019c98989a,0xbc8d70d090e806da7dc7df2d70d8b7d1,0xd16d877f02ae9c8de9c8d65d65d1aaa2,0x87f0810104c7d004187f040004f8d8c8,0xf04c9c948944c2d40949aba4d1f0016d,0xf4c2df8d66d97f04c2d4e1f76dc2d8e1,0x55fa1e569509d09d709d55a555a50be1,0x2a5e95a5551aaa50919d5550df1ca16d,0xd94d2d8d39d5551df0ca2e50e29d522a,0x58d59599ed9ed0e89ed275d94d94d294,0x43e0413a4604649ed819df1d2df50dca,0xa949d39349d00009d3df44029d6d1000,0x33319d4df50d13ea1e3793336933a933,0xd5df45e0f1f19c9c90bfb04049a9a4ba,0x32d399a93332aed272d198edaed00029,0xad2100299bad633339d6df50d05e332d,0xb4da92d7d09e1d021d09195900b4d2b,0xd0906d0e70d8a7f9aba59259d70d59d,0xf447df70db7f019c9898944c7f464647,0x989411902f621dbed9aba21d2d7d2ba7,0x2f21dd7f2802f22f22f2e21d812f819c,0xade1d14832f410c7fced1402f12fcad2,0x1de1d60d03981390060d0b42f6919dfd,0xad1e060d832fe1dcade7f260d32f60de,0x9e7da914e6d5afadbdf000e6dadf00e,0xe5cdf1f7f55a22ae95525a51aaa0ee7d,0x4d91d140459e6d1bead70d029926f7f1,0xf1bde1d16d5814d569dddf0bfad10490,0x54b514d69fa0b52fe1d7e1de1d579ded,0x31d1aaa21d095a289d10d814d08f025b,0x31df1df1d862f0e21d5af1d2ae92bd52,0x8d49f6d231d62f89d31d18f0a262f31d,0x190060ced0018dded04172fa0d099d40,0x9aba44919a9d04d006f7dded00019190,0xd444e0eed0819c9c90bfb04191946094,0xa8b9dfed63dfdfa9d411428f00069dee,0xb72f7bd46bd38f80fd1438f84bd4c9d3,0x972fa0de1d48f281a0d01b71ee1d6915,0x393903900dad082fded01fd0028dd9db,0x90417469101fd3a3992f04d001bdded0,0x8f0079deed04000eed2e040129294b13,0xd1e0c1bd9d03813911d7a2f691140392,0xfed11d89d58f0a011d363dfed63d3bfe,0xbad0d21d4e0c80d19946d7d093e0c21b,0x8f88f0e21d8b2fd0d68fc98941280d9a,0xf88e0cd0db2fa2fd0d21d78f2b2fd0d8,0x44d2f09e2f47d88d2f9aba91da9c2fc2,0x2f042fd2bd98f819c989894442fd1946,0x8bd90d0b291959000e9d02992f2d0bd,0xdf2d8b55dbbd2409abd4124199bd81d0,0xd70df3d606d70d3be9d9aba592e9df3,0x3be9d019c98989e9d4090970df2df2d7,0x3f9aba8bd7abbd24f3de9d8f2ff2d70d,0x90d4b8bd119c9c9b8f89fbeb0913f640,0x8bd84fd90dc8f27a8bdb8f7a90d90d7a,0xbd0a0020d4b9bd80d00df2d81d6f2d7a,0xf220d9bd20d81d81d20d04a4900d00d9,0xabd4141bbd409eb20d9bd6fd81d4fdd8,0x811abd3fd05babd6912e8f7fd51d4124,0xdabd6fd51d5fdf8f2e8f55d51d51d139,0xa0e65d59c8d65d23fa7df2d402992255,0xbcbd531d5cbd80d88cbd81d4a81d81d5,0xd559fd2533f8fd31dcbdf9d09f02cbd0,0x19f69fa0b9fd51d751d51d24b5219f51,0xf210d10d9fdf9d29f1286dfa9fd516d5,0xa2a39fe9210ddbd5a1aaa90d09afd533,0x49f4210d10dafd39f0bafd0e90d5ebd2,0x1d80d00d8fbd88bfdfbd10dafd10d8fd,0x1cd81d59f2490bfbd00dd0d0fbd4a1e8,0xd063f863f1e01cd0a000a0853fd0dfbd,0xc2d2cd03a0a11d11d0f9d63f12e0f96f,0x53f034949801c00d0a11d4adfd80d5b6,0x11d8fd69f4011d32cd2cdf4d0b2cdc2d,0xc47fd41e51d41879f41944194411d2cd,0x62944b979fcfd51d89f229d6d4140c01,0xd899f1b4c9c94892473f69a9a4ba3cd,0xa8b9f4b999f4dfd90da9f81b4011c0e9,0x19604dc2d43cd05d0983fc2d4b3cd9ab,0x4d3cd04d0c2ddbd4b3cd16c9c9b9f89,0x22d54a5a539343ebd411c139443e3444,0xd07f9d5524d55524d5f9f93e54bdb1e5,0x14d514d58611c55524df95f9550ad524,0x24d51e24d51ef95f9f9514d514d5514d,0xf1d7e31d4cd0b24d524d24d014d755a5,0x5a31d0e26d80d26d26d80d26d5e40d7e,0x42d509826d26d80ad26d80d0a31d231d,0xa5e9f15522a2a5e95a5f7d1e51aaa42d,0x12ae9521e55a51aaa55090e71dffd555,0xffdf1d275d79210d10d210d24b555f9f,0xd2d19d9ade4d69e4d1e7958d58dd2d59,0x5742d1e5d2d0ade4d397d2de4dd2de4d,0x55cd555e9f15510d5b5551bd555fa42d,0x97e4b54b55f9f14e5fa55771d71d4b55,0xdd2d69e4d5e790ed2d5cd9ad69e4d0e7,0xcd9ade4d693910d210d710d0ed2d69e4,0xf008893f004903d00d080d00dd2dd2d4,0xad80d00d1ad0a3fc3f0000f800f3e0b3,0xcdd0d4903d00d0e1ad4a6cd4a66cd81,0x2add0dd0d2adb3fe3f1ad8d3f6cd86cd,0xd0cd0bfd2ad4a6d0d2ad10f10f80d00d,0xd0804fd0d2adf3f10f810f4903d2ad00,0x73d00d3f00d0d49ab000d020ff90000,0x73d087cd0f973d71cd0073d000f90f90,0x3a73d073d73d08621c00034ff924ff90,0xf9f93af9073d73d3a73d0f9f9f3f44f,0x87ed0d30f0b73d0f9f973d73d7f9603a,0xde2de2d80de2d40d40d0ee2d1bc3f80d,0xcd40d40de2d80d240d68b0ee2d4e0b80,0x493a00d0f940f80d54f5b60e2de2d2b7,0xb0d000f91e0b0d1e020ff9050f0a49,0x312da9311d30a11d8cd00f9b0d14acfd,0x390383d3333b3383d1e37cd96f1e38cd,0xcd11d3a03a060fb0d64f02d0030ad83d,0xf9b0d10f900024ff90083af3e0b0d009,0x90a0d70f83af3a0acdb0db0d0a0d3ad0,0xdb0d3ab0d0f9f90a0d0a0d0034ff93bf,0xb0d0f9f9b0d8b708f93a0f9f93af90b0,0x3ad383d3311d31e11d311d311dbcd74f,0xd383d83d363d3330f63d363da6f3331b,0xd13d83d83d3930a3011d83d83d383d83,0x41141db1411253d116b14849a483d34c,0x44ad14434dccd1b5d62d84f4116a1129,0x53d2941a8480f437d341d335d79ccd41,0xa6a453d48ad6a4a6d10e62d6a46a90f2,0x8418e1a9e9aa4f6a454f62d94f846946,0x6a140f81a1adb9a1a1a220e1a2253d1a,0xe061009abab4f29414003a080f221a1a,0xf042dc4f099d19c9c90b80960f6d2,0xe71d9aba4ad4144ad68d434d90fd4f0,0x4fc9809b9194b94ad99d608d34d191b9,0x922a4f72db9b919b98b934db950f71de,0xd30e7937d6984d32d32d41d99279d4fa,0x84d2141d37d41d37d41d49d98d7979c5,0x19c9c92980961066019aba41db98cd79,0x1904d3f4f11042d00f1118d83e1004af,0xffd5af1332d32d399a93e32f4f33272d,0x8b2e100b919c980919106119aba33a93,0x6a4dcd453d294105f48b11071d211129,0x453d6a62d62d6afcd453d6a44ecd4691,0x1453d111416a416a4a0f6a64f62d15f4,0x9296a16962d62d6969296a169b5d6a6a,0xfb5d62d69b0f699a181b9d6953d81696,0xd000a0dcb025f1483a005fc0f696a160,0x4f04bd3929294b13bd000100691017a0,0xb434d8b14434d434ddcd0dd035f042dc,0xbd0c9d34d391b971d71d6914ad171b41,0x111cb00ecd6afb934d9cd71de4f7b814,0xf11042d142d1b9e0d11128d8111a0d00,0x1071d171d1110818b1001113929fcdd0,0x35d41d30dd3c0f69a0feab9b9398b18b,0x41d0e7937d1e41dd0f98d7936984d35d,0x6ae0f453d6a445f441d3ad7984dcb791,0x690e6a62d6962d62d69690e6a2b8ad6a,0xad62d6955f69846a6a0fd6953d6a6a69,0xea0db4f69125f0445ff0f696a6aacd8,0x4f42d7bdb9e0d2925f15bda0d42d71b7,0xd6914ad1b434de0f1ddb4f65fa0d42dc,0xf71de4f71d817bd06bd34d7b9b90e71,0xe41d1dd98df0f6984d7eb975fb934d7,0x2797b90e41d4e0b6937d41d6984d7979,0x11a0d17a0d141d41dbcd98d797984d69,0x42d01f1182f810085f3981811e01e10,0x3135d3e395f333ea333d0f3904d395f1,0xb93911001e18b118b178b13335cd5af,0x8b1071d7af11298b110]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
def s27_x_8 := toC16 s27_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_8 : 187 = s27_d_8.length := by decide +kernel
def s27_d_9 : List (List Nat) := decSt W_tab 211 [0x697bc1baf1ed2,0x1e3766c5092c7,0x24a9193d816,0x1e84501b3f6,0x1e37688d81faa,0xc26fe17e1c982aa,0xebe7970b0e10a,0x1e3801e6ab8ba,0x4667543e3c12ec0,0x56f100ad26cf5ac,0x697bc1c3e7291,0x1e3766d671a04,0x1e3766c4ddb22,0x1e376e2729934,0x19271c5feceba,0x1e38d809440a7,0xebe79713ee2db,0x556b2acb488ad,0x1e376e2729947,0x24a92aa5f53,0x24a91912071,0x1e8bb23ba63,0x1e3766d6793e6,0x56f101482e28b40,0x78045a2603a1918,0x919cefac44488,0x1e3801ddcb620,0x1e3801e6ab156,0x1e3766d671a45,0x19a6e36e917b6,0x4667543e3c1477a,0x1e3766d673a0f,0x4667543fab774bd,0x1e376845d6752,0x783b8d4ee83e90b,0x556b2ac268613,0x4667543e3c1275c,0x556b2acb48149,0x4667543e3c12772,0x1e3766d671a07,0x56f100ad26d0d93,0x1e3766d67393c,0x784f9de5e0dd2ef,0x697bc1bb06ff7,0x697bc1baf1421,0x56f100ad26cee48,0x697bc1c3e6b2d,0x56f100ad26cee5f,0x1e3766d671a08,0x24a921a6289,0x1e3766d667446,0x24a92a9b995,0x1e846179575,0x24a921b0840,0x1e3766c47c2e4,0x24a918b0833,0x1e844f8e413,0x18e7a9c2bfa61af,0x1e3766d6719f5,0x1e3767ad89f97,0x13221a771393a8,0x19271c5f8b74e,0x1e376e26c81cc,0x24a92aa5f44,0x1e381f6fda99a,0x13221a77a18e15,0x1e8bb1da2f7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_9 : LevelNA s27_T 9 s27_d_9 := levelStepA_fast (nl := 187) (nx := s27_x_8) (decHints s27_P 3602 [0xd059001a2aaa5fa5f22211f59202220,0x30d30d22230d59230d0c0dc0d60a1d2c,0xa5f2498e911fe959592202011f59092,0x601a0aa0874da1d211f59c4d030d2c0d,0x23d000771e02049ab00e90eb07000,0x23d00c4d2e023d0007700079e023d23d,0xd931c0007700023de3d60d00770023d,0xa7052d052d0023d23d3a23d07752d006,0x2276d60d23d07752d023d23d603a0773,0xa9a9297d59297d222a92592a1d222a1d,0x7d26297d97d592b1d592b1db1da9a959,0x1119a0ba101ca197d598e3db1d2a9a99,0x1000810101cacacb01000163e021f110,0x1810110127d0190c92989fb016009eb0,0x11aaa11212147df3d01011e0caca21f,0x185d11000cb0109d9d91120121185d11,0xd911030d112a3b1e9d9d911b109d9121,0x91230d09a2ba131f22285d121212296d,0xd60d9028af8101192d9d92d92230d12d,0x2b129219d909d91b1d9212185d127df4,0xd9285d1a6d105d030d231f2c9298985d,0x110106119af11011a0aa101ca111868d,0x5d020829e9e90100081cacacb01eb4e0,0xd020200d15db1f011e0caca019af181d,0x27dadd0101d919499999006601aaa36,0xd0101d92036d590200093d0009f0d002,0xaa112121b6dd9000f0d036d2ae9d5d57,0xdd1100cb0109d91120d919199991011a,0xd121222178dd911030d112a3b1e92112,0x1230d0d919212dd1011a2aa1aaf2222d,0x92d5d88d00d92741c81092d9d922230d,0x2dd125d030d2e5d1aaf2829e92dd3b12,0xc9c9112b11b1e1617119a1ba1867dd92,0x1f111008110111771e17111000ce1191,0xa062e087d7a1e10077111b111e5d2e14,0x82d82d00082d0004a4a82d000d8e04,0x82d0004a4a1e04a005d000ab0a3d00d,0x1b7d20d1e04a4a0082d82deb00025d2e,0x12a0b113b111011b1e8d7111b116b1aa,0x10081177111000a6d2e1da111000fe12,0xd922192d9d922c7d55d1100771e11b11,0x92201d01d201d1e272d01d25922d9d92,0x1db1d32dab999901d5947d3a98a201d5,0x1d59db01d5915d38a8a2b1d59b1d222b,0xc7d3b7d8ab1d287d301d20920e01d590,0x110101121f11011a0aa101ca11101d59,0x6d020829e9e90100081cacacb01eb4e0,0xd1212221f8df3d011e0caca0121f1811,0xd1230d0212185d1011a2aa131f22285,0x9216d19d00d9028af81092d9d92d9223,0x85d149d030d239d131f2829e985d3b12,0x1a2aa36d36d22236d592022208f1fd92,0xf0d59293d016dbad10d92036d59093d0,0x22a8e95959220293d059092f0df0d222,0xb1aa1859dd9236d5993d0f0d2d7d036d,0xf111000fe1212a0b113b11101e8d7116,0x7a1100771e1008117711100039d2e141,0x1141f1b5f17117abaf11107ced711cad,0x77b5f11b181d7d0baf81772971770b5f,0x3d093d004a93d00093dead7a41f1dad0,0x49d0082d082d82d3a82d04a4a82d009,0x82d04a4adad082d82deb03a04a4a3a4a,0xd59201d22201d2592d9222d922e6d20d,0xd592b1d592b1db1d01d01d59f8d8a201,0xa001d59e6d8ab1d21bcad01d2092db01,0x6009eb1e0660051f51f4e0caca9a0b,0x51f51fde0caca8e0fad01909b089fb,0x4f7d02000400dcaf0210bd06d3e0caca,0x50d40819641919029999900100606010,0x400d92d040450d1e069dcafab0000d,0x1e079d92dab0000d1e092d3e041bd040,0xd92d50d50d3a92d040c0d092d92d450d,0xd50d50d3a92d04d5d0c0dc0d09a4ba92,0xb03a040092d050d0c0d000c0d0094889,0xd008d0c0d0f6d70d92d92dc90b8992df,0xdaa0e85a5a4eca096eca99d450d50d92,0xde9e961d61d69d1b0e85e5a2e61d1a61,0x5a5a61d61d6db61d61d1b79d2d8d2a61,0x116013bd011b9d1b61d61da9d518d5,0xb0173e061f110161f0110161f1100116,0xf1618108d0002929da101000812bd1fc,0xeb04bd09a0ba0c9dd1f011e018d09d61,0x5ad4e05ad5ad00190c99b00fb0600100,0xed3e0a9d29d5ad5ad6ee03b8ed6e05ad,0x3b3d3a9a9b3db3d50d50d198e50d28d8,0x94d0bd394d15d30ea9b3db3d32b3d72d,0x50d32d39999b3d33b3d33ea9b3db3d32,0xdb3d328d3c9d3a9a9b9d94db3db3d6,0xaba1d81949990fd01966a1d207d895d2,0xd5985bd95d2a1db4db4df0df0d2a1d0e,0x9a2ba07d1fda1d95dd9db4df0d7bd895,0xa1d66a1da1d07d22295d59207d207d22,0xa1da1d6a1d192c995d8959892f182f19,0x2b4d95d590eb4da1d222f0d5920ef0d2,0xdf0d2868f07d2592a1d295d95d59a1d2,0xc5f1c5f0200da1d295d598e2fb4db4,0x3fd06ad081949992e019606e7d5bd002,0x4e19a1ba2e14fd6ad1e013fc5f818,0x912b10081101119161e7d6ad3e11b111,0x6ad6ad3e1005fde7d1e16ad2e161191c,0xd26fd70d6bd3dd57dc0d200d7b92d88,0xdd5f49993dd993a083fd03dd50d0c0dc,0xdf0d2f0df0d2228f9d50d3dd23fc0d7f,0x246d59246d25af0df0d09222f0d592f0,0x46d5925a25a5a590e5a1a2aa46d46d22,0x2622a46de959592f6d0b0b13f56d246d,0x20cd200d8bfd56d246d598dbd5a5a46d,0xa2d0a2d0101853f001949ab0991cd006,0x1013900a2d3e052d007e2f0e1d00a2d1,0x873f0a2ddfd3900dbda2d8108d23f0,0x2d052d0a2da2d1084cd039c51c000ad0,0xaa2d052d52d0a2da2d1a2da2d39393aa,0x294b103a0390052d007e1d6bd9d39393,0xd85cd3939a2d052d0ebde1da2da2d60,0xec3d91d66a94999a3f019190a20af20,0x1d3b4fd91d0a0aa9a921d1fd91d59da9,0x3f9ac3dbac3d8b91d5cd0abfdc3d91d9,0xac991d8991d81af1d3f190a0a0921d8b,0xc3d0a8b0e91dc3dc3da9a9c3dc3d6a90,0x1d1e0a3ea90a8b0e91d21dbedb6d0ea9,0x91d5bdfd0a0a43f21dc3dc3d62e8b0e9,0x933d19d91d9f3f0217d833d210a8b91d,0xff2dbbd30d424b30d44b30dd91929999,0xfd933d820f30d2af80e33d592d933d04,0xd17d22233d59217d217d229a2ba17d14,0x933d898933d5919d90909d9d9824f6f2,0x922230d5930d2d9d9230d30dd9d9192c,0x92d92233d33d59d92bbd33d59f7df2dd,0xe5fd9233d598840ff2d30d2830f17d25,0xd40c0d4264f404fe5f88dc0d21492d8,0x5f4c0d60fdaf29994993a92d4050d04c,0x922230d59230d30d230d30d2224450de,0x2aa44d44d22244d59244d244d30d30d0,0x9f6d60f5a65d56d233f44d5969d65d1a,0x1922a44de944de959592256d244d44d5,0xc0d0c0d870f56d244d59889cd65d44d2,0x43d043d43d60c0dc0d0c0d0c0d1e084f,0x81d25d043d43d00d43d43d0a0a3a43d0,0x3a00a00043d04a81d5b20f0a0a3a43d0,0xcd09cd81d43d43d190493aa3d43d00d0,0x91e119f5f1199102421880f0a0a43d0c,0x3ad6e14dd1100cb01450f14103e1191,0x5dd11939411194eaf1110194f4114391,0x4dd151dc4d05dd4115dd39114dd15dd1,0xd118108d400390eaf81746b7cd393929,0x9394dd1ccd0acd51d5dd11912929da4d,0xdd1d114f5f2949919194a4f024213943,0x7b39444c2defd414fd1d67d74d454d54,0xdd4f49a54dba439d1d42b70f54d4d1d4,0x5f39c9c9efdd1d8941939484af640990,0x78d90dd4dc2d54d39390ed1d42e54d10,0xd7b3939efdd1dd1d4c2d39390ed1d43b,0xfc2dbcd90d54d54d194393940e394d1,0x9cd31d7e22d7e4a9e5a3939d1d7b3949,0x31d22d22d8dcd22d22d65a095a22d22d,0x2a2a5b5e9515f55a51a5aafa77097fcd,0x18d514d51efa50efa5fa5be7a0f5210d,0xfafa17fa583ad4b5fa50efa5dbd55b55,0x6dfafac0f14dfafa777b0f10dfa5dcd5,0xa7097fafaebd10d86d6efa7e735f10d8,0x256d256d1e20dd10dfafaecd14dfafad,0x275d275db1d592b1db1d2b1db1d1e259,0x209275d75d5958d75d59b9df1d275d59,0x4986af03d03d75d591b1bfcd0b75d219,0xd03d4903d4903d03d4a4a45fd0d4903d,0x94984fd0d4903d494a4a494a491e4a03,0xf0fd0d49498e0f4a4a03d03d094a4,0xe0f2e00a049ab0000d00065f00000d06,0xf900002d02d00002d00002d02d7e0,0xdcdf902d02d1000ccd2e002d000f911d,0x52d011d961c000875f002d001dd11d00,0x2d3a02d002d02d052d052d0055f52d0,0xcdf902d02dda0603a0f911d3a02d002d,0xd4e12d3ea9f0f0ea97e0a01f11d02d0e,0xfcd40d12d12d190a60a3e12d40de6db7,0x2e17af481817140095f14112d12d1bcb,0x14411d6d11cb0114111001e14e0d1e10,0x9748612c60512c9a412c6aba1faf107,0x16a16a16a1718812c194c9c9e0d292b1,0xbd0a0d177297174e8d17177706a11d6d,0x194f48b1e0d1d6de0dd6d10cd0e0d813,0x9a1ba2e10bfb9e0d17165f0776a10948,0x1cd0083e142d04d3e11b1b12c10004e1,0xd1e1610015f42d8e1191c9c9112b1611,0x11b1d12c139393e10009a1ba9e11bf04,0xe100a0f71d11c912b1e1197e1610081e,0x235bfaf2372dea9e39190e3919139391,0xeea3ea3eaea32d32d35d39931bf3a93,0xc9d363d3eaea37979c7d379e3d3eaea3,0xea31dd3b0f79eaea139ea30eea335d33,0x7ad29e0d8118022c00f12c6ae12c6a11,0xd1e0d12bf1a0d07116a16a18222c394,0x7297177706a11d6d16a1713bf11b40ee,0xfb9e0d175f0776a171748173f0e0d817,0x6a77922cb90ee0d822ca0d722c6a6a4b,0xde0d83fa0d0ee0d6e76a6ae0dd6d6b6a,0xbf1115bfb9e0de0d85f1b776a6a097e0,0x81142d04d2e1b22c100000fe101112,0x6bf04d1e100c0f42d5e13917ad2e10ad,0x1e1d22c13939111000ae1395e13bf111,0xeaea7e39113939110035f71d9e101008,0x7976d63d4eea35deaea6bf63d792b4bf,0xea01f63d0dd79eaea1939da3935d2eea,0xea]) s27_cfg s27_l_8 s27_n_8 rfl (by decide +kernel)
def s27_x_9 := toC16 s27_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_9 : 67 = s27_d_9.length := by decide +kernel
def s27_d_10 : List (List Nat) := decSt W_tab 211 [0x24a921b12e5,0x1e3766d672155,0x24a92aa66a4,0x1e3801ddcb6e9,0x556b2ac2686dc,0x697bc1bb070c0,0x24a921c640a,0x24a921b0834,0x1e3766d6719f1,0x24a92aa5f40,0x1e846183b20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_10 : LevelNA s27_T 10 s27_d_10 := levelStepA_fast (nl := 67) (nx := s27_x_9) (decHints s27_P 552 [0x495e094e66ddaa496dd496ddaa090966,0x49874d0909666ddaa4949c4da1d496dd,0x2d1aaaab2daa0909b2d1baaae3da1d49,0xc92a8989b2de976d061b2daa2ab2de9b,0xe9f4d07bf2ae996d093d18e09827d191,0x68d1b2daa2ae9805dd912a2ab2de9b2d,0xa0909b2daa15dd9b2de9d5d1c5d00909,0xdd92ab2de9add93db2daa2ab2de9b2da,0x878db2daa2ae9b6d93d7bf2a0b5e0957,0xd3d066d3dd3d25dd9b2de9e5d93d0909,0xca96d0666d3dd3d49d3d49d3dd3dba0,0x7d049d3d495e6ca50d49d3d4909ca67d,0xad3dd3d4949887d190c9498989d3d497,0x66a5da5df8d50d494916d0c7d066e8dc,0x66a5da5dbaa5da5d1919499949a5da5d,0x96e609f0d819d1919499949f0d7bf4d6,0xa5dc9493b491919b7d8849d191949994,0x3e64d8bed191949498d7d66badf0da5d,0xd30dc4dc0d64d64dba64d64d19190e99,0x99977dc0d0930d8ced19190e9930d805,0x9989992e190e99b7dead6c0d1919f5f9,0x19999988fadc0de6d30d64d64dc99989,0x38daa2a38de938daa38daaae09869d19,0x9e6d56d2a38de9bad5a271c2ae9e8d5a,0xd666f6d56d38de98879d5a38daa882ae,0x494a6bc5da3da3d49a3d491ea3d5e608,0xda3d8964949fad0a49a3d494a0a49a3d,0x1b18b9dda1ba1a9d0a494983b79d4aa3,0x1da1da14bd11939c9c97ad12b1c9d160,0x173929da177d5d1774d0da11da1da1da,0x180bd391da10eda1d7d07ad81c7d052d,0x52d780fddada28d39da199d089d7da18,0x390eda7d4d52d6eda7bd397addada6bd,0x8d52d2bd7dada890eda59d397addada7,0xdb1de3da90e1b3e72d7e19d9d39dada1,0xd89190e9932d9999f8da90e99b1d5b15,0x99993b3ba9da9f6db1d72d72]) s27_cfg s27_l_9 s27_n_9 rfl (by decide +kernel)
def s27_x_10 := toC16 s27_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_10 : 11 = s27_d_10.length := by decide +kernel
def s27_d_11 : List (List Nat) := decSt W_tab 211 [0x24a921c64d3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_11 : LevelNA s27_T 11 s27_d_11 := levelStepA_fast (nl := 11) (nx := s27_x_10) (decHints s27_P 41 [0x609190e809874d09c4d6baba0e893eba,0x9baba898927d190e8976d6c98989e3d,0xa6d1989898896d647d]) s27_cfg s27_l_10 s27_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 12 := lowSearchA s27_B s27_l_11 (by decide +kernel)

def T_raw : Nat := 18101078730556219950
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s27_B (by change LowNA s27_R s27_T 12; exact s27_L) h hlt

end PEqualNP.Outside.V_meta_128250__k12

theorem PEqualNP.Outside.V_meta_128250__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18101078730556219950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18101078730556219950 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128250__k12.upper, PEqualNP.Outside.V_meta_128250__k12.lower⟩
