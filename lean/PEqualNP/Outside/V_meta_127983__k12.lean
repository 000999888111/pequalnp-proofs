import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127983__k12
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
def W_tab : List (List Nat) := [[0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0x3333333333333333,0xffccffccffccffcc,0xff00ff00ff00ff,0xffffaaaaffffaaaa,0x5555555555555555,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0xffffccccffffcccc,0xf0f00000f0f00000],[0xfcfcfcfcfcfcfcfc,0xeeeeeeeeeeeeeeee,0xfff0fff0fff0fff0,0xf0f0c0c0f0f0c0c0,0xfcfcccccfcfccccc,0xff00ffffff00ffff,0x33003300330033,0xffc0ffc0ffc0ffc0,0xff00ffaaff00ffaa,0xffffff00ffffff00,0xccccffffccccffff,0xffeeffeeffeeffee,0xaaaa0000aaaa,0xfff00000fff00000,0xffffc0c0ffffc0c0,0xffcc0000ffcc0000],[0xfffff0f0fffff0f0,0xfff0ff00fff0ff00,0x3333000033330000,0xffffeeeeffffeeee,0xcccc0000cccc0000,0xffffffaaffffffaa,0xfcfc0000fcfc0000,0xf0c0f0c0f0c0f0c0,0xf0f0fffff0f0ffff,0xcfcfcfcfcfcfcfcf,0x3f003f003f003f,0x3030303030303030,0x55005500550055,0xff0fff0fff0fff0f,0xf0f3f3f0f0f3f3f,0xfff0ffc0fff0ffc0],[0xff005500ff0055,0xf0fffff0f0fffff,0xfafaaaaafafaaaaa,0x555500005555,0xffffffccffffffcc,0xcccceeeecccceeee,0x3333222233332222,0xfffcfffcfffcfffc,0x303333303033333,0xffaa0000ffaa,0xfffcffccfffcffcc,0xc0c0ffffc0c0ffff,0xffff0f0fffff0f0f,0xf0f00000f0f0,0xc0c0c0c0c0c0c0c,0xffaa0000ffaa0000],[0x2222222222222222,0xff00ffeeff00ffee,0x303030303030303,0xffeaffeaffeaffea,0x333300003333,0xf0f00000f0f0000,0x3322332233223322,0xfefeeeeefefeeeee,0xffccffeeffccffee,0xeeee0000eeee,0xf0f0f0c0f0f0f0c0,0xf0f0f000f0f0f000,0xff0f0000ff0f0000,0xf0f0a0a0f0f0a0a0,0xffc00000ffc00000,0xfff0ccc0fff0ccc0],[0x1111111111111111,0xc0c0f0f0c0c0f0f0,0xfffcccccfffccccc,0xf0a0f0a0f0a0f0a0,0xffff0055ffff0055,0xbbbbaaaabbbbaaaa,0xfcfcf0f0fcfcf0f0,0xffccffffffccffff,0xfafafafafafafafa,0xff22ff22ff22ff22,0xf000f0f0f000f0f0,0xf0f0c0c0f0f0c0c,0xffccff00ffccff00,0xffffffc0ffffffc0,0xff33ff00ff33ff00,0xff03ff03ff03ff03],[0xfffaaaaafffaaaaa,0xfffaffaafffaffaa,0x3333330033333300,0xfc00fc00fc00fc00,0xffffeaeaffffeaea,0x3f3f00003f3f,0xccddccddccddccdd,0xfcfcececfcfcecec,0xfffff000fffff,0xfcfcfcccfcfcfccc,0x3333332233333322,0xccccddddccccdddd,0xffff2222ffff2222,0xff000000ff,0xaaaaffffaaaaffff,0xaa00aaaaaa00aaaa],[0xe0e0e0e0e0e0e0e0,0xcc00cc00cc00cc00,0xf000f000f000f,0xfff0fffafff0fffa,0xccccffeeccccffee,0xff33ff22ff33ff22,0xfffc0000fffc0000,0xf00ff000f00ff,0x3030000030300000,0xfefeaaaafefeaaaa,0xfafaeaeafafaeaea,0xfcecfcecfcecfcec,0xcccc0000cccc,0xff00fff0ff00fff0,0x8888aaaa8888aaaa,0xccccfcfcccccfcfc],[0xaa00aa00aa00aa00,0xf000f000f000f000,0xffc0ffeaffc0ffea,0x22002200220022,0xffccf0c0ffccf0c0,0xfffcff00fffcff00,0x303ffff0303ffff,0xfcfcfc00fcfcfc00,0x33000000330000,0xcc00cccccc00cccc,0xfcfca8a8fcfca8a8,0xff0fff00ff0fff00,0xff00ffccff00ffcc,0xeeee0000eeee0000,0xeaeaeaeaeaeaeaea,0xa0a0a0a0a0a0a0a],[0xff001100ff0011,0xfff0c0c0fff0c0c0,0xf003f000f003f,0xffffffeaffffffea,0xcc88cc88cc88cc88,0xff00ff33ff00ff33,0xeeeeaaaaeeeeaaaa,0xf0f00000f0f,0xfcccfcccfcccfccc,0xf3f3f3f3f3f3f3f3,0xff03ff33ff03ff33,0xee00eeeeee00eeee,0xfc00fcfcfc00fcfc,0xf0f0aaaaf0f0aaaa,0x33002200330022,0x15001500150015],[0xffc0ffffffc0ffff,0xc0c0eaeac0c0eaea,0xffee0000ffee,0xdd00dd00dd00dd,0x3232222232322222,0xf2f22222f2f22222,0xf0f0f3f3f0f0f3f3,0xf000f0a0f000f0a0,0x3333111133331111,0xff003300ff0033,0xcccc8888cccc8888,0xff0cff0cff0cff0c,0xcccccc00cccccc00,0xafafafafafafafaf,0x3300330033003300,0xffc0fff0ffc0fff0],[0x3333001133330011,0xcc88ffaacc88ffaa,0xf0a0ffaaf0a0ffaa,0x303131303031313,0x3f0000003f0000,0x2a002a002a002a,0xfffeffeefffeffee,0xfffaffeafffaffea,0xdddd0000dddd,0xffcfccccffcfcccc,0xcc00cc88cc00cc88,0xffff1111ffff1111,0xf0f0a0a0f0f0a0a,0xffffffeeffffffee,0xffeeaaaaffeeaaaa,0xffcc0000ffcc],[0x3300ff003300ff,0x505555505055555,0xccccccffccccccff,0x3300333333003333,0xffff0c0cffff0c0c,0xfafa0000fafa0000,0xc8c8c8c8c8c8c8c8,0x505050505050505,0xf2f2f2f2f2f2f2f2,0x3ff03ff03ff03ff,0xfc00fc00fc00fc,0xfcf0fcf0fcf0fcf0,0xf000f000f000f00,0xccffccffccffccff,0xf0fff0fff0fff0ff,0xfcfceeeefcfceeee],[0xf3f3f000f3f3f,0xff02ff22ff02ff22,0xff80ffaaff80ffaa,0xe0e0eeeee0e0eeee,0xf000f0e0f000f0e0,0xfff0fffefff0fffe,0xc0c0ffeac0c0ffea,0xffff3322ffff3322,0x3f002a003f002a,0xcccc5555cccc5555,0xf0ffff00f0ffff,0xccccaaaaccccaaaa,0xffea0000ffea,0xffeaaaaaffeaaaaa,0x3003300030033,0xfffeeeeefffeeeee],[0x3333300033333,0xc3c3f3f3c3c3f3f3,0x202222202022222,0x8080aaaa8080aaaa,0xfffaeeeafffaeeea,0xf333f000f333f,0xffff0022ffff0022,0x33001100330011,0xf0ff0f00f0ff0f0,0xffffff22ffffff22,0x3300332233003322,0xff0fffafff0fffaf,0xf0005000f00050,0xfcecf0a0fcecf0a0,0x313031303130313,0xfcf8fcf8fcf8fcf8],[0xffbbffaaffbbffaa,0xf0a0f0a0f0a0f0a,0xfcfcf8f8fcfcf8f8,0x3030202030302020,0xf0f5f5f0f0f5f5f,0xffea0000ffea0000,0xfffff0c0fffff0c0,0x3300000033,0xfffcf0f0fffcf0f0,0x33ffff0033ffff,0xffccfffcffccfffc,0xffeeffaaffeeffaa,0xff0fcc0cff0fcc0c,0xccc0fff0ccc0fff0,0xfcfcfcf0fcfcfcf0,0xf0f0f000f0f0f00],[0xaeaeaeaeaeaeaeae,0xc0cffff0c0cffff,0xafafaaaaafafaaaa,0xff00ff0fff00ff0f,0xaaaaeeeeaaaaeeee,0xf0f0fcfcf0f0fcfc,0xeecceeeeeecceeee,0xfffffcfcfffffcfc,0xfcfc0000fcfc,0xffcfffcfffcfffcf,0x30003000300030,0xfff00000fff0,0xa0a0a0a0a0a0a0a0,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0x55ff55ff55ff55ff],[0xaaa0aaa0aaa0aaa0,0xf1f1f1f1f1f1f1f1,0xe0e0e0e0e0e0e0e,0xfefefefefefefefe,0xdddddddddddddddd,0x8888888888888888,0xeeaaeeaaeeaaeeaa,0x202020202020202,0x333033303330333,0xcececececececece,0xccfcccfcccfcccfc,0xcc00cc00cc00cc,0xf000f000f000f0,0x3f0015003f0015,0xc2c2e2e2c2c2e2e2,0x7f0055007f0055],[0xf3f0f3f2f3f0f3f2,0xccffff00ccffff,0xe0eeeee0e0eeeee,0xffe0ffeeffe0ffee,0xf0affaa0f0affaa,0xfcecffeefcecffee,0xffc0ffd5ffc0ffd5,0xc0c5d5d0c0c5d5d,0xffff0015ffff0015,0xffff002affff002a,0xaabfaaaaaabfaaaa,0xaaaaffeaaaaaffea,0xf0c0faeaf0c0faea,0xffcc0033ffcc0033,0xffccffaaffccffaa,0xceceeeeececeeeee],[0xfff0ffaafff0ffaa,0xff00ffddff00ffdd,0xff000000ff0000,0xf0c0f0e0f0c0f0e0,0xfcccfcecfcccfcec,0xcc004400cc0044,0xfcf8cc88fcf8cc88,0xffc0aa80ffc0aa80,0xc0c0d5d5c0c0d5d5,0x3f0000003f,0xffc00000ffc0,0x33003000330030,0xfafafaeafafafaea,0xf0f0f3f0f0f0f3f,0xffcc0f0cffcc0f0c,0xf0c0ffccf0c0ffcc],[0xf0f0e0e0f0f0e0e0,0x101111101011111,0x3330330033303300,0xff30ff00ff30ff00,0xccccf0f0ccccf0f0,0xfefefeeefefefeee,0x303033303030333,0xbbbbbbaabbbbbbaa,0xf0f02020f0f02020,0x4444555544445555,0xbabaaaaababaaaaa,0xcc00ff00cc00ff,0xffaeffaeffaeffae,0xff0c0000ff0c0000,0xf300f300f300f3,0xffafaaaaffafaaaa],[0xffafffaaffafffaa,0xf000ff00f000ff,0xfcfcfefefcfcfefe,0xf000f0c0f000f0c0,0x3333030333330303,0xff000f00ff000f,0xfcccfcfcfcccfcfc,0xfca8fca8fca8fca8,0xfcfcfffffcfcffff,0xfff0fffffff0ffff,0xa0a0aaaaa0a0aaaa,0xfffffff0fffffff0,0xffffffff00000000]]

def s0_T : Nat := 3182967604875373612
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32]
def s0_QM : List Nat := [1,2,16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_2 : List (List Nat) := decSt W_tab 350 [0x9a80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelNA s0_T 2 s0_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := by decide +kernel
def s0_d_3 : List (List Nat) := decSt W_tab 350 [0x5b42a,0x59f55,0x59e54,0x5a26a,0x3c3e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 1) (nx := s0_x_2) (decHints s0_P 1 [0]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3399988123389603631
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,4,8,32]
def s2_QM : List Nat := [16,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,5,2]]
def s3_d_3 : List (List Nat) := decSt W_tab 350 [0x5b42a,0x59e54,0x3c3e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 3 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 5 [0x43210]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 791519712142691068
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SlicePropA s4_R s4_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SlicePropA s4_R s4_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,5,[0,2,3]),(1085102592571150095,4,[0,1,3]),(14757395258967641292,4,[0,2,3]),(12297829382473034410,5,[1,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[]),(3,[(2,1,0)]),(0,[(2,1,0)]),(0,[]),(3,[(2,2,0)]),(0,[(2,2,0)])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,512,2048]
def s4_QM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 11 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[5,1,8,2,13,14,16,17,9,11,12,15,18,4,19,20],[22,10,0,3,21,6,7]]
def s4_d_4 : List (List Nat) := decSt W_tab 350 [0x29545a9,0x488ca50,0x2ae03d7,0x1701df57,0x293d7d0,0x292a5e5,0x7af16d8,0x2b776264,0x1701e199,0x17059ea4,0x293d7d1,0x525d320]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 12 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 350 [0x293d741,0x2ae035b,0x1701dedb,0x4264fab3f5,0x291fc5d,0x3861fa160,0x7ae6d50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 12) (nx := s4_x_4) (decHints s4_P 47 [0x938db0b33559eb8188141186a9888819,0xab82b07b098091b720db8801b6113c]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 7 = s4_d_5.length := by decide +kernel
def s4_d_6 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelNA s4_T 6 s4_d_6 := levelStepA_fast (nl := 7) (nx := s4_x_5) (decHints s4_P 20 [0x88cb12200514222b2204b3e0]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 7 := lowSearchA s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,4,1,2]]
def s5_d_2 : List (List Nat) := decSt W_tab 350 [0x1797]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 350 [0x1fcae3,0x5a26a,0x3c3e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 3 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 3) (nx := s5_x_3) (decHints s5_P 5 [0x83201]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 4412750543122677053
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[1],[]],[0,2,3,4,5],[1,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [1,4,8,16,32]
def s6_QM : List Nat := [2,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,16,3,1,19,21,8,23,10,24,17,4,20,22,25,26],[27,9,11,2,12,13,14,15,7]]
def s6_d_2 : List (List Nat) := decSt W_tab 350 [0x1769e,0x3cf]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelNA s6_T 2 s6_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 2 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := decSt W_tab 350 [0x6aba3,0xa660c5,0x203ea6c,0xa65ea7,0x59f10,0x21a80b,0x65f10,0x1fd88f,0x71644,0x59e4d,0x3cd77,0x59ed8,0x3c72a,0x9638b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 2 [0x20]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 14 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 350 [0x7ae6e5c,0x7cc5171,0x5b42a,0x7ae783b,0x2b775e45,0x7ae6d52,0x59e54,0x7ae6d4d,0x3c3e5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 14) (nx := s6_x_3) (decHints s6_P 22 [0x1b8747b298cb097685188482180]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 9 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 9) (nx := s6_x_4) (decHints s6_P 14 [0x8180a8888b8808899]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := decSt W_tab 350 [0x59e4d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 4 := lowSearchA s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 464440798376756850
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SlicePropA s8_R s8_T (1085102592571150095,5,[3,0,1]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SlicePropA s8_R s8_T (14757395258967641292,5,[2,3,0]) := mkSliceA (w := 2) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SlicePropA s8_R s8_T (71777214294589695,4,[2,0,1]) := mkSliceA (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(18374966859414961920,5,[0,1,2]),(6148914691236517205,5,[1,2,3]),(1085102592571150095,5,[3,0,1]),(14757395258967641292,5,[2,3,0]),(71777214294589695,4,[2,0,1])]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,2)]),(4,[(1,2,0)]),(5,[]),(2,[(2,1,0)]),(4,[(2,0,0)]),(1,[(2,2,0)]),(2,[(2,2,0)]),(4,[(2,1,0)]),(3,[(2,0,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[1,0,2,1],[]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,16,32,64,512,1024]
def s8_QM : List Nat := [1,4,8,128,256,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 14 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,2,4,16,0,17,8,9,11,12,14,15,7,22,25],[10,19,28,13,5,6,23,24,26,27,29,18,20,21]]
def s8_d_4 : List (List Nat) := decSt W_tab 350 [0x532e8bc,0xcd61814]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 2 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 350 [0x136fd0986e0,0x3861fa21e,0x388256215,0x38462c2a5,0x29205ef,0x7ae76e2,0x525d320,0x7b40cf6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 2) (nx := s8_x_4) (decHints s8_P 18 [0x6cb0384018cb0249b8885]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 8 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 350 [0x461e87415,0x386203661,0x291fc5d,0x7ae6d50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 8) (nx := s8_x_5) (decHints s8_P 60 [0x561b33415f9269e91ab802b13581b222,0x3e0a9898b090a72109db0b7873e10793,0xdbb9fb29eb7b8029b99b1988b]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 4 = s8_d_6.length := by decide +kernel
def s8_d_7 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelNA s8_T 7 s8_d_7 := levelStepA_fast (nl := 4) (nx := s8_x_6) (decHints s8_P 20 [0x5a0fb16348013db8102eb232]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 8 := lowSearchA s8_B s8_l_7 (by decide +kernel)

def s9_T : Nat := 1076939693690588914
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (1085102592571150095,4,[3,0,1]) := mkSliceA (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SlicePropA s9_R s9_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(12297829382473034410,6,[1,2,3]),(1085102592571150095,4,[3,0,1]),(3689348814741910323,4,[0,2,3])]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(1,[(1,0,1),(2,3,0),(1,4,2)]),(1,[(1,0,1),(2,2,0),(0,4,3)]),(1,[(2,2,0)]),(1,[(1,0,1)]),(1,[(1,0,2)]),(2,[]),(1,[(1,0,1),(0,3,2)]),(1,[]),(1,[(1,0,1),(1,3,2)]),(0,[(1,0,1)]),(3,[]),(1,[(2,0,0)]),(1,[(1,0,1),(2,1,0)]),(1,[(2,1,0)]),(0,[]),(1,[(1,0,1),(2,3,0)]),(1,[(1,0,1),(2,2,0)]),(1,[(1,0,2),(2,1,0)]),(1,[(1,0,2),(2,2,0)]),(1,[(1,0,2),(2,3,0)]),(1,[(0,1,2),(1,0,3)]),(0,[(2,1,0)]),(1,[(2,0,0),(2,1,0)]),(0,[(2,2,0)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,0,0),(1,3,1)]),(0,[(2,0,0)]),(1,[(2,1,0),(0,3,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,2,0),(0,3,0)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,16,32,64,128,512,1024,2048]
def s9_QM : List Nat := [1,4,8,256,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 35 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[6,11,8,3,4,7,12,14,15,5,44,35,36,37,16,42],[43,45,59,62,38,17,41,46,47,54,57,58,60,61,28,63],[13,39,40,50,51,52,21,23,25,55,56,29,65,66,67,34],[0,1,2,9,10,48,49,53,24,26,64,32,33,68,69,70],[71,72,75,76,81,82,83,84,87,92,93,18,19,20,22,27],[30,31,73,74,77,78,79,80,85,86,88,89,90,91,94,95],[96,97,98,99]]
def s9_d_3 : List (List Nat) := decSt W_tab 350 [0x2f195]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 350 [0x187baaf67,0xff93b14a,0xff91d2c5,0x7ae6e10,0xf55acb4d,0x7ae6e11,0x2c2cb265,0x2b776324,0xff93b185,0x2979ae1,0x2b7b2228,0xf574f7e3,0x29430b6,0x3ae1af9,0xf55acfa5,0x7b45da0,0x2b776325,0x20a480169,0x293dbf3,0x187056224,0x405f23e,0x294c387,0x29d857d,0x7b9f670,0x3ae1abd,0x189939a9c,0x29d36ba,0xcd61814,0x7b45828,0x49d58a3,0x52a4b76,0xcd48620,0x9bbac34]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 7 [0xa0d39880d8880d]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 33 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 350 [0x53dd30b845,0xa808860b4,0x3a9e92b75,0x1f74a8d7eb,0x3c6518223d,0x47e04e13d,0xff93ad2d,0xc3ab573a45,0x3a9e89672,0x3a9e6b7ed,0x3861fa199,0x3b6d32e260,0x426514e08b,0x3aa9de3b7,0x2c2cafa7,0xc3ab7166db,0x2ae0619,0x3a9e896ad,0x293db1d,0x3a9e89674,0x2b776264,0x587cbd1fd,0x1f748f4475,0xbc790a209,0x38462c2a5,0xa81452ac8,0x1f748eaf72,0x1f748cd0ed,0x1f79a941e0,0x3861fa16d,0x505769215,0x3ac397b,0x4265e81771,0x3870ee35e,0xbc7900d08,0x4264fab812,0x4264f8d98d,0x426a154a80,0x3861fa1c9,0x3861fa205,0x38397088b,0xa807970ae,0x293df35,0x386254128,0x3ae17ff,0x3862541ab,0x386254103,0x2979c03,0x386254106,0x7b40cf6,0x293db19,0x3861fa223,0xa80796f50,0x291ffa2,0x383970765,0x2979add,0x3839707f3,0x383970730,0x525d320,0x3879cee71,0x58f767b65,0xa8079747c,0xc89c8d0a8,0xa8079747d,0x2d345378640]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 33) (nx := s9_x_4) (decHints s9_P 169 [0x5980b149888b0d88495392e808588883,0xb0e90b100b0d88e92e5403d9aa699a09,0x984b298b069e0d182b8969f98c0d8295,0xdb052888db37da5195da023b999b0d9d,0xa1b620d110d88862d1a3818f0d0ea390,0x12afb29faa99b6920d4a1a9db1cb682,0xa01d7a0fb10011b900d3100d0b3ab9fb,0xd50dfb1a906acb72b5a87021deb30d7,0x60d382d3b930d3030d84]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 65 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 350 [0x3861fac4b,0x3a9e89255,0x2ae035b,0x386203661,0x1f748eab55,0x3870edf41,0x4264fab3f5,0x3861fa15e,0x293dae2,0x3861fa15d,0x291fc5d,0x3861fa160,0x7ae6d50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 65) (nx := s9_x_5) (decHints s9_P 234 [0x59012429b2e44901192d013910121209,0x98888ca0448880a04e4088889488888,0x8b1e198a91131d82a15920d131d11212,0xd040d102020941d8885a197902a1c92,0x910a20970d70d61d0051d41d60d03a05,0x1681811b2d102092b188871d70d60d07,0xb51d2e818e2d1d2d1c2d68a1d65a189,0x70707013d003d102097b0888c1d6621,0x2e7053d0833d023d74bc1d781d0ca029,0x1a1e373d063d120988b5ba1d77201ba9,0x37b8b493e388883d337be1d31b4b1b4b,0x4b1b6bb1d332]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 13 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelNA s9_T 7 s9_d_7 := levelStepA_fast (nl := 13) (nx := s9_x_6) (decHints s9_P 17 [0x888887922888888395e2]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 8 := lowSearchA s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 465848194735474295
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (1085102592571150095,6,[3,0,1]) := mkSliceA (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceDA := [(1085102592571150095,6,[3,0,1])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,2,4,5,6,9,10],[3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,16,32,64,512,1024]
def s10_QM : List Nat := [8,128,256,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x3fe0]) s10_cfg (LevelNA_nil s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 792082670686178046
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(3689348814741910323,4,[0,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s11_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 2 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,3,1,4,5]]
def s11_d_4 : List (List Nat) := decSt W_tab 350 [0x3349878,0x293d6cc,0x291fc5d,0x7ae6d50]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 4 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 4) (nx := s11_x_4) (decHints s11_P 8 [0x84320010]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 1080317444951510782
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceDA := [(6148914691236517205,4,[1,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s12_QM : List Nat := [1,256,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 17451714848096318
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s13_B s5_B s5_L (by decide +kernel)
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
def s13_d_5 : List (List Nat) := decSt W_tab 350 [0x293d6c5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x6e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 16957965407633198
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (1229782938247303441,5,[2,3,4]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (3689348814741910323,7,[2,0,3,4]) := mkSliceA (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (6148820867675914240,5,[1,2,3]) := mkSliceA (w := 16) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SlicePropA s14_R s14_T (47851476196393130,6,[4,1,2]) := mkSliceA (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SlicePropA s14_R s14_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SlicePropA s14_R s14_T (93823560602965,4,[3,1,2]) := mkSliceA (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SlicePropA s14_R s14_T (6148914691236517205,8,[1,2,3,4]) := mkSliceA (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SlicePropA s14_R s14_T (723401728380766730,4,[1,3,4]) := mkSliceA (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SlicePropA s14_R s14_T (3472328296227680304,5,[0,3,4]) := mkSliceA (w := 4) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SlicePropA s14_R s14_T (71777214294589695,8,[0,4,1,2]) := mkSliceA (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SlicePropA s14_R s14_T (14355442858917939,4,[2,0,4]) := mkSliceA (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SlicePropA s14_R s14_T (23925738098196565,5,[4,1,2]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SlicePropA s14_R s14_T (5787213827046133840,5,[3,4,1]) := mkSliceA (w := 4) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SlicePropA s14_R s14_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SlicePropA s14_R s14_T (2459565876494606882,4,[2,3,4]) := mkSliceA (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SlicePropA s14_R s14_T (1095216660735,4,[0,1,2]) := mkSliceA (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SlicePropA s14_R s14_T (361700864190383365,4,[1,3,4]) := mkSliceA (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SlicePropA s14_R s14_T (1085102592571150095,6,[1,0,3,4]) := mkSliceA (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_18 : SlicePropA s14_R s14_T (281470681808895,5,[0,3,1,2]) := mkSliceA (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_19 : SlicePropA s14_R s14_T (17361641481138401520,6,[0,3,4,1]) := mkSliceA (w := 4) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(1229782938247303441,5,[2,3,4]),(3689348814741910323,7,[2,0,3,4]),(6148820867675914240,5,[1,2,3]),(47851476196393130,6,[4,1,2]),(12297641735351828480,5,[1,2,3]),(93823560602965,4,[3,1,2]),(6148914691236517205,8,[1,2,3,4]),(723401728380766730,4,[1,3,4]),(3472328296227680304,5,[0,3,4]),(71777214294589695,8,[0,4,1,2]),(14355442858917939,4,[2,0,4]),(23925738098196565,5,[4,1,2]),(5787213827046133840,5,[3,4,1]),(12297829382473034410,7,[1,2,3,4]),(2459565876494606882,4,[2,3,4]),(1095216660735,4,[0,1,2]),(361700864190383365,4,[1,3,4]),(1085102592571150095,6,[1,0,3,4]),(281470681808895,5,[0,3,1,2]),(17361641481138401520,6,[0,3,4,1])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_19
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,0)]),(1,[(0,0,3),(1,4,2)]),(0,[]),(2,[]),(0,[(2,0,0)]),(3,[(2,2,0)]),(4,[(2,1,0)]),(3,[]),(5,[]),(6,[]),(7,[]),(6,[(2,0,0),(2,1,0)]),(6,[(2,0,0),(2,1,0),(2,3,0)]),(2,[(1,0,2),(1,1,2)]),(8,[(1,0,2)]),(9,[(1,0,1),(1,2,1),(0,3,5)]),(9,[(1,2,1),(0,3,4),(2,2,0)]),(10,[]),(4,[(1,0,2),(1,1,2)]),(8,[(1,0,1)]),(9,[(1,2,1),(0,3,4)]),(8,[]),(8,[(2,0,0)]),(8,[(2,1,0)]),(8,[(2,2,0)]),(9,[(1,0,2),(1,2,1),(0,3,5)]),(6,[(0,0,1),(1,0,2),(1,1,2),(0,6,3)]),(9,[(1,2,1),(0,3,4),(2,0,0)]),(9,[(1,2,1),(0,3,4),(2,1,0)]),(11,[(2,0,0)]),(9,[(0,2,3),(1,4,1),(0,3,5)]),(3,[(1,1,0)]),(12,[(2,2,0)]),(12,[(2,0,0)]),(4,[(2,0,0)]),(3,[(2,1,0)]),(3,[(2,0,0)]),(6,[(2,1,0),(2,3,0)]),(1,[(1,1,2),(0,0,3)]),(13,[]),(1,[(1,1,2),(2,3,0)]),(1,[(1,1,3),(0,0,3)]),(1,[(1,1,3),(2,3,0)]),(1,[(0,0,3),(1,1,4)]),(0,[(0,0,2)]),(1,[(0,0,3),(2,4,0)]),(1,[(0,0,3),(2,2,0)]),(1,[(0,0,3),(2,3,0)]),(4,[]),(1,[(1,2,3),(0,0,4)]),(1,[(2,2,0),(2,3,0)]),(1,[]),(4,[(1,0,2)]),(2,[(1,0,2)]),(1,[(0,0,3)]),(9,[(1,0,2),(1,2,1),(2,3,0)]),(1,[(2,3,0)]),(12,[]),(6,[(1,0,2),(2,3,0)]),(4,[(1,1,2)]),(4,[(2,2,0)]),(2,[(2,2,0)]),(14,[]),(13,[(2,0,0),(2,1,0)]),(3,[(2,1,0),(2,2,0)]),(3,[(2,1,0),(2,0,0)]),(3,[(2,2,0),(2,0,0)]),(0,[(2,1,0)]),(6,[(2,1,0),(2,2,0)]),(11,[]),(6,[(2,2,0),(2,3,0)]),(9,[(2,2,0),(2,3,0)]),(9,[(0,2,3),(1,4,1),(2,3,0)]),(9,[(0,2,3),(0,3,1),(1,2,5)]),(15,[]),(6,[(0,0,1),(2,3,0)]),(9,[(2,3,0)]),(9,[(2,2,0),(2,1,0)]),(9,[(2,3,0),(2,1,0)]),(9,[(1,2,3)]),(6,[(1,0,1),(2,3,0)]),(9,[]),(11,[(2,2,0)]),(9,[(1,2,1),(0,3,4),(2,5,0)]),(9,[(1,2,1),(2,2,0),(2,3,0)]),(9,[(1,2,1),(2,3,0),(0,5,4)]),(11,[(2,1,0)]),(3,[(0,2,0)]),(9,[(1,0,1),(2,2,0),(0,5,1)]),(9,[(1,0,1),(2,3,0),(0,5,1)]),(9,[(2,2,0),(0,4,1),(2,3,0)]),(9,[(2,0,0),(2,2,0),(0,5,1)]),(9,[(2,2,0),(2,1,0),(1,5,2)]),(6,[(2,0,0),(2,3,0)]),(9,[(2,2,0),(0,4,0),(1,5,1)]),(9,[(2,2,0),(0,4,0),(2,3,0)]),(9,[(2,2,0),(0,4,0),(2,1,0)]),(9,[(2,2,0),(0,4,1),(1,5,0)]),(9,[(2,2,0),(2,3,0),(2,1,0)]),(9,[(2,2,0)]),(13,[(2,0,0)]),(9,[(2,2,0),(2,1,0),(0,5,0)]),(9,[(2,3,0),(2,1,0),(1,5,2)]),(9,[(2,3,0),(2,1,0),(0,5,0)]),(16,[]),(9,[(2,1,0),(0,4,0),(1,5,2)]),(17,[(2,0,0)]),(17,[(2,3,0)]),(3,[(0,1,2)]),(1,[(1,1,3),(2,2,0)]),(9,[(1,0,1),(0,2,3),(1,5,1)]),(1,[(1,1,3)]),(2,[(1,1,2)]),(3,[(0,1,2),(1,2,1)]),(18,[]),(9,[(1,0,1),(1,2,1)]),(9,[(1,0,1),(1,2,1),(2,3,0)]),(9,[(1,0,1),(1,2,1),(2,2,0)]),(9,[(1,0,1),(1,3,1)]),(9,[(2,1,0),(0,4,0)]),(3,[(0,1,0)]),(9,[(1,0,1),(1,2,1),(2,3,0),(0,6,5)]),(6,[(2,0,0),(2,2,0)]),(6,[(2,0,0),(2,2,0),(2,3,0)]),(6,[(2,1,0),(2,2,0),(2,3,0)]),(6,[(0,0,3),(2,1,0)]),(12,[(2,1,0)]),(17,[]),(6,[(0,0,1),(1,4,2),(2,5,0)]),(9,[(0,2,3),(2,3,0)]),(9,[(0,2,3),(2,1,0)]),(17,[(2,2,0)]),(1,[(2,1,0),(2,2,0)]),(9,[(0,2,3),(1,4,1),(1,0,5)]),(17,[(1,0,2)]),(9,[(0,2,3),(1,4,1),(2,0,0)]),(9,[(0,2,3),(1,4,1),(2,5,0)]),(6,[(0,0,1),(1,0,2),(1,1,2)]),(19,[]),(9,[(1,0,2),(2,1,0),(1,5,2)]),(9,[(1,2,1),(1,0,4),(0,3,4)]),(9,[(1,2,1),(1,0,4),(2,3,0)]),(9,[(1,2,1),(1,0,4),(2,2,0)]),(9,[(1,2,1),(0,3,4),(1,0,5)]),(9,[(1,2,1),(2,3,0)]),(9,[(1,2,1),(2,0,0),(2,3,0)]),(9,[(1,2,1),(2,0,0),(2,2,0)]),(9,[(1,2,1),(2,3,0),(2,4,0)]),(9,[(1,2,1),(2,2,0),(2,4,0)]),(6,[(1,0,2),(1,1,2),(0,5,3)]),(9,[(2,1,0)]),(9,[(1,0,2),(2,2,0)]),(9,[(1,2,1),(1,0,4),(2,3,0),(0,6,4)]),(6,[(1,1,2),(0,4,3),(2,0,0)]),(6,[(1,1,2),(2,3,0)]),(6,[(2,0,0),(2,1,0),(2,2,0)]),(1,[(1,1,2)]),(13,[(1,0,1)]),(3,[(1,1,2)]),(1,[(1,2,3)]),(1,[(2,2,0)]),(6,[(2,2,0)]),(6,[(2,3,0)]),(9,[(1,0,2),(1,2,1)]),(6,[(2,1,0)]),(9,[(1,0,2),(1,3,1)]),(3,[(1,2,0)]),(9,[(2,2,0),(0,4,1)]),(9,[(0,2,3)]),(9,[(0,2,3),(1,4,1)]),(9,[(0,2,3),(1,2,3)]),(9,[(0,2,3),(0,3,1)]),(9,[(1,2,1)]),(9,[(0,3,1),(1,2,4)]),(9,[(1,2,3),(1,2,1)]),(9,[(1,2,3),(2,2,0)]),(9,[(1,2,3),(2,3,0)]),(9,[(1,2,3),(2,4,0)]),(9,[(1,2,3),(2,1,0)]),(9,[(0,2,1),(1,4,3)]),(9,[(0,2,1),(2,3,0)]),(9,[(1,2,1),(2,2,0)]),(6,[(2,0,0)]),(9,[(0,3,1),(1,3,1)]),(9,[(0,3,1),(2,2,0)]),(9,[(0,3,1),(2,3,0)]),(9,[(1,3,1),(2,2,0)]),(9,[(1,3,1),(2,3,0)]),(9,[(2,2,0),(0,4,3)]),(9,[(2,2,0),(0,4,0)]),(9,[(2,3,0),(1,4,2)]),(9,[(2,3,0),(0,4,2)]),(9,[(2,3,0),(0,4,1)]),(9,[(2,3,0),(1,4,1)]),(9,[(2,1,0),(1,4,2)]),(6,[(0,1,3),(2,0,0)]),(9,[(1,0,1),(1,3,1),(2,2,0)]),(9,[(1,0,1),(1,3,1),(2,3,0)]),(6,[(0,1,3)]),(9,[(1,3,1)]),(6,[(0,0,1),(2,2,0)]),(6,[(0,1,3),(1,0,4)]),(9,[(1,2,3),(1,4,1)]),(6,[(1,0,1),(2,2,0)]),(6,[(1,0,2)]),(6,[(1,0,2),(1,0,3)]),(9,[(1,2,1),(2,4,0)]),(9,[(1,2,1),(0,3,1)]),(9,[(1,2,1),(1,3,1)]),(9,[(1,2,1),(2,1,0)]),(6,[(1,0,2),(1,1,2)]),(6,[(1,0,2),(2,1,0)]),(6,[(1,0,2),(2,4,0)]),(9,[(2,1,0),(0,4,2)]),(6,[(0,0,3),(2,2,0)]),(2,[(2,1,0)]),(6,[(1,0,3),(2,1,0)]),(6,[(1,0,3),(2,2,0)]),(9,[(1,2,1),(2,4,0),(1,5,3)]),(9,[(1,3,1),(2,1,0)]),(6,[(1,1,2),(2,0,0)]),(9,[(2,1,0),(0,4,3)]),(6,[(0,1,3),(1,4,2)]),(6,[(0,1,3),(2,2,0)]),(6,[(1,1,3),(2,0,0)]),(9,[(1,3,1),(2,0,0)]),(9,[(1,3,1),(2,4,0)]),(6,[(1,2,3),(2,0,0)]),(6,[(1,2,3),(2,1,0)]),(2,[(2,0,0)]),(9,[(2,3,0),(0,4,2),(1,5,1)]),(9,[(0,2,1)]),(9,[(0,3,1)])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[]],[1,2,3,5,8,9,10,11,12,13,18,19,20,21],[0,4,6,7,14,15,16,17,22,23,24,25,26,27,28,29])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,256,512,1024,2048,4096,8192,262144,524288,1048576,2097152]
def s14_QM : List Nat := [1,16,64,128,16384,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 233 65535 14 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,268439552]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,21,2,57,127,48,7,10,74,51,39,6,138,17,34,114],[24,62,5,56,9,81,35,36,8,61,23,69,14,104,76,53],[150,19,0,111,131,107,100,99,20,22,160,78,108,77,106,87],[172,93,37,54,112,134,156,157,126,11,31,158,52,79,63,71],[66,159,164,13,168,173,65,232,42,60,199,40,64,162,182,50],[169,29,122,120,33,86,130,68,119,144,109,167,231,46,1,58],[171,12,44,132,184,151,240,16,245,70,75,115,129,163,190,237],[41,80,181,188,239,244,247,251,47,59,281,73,349,123,201,234],[238,242,18,250,45,336,124,189,233,235,236,241,249,254,255,276],[277,285,83,391,407,180,195,206,221,4,246,248,252,257,272,273],[278,279,284,82,311,316,317,338,377,408,416,427,431,481,482,178],[192,198,243,253,260,261,38,275,282,286,291,329,101,341,103,354],[355,370,379,118,399,417,447,465,473,480,484,154,185,191,229,256],[258,259,280,295,297,300,301,303,306,309,312,314,315,318,333,347],[367,375,378,380,386,392,406,411,424,426,448,455,471,478,479,483],[492,493,495,496,497,500,519,564,607,621,622,161,193,262,263,43],[264,274,283,72,288,294,296,298,302,304,305,308,313,319,328,330],[331,332,334,335,345,358,359,369,371,372,373,376,381,384,387,388],[390,394,395,396,398,402,404,409,410,412,413,418,419,420,423,425],[432,433,434,438,443,444,445,450,456,458,462,463,466,474,488,489],[491,494,499,502,515,518,556,576,598,616,627,628,697,268,269,270],[271,287,292,293,299,85,307,310,96,326,337,339,342,343,346,348],[360,362,363,364,365,366,374,382,383,385,389,397,401,403,405,414],[422,128,428,435,440,446,457,460,461,464,469,470,472,475,486,490],[504,509,514,516,520,527,534,538,542,550,569,570,572,573,577,578],[589,591,596,597,604,606,613,626,630,631,632,638,645,666,670,674],[675,696,698,702,706,707,204,205,212,30,266,267,290,320,322,324],[325,327,98,340,344,350,352,356,105,361,110,400,415,429,430,439],[442,452,453,459,468,476,477,485,487,498,503,505,506,507,511,517],[522,524,525,528,529,531,532,533,535,539,544,546,551,552,561,563],[567,571,574,575,588,590,593,595,599,600,605,608,611,615,617,618],[619,620,623,625,629,637,640,641,644,646,649,650,651,656,660,661],[663,668,676,677,680,681,682,683]]
def s14_d_4 : List (List Nat) := decSt W_tab 350 [0x4d260034,0xa8b98ca8,0x7ba63cc,0x52a4cd0,0xa53e10f,0x2b58b4c,0x1c1cc7102,0x4f4d8045,0x4131584,0x14ecaac08,0x7afed7a,0x102565365,0x5049c4bd,0x4f49b0d3,0x4f5c6ad3,0x3097a954,0x4f929635,0x4f49b095,0x3116b658,0xa3c48ff,0xbc17c27,0x400ad658,0x3fe792cf,0x21b3c99ff,0x7aeb8a9,0x128fa1bd0,0x7aeb998,0xae137b7,0x147f1c60,0x41ffc1b2,0x7aeaa90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 31 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := decSt W_tab 350 [0xe6c4a6ca66,0xe748054ce,0xe10c6c3c7,0xdfc7883bb,0x201aab01ce,0xe27c8c604,0x61d6fee7f0,0x7dca888870,0x68d3d7f0ea,0xe2ace634c,0x430b170a6e,0x3937a692c,0x3ef874902e,0x392f015ea,0xa8fd81996,0xe69bc34b1a,0xa8b03572,0xea274fd7f,0xe6a0dddc28,0xdfeee64c2,0x70ed8ad0e,0xea2714077,0xab442ab,0x3839c487c,0x3c374ef9c,0xe69bc16b38,0xa8ae5590,0x50d1f63d0,0xac0575bd6,0xc991e2a4a,0xea2761df4,0x101d2366b4,0xea274fe09,0xffb6f805ce,0xe6a2683c1e,0x2ec5b51b29e,0xe6a0de98d4,0x7af2cb4,0x3fc3bb33906,0x84cf0c3ab3,0x850228a3ee,0xec3c26b43,0xec3addbbd,0xe1d8fad95,0x53fe67beb0,0x12905fc0bac,0xe01737461,0x53e24b857c,0x30f1df7a20,0xe371fba02,0x53e24b505e,0xe1d8dd753,0x30ece663f8,0x3a7588a98,0x30ecc3206f,0x3861fecb5,0xdfc58a7d7,0xdfc594447,0x38620c078,0x386f6a198,0x128fe6d6c00,0xdfc72d401,0x84cfba11dc,0xeef1f9bb5,0x31df8ba42e,0xe1eb161e0,0x327b6f18c6,0xe1d8dd073,0xe1eada4d8,0x128fe4bc6b8,0x3b421746a,0x128fe2a333c,0x38639d0e2,0x3a7588264,0xdfc575811,0x386202cd0,0xdfc628f29,0x3862b63e8,0x84c76af090,0x384126534,0xe3203491f,0x4ce56940e8,0x128fe2a2033,0xdfd139acb,0x386dc6f8a,0xdfc58a7b1,0xdfc594442,0x3864e608e,0x38768a036,0x386f69ac2,0x2f2b9beb8db,0x39367b804,0xe32035153,0x4ce5747800,0x128fe2a2867,0x3862b01ac,0x12905d114ab,0x392f04af8,0xe1db5111f,0xdfc6206a4,0x312278b0e8,0x392f015da,0xdfc58afe5,0xe322c6996,0x3876a7eba,0x4d1da3a39a,0x547e67698,0x485adb2f8,0xe322c6837,0xdfd2dbdcf,0x383eb2494,0x3839c4b38,0x3c374ef8c,0x384da6660,0x4d1da1c3b8,0x4a974c988,0xeb47c0dec,0xe32034909,0x386200ad6,0x26711a07fde,0x66dcbac2e,0x576162daa6,0xff4686512e,0x4ce56922d4,0x386208c84,0x205243ea9f8,0x20523b09993,0x20556cd02ce,0x267919e555,0x26ac364e90,0xe371fbaa1,0xe01737253,0x26768bddf0,0xe017371ae,0x53e24b5058,0x10ebd4c304,0x4f4d8037,0x6c6be28f21,0x6c6bd39dcd,0x6c6bd581bc,0x26794e3e63,0x267939b439,0x269f7c5208,0x267955b873,0x2679846867,0x2679b144c7,0x2679180f13,0x26793d7134,0x267192c7c8,0x2679180f8e,0x26722dec94,0x26716f843f,0x5123bdcf4,0x267939aebe,0x3484f699e1,0x2679abb421,0x26796fe3b2,0x267926f2c1,0x2679181883,0xdfc56cff1,0xf275875ef,0xdfc57efd3,0x2679180833,0x26793b8bda,0x26791a1be4,0x3473b78109,0x3472dd188d,0x3472e0d598,0x26791a596a,0xf2754b8d7,0x19c4ac1d626,0xdff481928,0x383f47cf4,0xa80d6e92e,0xdfd1cf35f,0x386e5c81e,0xf2754c10b,0x19c4ac1de5a,0xe0e9d6bf8,0x39349cfc4,0xa902c3bfe,0x2733a61b6e,0x2733a62243,0x26835c23be,0x392f015d4,0x387433de6,0x5123bd4c0,0x2733a61a47,0xdfc56d07a,0x26716f3c9d,0x38528e808,0x49274cd50,0x59204b3de,0x541a860386,0x1c9b6817af6,0xea81f7d9f,0xec3addc30,0xee5ffadf96,0xea78f96e5,0xedd36ae620,0xea7916f1d,0xe0173721a,0xed9dc07580,0x40dbbbb28ec,0x53e24c22b6,0xea8b8c540,0xe371fbaa5,0xef3188f606,0x53e24b5101,0x307e3860f6e,0xdfef7b91d,0x53dfcfca38,0xa8086b620,0xdfeee924c,0x709b6d2e4,0x53dfc6705d,0x4113a051af3,0xa80c16626,0xe0174cfa5,0xa80c0759d,0xf489153f6,0x1c9f1488dbe,0x14ecc83b6,0x53e24ce21e,0x6c5a11ba89,0x102565357,0x16131f334e1,0x16131e4438d,0x16131e6277c,0x4f5c80a5,0x6c97544f19,0x5049ca23,0x4f5c66ae,0x4f5c6141,0x309f0ac8,0x4f929b9b,0x6c5268efa5,0x6c66b7391b,0x6c52493273,0x6c524ce8a5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelNA s14_T 5 s14_d_5_0 := levelStepA_fast (nl := 31) (nx := s14_x_4) (decHints s14_P 127 [0xd390b75d039880b2875d82806d06d8aa,0x8c974d6baa8285d0874daa2816d06006,0xae3d80e8b00c4dc4d293d811d6b085d0,0x22aa36db1d4a4a8e3df00ce3db1db1d4,0x1d4ad4d0eb1df3de3d895daa295daaaa,0xd5bb1db1d0ea5d88593bb1d59d4db1db,0xae4d18d4d2bb1d10de4d11eb1d804db1,0xd1b1da5da5d8937db1d1a5d9bb1d37d2,0xe4d46db1d846db1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := decSt W_tab 350 [0x1f74926f94,0x3862555e4,0x6c52474b17,0x6c52474ad9,0x6c54e836ac,0x709b6a626,0xe46a3d11b,0x42aa05eec0,0xf2a1567e3,0xc3f05380f0,0xe50dcb2fb,0xe90c02bc3,0xb97a2b49cf,0xef1e0558b,0xf6f19247b,0xe468052c6,0xe4687c1f1,0xe10dd206b,0x68e85c69a8,0xe2a6b5e5b,0x42797f368a,0x4283a93354,0x42797f2e6d,0xef4760813,0xe50b934a6,0xe50c0a3d1,0xe10dd207a,0x76e22139e8,0xfcddd77df,0xe908dc43e,0xdfc6b5d21,0xce26bd8bb8,0x1fb1e405a0,0xff10dbbe60,0xece967097,0x1036d15f77,0xecde30f7e,0xdfc6b5d23,0x122015a6d38,0x42655a174c,0x42a24e2fbc,0xe908e14e9,0xdfcd9afd7,0xeb1ec04a4,0x436986870,0xdfc6b660d,0xe2f87cf3e,0x3b434330a,0xdfc7b7e8d,0xdfc6ba43d,0xdfdf9804f,0xf85e2f137,0xe1b0754e4,0x39fb3b8b0,0x49808b89ae,0x3b4342aed,0xe914303db,0x3a7b9bd34,0x5781f56be4,0x383fddc5f,0xa80e04482,0x796410670,0x384bc7e20,0x4088973ac,0x575e42dccc,0x383fdd59f,0x383ff03af,0xa819eea5a,0xb056bdfe6,0x3e79d40ec,0x3fe9223c,0x57c1d8ef9c,0x1c9f3d6c636,0xff4e3109a0,0x1958b32e9cc,0xa80889cd8,0x21b3e296c,0x5784857c0a,0x3b6d331e84,0xe2a8763fa,0x34b5810dc1,0xec66ad881,0xe74a3c992,0xe4163d191,0xe4154f753,0x622651e434,0x1faa394dcb,0x133797dbce3,0x7dd247c44e,0x7dee78c111,0x7dd2b9c9b1,0x7dd27df942,0x7dd2350851,0x7dd2262e13,0x34b55db459,0xec6477f19,0x34b55d9901,0xe46805c51,0xe2a63ef30,0xe2a786a65,0x42798c4294,0x3560bd9231,0x34b55d81ca,0x34b5524d79,0x347fa7abf3,0x68e849b8bf,0x104392e929,0xec6474c8a,0xec63c1839,0xe10ca6fc0,0x1179a65e3a0,0xdfd390d93,0xfd0572ba2,0xe748054c8,0xe7494cffd,0xe10ea3631,0xa7cc5f2864,0xe10c6bb93,0xdfc787b87,0xdfc5ca1a5,0x1f7492a5e4,0xdfc788afe,0x3b197157c,0x3473832d69,0x36b6f8e3ed,0x431cfa95b6,0x3884e816e,0x576103865a,0xe51a0ed85,0x41f2c1f41a5,0x1fb1e3feca,0xff10dbb78a,0xedfc87121,0x1fb1e21ee8,0xff10d9d7a8,0xe017416ff,0x13a7b7ad388,0x5760bc9b78,0x1f79a97e04,0x38620d7b6,0x575e6fb92c,0x422e7e5c0f6,0xa80b57938,0x7dd2261dc3,0x7dd249a16a,0x7dd2283174,0x7dd2286efa,0xf343f5f32,0xdfc698207,0xe2cf7b2ca,0xdfef7efac,0xe069b1f04,0x38b4782d0,0x45edae2d6a,0x70a016a66,0x70a55879a,0x42a250076a,0x426a1586a4,0x3862bb334,0x400d571b0,0xdfc5a441d,0x101274c131,0x3b421bb4e,0x578ebe55b6,0xdfc5c6d25,0xfa2031496,0x526af7862,0x5760d6b22e,0x5781f563b0,0x429e4c82916,0xaa43b23bc,0x3319db461fb,0x2a01cd57ce,0x38681097e,0x5760bcb82e,0x408801b18,0x575e398438,0xb05628752,0xe39ae1476,0x5760eb41da,0xff4e3102ca,0xa807f4444,0xdfc62070e,0x13a766983d0,0x3862bb1d6,0xedfedcdea,0x13aac0ace72,0x17ce07b0a6c,0x17cd8d06100,0xdfc620723,0x17cddecd60a,0xe017e7c2d,0x1107c63256,0x1c99b31a46,0x5760c7ef46,0x45a472a18,0x5760c7e2f8,0x5760c7bcb0,0x1c057fe541,0xe39b751b0,0x26717a72e0,0x575bab4bc0,0x3ff28170,0x24788af129a,0xe017eb0cc,0x3862c12e8,0x3862b149c,0x57c1dac74a,0x5760c8f468,0x5761f2d08e,0x1958b34c17a,0x5760c7f61c,0x7b9e08c,0x3866aa8fa,0x5761074362,0xa0f8407ce6,0x338d04520c6,0x590666eaf0,0xa807d65c0,0xfd51bbd09,0x3ea2b7130,0x57c4671fe0,0xa0f83ea538,0xbcb10a8f9e,0xe39dacea7,0xdfeee99d0,0x575e8805e0,0x384c993bc,0x3839afda0,0x579e11d0d8,0x338d0434918,0x575f881a84,0xff4e2f22e8,0x575e37df20,0x529c990,0x709b78086,0xa81abfff6,0xe01a1f481,0xa80cd4824,0x5760bcec22]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelNA s14_T 5 s14_d_5_1 := levelStepA_fast (nl := 31) (nx := s14_x_4) (decHints s14_P 90 [0xd0b8bf3d86ba5da5d00d910c2b27d37d,0xb95dbb95d56d036d0bb2b74d881e2be4,0x59591b7adaa292d57d8ad80b66daa28b,0xdb1da5d5b59fb4a598118b5bb1d4a4a8,0xd692056d0b8d8020caaaaf4dc8d8b846,0xd8df98a9d8d0b698695dd69d8d396911,0xa]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := decSt W_tab 350 [0xac05790e4,0x8f47d00004,0x19605df4fc6,0x5762f8788a,0xff15f68204,0x5760bdb936,0x5a6ebddcb6,0x19552fa40b4,0x5760bdc00c,0xa80cd4c3e,0xa80cce870]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelNA s14_T 5 s14_d_5_2 := levelStepA_fast (nl := 31) (nx := s14_x_4) (decHints s14_P 5 [0x6ddf9aaaa8ad]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (s14_d_5_0 ++ (s14_d_5_1 ++ s14_d_5_2))
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := (LevelNA_append s14_l_5_0 (LevelNA_append s14_l_5_1 s14_l_5_2))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 491 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := decSt W_tab 350 [0x505cf90ef10,0x137d524d8bf0,0x85c4077996d6,0xac0550566670,0xabfafda305d6,0x131fb1ceb788,0x14eface9e482,0x131f5d362471,0x131f01523d83,0x13a3c61ff766,0x54f29d06dc2,0x132055199f7a,0x5024bf87824,0x513f746f6b3a,0x5024bf811de,0x133aefa37b7e,0xe10c6c666,0x47b51e5473bf,0x47b509e66d17,0x4d1c07344da,0x133aefc50988,0x13925d235202,0x13e9a1bfa3d2,0x138b4beb1a03,0x98df5ee34182,0x133af02a0dd2,0x131f2789aab1,0x2b0181639000,0x131f01523d85,0x4d1881c9f00,0x133b254e1a8a,0x144ef49289a2,0x2b015b0e3fde,0x2b4aba7567b2,0x1a4601a054a82,0x13c332e26722,0x132629a6651e,0x13c333022de6,0xdfc74b0eb,0xe2d02e1ae,0x47b535563f74,0x506e3858a98,0x137d522be6a8,0x137d520a532c,0xe4154e6db,0x61d6f590ba,0x85c3e3b0a898,0x61d6f3b0d8,0xac055034c128,0xac0550132dac,0x7dd2261d9b,0x7dca7f313a,0xabfad9da1798,0x7dca7d5158,0x131f01523d65,0x8f51a158e5c2,0x135de00f6bba,0x5ac60ec20a9e,0x131fb1ad1240,0x131f2f362c01,0x131f01523d35,0x1364e22a4e46,0x51045dac4a2,0x131fb18b7ec4,0x139248b18e48,0x139248cd8223,0x131f01523d74,0xa26d1c6d9d42,0x131f014e8879,0x131f01524562,0x13261f6d8b72,0x4d1831e01ce,0x1326246c4d8e,0x4d1881cc3ea,0x1353902bb794,0x4fef3dc2df0,0xe8cb1668dca,0x1320086f016a,0x131f01bebccc,0x7c409c7b61b7,0xdfc626b9d,0x3862b405c,0xe27d3c66c,0x131f2794e1b8,0x3ac802a38,0x132624774df2,0xaa9629672,0x13685b631d88,0x3862ada16,0x691aab2f7ef6,0x3821995265787,0x290e55cfee7,0x4d15fccac5c,0x38425165c,0x142885b54cf2,0xdbbf8dabc3c2,0xe93856ec6fe,0x131f01345bdc,0x4d15f42591a,0x142885d140d3,0xdbbfb3e33160,0x123713cc47db4,0x135a6433f4de,0x3ee91f3d5e,0x131f27b85eaf,0xdfc56cf9c,0x13685b7f1163,0x505c834c750,0x50607be9248,0x3839ac31a,0x691ad166e460,0x1326249ac6d2,0xe017344a6,0xe93c548f222,0xa8082c6c6,0xc3e456ebb83a,0x131f016356ba,0xea27141d0,0xab44404,0x13685b63da2e,0x3864e586a,0x4d19f7db152,0x4d1881cefaa,0xe69bc342e6,0xa8b02d3e,0x387a8258a,0x691aac3169ea,0x3873f78aa,0x4d242c884c2,0x136ff945554d,0x134c6cf3fdd1,0x72d5d45b932c,0x42e3b4e86ecd,0x132159c4096d,0x1320366ee81a,0x131f013459c5,0x6782548d2ec,0x4d230ccb4fa,0x131bb656cec35,0x131bb37854496,0x131bb3770b91f,0x13fb19f95783,0x131f065c5b21,0x4d166ef39a0,0x42e3ba0fce60,0x136f79f054ac,0x84cf337cbc,0xec3c26c9c,0x1c114039b2314,0xe3734497b,0xe371fb9f5,0xe1d918543,0x136f797e4dde,0x53fe69965e,0x6c737e45c7,0x42e3d8b123a0,0xe1d8de217,0x42e3d6210ca4,0xb58897647b8c,0x42e3b26e7d8c,0x19615f3d0e26d,0x4d15f4dc540,0x134c9d840905,0x131f01346400,0x30ecc4afdc,0x42e41604905c,0x432d143173dc,0x4d15f4d9022,0x134c67f3aaf6,0x47d7fa95abb0,0x134c681cb316,0x134c681cb1b7,0x131f5d36244d,0xb5930db7a2de,0xb5930db7a17f,0xb5930d9d7683,0xb588bb2d6196,0x131f24fd5231,0x42e3d8b11cca,0x131f24fb724f,0x42e3d8af3ce8,0xe1e3f5c6c,0x131f0134adc7,0x42e3b4e87860,0x131f24fdd3e8,0x19615f3eb0ef8,0x5024bf846ec,0x134c9d9e3590,0x131f24fd4a0a,0x432d37fa59e6,0x5024bf811ce,0x42e61294451e,0x134c6a191f50,0x42e3b36cb3ac,0xb5930e3a7af0,0x131fd7e0bacd,0x42e48b948566,0x134c6990abac,0xb5930d9bc79d,0x131efee78f53,0x42e3b29b59ec,0x134c67d97fc4,0x134c67fb2506,0xe1d8de0b4,0xe1d8dc83f,0x47b52b1b806b,0xe1d8dc86c,0x134c68bb94ea,0x134c68bb938b,0x134c67d9680f,0x42e4ea22aebe,0x134c6870d71f,0x42e3b5816dfe,0x42e483e80450,0x1471e5202308,0x159ae0b66c58,0x43bfcdcb03a8,0xb5930dbf1ce8,0x134c67fb0dce,0x134c67fb0c6f,0x134c67d96759,0x131f2f362bdd,0x42e3e2e9f676,0x1471e4fe8f8c,0x43bfcda9702c,0xb5930d9d896c,0x131f014e803b,0x134c67d96fcd,0x131f014e886f,0x134c67d96f86,0x134c67f1bc0f,0x131f014e8855,0x42e3b50252ee,0x42e3d6210470,0x131f014f0a0c,0x128fe2a3336,0x38639c8ae,0x43bfcda96557,0x134d08d597db,0xdfc58a76b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelNA s14_T 6 s14_d_6_0 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 765 [0x5d68c5d2a3d22963d883bf982968a0d,0x5d841d06ba3d41d119aa06d72daa2988,0x55926da91b41d26d910c16d0e41db0d7,0x202939355f970b02963d1963d67b0d6b,0x6d779b575d8b6029005aa73d74dc91b5,0x2d812d12d910c910c3985d7c5d077391,0x1d861d9a9929657a92a12d85dcb53d01,0x3969e1dc4d52694b6969c4d61d42d726,0xe3d42d7261d61d4a9b073981dc4d5739,0xd071e3969e1de3d8269690a02d26961d,0xdc958c95700b36d95df9536d23981de3,0x3baa340c69e922527990805d910c68c5,0x692aa69d4d42d71217d17d8990297f98,0x17d04d42da959142df2d2a42de1dd4d5,0xde4de1d340c8d4d39bb1c4dbb894be3d,0x69837d696926904de1d0bfb599b72de1,0xda0d1e8817d29a9a934baa69827d8269,0xdb8d81d47d7778b5d72981dd4d395781,0xd0b2a939739856d393381d04df98a981,0x393957d88ad39a0da0d87ad17d393947,0x7d340c261a6f93af9f93ac8d395b27d0,0x27b4be4d0f9f9d8d14df9f914dd8df94,0xd221e086dd3e206f956d2290095df922,0x73d74df9000b902b57d2aa2e068b3bb5,0x208828faa06daa3e0f9f98b37d2a8df9,0x5dd89aa89282f008988b6b0b46daa,0x9073b69599290c999f9c8df9aa2005aa,0x9867d70e990a99993a69b99a171d1919,0x77379970a0a89dd7b0a0a3a0a7b0a599,0x59897d7992f8d87d25b99876d7fb29dd,0xaadd0a77d0a80b1b76ddb267d7b0ac9,0xddfb27397bdd39781b86d32d232d032d,0x896d735da7d77735d735d35d777397b,0xad92dcdd73a087d3986d92f077d0996d,0x2f32d232d090a19d009d28121c2050aa,0x95900dadd0924d829d24d50a0acdd099,0xda950de909bada9e9ddd6b2f3a7cb995,0x2f668edd8edd51d39abad0ac99a39a30,0x66295b0909094d94dc2f3b3a22fddf9b,0xdad02e69e8de8d58b729939b7d295b09,0x50cbb397a6ddad077397a6d776969f3d,0x92732593a3939d2f9a30e39361d71d4,0x3aead7cb995969296072957657296575,0xd61dd2d2ecb509096dfad6570ed3aa7d,0x70d771ed070d70ed3a390bd6981edd2,0x99971ddb2090bd092ed00919dfad0090,0x3ede9e2f992b869e9ddd5b992]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := decSt W_tab 350 [0xb5930d9b9ff7,0xb588976474b6,0xb5930d9d7ea0,0xb5930d9d7e97,0xdfc58af9f,0xb5930d9d7e7b,0x84cf0885bb,0x84c761995a,0xb58897647358,0xb5930d9b9ed1,0xb5930d9b9ed8,0x84c75fb978,0x42e3b4e858ee,0xdfc5726d9,0x131f0134b318,0x3861ffb98,0x134c67d7b5c1,0x131f01348207,0x131efeb15a5f,0x42e3b26524f8,0xdfc59311e,0x19615f3d0e268,0x4d15f446cac,0x134c67d98956,0x134c9d840900,0x131f01345d2a,0x42e3b516e29a,0x432d14316d06,0x4d15f44378e,0x131f013fc56d,0x42e3b4f39006,0x134c67e31e11,0x42e3b4f3b4f0,0x2f2b9beb206,0xdfc625df1,0x131f013fea30,0x3862b32b0,0x1665863a99a7,0x134c67e2ecd9,0x131f013fb91f,0x42e3b4f383b8,0x131f013f92d7,0x42e3b4f35d70,0x123713289beab,0xdfc620697,0x134c67e2c690,0x30ecce0f10,0x12905d10dd6,0x3862b0f24,0xe1db50a4a,0xdfc58af6e,0x42e41606680a,0x31226f59b2,0x3862ada06,0x42e3b532e422,0x131f0134b1e1,0x131f01f11ed7,0x19615f3d0e267,0x4d15f428e28,0x134c9d8408ff,0x131f01345bcc,0x42e416048828,0x432d14316ba8,0x4d15f42590a,0x131efeafc86b,0x42e3b2639304,0x42e41892c0a0,0x42e3b26487be,0x131efeafd1fd,0x42e3b2639c96,0xdfd139297,0x12905d10c77,0x3839af828,0x134c68064387,0xe1db508eb,0xdfc56cf8c,0x42e3b2b3a6a0,0x42e3f23d7198,0x31226d79d0,0x3839ac30a,0x386dc6756,0x134c9d840982,0x134c9d8482a8,0xe322c6990,0xdfc59443c,0x3864e585a,0x42e3b4e88ce2,0x386208de2,0x3876a7686,0x432d14321ec2,0x432d14d7c0b6,0x4d1da39b66,0x386f6928e,0x349993ec3651,0x34df74c4476c,0x13205cc43722,0x132003527eba,0x131f0134598a,0x6324470c1ac,0x4d22177622a,0x131efeac004d,0x131f065c4541,0x4d166ef23c0,0x348f1dc044c0,0x7c591949a7cc,0x3499c994f567,0x34998ed19fcb,0x34df6fa9b0e6,0x3499ca26c2f8,0x1c12c45a9d74c,0x3499cbda491c,0x20523d7db9c,0x267942fdb3,0x3499c998b293,0x26791bbd03,0x3499c998b26e,0x26ac38263e,0xe371fb9fc,0x6c6be28f1d,0x6c6bf54044,0x6c6bd39c5f,0x6c6bd7596a,0x3499b7b53634,0x348f3c619a00,0x267939aeb7,0x349a1b6af72f,0x3499a33fb989,0x3499a33fb569,0x34998ed1aec1,0x34ab0707b300,0x3499d8ea483d,0x34cdf771dd1c,0x26791819d7,0x3499e3232a1d,0x3499b5251f38,0x348f39d18304,0x2679188b51,0x348fd8433014,0x349991729020,0x348f161ef3ec,0x349613016026,0x26717113ac,0x348f79b506bc,0x4d15f4d901c,0xdfc58a839,0x34998eebfece,0x34998eebe376,0x47cd7f420f80,0x34998ef34648,0x354f3dd032e6,0x34998f14eb96,0x34998f14ea37,0x34998fcfd726,0x34998fcfd5c7,0x3499b7b52f5e,0x348f3c61932a,0x131f24fd5238,0x3499b7b34f7c,0x348f3c5fb348,0x131f24fb7256,0x349a8194d880,0x349993ec8af4,0x348f1898eec0,0x131f0134adce,0x34c6ffabe1d2,0x5024bf811c8,0x131f24fddabe,0x3499a33fbef6,0x47cdce33de70,0x47cd86c75ecd,0x3499a33fa7ca,0x267926f2a6,0x47cd93a6bae9,0x47cd86b4a2b9,0x47cd86a5b165,0x3499bcdd031e,0x3499d8f93db0,0x3499bcd19827,0x34ce0be57056,0x349a1b5c3856,0x34998ed1d39c,0x348f18df9d7a,0x3499a33fc055,0x3499e3321f90,0x349a2306af28,0x9dc978111830,0x349ae02301d8,0xfd52df78adb0,0x3499de06ba86,0x3499de06b927,0x3499a3400a28,0x3499a33fa7e2,0x3499a33fae93,0x34ab0707ac2a,0x3499a33fa7e0,0x3499a33fdd0f,0x34998ecfc809,0x34ab0705cc48,0x133aefa3636f,0x131f01347211,0xdfc58a79f,0x348f1898b298,0x3499a366e88c,0x34ab3cb245ce,0x349a6a9897fa,0x348fef44fbc6,0x131fd7e0bad4,0x349a79ea2dbf,0x3499919f6c80,0x348f164bd04c,0x131efee78f5a,0xdfc58a7da,0x3499bccdf3a6,0x47cdc9176d80,0x349a58b15100,0x349a06ea4200,0x34998ed1b844,0x3499940dd75e,0x34998ef35d86,0x349a06ea593e,0x2679181874,0x267917ffff,0x26793b83a6,0x3472dcd1a5,0x47cd86a5b82b,0x47cd86a97536,0x267918002c,0x47cd86a79554,0x34917def64e6,0x348f17464964,0x349a605bfa68,0x3499d8ea4996,0x3499d8ea4837,0x34cdf773b4ca,0x34cdf771d4e8,0x348f18993060,0x34998ef3464e,0x34998ef344ef,0x34998ed19fd9,0x3499c1ee090a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelNA s14_T 6 s14_d_6_1 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 807 [0x2fe91bd9999e92e99850c693ed61de2f,0xc7d099f2f0e6961dc7d42d79942d1bdf,0xd393761d3981dc7d071e39950c769e1d,0x5693bd092d04ed3a2bdb7dcb1b2b7db7,0x7d7b50c4bd3aa50c792d2bd32d5292d0,0xb4bde7de9d7d22b8692992999c4d2bdd,0x8f690925ed3a2694ed4bd2de7d569691,0xb9999690e9958f090d68f090d693bd85,0xc9ad7d2f50c9a341c9a9969e50c341c5,0xde7d232d90d13f6903f6988f6978ff50,0xd696edb50c98fd2da50c61d803f78f32,0x8f887ed42d7999a42d39d11d61d61d71,0x91ed6b98f7eda8f39db9a78f86bdc7da,0x88fe1d7ed5699990d3e69e939d2920ee,0x6ed9969221e69fa8ed069fb5950d229b,0x9ab13f696923f69d2d9ed3aea69692ed,0x6949d0e6990d90d0e6950d6bd06990d6,0x3909a0da0d33f0bd033703a49daed069,0x397b8fa99ad7d29a9393a939b7d39b7d,0x7ed5397a0d39b8f1e8a939d2930ea939,0x96a8ed039396a30d3359d39660ceb81d,0x53f39b7d9ed3aa91e39739333943f393,0xd3973f3930d6bd039a0d397bd0e39888,0x90f95069daed0393969d390b53fa0da0,0x3a3b00a35a4b245d5a20f9b8f32de7d2,0x3a43f5bd5ed3a292048f03a7b3bd5d,0x2d3a00508f51c0909ced0958f009f51c,0x933f92d23f30161c550090963f141c9,0xa7b7bf7d00a79d6baa89d0079daa0,0xa560d0e99209f73f561c68f9b73da2f0,0xd0867d0a7799211d69b94a161d73690d,0x9fab277998eed799ded1e997ded40d40,0xf02d2aa282b19f23d223d3beeda3f781,0x4a8d3f7992299071c990b1b93f02d283,0xed29f4a7a7a0fd29f99dba3e7afed29f,0x7799d3977c0dc0d4a29f4a4a0ec0d4af,0xa1fd23d21a6b0e1a0e29f3971fdab273,0xbd4ae3f4a40d2fd40d40dfedb1d4a1a1,0x779bd3b2fdc0d81b899d83fd7a3b40d9,0xc0e994fd0bbd1a83fd788a9d77708d7,0x5fda91fda904f09904f170cf3f0e9917,0x4f0a095fd02d20902d279f909093993f,0xbad29070a40d7992c9990a298bd0a0a1,0x6df00c8fd3e7a1bcbdba88cbd9b07a79,0xe3f6cb2fd40d570cb6d1ba9834d7a7ab,0xa929b9d29008d23fd677a002d99202d8,0xc999860a981ce92999839dbd366961d0,0x80a299fd7003d003a20a0ae9dbde960a,0x222902907fd4a6fd4acbd0b2d9fd9920,0x769698afd00e6984d84d0c0d24f0761a,0x1a8bfd00e1af00c3b7390bafd0778fd7,0xf4ac9d4a690a8c9d00a69699999cfd1a,0xda944f393944f4a339970c393e9bfd39,0x61a8a9d372690ae9290ab]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := decSt W_tab 350 [0x348f469a6cd6,0x131f2f362be4,0x3499e3232b76,0x3499e3232a17,0x9dc92e10bafe,0x34998ed1a84d,0x131f014e885f,0x34998ed1a806,0x34998ee9f48f,0x349994066582,0x348f18b2c94e,0x131f014e885c,0x3499b5251704,0x348f39d17ad0,0x9dc93086aef6,0x9dc930d70588,0x9dc93084cf14,0x34998f8e6b1a,0x34998f8e69bb,0x34998ed1a054,0x34901ab6bbbe,0x34998ed1b2cc,0x34998ed1a8c8,0x131f01c26c57,0x34998ed1a8c9,0x34998f5dd887,0x348f1926ad46,0x348fd84327e0,0x34998f92281c,0x34998ed204d4,0x7c409c5f4ff7,0x7c409c5f582b,0x34998ed1a837,0x7c59191eb0cb,0x349993ec6b82,0x348f1898cf4e,0x34998ecfee41,0x34998ed00999,0xf2754ba30,0xdfc5710f9,0xe017381ec,0x3861fe5b8,0x34999169378c,0x348f16159b58,0x131efeb15a66,0x349612f80792,0x34998ed1c1d6,0x348f18c758fa,0x4d15f443788,0xdfc5937f4,0x349993f7a29a,0x348f18a40666,0x131f013fc574,0x349a7f06a00e,0x34998edb2559,0x349993f7964c,0x348f18a3fa18,0x131f013fb926,0x34998edb40b1,0x348f18a41570,0x131f013fd53e,0xf2754ba36,0xdfc624811,0xe017eb904,0x131f013fd450,0x3862b1cd0,0x349a01cdd116,0x349993f77004,0x348f18a3d3d0,0x131f013f92de,0x349a01cdd7eb,0x3560bdad2bcb,0x2679251c4c,0x34998edaff10,0x26717a72e0,0xdfc62069e,0x349993f7741a,0x267696e7ea,0x3499c47885d6,0x348f79b6de6a,0x34d872c750fa,0x3862ada00,0x34999436f6b6,0x348f18e35a82,0x2733a61b68,0x352c4d642a46,0x349612f6290e,0x348f79b4fe88,0x4d15f425904,0x131f01fa776b,0x349b43cd9ac7,0x349a01cdcfef,0x34999167a598,0x348f16140964,0x131efeafc872,0x3499f796d334,0x348f7c433700,0x349a5106a63f,0x2733a61a0f,0x352c4d625298,0x349af2068bc7,0x34999167af2a,0x348f161412f6,0x131efeafd204,0x3560bdaf08f4,0x348f1614b5a8,0x348f18989cb8,0x349991675d1e,0x267406d0ee,0x34998efe7c07,0x3499c4788477,0x348f16641d00,0x348f55ede7f8,0x34d872c57118,0x3839ac304,0xdfd1ceb2b,0x348f18990342,0x38620c74e,0x3874335b2,0x348f193ef1c6,0x386e5bfea,0x4ebe685b8,0x7c4147bf595c,0x14094e7db847,0x145270990e7c6,0xb5dff329db3c,0x7c40d7aed631,0x7c40d7266294,0x7c40d7248825,0x7c40a179e671,0x7c868251f78c,0x136f5d6006b4,0x142f8295c4cd,0x136f58439eef,0x131f01346293,0x72a8689bf7ee,0x131efeabbed1,0x72a86613542c,0x4d15f3ece64,0x136f8df0119d,0x72a8689befd1,0x72f1c7e533ac,0x1409db0f9715,0x16773937a86d,0x140918d4f931,0x145270eab7e4c,0xea81f7ef8,0x1c114741f88dc,0x140b85fdaf8c,0xea7b8af43,0xea7916e93,0xe371fba68,0x14094e81754e,0xedd36cbdce,0x103146a8cc,0x1c1149014b3d5,0x13701f9aa45c,0x13701f98c9ed,0x73b8ef19cb3c,0x2c44141f565bc,0x1c114040d272d,0x1c11403869214,0x1c1140384b7a5,0x1c113cdda15f1,0x1c159aeb2270c,0x136f5d600780,0xe371de8f7,0x136f5d601003,0xe01734743,0x136f5d600fde,0x53e24b585e,0x136f5ad76c41,0xdfeeaa381,0x136f5ad76c1c,0x53dfc2b49c,0x136f5d6006fb,0x72af62f5ed84,0xe01737230,0x1325fb8e58b3,0x1325fb8e5804,0xa8079a084,0x136f5d6007c1,0x154e3da15f1d,0x53e24b5041,0x72af63bbdc38,0x72af62f5bc23,0x30165fc4d28ac,0x6c5a11bfef,0x94230aa73ff9,0x9422f6393951,0x9422f8cb3180,0x16131f334dd,0x1613205e604,0x16131e4421f,0x16131e7ff2a,0x6c97544f15,0x4f5c66a7,0x6c66b74409,0x6c66b72cd2,0x6c66b72f89,0x6c524928e1,0x1f748eafd0,0x6dc4d363a5,0x6c80456024,0x4264f8d9ec,0x6cca61c5b5,0x6c82d57b38,0x6c524753df,0x6c5763c4d2,0x6c54db2110,0x38397078c,0xa807973c6,0x513f67adec6e,0xe2a8763f3,0xe8915825b,0x137d667859e9,0x137d667855c9,0x85dfd21fbee0,0xfd3a493664f7,0xe468052bf,0xe2a63e59e,0xe2a6b54c9,0x135df493e478,0x42797f2cf8,0xfd3aa7b59a2f,0x14bb58b5d777,0x13df3ada078e,0x10ba02fc36998,0xe50b9349f,0x13e9b62da3b7,0xe908dc437,0x133aefbbbe9a,0x131f2281c6b1,0x2b017c5bac00,0x133aefb621ab,0x131f0148f22b,0x2b015b22d77a,0x131f1ac82be5,0x2b0174a21134,0x4d17b5b2034]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelNA s14_T 6 s14_d_6_2 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 906 [0xf72990a79020c020c227990733b004fd,0xae9cfd299961d899995b9929072008f3,0x7b1b2c9d3dfd761d54f6e9dfd995b990,0x54f00a3b00befde96239f3a6e9e98efd,0x2e1debdc6d7e3d64f42defd864f02d82,0xe99299218de9c6d2292e90299918d0aa,0x4ac6d24a4affd00f99e9ffd0e99e9e90,0xd200f2e6920bfbde9e9223da2de98fbd,0x811d42d28da9e94afbd42d88810f0a18,0x91b11d61d861d828d39694ac7d10f11d,0x1d28d0969e920fe1da2d8a2dd9d42d79,0x77e1dd9d09969e1d6949d6930fd2d69e,0x750f75a1c8a950f740f077909774f779,0x1df2de5df2d5a7739784f950c49f7977,0x3960f01db7d39d70c81d28d098a981d8,0x94ac6d293a93981dd9d073981d0cd69d,0x914f70f0000960faa4b209000790cda,0x40e39f90cd0a18d293b000940f0a30f3,0x6a79dd1279867d471229999281d39895,0xa81cd1b5225d039876d30aa94f2935a4,0x4f759997859f59a4f59ded1edb29905a,0x81b48ddb2eed5990f25980f748dfb27a,0xc4f83f69f881ba0f799259f4b1c29999,0xded89f995b79922990b1b80f32d232d8,0x15a27789e2d69f89f44da4f7440d40d2,0xf94f998c0f10d420e5a12da83fcaeed7,0x92aaaa8bdaa990bc0fb3ddb294f94fa0,0x5ae9d2ac0f59419f2adb48d5a8d0faab,0xb4faa90f99e9d89d0fb9480f892cd93f,0x2df0f99fc3f94f82bd4fdb294f1c1c59,0x86c1caaaa2b0f02d4be9d72de0fb9597,0xbb1dfed0eb1da5daac4f2b2b2cdaa2aa,0xd1b1db1d1e4fb1d5bb1d11b1d12bb1d2,0xa11f580c7ba91fd4b8f3de4f0fdbdd99,0xec0d4a11f580c4a7a7af4f580cb9f3e7,0x3905fab277b9f7397c0dc0d4a580c4a0,0xf599a1a1a05f23d20e1a580c580c23d7,0x1121f85941d41d595931f7a595941d21,0x41f59f9db1d115f1b1d591111fb1db1d,0x7a7ac9f18fd0d841d41dd0d3d1cb1d11,0x5f197a7af9d780c10d2227a25f18fd0d,0x35f19bddb9f31fbdd1d0d17a4cd780c3,0xd19591b41f592af4f59195959845fbdd,0xb193d1c880c8941d41d0e7a51f5984c,0xd4115f7b1c0dc0d15d15d151f880c0ad,0x9d780c10dc0dc0d10dc0d55f7b1c0dc0,0xc8915d8989c0dc0d10d780c10d4c0df,0x18f63dc0d0e15d89880c89c0d43d1c88,0x12dca53d1ac0dd9f18f63dc0d1c0dc9f,0x9f10d4235f0e5a395a1aca53d1a41aca,0xd2a1ae9fb3ddb20e1a780c780c12d39e,0xad3939da39395cd2ae9f59405f0e2abd,0x72d1a05912d880c72d0e1a5cd891b040,0xe591ad9a40d59596cd40d5921f8595cd,0xb31f87cd41d68d9a170c595958d170c0,0xaf12fda10c5b6cd1d0df9fb1d40d0bf,0x10d980c980c10d8871f11bf9fb1d800d,0xe4f59e3f1e599cd10d8cd8161ff9db1d,0xb81fb1d9bd11980c91f4b598cd171f7b,0xd58dd0d59170c8991f899cd11ad1e892,0xd0dccd1b1dd0dd0d3fdbb7cdd0d68dd0,0x1f35dd0dd0d08d5f1c35dd0d2ad881af,0xf2bdcd7a1aff3d3bccd7a82af35dd0db,0x91f45f88cd835]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := decSt W_tab 350 [0x133b254e13b7,0x2b015b22cf5d,0x2b01bc3f2fb8,0x2b4aba6c1338,0x146eb0a5f0ed,0x1519e450e7f5,0x143dc675270f,0xecde30f77,0x13844eead8b2,0x131efebab073,0x8f519ec158d0,0x5ac60c4869c2,0x5ac60c4861a5,0xdfcd9ba9b,0x13e9a1e14247,0x7c409c810417,0xdfc7a5b5e,0x131f2f48e12b,0xdfc6b5c7b,0xe2f87c5ac,0x131f2f48e0f8,0x3b4342978,0x1472395006dd,0x13e9f611276f,0x139248afa8f2,0x131efebab082,0xa26d19d61050,0x1353675cc696,0x4fecb0d3cf2,0x4c750a778a7e,0x4fecb0d34d5,0x7c409d1fe5eb,0x132299467584,0x4cdfcf6ebe0,0xe5bba814bba,0x3861fec94,0x556241b5282,0x9bb361e3e36,0x131eff128a4d,0x4cdfced9205,0x4ce7506344c,0x383fdd2cd,0xe5bba7d8951,0xa80e03af0,0xc3e0cbb9055e,0x131f01352f82,0x131f0195969c,0x1372dbd1454c,0x386207802,0x38680df1c,0x776f4761272c,0x5760bc8dcc,0x3861feca5,0x556241b4a65,0x3861fed6c,0x47b50a00b651,0x133aefbda6a9,0x131f5d7b4d39,0x131f254272f0,0x502aa863994,0xac05502d5e56,0xac2bbf33a320,0x131f251d10a0,0x135713b959d8,0x5027769d034,0x47abc40eb798,0x47aaefaf1ccc,0x47aa93ad51fd,0x482f587b0be0,0x54f29b289db,0x131f0134590f,0x51045bce07c,0x502c6a48126,0x6714c2f5bc6,0x1320317419b0,0x13203195befe,0x13203195bd9f,0x14eface9ceac,0x14eface9d2c2,0x14eface7f43d,0x131f5d3631d4,0x13a3c6021cd2,0x131f0139f903,0x13a3c607b2e6,0x54f29b82942,0x131efeabbf2d,0x13a3c3797910,0x54f2729ef6c,0x1320551989a4,0x132055198dba,0x13205517af35,0x7c418f26444d,0x1356e85a4f22,0x5024c0ac57e,0x513f4b9e94e2,0x513f5341c43a,0x5024c0348c9,0x513bd4ceb1a6,0x1ca971010d55c,0xe5ba6765656,0x513f4b9ad279,0x1372ff9a2b56,0x348f3c618af6,0x13208ac42b75,0x5024c593ef2,0x776f6b2a0d36,0x57848573d6,0x50249ff6104,0x6eb71e088fc,0x137d66785f56,0x47b538151409,0x137d6678482a,0xe4163d176,0x47b54ef18189,0x47b54ee29035,0x135e2545966c,0x138493f7d540,0x135e250f602f,0x5b247409b3e6,0x85c3e3f7a95a,0x14bb8943fab0,0x10be292179186,0x137d667860b5,0x13928dbca580,0x13e9e6bbc6f0,0x137da13f5987,0x86302e4b5d46,0x137d6678aa88,0x137d66784842,0x137d66784ef3,0x85dfd21fb80a,0x137d66784840,0x137d66787d6f,0x137d52086869,0x85dfd21dd828,0x137d520a4089,0x85c3e3b0be78,0x137d669f88ec,0x137e305bb520,0x133aefa36373,0x85e007ca51ae,0x86f3d70ec0c6,0x2b015b0e4037,0xac05648139d6,0xac2c0e257210,0x13c347541505,0x4816de67cfa9,0x133af083c94e,0x133aefc520b9,0x13c34773dbc9,0x13e9a1df54b9,0x138b4beed709,0x133aefc329a0,0x133aefa18895,0x131f2ca618e5,0x2b01867ffe34,0x4816de4808ec,0x4816de462e7d,0x98df5ec55d9b,0x133c6c6a40ad,0xac2bc6b8f26d,0xac05648122aa,0x7dd2350836,0xac2bd3984e89,0xac2bc6a63659,0xac2bc6974505,0x47b537f1baa1,0x47b537f19f49,0xe2a63ef29,0x47e987305e27,0x47b5540df533,0x34b55d81c3,0x47b5d3d4fca3,0xec6474c83,0x47b537f18812,0x47b537e653c1,0x47e986fa2bf0,0x135df481338f,0x47b59670efd9,0x13df3ada1119,0x4946eb2ec26b,0x47b55e46d713,0x9dd722a0d1c1,0x47b5820deda3,0x133aefa37b78,0x131f0155fe35,0x2b015b2fe384,0x47b5820e04e1,0x47c6d1518d91,0x47b51e546221,0x47b50a062215,0xe10c7533a,0xe748054c1,0x13e9b62dad49,0x133b3ed894f1,0xe10c6c660,0xe10c6b201,0x133aefc32dc5,0xdfc7871f5,0x1f74ae7634,0x47c6d151765a,0x47c6d1517911,0x2b6da5a8f9ff,0x47b5591b74c1,0x47b51e546b8b,0x47b509e664e3,0x47b51e54624e,0x47b509ea1b15,0x47c682201f54,0x133aefa726f3,0x47b509e6745a,0x47aa93b305a4,0x131f013a0d43,0x49bef1aa319ad,0x138463a394f9,0x135df4c65850,0x5ae260d9d2d4,0xfd6ed30609dd,0x135df507c455,0xfd95071c33c5,0x146eb0b4e660,0x143dc6840d83,0x1384635e6bec,0x138454073ebd,0x133af4bdf9bf,0x8f6d94c4a21c,0x135de52a0b9f,0x5ae2024bb30e,0x135de52a1b16,0x5acd091beccc,0x135df47f5504,0x5ae2024baaf1,0x5ae1ffc30e26,0x14bb448ceac9,0x13df26b11ae0,0x10b849fcfd3b4,0x133aefc53c11,0x13925d686539,0x13e9a204b709,0x131f017b6a08]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelNA s14_T 6 s14_d_6_3 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 672 [0x5af0af15d5af65f15d8989acd83af17a,0xc0d38ef1c35d195fd0d11abdcf1c35d1,0x77acd8002c9cd6af81fc0d375f95f61f,0x5a4b1f3e5a77a5f8b5f7c1f7777dda5f,0xa9da7d60d9af60d85bc1f902c5a88d1f,0xbdb5fca35dca35d8aaf60dd1f460d60d,0x96d7afdadabaf4fd5a0baafcaecd4cab,0x1f3bccdcafcafbcd8e02cdac5f485fda,0x97baf0daf14f1bd5f1ac5f0ecd1a2b8a,0xaa2790e0a1af9fafd0fa0deafe9ff2da,0xbfa0df5f2cd8880bf5fd381d30d88eaf,0xfaf7972d1e0984be5f894eaf7992f891,0xaf00aa9f34b2212c0320a9f2e5f72d59,0xaaa06faa03b0bfaaaa23cd38daa0aa0d,0x5b83af81cd09093b812caaaa24b4afa,0xaa283bf01daa3cd122caaaa8f12caa3b,0xb06f09f5faa20af12c096baa9b912caa,0x60dc9492444091bfaa20a522c096baa0,0xad7991b8a9369e923a2799c929570da5,0xdaa3b001d09aafdd00a30cad16f4979b,0x2c65bf9ac2f4bf01d01d16f201d92d01,0x1d41dd22c910ce1f82e41d1b5bf59892,0xd1ad598b6922c6cd8b65959d22ca91b4,0x9a92952ad27cd6741d68d29658d32d32,0x80ce22c22059293a9692db7d5f9e22ca,0xf22c73d74d73d032c74d5f22c07a222b,0xb541dd0d5463dd0d75d442b5819d0d08,0xb6bfba886bf3bc95541d26d0716d07a3,0x1ba9d80c21d7a7a632cc80c532c4e7a1,0xbfd0d00d26f16bf88bf2bb1de80c632c,0x6fd59156f146fd0d836fb0d11159cbd5,0xf1f1bbf5926f1113b232cabf922c36f1,0x591800d832c7fd342ca22c800d17bf88,0x6f3b2b46f2a3b2b9bf10d88542c1442c,0xdd0db1d59590b179d0d5935d76f898b5,0xa00d26f5bb1dfcd56f146f599bf21800,0x41d41dd0dd0df3df3d632c0ea6d532c7,0x942cb22cd0d41d842cf80c41dd0d41d8,0x88b42cd0deb36fb0dc9fb1dd0dd0d24f,0xfb10cdbf87a7aa42c2e841d41dd0d41d,0x2ca6ddbfb0da6d8fde1fa6d0ed0d7a96,0xb42cb6df3d842c153d252cd22c17a805,0x86f0e41d7a17afbff3d896fb0df3d25f,0x96fa9190c7a13d21dfbfc10cebf7ab0d,0x252ce98a6fbbd0d30d450cd2fd2f290c,0x418940d00d8bf800d1b1d490c59fbf59,0x59f1f71f6bbf61f590c136f16abf8f9f,0x191f59d3daa88cd8a81f590c66f75f19,0x22d0dd0d735d89aaacd02f]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := decSt W_tab 350 [0x4d1c0556a46,0x4d1c05b005a,0x4d1c0556229,0x55685231b14,0x13df26f286e5,0xfecbe8058995,0x133aefc54b19,0x13925d7cf640,0x13e9a2194810,0x13925d44e2cb,0x133af0247661,0x133aefc50982,0x133aefc50c39,0x133aefa36723,0x131f2f362fe1,0x2b0189101530,0x1472395efc50,0x9db108240f75,0x13925d233c2c,0x13925d234042,0x13925d2161bd,0x13924dcc0efd,0x133af4bdf9ce,0xa2890fd9599c,0x159b74c9d538,0x13e9a2462315,0x13e9a1bf8dfc,0x13e9a1bf9212,0x13e9a1bdb38d,0x131f013459b5,0x119d8dd9133fc,0x14ec2e90e749,0x14ec2e789a9c,0x27b55429076bc,0x131f01345a12,0x138b4c55a565,0x38c52d590c530,0xfd9bf0136d45,0xfd9bef8cd82c,0xfd9bef8afdbd,0x98df5ec55e4e,0x2b6ddb53977d,0x16835f4e5f38,0x15b723537fb7,0x138b4bcf1df4,0x138b4bcd3f6f,0x138b4bd2d583,0x98df5ecafd02,0x131efeabbfa0,0x98df5c3cc32c,0x38ba7671f1dc8,0x133af1eeb488,0x13c347daaa25,0x133af029f7fc,0x133af029fc12,0x133aefa189a4,0x131fb9343aad,0x2b02130e1ffc,0xdfcdf4042,0xfd3a1b2eeba3,0x133aefa370a8,0x133aefb43daf,0x2b015b20f37e,0x133aefa3998c,0x133aefec569f,0x131efeb8d459,0x2b015892b9a8,0x4d15f4bc8a8,0x133b254e04b4,0x2b4aba578d1e,0x2b015b140f1a,0x2b016035e900,0x133b254e08ca,0x144ef49277e2,0x2b015b1976c9,0x2b4aba5d2332,0x1a46019ed0602,0x131f017f1d8d,0x2b015b5902dc,0x131f64e4917d,0x2b01bebe76cc,0x17760cb693cd,0x131efeaf9212,0x131efeabbf2f,0x4cde87be56c,0x133b254c2a45,0x144ef490995d,0x2b0158895fcd,0x2b0160340995,0x2b4ab7cee95c,0x1a460175ecc2c,0xedfca48cf,0x44f8100450c37,0x4d15f60ed5a,0x14676ec576cd,0x1368607d9e3d,0x4d15f60412d,0x4d1670aeaf5,0x6921a56b766c,0x133b2cf8ae16,0x141a8bf066d6,0x133b254e04c5,0x133c2f14f56d,0x168876a699f5,0x133b254e0518,0x133b254ebe9d,0x2b015b6f6cf2,0x1fb1e3f696,0x15cd4fac8c036,0xff10dbaf56,0x2b4aba578501,0x2cb61854aa0c,0x4aefff1739bfc,0x4d48be323f4,0x2b4aba578446,0x2b4aba5815d6,0x2b4abb55b9ac,0x1a46019e76716,0x500584978,0x19fa0357c0a86,0x168ce0305c1f,0x47b5f4fee959,0x14606cc6a73f,0x131f01346329,0x1bc4273c1554e,0x131efeabbf67,0x1bc427138b18c,0x47b565ea0be8,0x131fb1ad1263,0x131f0175c51b,0x1322d69bc0c4,0x4ce3a4c3720,0xe5bf7d696fa,0xa0f10bb1fb6,0x131f3e89a41d,0x4ce3a42dd45,0x52539db7eac,0x5760bcae9c,0xac057e0f6e86,0xac2c09090120,0xac0619f2cbe0,0xac05c82bbce0,0xac0550133324,0xac05554f523e,0xac055034d866,0xac05c82bd41e,0x7dd2262e04,0x7dd226158f,0x7dd2499936,0xac2bc6974bcb,0xac2bc69b08d6,0x7dd22615bc,0xac2bc69928f4,0x480fe1856789,0x13844f0c6ee9,0x135de02f3240,0x5ac63a33c8f4,0x48fa431eeae0,0x480fe165a0cc,0x47aa93ad51df,0x8f51a13b01db,0x163c62cbd1f0,0x14330108d34c,0x131f013459bc,0x17e2923bdf75c,0x159ed71e9c20,0x13c332e2514c,0x13c332e25562,0x131f01345969,0xe54d4b183b5c,0x131f015607b8,0x132629888a8a,0x1326298e209e,0x4d18d3e96fa,0xe9a824d7216,0x47b509ea1c8b,0x47b53a784d4e,0x47aa9124ee3c,0x131efeabf5b2,0x47b50c788a30,0xdfd390d84,0xf343f56fe,0x131fb1ad297e,0x131f2f55f280,0x131f2ca61907,0x13650d7e2a18,0x510712ea074,0x159ed71eb35e,0x13c333021810,0x13c333021c26,0x131f2ca61961,0xe54d7689fb54,0xdfc787b78,0xdfc56d657,0xe2ce5071a,0xdfc5c6c6b,0xe2cea9d2e,0x3b19700fa,0xdfeeada10,0x383973ddc,0x45e5fde876,0x47b509f731ff,0x47b50f13a2f2,0x47b50c85691c,0x47b509ea414d,0x47b514289874,0x47aa98d4fc40,0x131f065c03df,0x47b195b7687a,0x1326033e7019,0x152793fd13c2,0x48b4182e2fb5,0x168f73890215,0x48b4182c554d,0x168f738727ad,0x47b50c78c7b6,0xdfeeb1796,0x383977b62,0x47ae174455e6,0x132284cb5d85,0x152793fb353d,0xfa48f6a70,0x143e71ade0c8,0x146eb0a5f246,0x146eb0a5f0e7,0x162af2407708,0x143d7c7c3639,0x143d7c5c6f7c,0x131f013459b7,0x18c7dc00d80fc,0x13844eecb5d4,0x131f0139f8e5,0x8f51a140a142,0x131efeabbf0f,0x8f519eb2676c,0x5ac60ed4be3e,0x135de01330ea,0x5ac60ecd4189,0x5ac613e9b29a,0x131efeac528c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelNA s14_T 6 s14_d_6_4 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 564 [0x44d0d2945b4d0d64d0daa80cfb969aa0,0xc63d99bcd5bda7af3d60d465a7a6741d,0xb1fc9d0d555f1c79881af4192ccd952,0x22ca52c3b55c9952c085f52afc976999,0x6985076904d0d530d3936961da932a9e,0x825a0d73690d11d61d169f3d60d6940e,0xcf42d6a7890990d69698b52c2fb69c4d,0x7b0ac95a3a59a0d39398d6f3139a0d72,0x59162ce1de9b6f0a0a81b2cfdb2a6f59,0x1b5245d009f7a045d200a7a3b82262c0,0x52c273d001d1cf92d3af3b07a73d245d,0x9f1bc6f202faa4af089d7a262c3b1bb,0x381d3989010e1b089d6b5050089d462c,0xb03b0a0de6f60f33b1aa0df2d5393029,0xa232c4a6bf0be6faa4b2662c0a01d0a3,0xf00e695b6984d0c0dfcd71a229007bf4,0xcc80c7390b12f0739532c37776969812,0x39890c6cf8c9d4a1a1a86cf01a1ac80,0xa856f10d9bf136f5126f8cf39398cf9b,0xb0442cc95342c8976f49366f21dbbf34,0x9e91a3a2205c969990c950742c5642c4,0xe697dd7dd7cf2a3477812f1bb2abb15,0xca9cf41aca12df80cf80c699cf6960d4,0x2c015d942cda5ca12d60d05a0712d12d,0x69690e8b6986f5d9fcbf063d69c0da4,0x1ab10c12d390b1dd40dbf2e5a6981dd1,0xdd41afddadc5dc5d8960d1a82ddca01e,0xb0b2ddca153dbfd9cf53df3df3d81b1,0xdcacaa6da6d8bcf6901696905d05d169,0xf1b04ebf3939da39391b8acf2b434f85,0x10d8f6f1a0ca12d12dc10c1a2a1a0bbc,0xd11d60de3d8942d2af2dc2d2dda2d11d,0xf2a2ac2d8cf7497294729b2aa2df6fe1,0x1d32f32f891b0491e3932f2a8b2a4944,0x955af1a2a2a1a491a2a2a2b339f2dca8,0x990c206af5ef1c4b095fc9155cf1ce92,0x69ccf3933498969990c2e9]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := decSt W_tab 350 [0x4cde945ae16,0x135e1d64b6b6,0x131f0135ad49,0x5ac60f2337b2,0x42a24fff36,0x5ac60cc959c4,0x4d1611008d4,0x131f2f8fe5d6,0x131f2f362c72,0x131f7be0c9f9,0x13655cb8db0a,0x510c0695166,0x1392490b3286,0x131f014e88cd,0x131f014e88ea,0x13cdb36ab352,0x579171b29ae,0xdfc58a7a5,0x5791700fe76,0xdfc58afd9,0x131f7be0d217,0xdfcb267fb,0x400cc1a7a,0x400ca3a98,0x131fb1aec504,0x13e9a24088e4,0x131fb1ad1246,0x131fb1ad10e7,0x131fb18b6bd1,0x131f2f362cf2,0x1417409b9c2a,0x5c2a44c1286,0x131f2f363964,0x131f2f345adf,0x131f013462a1,0x1364e20c73b2,0x51045bcea0e,0x131f0139f8b5,0x1364e21209c6,0x51045c28022,0x131efeabbedf,0x1364df83cff0,0x5104334464c,0x131f0134a0d1,0x15390c3313f5,0x1325fb8e6b2c,0x4d15f3ee188,0x645ac6a636c6,0x51045bce1f1,0x13ea999f37c0,0x147239500836,0x1472395006d7,0x9db108151f72,0x139248b18614,0x139248afa78f,0x131f013462e0,0xa26d1c4fc2ae,0x139248b180d5,0x131f0139f9bf,0x139248b53da3,0x131f0139f8f4,0xa26d1c5558c2,0x131efeabbf1e,0xa26d19c71eec,0x9db0b3c7564e,0x9db0da1ca52e,0xdfc56cd7f,0x131f01470e91,0x131f01470e4a,0x131f227fec37,0x13261f62545a,0x4d18312cab6,0x1325fb9b7736,0x1353675ae13c,0x4fecb0b5798,0xe8c8895b772,0x1320a1c43ad4,0xdfd895672,0x1455f174ef0c,0x208bad64d428c,0x131f013fe228,0x13261f5b2838,0x4d1830b9e94,0x178784ee76a2,0x1326033f07a0,0x4d166ef7dfc,0x131f014ef2d4,0x1326033ea68e,0x4d166ef1cea,0x13536efe1094,0x4fed2ae86f0,0xe8c9038e6ca,0x4d1830b4e01,0x4c74f60983c6,0x4fecb01fdbd,0x4d18361442a,0x5760d6a9fa,0x9db0b8f0dcb2,0x9dad3f94a23a,0x9e437254411c,0x9da9c1218fa6,0x9dad77c23ea0,0x4d1a1783f0d,0xb5930f748190,0xb5930d9c818d,0xb5930e5dfebc,0xb5930d9ddb74,0x7c409c5f502b,0xb5930d9d7ed7,0x7c409c5f585f,0xb5dff2fee43b,0xb5930d9b9f92,0x13223b67fb24,0x1320086eeb94,0x1320086eefaa,0x131f01345a1d,0x639415329cc,0x131f01beb498,0x131f01beaf59,0x4d21c5af13a,0x131f013462cb,0x131f01470e7b,0x7c409c702a9f,0x131efeac3c75,0x131f029d1a62,0x3319db45b26,0x7c409c68fe7d,0x131f0395b96b,0x131f065c8169,0x4d166ef5fe8,0x7c362b4df4e0,0x131f065c0408,0x1320ebdeb2dd,0x1325fb9b6f02,0x4d15f4be55e,0x146769aae03c,0x131efeb8fa91,0x1325fb9b62b4,0x132296b0c2fc,0x4cdfa613958,0xe5bb7eb9932,0x131f01631d54,0x4d19f2f37de,0x1326152229a2,0x4d178d29ffe,0x146769aaede4,0x131f183fb531,0x132615221d54,0x4d178d293b0,0x13bc35fff6d4,0x13261521f70c,0x4d178d26d68,0x13bc3610c3ff,0x123711165703f,0xe187e739c,0x131f183f8ee8,0x39d2ad768,0x13261521fb22,0xa9a0d43a2,0x13685b631554,0x55626a7a6fe,0x691aab2447de,0x132661c164da,0x4d1c571db36,0xdbbf8d8de92e,0xe5bb7e9baae,0x13ae3eda2adc,0x559a28aa138,0x142885b3663f,0xdbbf8b125b08,0x1237113f3a75c,0x132296aee88e,0x71b9a310e,0x131f3e89adaf,0x13685b6136cf,0x4cdfaafbb00,0x52539e89448,0x691aa8960e08,0x13263b6c15d2,0xeb2f772f422,0xc3e42e1ae1e2,0x4d15fce91b6,0x4d242aaaa2e,0xe5ba64b587a,0x4d15f878201,0x131eff434cb9,0x146769a905cd,0x132284ffafa0,0x4cde8b025fc,0x99f4a3f471e,0x131f3e8f43c3,0x4cdf02677ad,0x525418bc3a0,0x13263b71abe6,0xe5badb66ef9,0xeb2ff16237a,0x131f01958fc6,0x1372dbd13e76,0x131f016317f1,0x131f0163ba8e,0x131f021fddd6,0x38680d846,0x776f47612056,0x5760bc86f6,0x4d19f27bb29,0x4d1a0062d2a,0x4d22bb0440a,0x4d2a13e699a,0x4d15f3f9f92,0xedfc693eb,0xdfc58afd8,0x1455f174e41a,0x13a76602c9a,0x208bad64eee7a,0x17ce06df62b,0x17ce071b336,0x17cd8c709ca,0xdfc58afed,0xe0eb01d20,0x131f0e71386c,0x3935c80ec,0x13260b53a4a6,0xa903eed26,0x13685b631015,0x691aab1d1bbc,0xe6629499e12,0x4d16edcd4d1,0x131f01d160b9,0x146769ab5310,0x131f01638280,0x131f03997633,0x131fd55c07e1,0x1326d23e7004,0x4d235eee660,0xdfcf3d407,0x386bca8c6,0x131f039b54b7,0x1666766f91be,0x146769aea573,0x131f0139f9c8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelNA s14_T 6 s14_d_6_5 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 520 [0x2c0a01d0c0d02faa002c000ac0d30c0d,0x5a01d07f01dccf33ad092d01daa02f10,0x9920ecb50da6caca60dc955ac95a9969,0xfe94a9999299690a0ae95a9929c99929,0x7f0996917f6927f861d4994a61dab217,0x695a295a5f5781d3927f040e39e1d692,0x3ad1f29369257af12db5f58c95ac1fc9,0x8af8972c8a93469699be920c5f01aecd,0x70fb72c1ad5ff9e02c0aaf3a9afc9ead,0x9369261d1999902932295caf0bafc72c,0xda2d11d9927909dcf0a49790939dcf3,0x837f29959837f994a329981aa0df2d69,0xf81decf30fe1d27f42d90da2d269e999,0xadafc72c3b0303070f212cb72cfcf40,0x9579999693a2960760bfcf0aecf3282c,0x999277b2c9699920da560dc9699905ac,0x2c9311dc7d6961d0df9969e50c0df3a6,0x90da2d7b22699955df94b39b90ca9ab3,0xdd9d93d61d47f2aa9bb10db90c42d42d,0xb69e90ee1d55de947f8939ab8b93dd4,0x8a9e5d81d81de5da935a69699947f50d,0x5d8a91781df0af9f980e397747f30df9,0x982055d3df1aa2d93d8882c3911d04de,0xd82c6f1df0696904df69aa00a4df2206,0xcc82c693b08b52caa92daa090b882c90,0x9c82c3b2df2d82caa16faaaa92daa782,0x9299998f82cf50c320dff50c0e9a890b,0x9392c6903f698192ce9f82c62e9e9996,0xdf320df4a4a192c03f5df8203f32d4b6,0x826902d2696981b6df3a2e9dbe50c886,0xf50c690b692c8299299992c99690b7df,0x3db915df93d7df11d57f2ab90c5916df,0x2c57f1a55db95903f55d8dfa2d57fab9,0x861d724a61dab22299b92c90d392c229,0x218992e1d9df6952696b699df]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := decSt W_tab 350 [0x1c5d031514722,0x132d07fdf538,0x4d86bae6b94,0xe662938cb6e,0x4d16ecc022d,0x142885b53b32,0xdbbf8d937f42,0x123711674cb96,0xe66290474fe,0x4d16e97abbd,0x4d86b7a13fe,0x726dc8ca8d0,0x142885b8fc53,0xdbbf92b58a60,0x123711b96d6b4,0x12366a0433a80,0x132d07c9a2de,0x118cb4eb5e,0x131f0e04cd3d,0x13685b66cce3,0x4d86bca7550,0x4d86b7a1405,0x392f015bd,0x64abeb0d8e0,0x691ab0393d60,0x131f065c03a0,0x13260aecd0e9,0x1326033e7012,0xe66290a0b51,0xa8fd81969,0xe66290a0b4a,0xc3e435be113a,0x1372d6b6ac0a,0xe39adfa7a,0x2671711baa,0x13685b630ff1,0x14d3b9603242,0x4d18305b51a,0x131f0139f940,0x13685b639e0c,0x529416de2,0x2cc8a0dae2242,0x575ba1f48a,0x3fe92a3a,0x55626a02a49,0x691aab1ccb29,0x259e52b31d542,0x4d166efe486,0x691aabdf336e,0x4d242b04042,0xee76007eb76,0x4d1c571d319,0x15a55be861e5,0xdbbf8d8de111,0xe5bab283681,0x99f47b6a4f2,0xc3e0b74afea6,0x1372dbd13d18,0x4d1e41c7a00,0x776f47611ef8,0x5760bc8598,0x6861c8508fc,0x259e528a39b6c,0x3856e111c,0x17a8abe54237,0x17aa7558a0bd,0x131efeabbff5,0x335a13011d9ac,0x3ad17dd112475,0x3ad176ca6f0c0,0x142885b35ce5,0xdbbf8b0591fc,0x99f4819bb86,0x131efeabbfa8,0x4cde87d26b6,0x4cde8cc7c48,0xc8a796102c86,0x559a281475d,0x17b23471e9df,0x15a55be6877d,0x131efeabbf81,0x16fd484e5d38c,0xdbbf8b0544a0,0xdbbf8b09012d,0x38571ce24,0x1237274898185,0x17b653e30377,0x131efeabbff8,0x29cc5576c1dac,0x1237113e6e7e2,0x99f4826d122,0x1236a1eb29426,0x132289ed6461,0x1379d62b0850,0x99f47b6a54c,0x99fb5948ace,0x70ed8ace1,0x99f47b6a531,0x810088827c66,0x131f83899b80,0x1372d6b4cc28,0xe39ac1a98,0x26716f3bc8,0x131f3e89a6ef,0x13685b61300f,0x131f3e8a4ae9,0x13685b61bf87,0x4d9fdc3d99eac,0x4ce5b7bbb5d,0x40874e400,0x575ba014a8,0x3fe74a58,0x52539df3a6d,0x691aa88cb42d,0x385758b2c,0x2a18c36314b8c,0x1eca97f7fec,0x5253abf8994,0x691aa950f998,0x1326806c07ba,0x13273d885398,0xb0557503a,0x4e3927e4666a6,0xe5c6ac96e76,0x1013da0f68d6,0xc3e42e0dcc7e,0x13685b634eba,0x131f01353914,0x131f01349504,0xe39ae1470,0x1372dbd23330,0x141ac945b216,0x1372dd077fda,0x14b1064970c6,0x1372dbd17684,0xe017379b4,0x13685b646c78,0x55626f62072,0x691aab72c152,0x96756bcbb12,0x15cb90cbae4f2,0x386208194,0x15d0ce1dc0136,0x22a744cfab5d6,0x3861fdd84,0x5760eb39a6,0x57c1dabf16,0x5760bd7bb0,0xff4e30fa96,0x5761f2c85a,0x1958b34b946,0x5760bcbf04,0x7aea974,0x4d15fce8999,0x4d242aaa211,0x4d15f3f7c06,0x2a19692d4a3d4,0x2a19333149286,0xa807a4e26,0x4d15fcf2ef0,0x348bcadaf2b5c,0x4d15f4065d0,0x4d15f40672e,0x691aacf96b16,0x4d242ab32e6,0x97550205c9c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelNA s14_T 6 s14_d_6_6 := levelStepA_fast (nl := 491) (nx := s14_x_5) (decHints s14_P 583 [0x61d60d67f74f99d92c02de1d9df42d69,0x2c47f850d82a57fa8ff92c28db90c49f,0x396911d93d877f0e93dbcf811d8ed80a,0xd1e55dadf55de1d1a2c11d93d6bdf92c,0xc6920e6949d69d5d6955df92c0969a2,0x693b0a2c06949d69ecf69d92cd5d0b02,0x969d5d126969d5d69e1d1a2c826902d2,0xa49d69f7d6990d6969adf8969018b898,0xcdf69aa697a2c49d77f82ccf49d6a2ca,0x3b67f090d2698edfaaddfaab92cf7d69,0x5d0b2c298ea2cf7d8990d69f7dcdf87b,0x69d0b2c09812cea2c39fcf00a35a5a3e,0xc01d912c1b2c92dfa2caa01d393b001d,0x6a7481d89395491e393b2c67f301d2b2,0x85b2ca0d381d4b2c50fd2fa92ad2f393,0x89395490e397b2c39da84f37494b2c77,0x939f2de5d97f0ee5d0b81d81d39381d,0x5a3393969d3959d2e39e5d81d30df92c,0x7f0a2c03969d39e6f3901d59d3942f39,0x2c3959d59d42f3981d1a2c033939339a,0x97bd3997fcb2c882c030dd5b2c3939bb,0xb2c39db2c69d77f038d6f69d7b2c01d3,0xd33988fb2c01d6b2c01d7bd39b7f39b,0x981d891b010e397bdb7f8c7f87f2df0a,0xc09ff91af91af91a7bd4c2c891b012e3,0x63b698229245d20997f5c2c3df03ad12,0xb42f24df3b820a0aab35a00a1af90d8f,0xd00a0a3a00a09f7a3b045d200a4b20b,0x6c2c1a66f9f900ad8f3a3a000ac0d30c,0x5d2a7fbdf01a382c1a5cf1a7c2cc2d1a,0xd82aaaa069690aaaaf989d0eaa06f24,0x607ff94cff901a92df8ff9007bcb2c9,0xac82c00a03d0a8c2c03b00f9db2c7a2c,0xc0a01dcdf30a03d6baa2bf000a9bb7f0,0x9d7a92d0c2caaaa292daa01daa3b0ac2,0x8ab1c2cd82c201d8bc2c92daa3bf3b08,0xc0d92d2b2c92dedf392d01dfc2caa3b0,0x1dfdf392d01d01daabc2c322c3b001d0,0xc92d92d1d2c92daaf8f1a3b001d0d2c0,0xc1a9c2c1af9f9c7fca2c3a0d2c92ddc2,0xe82c014d61a1b422c92d3d2c92d6bac2,0x5912d1a812d0512d079d793beb4bda2c,0x79d589daa12de8f794c2c72d1a0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((s14_d_6_0 ++ (s14_d_6_1 ++ s14_d_6_2)) ++ ((s14_d_6_3 ++ s14_d_6_4) ++ (s14_d_6_5 ++ s14_d_6_6)))
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := (LevelNA_append (LevelNA_append s14_l_6_0 (LevelNA_append s14_l_6_1 s14_l_6_2)) (LevelNA_append (LevelNA_append s14_l_6_3 s14_l_6_4) (LevelNA_append s14_l_6_5 s14_l_6_6)))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1606 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := decSt W_tab 350 [0x1a24e170234ec1,0x6d92406041ca4,0x4d27ae37aec,0x1a24650b52c185,0x1320646d0205,0x1a24a28c2da5a1,0x1a2463c970deb6,0x131f278f478b,0x4d18822260a,0x6967816ffbe1c,0x505c7e0aa1c,0x137d52246c98,0xac05502d4718,0x131f5d363a02,0xa9e055ee181632,0x131f24fd4a21,0x1356e8657e06,0x1a24949268d562,0x5024c15f462,0x47b51e545f48,0x131f017b7236,0x1a4a93a17b5c36,0x138b4bcf2622,0x15a358d136d9df2,0x133aefbf6c93,0x131f01523d13,0x1a4a93a17f0362,0x2b015b2c2262,0x131f01560fe6,0xdfc7883a6,0x47b50a0260e3,0x47b50f1ed1d6,0x131f228bb2d8,0x131f28591f07,0x4d188ebfd86,0x137d520a5326,0xe4154e006,0x137d520a4007,0xe4154dea7,0x61d6f58886,0x1a2463cf75137b,0x131f288f53fb,0xac0550132da6,0x7dd22616c6,0xac0550131a87,0x7dd2261567,0x7dca7f2906,0x13844eecbe02,0x1a7a585532ce22,0x5ac60edfed22,0x1a24a28c29fe76,0x131f2f364192,0x131fb18b7ebe,0x1ac1ff62bcd716,0x139248b18e42,0x131f014e95dc,0x131f014e8045,0x131f01523d2e,0x131f228b1b1b,0x13261f6d833e,0x4d1831df99a,0x9db0b8fc0b96,0x131f01bebcc6,0x7c409c5f65a8,0xa9e055ca6cf383,0x7c409c7b5983,0xdfc58af85,0xdfc74b8f7,0xe019129ea,0x131f01524536,0x3863d8db6,0x290e55d0040,0x131f0134c0c5,0xdfc573485,0x386200944,0x13bc35ffff02,0x1326246c12c4,0x1a2463ce6f6a20,0x4d1881c8920,0x13bc361bf2e3,0x1237111709f23,0xe27c88f54,0x131f2789aaa0,0x3ac74f320,0x1326246c16da,0xaa9575f5a,0x131f01525f2c,0xdfc58a74a,0x13685b631d82,0x4d1884b3d2e,0x3861fa2fe,0x55626b2d5e2,0x691aab2f76c2,0x1320f38b3aca,0x1320f3895c45,0x5fddbd45462,0x5fdd9461a8c,0x136f797e4ddd,0x1b514d7dbe054b,0x5b7351556fa210,0x1a6276573ccfe5,0x1b514da186eb55,0x1a62761f03f9b2,0x5b7382421a23bc,0x1a2464771a2213,0x1a6275f8ee3831,0x1320366ee3fd,0x1a24647719f656,0x131f01cd9f26,0x4d230c71554,0x1a6276293cd775,0x131bb37854079,0x1a6275fb552fd6,0x1b514d7dbdfa5e,0x13fb19f59662,0x1b514d7dbdfa5d,0x13fb19f3b7dd,0x1a6275fb3b04b9,0x1a6275f8b26bcb,0x5b73515560b20a,0x1a6275fb40a468,0x131f0139f8c3,0x1a6275fb40a45f,0x1a6275fb40a443,0x134c67dd2c63,0x42e3b4edc342,0x5b73515560b0ac,0x42e3b25f896c,0xe37344ad4,0x6c737e4720,0x134c67f393c3,0x134c67f1b3e1,0x1a635213fc3e0d,0xb5930d9d764d,0x134c67d797ad,0x131f013463f3,0x1a6275fb3b0f8c,0x42e3b4e82e8c,0x6209b0efaa5f78,0x1a62761f0465ae,0x1a62761f0408b6,0x1a627621815cc4,0x1a62761f474180,0x134c681cb310,0x1a635214166a98,0xb5930db7a2d8,0x134c67f393be,0x134c67f3925f,0x134c67d96763,0x131f24fd49fd,0x1a62761f03f596,0x42e3d8b11496,0x134c699468b4,0x1a6275fb552c49,0x134c67d8519d,0x42e3b4e8e87c,0x134c68766bd0,0x1a6275fbd446e9,0xb5930d9d7665,0x134c67d7b87d,0x131f013484c3,0x42e3b4e84f5c,0x134c67d97fbe,0xe1d8de0ae,0x47b52b1b7996,0x6209b0ef9032e7,0x47b52b1b7837,0x134c68bb94e4,0x1a6275fbd446cc,0x134c67d9d744,0x134c6870ceeb,0x42e3b58165ca,0x1a6276293cea96,0x134c67fb0dc8,0x1471e4fe8f86,0x9dd3a42faca6,0x43bfcda97026,0xb5930d9d8966,0x1a6275fb552bbc,0x134c67d97a4c,0x134c67d96752,0x134c67f1b3db,0x131f014e8021,0x42e3b5024aba,0x9db0d4f8b356,0x9db0d4f8b1f7,0x1a635213fc3e08,0x134d08d59106,0x1a635213fc3e07,0x134d08d58fa7,0xb5930d9d7648,0x84cf087ee6,0xb5930d9d7647,0x84cf087d87,0x84c7619126,0x134c67d9674c,0xdfc58a747,0x134c67d96743,0x134c67d790d7,0x131f01345d1d,0x1a6275fb3b08b6,0x42e3b4e827b6,0x134c67d96f80,0x134c67d96f9b,0xdfc58af7b,0x134c67d96f77,0x134c67d96f5b,0xe1d8dd04b,0xdfc58af61,0x134c67d96f5a,0x30ecc4b7da,0x134c67d99dd2,0x134c67d96766,0x131f01345bbf,0x1a6275fb3b0758,0x42e3b4e82658,0x134c67d78fb1,0x134c68224d43,0x134c67d79064,0x134c67d78fb8,0x123713289b677,0xdfc56cf7f,0x134c67d78f78,0x30ecc2d7f8,0xdfc593118,0x12905d10dd0,0x3861fd80c,0x134c67d98950,0x134c68207018,0xe1db50a44,0xdfc58a73a,0x42e3b516da66,0x42e416065fd6,0x31226f517e,0x3861fa2ee,0x3499c998b26d,0x47dba3a0b17950,0x13205cc43305,0x47e9f1666138b2,0x47dbd48d5bfafc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelNA s14_T 7 s14_d_7_0 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 4491 [0x6b3e505550550aa6b50292a3ddb29c9,0x3a94499b41449f9dadaaa51bf9f909aa,0x91b8a90b17da929a96a3931a97a91a91,0x61d11d311332e160d9929923029c9472,0x6d42d11d11d31961d17d61d6b61d11d,0x6950d69aa6990d6990d0b96900b91e69,0x9892e39da39a0d58950e1d06d69690fb,0x7281d3906d1b033930d39bb893939893,0x9a9ae0df0d31d575d29f0d31d6688e0d,0xf0d29f0d026d31d6f0dba7216df0d31d,0x5d292a3d1119b0d11f0d74d31d4a4aba,0xf0d91d8836d1e3d1c4d631b50b75d298,0x1d10d10d21b5e3d31d63e2292223d4d6,0xa95d31d61b31d20d20d8b631d31d04d3,0x90e4d04b74db938227d2a2a31d20d192,0x27d898904d3b1989f916d552daa0eb98,0x54d5946d41d37d1121d221d254d254d2,0x41df4d54db5d21d654d641d5954d654d,0x5917717110719191677297292161941d,0x5941d8b68b6195b766d756d56b0d847d,0x57d59597adb2d595919637b2d2959292,0xad1ea97a1da9a9b5d11131159598ad65,0xd19593729c9c98b65989ada9a9119397,0xd599ade95919592ae95959f4d0ecb0d8,0x8901cb9057df9f9541d8dd06dd2195d,0xdf93b198947d895f9552df9f90eb938f,0x5552f60555295292537d111195ddf9c8,0x505546db0d1b0d1562f175105517191b,0x5067d910c82f755b0d10550572f7004e,0x1198a9730ca9397a1d0e3911b5d11131,0x21d21d20d8b654d5954d54d393977d39,0x77d21d20d192a67d12d62feb621d63dd,0xd757a3d70d555290529529a3d112d12d,0x9dda97712977397a9711172932911570,0xf99dd5aaaa1bf9555f9f9aa52d6b5550,0xe0d5570d7776d02e529295570d67f8d2,0xd596976d99ead3ddb2e0d3ae0d992db2,0x7d69ea99d3d5986d9a292ea99ead3dd3,0x7d7a97b7a939777a977b759a29776728,0x9a297a971ea939cba9a977b777a979a9,0x5551ef916d32d505e5aad8a97a9a986d,0x970ea939a1d173375255f9f98887d829,0xd7709d1e070d6725d28a9a90b17d29a,0x9eaea6909de9e9eaba992ba2e92ba007,0xea99a7d69e9e9add4a292ea99eae9e99,0x2b796da92b777397a972b729702b7672,0xd4a297a970ea9397ba9a97a9772b7a97,0x294e01ef974d02d25e0a9719d8a9a9ad,0x970d29270d70d11191100f9f988a7d1b,0x892f70d170d170d70d613616570d70d2,0xeab89b90e89015d48f0cdd89f93015d8,0xb8db0d115529d7189ab89abfb6f9f950,0x19166d611b54b54bf8d2929d29c9a3d1,0xd577edd01e570d6729d9988b2f1a2f1,0x2970d29270d70d66d1956d63d7570d57,0x318c2f70dfdd70dcad6170d15d65770d,0x8ead511cad594b76da3deaedd9921191,0xead55570d67a2f2070d527229358fad1,0xd770ed5392e73776072922771b570d77,0xd8e2f7715fdd777a97771103011182e,0x12d2a70d70d670d670d53dddd8b670d7,0xf93e805dbadb9303500b0b2ed70dfad5,0x2a20d4b59eb60e5a0c80b0bd51ed5dad,0x7f2f192a12d2a6a0c2a312deb66a0c1a,0x91d570d775c7d070d6570d6055295292,0xde96d3d591c7deae9992e9d3d1991d3a,0x2bd61ea970ea939173377036969d3d2b,0xd10d292192e9869eade9e9be2398a9a9,0x1d17d86d61d17d1e137e13bd69e9e94e,0x959884bd42d4ed17d111912bd42dadd6,0xd5920d3a20de959d3d59d3d59d3dd3d5,0x81b4bd2ae9e965919592afad2ee95920,0xeda7d2e69b90b958f59169992269fb69,0x896969141c69b9690bd7d69069e1d691,0x8b89e1d87d69aa69aa1eb90b9b968f8b,0x665b2e266225ede1de7d893bd6953bfb,0x375ab76722292200668341c223e62200,0x97ab7788fa910d3397a97ab7341ca977,0x9a939fba9a978fa97a9a973a9a97ab7a,0xdaaf91e506e50513f8a9a94ed817297a,0x292771191f9f989b3bdaa552951ef904,0xa94bab0ea96a96ed6a9171098f176377,0x7ed7339da92a32ae2f0ea92a2a12deb6,0x958989b989398ed0bd0393ed96d08937,0x3112b88f8938981d97d399dd89896edf,0x7a91e7111376bd7a971179ed1e71171,0xa977d2aaed2aa9a92a2a6ea9739aed71,0xf7d393923f1738beda9a94bdeb6a911e,0xed39d7d03981d19d2e3989398933fa97,0xd89390e8953f393943f3959d39b8f39b,0xd13f39e7d8951b139aad3981dc8d896b,0xcb0ebb2a12d6cedf91ac8f8b6f9d5d81,0x963f12df9f9bedf95bd012d1bd1ef98b,0xd0b5f960ef927dcb4ef973f12df97bdf,0x98dd63729c9c945d0b9b95b39df9f95e,0xd8f2e25b2255b23f519b9b80c505519b,0xcedf96b7ed222921e0121cf94e229228,0x58f6f90f9370292e8f25558dd196dd00,0x89d552d579d6b589161c505056f933f5,0x8f8f2e052d003b59d5b96b5538fab89,0x1caa200048ff9901cf9e4daa1e0161c0,0x955ded895589b989500897bdf99b8b14,0x8eed1e538fb928f50073f8989589389f,0xa990eea9921911f9f953f568f58919f5,0x945a4319b449698bb1ea2be9e959121e,0x98b89890e698a95a1329a9a95a11a93a,0xb0891b00e39e1d8b8969826950d8b896,0x92c99922281d39891b043930d3989391,0x8a3f997220a9993f2c919c9142199929,0x93ad929c95b9b3f50c3f7051993f9929,0x529592d8a501d2dfa99279493a51d792,0xab294f0d3a29f0d29c94f0d7173d3f1b,0xd1999ea1943fed3a071c48bd3a0792d9,0xb86960d210eea99faea9921960dd2d8b,0xbf9009fed6b3e50550599de960d4bea2,0x2952950fd293ad90729c9f9dada99d51,0xd9925097791fd55492929490970fd55,0x19d2dd2d69691999ea79193a3a1fd996,0xfea2be92591fd14bea99faea992ea2fd,0x76aa973a9a9744979b4704496969e9e3,0x293a291b398a9e3fa929a936a39391a9,0xb96990d592d5061d161d9a1b7d73790a,0xe299d2d21915bfa29b19192160d99269,0xd99d2d9923fde99bd2299e9992992992,0x11d60d161d9a160d6b11d9919922fd33,0x1d71d11d3261de3f6b61d0e11d19bd6b,0x999d90d696990d693fd6990d2e6908d6,0xa0d3e39da39a0d589506950d08d69826,0x3930d08d1b033989a0d3939a0d398939,0x9c9597b7c1d7997e0d2db2e0d992e0d2,0x904f99f3f7e0d28bbd59a9d99abde0d9,0x501e582d7b78255282ddb2e0d2885fd5,0xaa0c2e3777505582d596fd7e0d200505,0x3d783d24f7e8d07775577fd7aa0c3377,0x965b752952abd8fd783d7e8d77783d78,0x40d9940d79929299999009999a9d40d9,0xf44d777b7737799b6d40d7999940d997,0xbd744d7b72744d744d6fd3977a9777f3,0x5999904f40d996981c299995b993a29d,0xd9a0929fd40d79999240d740d40d7cb5,0x988834f32d090b6de2d8fd009514f8af,0x2d32de2d7fd32d5532d32dcbde2d32d0,0xd1ddfd80d44fe0d9fde2ddbd32d32d2e,0x309f0d51d3ab309f0d296f0d51dea0c3,0x29293b3a09d9d90a335dfd75dd1d2e8d,0xd7993bfb33a60964f0909854f09090a,0xffd31d88ebd31d29f0d00931d668f0df,0xc6954f99d2d9afa599ae0d7e0d27f0d,0x7d36a6a3fb2332800ffa0c9a9a3ebdfa,0x3d92373810f0b0c39a3c6d0b0c3efd3b,0x1b0c39a318d1b0c9a3eb0329374f1b0c,0xd564f31d6631d79930f2f0d3a298849f,0xfd78d00909850f3040f31d1b0b00f331,0x3592d78d8a0978d16d7fd32d884f090f,0x29ab3d9d933af0d329240f78d1b0bfbd,0x1d6a732970f20cd3aab33e0df0dab309,0xd55501cda9a99a9a29a9a97a9a9399aa,0xe0d3225f91cd32d82955f952d090cd32,0xc33e0d38d3b0c30929ab3d9d93fb3e0d,0x948d99991e009638d992969f28a4f3b0,0xfb248dd6d399acba979a9ad6d6a73000,0x5b2d6a4f99825995b993a29880fd6d9a,0x5090959f09050900955b2d80f9999255,0xa00dd9500d44f7d1d250990f32d0922e,0x4f7558b77a0f05501e58b75055292953,0x4b1ce8d0055055501e58b701e50e00db,0xf6909e0d209e0de0d505500d00d5b1c7,0xa69991e69fafb59a4dfb59694b1c69a0,0xf3937b76a13d371b039a0e69a4db0f0e,0x971e396a396a13d3913d39bb3913d779,0xd9ab3af0d329f0d3a70e3913db0f0a93,0xac0f3a3a88c4ff0d3a0092929f0d3a3a,0x99ea869d2d62d59d2d2d2deac4f23a23,0x79b1c72937297e0feae9d0fd2d29eae9,0xc0f32d5550d4f7a97d0f297a9397a1d7,0x95e9d775f9d4f92de0f2955f952d095,0xdd9d9d1d9a35b4f509f8dd1d24f7e8d5,0x6c1cd1d88881c1cd1d00929292cd3ad1,0x9a53559a55097701f01e509657e9d998,0xe4f553292952929509571c1c357b0c37,0x8d2700097711f00009607f0fcb550977,0xc3d5905fe8d2f4f9976de8d3c1c2b9fe,0x15fc3d821f58e4fc3ddb9aea9901fd2d,0x9721f5770a0977737293a3a77d907728,0xf5774ada97774ad7799f70307e8d0970,0x76c1c99c9f05353a73a29841f74ad731,0xd3cd0925f5053035570d7715f1e570d6,0xdb9afb20e9a50941f09f9d2e5090958f,0x1e3bb0c0e69ab0c9a3990e69fafb5969,0x33939bb0c9a33393936a36a393bb3939,0xf69d2d35fd2d2d2d5969ea6923b3a2ab,0x69ea69e94cd29ea99e9e962dfae959e4,0x7a9a9a1d6aa96a8a9397b7736a737553,0x92945f99990ab9969978a98a94cd29a9,0x5f9951fe90ade9ea0e996999e999ebd9,0x99ea6911fe9e999e9f9999d9f99e9995,0x976799ea991ad69e9e985cd29990ee9,0x768d758da95cda977397a977c6d72970,0xb0ad2971ea97a93948da9a97777cd7a9,0x9000f909ffdb6d3a6e0a972ad8a9a94,0x7293a9ad93700f9091b84b51f29000f9,0xe3a293a3af9f7b4d7e0d77b4d7b4d720,0x3a9ab9f3a3ae0d23a3a2e0d203a3ac91,0x3a09d93700980af3a3a65f9ae0d2291e,0x71fe0d5090933d0a599a092e0d29293b,0xb3971f765fb7d9a9a6a9a7b730975f09,0x81f71d20ad71db0f9a86d61d9a9a71db,0x575f99699791f2999cd0e993a2999298,0xf88bcd220acde981f286999e99900fcb,0x2df9f88a1f6909051f50d694b690090a,0x2d32d50d50dfbd32d561f92d32d1b093,0xd269f4f99d2d0b59acd50d8cd287d693,0xd995999d2d8b1fb4d7b79a55fb4d0ee0,0x99e985f5b9999d2de999d2d9929999d2,0xd2db2e0d4af99d2d62d995999d2d3af,0x9a3a29cd99f5df5d599a05f0bdb2e0de,0x99ef1cd2d33d599af4f8cf1cf5d595af,0xd6af09bcd4b35f33d33d599a692e0dea,0x9a71d0e9adb9a999a71ddb29a8002c33,0x9a71d0e9a8a5fcb35cd71d9a31f9ad0f,0xcd0e71d9a6af9a1b85f9a71db5f9a61d,0x99887af61d71d71da1d9afa9a6cd61d4,0x9002c99e999b1fc5fea9920eea9999ea,0x69e9e91ba5f2999fa990e86915fe9e99,0xc99b02c69698af50dfb599a69269902c,0xdd1f01ad1e6950d6950d69f9d693bcf1,0x2af69e02c69aaf50d699af694b696950,0xdfa6969e0f50d50d692b3af50d50d32d,0xa7d927764d37902c6950d50d2bc1f550,0x3309d933fb2d5f764d777b764d009293,0xcaf3a2909baffb39a3090a330e9a2929,0x5f3a9397a9710f75baf76799212c3777,0x909058d30d3941f0098eaf3773dafa9a,0x30d97d20fdbd592d2b09d5f32d88e5f3,0xa3393a97335ad3daf30dc1f339d4f30d,0x764d9a38912c5adfb2368d5ad9a35ad9,0x7377373731bf764d77b7764d77b7776a,0xb3933a973388d39a3c12c7a99a337a97,0xa3977b739378d12c88d9a337cd88d9ab,0x73a9a9f12ca91e73974ddb5f02e76a76,0x70ea93980fa9a97d12c7a97912c2bfa9,0x396a3bf3973122c8a9a97af81f297a1d,0x930d3990f393906f7422c3939322c30d,0x916f39522c393930dd1f02ad1e3930d3,0xd39c12c30d30d8f5f395bf394bf30d3,0xd30decd8cd530da1d39aad391cd30d3,0x660e3a0b663a3a599666d9d99122c393,0x81c922c566cbcaf3a3a9cd9966653d1c,0x91f0b4e63a3a0c9f0660e3a0006630f9,0xf9fd01e5922c7e5053a3a0066cb8bc5f,0x370095f9f9cb8b902cacd552951ef940,0xbf09bcd052c0c5095209293a3a0909d9,0xb33eb0553293aab33d93355329a55093,0x1f505550ab22c01e50aa22c50fafd55f,0x55d90adb8b8afccd0055d98a55c9c9e,0x3a5a1cbfd293a3ac9c92e3ad22c3a3a5,0xadb8bb02c1af292e3a025f03a3a0003a,0x5032c51e09f22c5e22c50550950003a3,0x50e0950932dcfd05500950916f09a1f5,0x32c84fc9d55005050509098b9af356bf,0x8baafdcd50552d5fcd5550a7bf5550a2,0x3e0e22c0052d52d2e0532c00558a0aeb,0xe02c5f1c3a00003d0903d0960f39f03d,0xc722995914219229929922203d09eb8b,0xd290a29c93f0dda00a8bf504b2998632,0x1d0a3832c3c94931dd9ab29429990af0,0xa5821832c9920a3]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := decSt W_tab 350 [0x47e9f1404b7731,0x47e9f1709a1675,0x47e9f142b26ed6,0x132003527a9d,0x1a246467c4a386,0x131f01c2680e,0x4d22171c284,0x131f0134590d,0x47e9f1400faacb,0x47dba3a0a2894a,0x47e9f1429de368,0x47e9f1429de35f,0x131f0139f8b3,0x47e9f1429de343,0x34998ed564e3,0x348f189e39a2,0x47dba3a0a287ec,0x348f160fffcc,0x3499c994f6c0,0x267942ff0c,0x6c6bd39db8,0x34998eebcc43,0x3499a33fa7c3,0x3499bccddb15,0x34998ee9ec61,0x34998f5dd059,0xaa01d057ec562d,0x34998ecfd02d,0x349993ec4120,0x47e9f142984e8c,0x348f1898a4ec,0x131f013463fa,0x47ea0d31217a28,0x622afe16a297f8,0x47e9f1666147b6,0x47e9f166619c7a,0x349a1b5c05c0,0x47e9f166a48080,0x34998f14eb90,0x47e9f1675f6c10,0x34998fcfd720,0xaa01d0580682b8,0x34998eebcc3e,0x34998eebcadf,0x34998ed19fe3,0x3499b7b5272a,0x47e9f166613496,0x348f3c618af6,0x131f24fd4a04,0x622afe2af67378,0x47cd86b4a2b5,0x3499bcdcd088,0x47ea0d31078186,0x34998ed1d396,0x47eab17c3de498,0x47ea0d310760b6,0xd7b910676b67f8,0x47ea0d803c6870,0x3499de06ba80,0x15a56ebc709ccf8,0x3499a33fa7be,0x47ea0d31074d97,0x3499a33fa65f,0x47ea0d31074da7,0x34998ed19fb7,0x47ea0d31074d96,0x34ab0707a3f6,0x34998f6ea450,0x349a79ea2f18,0x34998ecff0fd,0x349993ec61f0,0x348f1898c5bc,0x131f013484ca,0x622afe4484a828,0x34998ed1b83e,0x267918186e,0x47cd86a5b156,0x622afe16886b67,0x47cd86a5aff7,0x47cd86a96d02,0x349990923cc0,0x34998ed0a831,0x348f18997cf0,0x47ea3021736956,0x9dc930a48d9c,0x47ea306b8c0020,0x3499d8ea4990,0x3499bccddc6e,0x3499bccddb0f,0x34998ed1a013,0x47ea3021735636,0x34cdf773ac96,0x47e9f1709a2996,0x34998ef34648,0x3499e3232b70,0x9dc928dc1076,0x47e9f142b26abc,0x34998ed1b2cc,0x34998ed19fd2,0x34998ee9ec5b,0x349994065d4e,0x348f18b2c11a,0x131f014e8028,0x9dc93082eb16,0x9dc93082e9b7,0x9dc93086a6c2,0x47e9f244b6cd42,0x34998f8e6b14,0x34998ed1b2c6,0x47e9f143264eb4,0x34998ed20790,0x34998ed1a095,0x34998f5dd053,0x348f1926a512,0x34998ed204ce,0xaa01d057ec5628,0x7c59191ea9f6,0xaa01d057ec5627,0x7c59191ea897,0x34998ed19fcc,0x34998ed19fc3,0x34998ed19fd7,0xdfc58a737,0x34998ecfc957,0x349993ec3a4a,0x47e9f1429847b6,0x348f18989e16,0x131f01345d24,0x34998ed1a800,0x34998ed1a7f7,0x34998ed1a80b,0xdfc58af6b,0x34998ed1a7db,0x267918080b,0x26791bc516,0x34998ed1a7da,0x2671711baa,0xdfc58af68,0x34998ed1d652,0x349a01cdd110,0x34998ed19fe6,0x34998ed1a05d,0x349993ec38ec,0x47e9f142984658,0x348f18989cb8,0x131f01345bc6,0x34998ecfc831,0x34998f1a85c3,0x349a01cdcfb7,0x34998ecfc838,0x3560bdad2397,0x34998ecfc8af,0x34998ed19fa7,0x267919e534,0x34998ecfc7f8,0x26716f3bc8,0xdfc56cf86,0x349993ec3d02,0x26768bb0d2,0x34998ed1c1d0,0x34998f18a898,0x3499c47885d0,0x348f18c750c6,0x348f79b6d636,0x34d872c748c6,0x3861fa2e8,0xdfc5937ee,0xdfd5e5737,0x387272bf6,0x14094e7db9a0,0x7c40d726628d,0x142f82979f35,0x265f95ccce11745,0x136f58456fcc,0x136f5843955d,0x131f01345901,0x1a923aaeeecf5c,0x72a8689bee5c,0x14094e81754d,0xea7b8b09c,0x13701f9aa455,0x1c1140386920d,0xe371fb9d4,0xe371ddf65,0x136f5d600671,0xe01733db1,0x136f5d60064c,0x53e24b4ecc,0x94230aa73d3b,0x94232435708d,0xdfc786dc9,0x9422f6375abd,0x9422fb53cbb0,0x16131e44378,0x6c66b72ccb,0x6c8045601d,0x6c5268eb79,0x6c524924bc,0x6c52474a4d,0x6c5763bb40,0x3861fa1bc,0xa9e055ee180f5f,0x1356e85c298c,0x1a2494925f80e8,0x5024c0c9fe8,0x137d66784823,0xe2a63e597,0x13df3ada0787,0x133aefbbbe93,0x15a358d136d971f,0x133aefa371e6,0x133aefb61819,0x131f0148e899,0x1a4a93a175aee8,0x2b015b22cde8,0x13844eead8ab,0x135de00d9c02,0x1a7a58529b4130,0x5ac60c486030,0xdfc7a5b57,0x139248afa8eb,0xa9e055eb87f863,0x131f226d41ea,0x1353675cbd04,0x1a249111601460,0x4fecb0d3360,0xf8a82e3872a94d,0xa9e05684dd3483,0xa9e055ca4f1a52,0xa9e055c7d56691,0xa9d20828684510,0x1a2463a5a06ff8,0x131efebab9a3,0x1325fb9d21c6,0x1a2463a5a07922,0x4d15f4d9822,0x132299395fe8,0x1a2460433cb744,0x4cdfce9d644,0x1a2dee00c7171e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelNA s14_T 7 s14_d_7_1 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 4393 [0xdf0d29f0d29c94f0d99229301729c973,0x1d36f426ff0d24931dd9ab29429444f0,0x929b1960de6d9926f1999ea319439bf3,0x6fe960d4bea3b6921e9590eea99eaea9,0xa0a46f01bf90ada9bf0a550550051e04,0x222c91999d99b42999292999c95b2f9d,0x4a156f730ae956f22290a992992992ea,0x992160d99269b96990d00a58261d161d,0x99992992993e219995914bea29b19192,0xd161d4a160d1b11d991992bbfe9abf22,0xd3261d71d11d11d61d11d1abf1b11d60,0xd69bbf6990d26969226961df1f42d11,0x369e1df1f69826950d6946f6990d699,0xd398939a0d33939333939da39a0d00a5,0xa23981df1f1b033930d398939a0d39a0,0x3b079a9d9940d40d66f40d672b7ba62b,0xba2ba2ba240d8342c40d76fba292940d,0x2c7ba2842c9988542c9972b72b7ba992,0x52c2b78208296fba2ba2dbf99888894,0x771e37771e0252c29febf7ba2004b9e0,0x802f3b6f40d4aba96f7ababa678fbf33,0x52cc0d4a5b640d8952c40d1cf1b2e40d,0x4a4a40db52c40d40d34ab6f40d4a40d0,0xd6f70cf2cf784d707700740dc6f4a40d,0x2c7992999009999292999780dd784d77,0x826066f99262c40d70e99740d9940d16,0xcfa9777ebf39775b76f7772b77377997,0x1a23d090e40d640d640d784cf2b72771,0xd23d240d0dd40dfbf23d6640d40d252c,0x2d7903cf0079cbf24a79240d0b4cf23,0x6f02d0002d0a7b442c02d09224d8662c,0x99291b8462c02d02d2b6d4bc6f02d4ba,0x99009999dbf40d99629940d99996cf99,0xaf0d3667cfba12f40d799992740d40d7,0xd34a290a37931d31d34a29f0d3888cfb,0xf0909633026d9cf1dd284d331d2dd331,0x7931d63329f0df0d293b30a7909798ac,0xba7ba27f0d30960a0a31d0a8bcff0dc9,0xb23328822f4a4a3ebd99bcf69acf4ae9,0x2c623738807f34a3c6d3f6f3072c3a9a,0x31d631d88a72c34a318d4a34a2930397,0x3031d1b2b1b22f3631d1a0931dfbf23d,0x3ffd00a2dd0974da6f02d294d7900792,0xa31d67992f0d31d0a29880b2b1b32f,0xc6060fcf634decf21d37f31d2b1bccf3,0x1d0a7947f34d62e34d0df7a382c7a282,0x6f4a4a7a21d7a782c34d1df21d634d62,0xf4a5b62df6ba4aba4a882c76282cab2b,0xbaba7677cf6272b882c6baba64df4a3d,0x2f7e82c40d77d82c77740d729297701b,0x4aba7a07192c795df0cff82c31dc82c0,0xcf67962b2d6df647f63392c0292c6b9d,0x8df0a79790987df0e096292c3794b79f,0xee94ad82c4ababa6e926892c606df34d,0x6b92ce957fe9e9992c6ea99e98697df0,0x692c1ea91dfa9a973a99df7374a1cf73,0x9e9f92c26a98d92ca9992c6a97a9a939,0xce9e9952c291a2c0a0a2c079223d376e,0x87fbae977fe9d92ce960ee93dfe9782,0x909f9a52c273d790adf7a0079f97a279,0xf977ff92b57f600f90af9f92dd1b4dff,0x8bdf33ba38d290a379360a793baba322,0xdfba2929098679090a79374aba096228,0xddf4aab248d6b394acdfa973b2d0e09c,0xd09ddf23d092b2d0923dbdf090960988,0x9edf02d7920009796a2c7920790790b2,0x9999200b2d67a2c99200a99ca2c99000,0x82c8cf71dd26388da2c4a282c0b2dfdf,0x2b2c771b2c3e0da2c729293e00b2c603,0xb2c84d8e04b2c72e02becf84d3b2c700,0xbba97f0aba21bba1e07b2cf00c6b2c75,0xa699962d69869570c695b2c691b2c691,0x1df7bb2c3932b7371b034a0e69842f0e,0xe391b42f0a9397a1d8a939470c0e394a,0x1a7b2c1a2b2c1a21d21d0923d61e34d0,0x360af0d32921a21d1a0ba7f0621d63dd,0x7ba9a973f0ddb2c31d33baf0d290a379,0xb2c4b21e0a9b7fa94a4a29a97a939a1d,0x6b9db9d1e9b0f9b7f02d0a29000f90ad,0x2dfb52c3363c0dc0d3b9d5b6360a7933,0x980c2c0e0967936796070dea2cfb2c2,0x998690c2ce94ae9e9ab24ae94b0a7979,0xc2ca9a934a4ac0d63363e9c7f4ae95b6,0x4a4a293037363ab2a9d7f3a95b63a931,0xbc0d330c0da94c2ca935b6a93a93a9,0xaf909f9f92dd02d4dfc6f33ad790c0d,0x79f82c2cf784d00779f94c2cf98c7f60,0xf292925d3b079192c64a303b2c025d0a,0x790960770d192c25dfd6f888885c2cf0,0x704abb0e098bc2c2929098679090a,0xc2c09d84d5c2c20a84d27930dc2c379b,0x288880d2c011f694abc2ce9fc2c84d2e,0x7790970d2c0779777337937979607979,0x9785d2c71d2c07cc2c776c2c7030784d,0xd2c092d2c009dc2c70d0dd8c2c090960,0x93d2c00097903cf9c2c79303030bb095,0xc00070d67ac2c3b300a3303b0096d2c7,0xd698694c0c69694aab20e9b070d774d2,0xc0c36b39392e38d2c0e697d2c4a39962,0x1a1a61eb9d339399d2c4a33a1d3a9395,0x29770e1a0b7d2c363dd1a09dc2c1a23d,0x7931d6f0d329f0d29f0d0a162c79929,0x1dd2f0ddd2c31d88ad2cf0d2929f0d3b,0x99ad2c20a99270009779ed2c00309607,0xea99ea6962ded2ce9e90e2c992fd2cea,0x70a7738c937629772ea3e2ce981e2c29,0xa977bd2c729302979971ba971e2c2977,0x62cdd2c0a31e074e2ca972e2c297a1d7,0x6075e2c20f94e2c0a3e2c29000f93b02,0x92097e2c0009776e2c00092929006009,0xc6eae99962d1e8696e2c288e2c99692e,0x97a1d1ea9397ba9737370369869e9ae2,0x7892c722970795b6378a98a9ae2c6a9a,0x9794aba79209637907978be2c7ba77,0x999920ac9799963729990a7909de2cba,0xa29ea99990ae9ee2c9929990a990aea,0x4ae997fba2ba2ba2c9990afe2c990a99,0xc0a1f2ce90f2c4aba229997e2c0a4b0a,0x2c2b70bee2c6b39de2c7ba94a2b732f2,0xe96e9883f2c20adadd61d4a4a42f4a99,0x23d22f23d61f2ce923d1a0923dbe2c0e,0x2d3b07927f2c220e91b3f2c21ee9a7f,0x2d02d0902dce2c290d8f2c697906969,0x1fa7d6902d02d57fe1d32f02d02f2c0a,0x997299e9af2c1e992999291b0b4f2c25,0xe99f2ce95f2c26999e999ccf9900a996,0x8bf2c2b74a55f0eba299fd2c69ec2c4a,0x97f2cd9f850c4aba692ef2ce94aec2c8,0x90e2c9929999ba99e999fd2c888ff2c7,0x3c99e999503c99403ce9303c0e99e99,0xce94afc2c4ae9ba2ba2e92ba62d99ba6,0xce924a88803ce9703c4aba2af2c998e2,0x4a2e2c4a1d2c4a42d0e4a994a694ab03,0x4a861d4a013c4af03c0e4a88c03c35cd,0x4a6cd61d42dae2c42d4a2b303c4aff2c,0xbf2c6ee9413c61d88113c42da1d4a62d,0x962d0ee93b2d2ce9803ce923d003c23d,0x2269713ce94a69269e9e982b3bc03c6e,0x691b213c06969e1d693d2c903c69103c,0xe1d02dcf2c290d69913c69813c696b69,0x91ad69e1d693e2cc7fe1d694b403c02d,0x9ea99a13c69613ce1d4bd03c002d62d6,0x99203c99e999df2c2eaeae9ea99ea999,0xe9e94be03c299962d99e98694d2ce9e9,0xb13c772b729707976277b92c37a13c69,0x97b03c2970d13c79778d2c7637772778,0x9fb34a30979330e4a09633ab27e13c6a,0x6a971ba934a29733378c9376293720a7,0x2b5d2ca907f4cf6a91a09b13c23d0ea9,0x90396d2c079337793a9f13cc03c3a9a9,0xf462c00ae13c09c13c02d3a0d023c397,0x90bf13cd03c358d394e2cd7f81d96d17,0xc3397a9727f700a7673b37a977223c72,0xa33423c4a3a9733393323c3123ca9e03,0x72b2e72b7a979df4a388523cab2368d4,0x9f03c1e78a23c1e72b7a93423c78823c,0x337cd950c4a6b3933d23c34a37c23c7a,0x9133c013c01e7a9772b7393788e23c4a,0x376727233ca94a33777373737373773,0x1b523c6ea97333ca92b7373737737293,0x13c3f2c6a9a1d1ea9cb2cddfa9a91b4b,0xf23c3339733ca9633c3973a9a98433c1,0x33c3939433c213c0393981d3939edf39,0xc23c81d1b623c3a0d39a33c39933c398,0xca1d392ad3981d19d39b7f67f81d394b,0x3ca9777b33c39533c81d313c4f2c0333,0xa939fdfa9a97033c7a97723c31ea97c3,0xb1a609b33c8a9a9413c5f2c297a1d7a9,0x433c513c01a09f91a1e3b3a3a09bb1ab,0x9f909f909f93a14df9bb1abb1a0909f9,0x33c7b613c6f2c0096092ef9dcfe6f09f,0xc797f2c07982279279796370079f9f95,0xb339b07998d0303363300329b0009633,0x3c713c3a3a796791e07937079287f00f,0xe33c079790979d33c1e0791e060973,0x790907902d5cf31e079009933c798f2c,0xc07902dadf2e009796b813c30f33c079,0x3c0007909a33c913c003d07900079043,0x13c9f2c290001ef937f12f3e0f91e014,0x996660a99009966f72c99f9f9b33c5ba,0x3c066c33c223cba99af2c996608664b0,0x80ea95a112940ea975aa975a4e15e414,0x955b9fb295f9f92e51e6b5e50555243c,0xd559343c8b677b78b62db2f9f9243c8,0xc99266f343c91d543c40d5959443c594,0x3c91d19091979591743c491d19a9d643,0x979297929c9bbd7b0a59888943c91d84,0xa7959197919d9d979d9459d979d9195,0x2c9292e25959440d54fd797959d43c7b,0xde43c21900a843c40d65a10d5a61e25b,0x176fa9443c73f3f44d75a11e48f43c40,0x598153c44d1e43c19392b943c44d1491,0x5fd59a3f59cb0791959d94d9ab29c9c9,0x3c59153c59f43c19a43c594b0e59342c,0x3c079b43ce2d442c514f790453cdb235,0x543c50cbde2db3fe2db9790653ce2d55,0x3ce2d253cb9053c198ada89da8a0e6b5,0x9953c722998753c14219992229922235,0x97b79977b7e0d2e0d992db2e0d2a53c9,0x3c99f53c59e53c7e0d2842c9988b53c5,0x919542cb53c59753c363c59992598806,0x5959663c598463c59159145959c1d595,0x491d19842c863c992642cc53c91d763c,0x10d5aee2888b63c91d4b463c5914963c,0x1115e48888f63c5a221923b563c10d5a,0xf63c5a1943b663c1e1942c75ae53c75a,0x53c0e59873c145919992259888473c11,0xb473c592bc63c594b0e59a42cf53c599,0xca20d20d5959b73c59ca0e59a73c94f3,0xf19592aca20d5920d59b42c632c94f2a,0x9143b199922885b573cca20d59173c94,0x763c89dab9b98cbf8bfaa163cb9f73c5,0x8283c89dab9b98083caa4b673cb93b4b,0x3caa19b989da1eb96ba53caa89da0eb9,0x7a96f7a7a241d82d2b0b773c89b9b937,0xdd90e82d5900d7ad0d17ad0d483c82d1,0xc0d82d17a7a683c82d583c7a597a5982,0xc0d1d982d594911483c82d1c0d052c0e,0x500444500c0dc0d182d1c0d00dc0d11,0xd00d44b0d11e02e40000db0d14400,0x11583ca93973ebf3975a391414411440,0xb20d82d3939783c13919396a39bdd149,0xd8b61a63a252c0e1a20dd982d5982d7,0x83c20d8b1922d00d1aca2a1aca80d592,0xa28e0983c2b708282883cba2ba21a1a7,0x3c41d282d82d2121e0b83c580ca83c7b,0x91e83cd0d159d83c82d1159883c7a2c8,0x193c5982d59093c1f83c27a5982d82d5,0x111983cc0dc0d1182d82d59111293c7a,0x5911493cc0d1393c182d591e1d83c82d,0x3cb0d144000500444500593cc0d1182d,0xcce200793c18f44b0d11e0693c4400e8,0x780c893c5a221922e0493c10d5a22f83,0x93c11a83c75a6fd75a111415e400993c,0xb93c39a93cbdd11893c5a19439bdd110,0xd595982d5982d82d5920d595982d82d,0x793cca20d5920d59b83c1a1a2aca20d2,0x9e0c93c1aa93cca20d59993c8b19592a,0x89b9b900190593c89da293c1e6b51e05,0xa20daa0c8b20daa0c497c93c880cb93c,0x89a6f42d93c2aca20dc2d192a20dfbf2,0xc8989b901d198989b97fd89b9dab901d,0x8f93c599ae93c599ac83c41d598b6d93,0x40d591112a3c40d59591a3c5940d5959,0xa3c59117b483c111b6f40d980c11e93c,0x59187a3c116a3c59115a3c40d14a3c13,0xa3c159591889a3c591102ff93c59170c,0xb0db0d00dd0db0d0cf0a3c83dd0db0dc,0xdb0d0b3c83d8ea3cd0dda3c83dd0d7a,0xa2261e259d0d4b3a3c7a40d81b3c83dd,0x3b3c21940d3bba3c35a3c40d10df83c7,0x11cf1a3c44d11d0d2bd0d11184b3c40d,0x491e5986b3c44d13b3c1944d9b583c11,0x9b6a3c592a9b683c0e59952c59591959,0xa52c9b3c11928b3c596b3c594b3c1959,0xa3ce2db98bb3cb9b9ab3ce2d9b7a3c7a,0x7b3cb95b3c19ca3c898a3ce2d89b9092,0xd800deb3c11b52c3db3c83d118b3ce2d,0x3c83d111c3c83d418fb3c14a3c83d1c0,0xc335a3c40d10d493cc0d10ddb61e382c,0x7a3cc0dc6f9b434c3c340d10d10d41c3,0xc489898a3ce2d898909e2d2e890b3c3c,0xf75a24f75a6c3c75a44489e2d89894c3,0xc5a8c3c35db0db0dfa3c7c3c35d3e42c,0x6ffc3c83d63d488cc3c35d8ac3c449c3,0x183dfa3c0d3c63dda3c83d63dc0d444d,0xa5a003e5a8c3c00782d3c83d63d41d3c,0x84d3c5aa3d5a41d3c0b3c9c3c5aa3d05,0xcca53d1aca00dcaca0ddca53dca1e83d,0xc3c003cf9b45a6d3cca53dca4d3c4cc3,0xcda05dda00da8fdda05dda4989da08bd,0x643c6d3cda05dda5d3c43d3c2b3cec3,0x9495a820843c23a8d3c00743c0776099,0x909192da009b43cb6d50939439943c7a,0x5af63ce43c5a5a5e35a5a35a30c43c54,0xd640d40d89d3c10d5a423b3c893c395a,0xb3db3d8c0c8c0c3a8c0c3a640d40d640,0x90b9d3cb3db3ddb24d3cc2db3d993c1a,0xcd3caa3b012f5d3c00a273c24d034b29,0x3c01daa373c053caaf924d24d024d058,0xb44d6a44d6a0e44d8ad3caaaab92db5b,0x94a93c783ccaca4cf2aa9caa9ca2a1e0,0x673c462c3989fd3c434ed3c2aca9d3c5,0x3989da1e892e3c891e3c390e3cda3989,0x3cb947b3c773c253c8989dbd89243c89,0xc1a09e6ff9092a09598c0ced3c8989ad,0x6d3]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := decSt W_tab 350 [0xe5bba74361e,0x1a2463a5a07105,0x131f0134a40d,0x1a24e86a6e29f0,0x1a88acf1647e8b,0x4d15f4d9005,0x696404ccf0a30,0x4d15fa568cc,0x3861fec8d,0x556241b48f0,0x8fb275e2156410,0x1aa572188cbd68,0x62099f77745b2b,0x131f254272e9,0x1a4a93fd62ea85,0x1ab871c8e12f55,0x15a357148c76f15,0x1a4a93c52a103c,0x1a2494924af14d,0x3acc0b6a328a7c,0xeb63d982ea6cb8,0x620983acd3dc59,0x131f251d1099,0x620983e4ecefe5,0x47aaefaf1cc5,0x620983b6ecf775,0x131f2f362bb5,0x620983acb4159c,0x6209bb6ffe65a0,0x61fb66d3aedbfc,0x1a2494924af17b,0x131f255703f0,0x1ac1ff866b8b15,0x1a70d1b5a5d478,0x6d92400e7abb4,0x14bb4447c1b5,0x1b2b1687948b5c,0x10b844141aa5c,0x1a260392c588b0,0x1320316c9fa0,0x1c9fae8b717695,0x1a2494924af1bd,0x1a714f5c5848a0,0x6d9a1a79a1fdc,0x13203195bef8,0x1a24a2e8118cc5,0x14eface9cea5,0x131f5d36242c,0x131f5d362842,0x131f5d3449bd,0x131f0134595d,0x13a3c6021340,0x54f29b2899c,0x4ed23bcca8c90,0xf8a82e388cd5d8,0x1a2495e63021fd,0x13205519899d,0xa9e055ee18005c,0xa9e055ee180472,0xa9e055ee1625ed,0xa9e055ca4f0f99,0xa9d2391512c6bc,0x1a2494924af1a4,0x131f24fd5784,0x1356e847a372,0x1a2494924aface,0x5024bf819ce,0x1356e84d3986,0x1a2494925090e2,0x5024bfdafe2,0x1356e5beffb0,0x1a24948fc2570c,0x502496f760c,0x146ae81c1445,0x1325fb8e78d8,0x1a2463a591d034,0x4d15f3eef34,0x1a70d191e46046,0x513f4b917f46,0x1a2494924af2b1,0x1a24949279a805,0x1a2494924af23f,0x1a88ad152d6495,0x5024bf811b1,0x6d923ddec5358,0x6d9241d0418dc,0x6d923dd263246,0x6d923dd263311,0x97c4d02c4bc,0x8fb2a6cebfe5bc,0x1a2494924af13c,0x6209e1ee2f13d8,0x47b54ef18185,0x135e251a9890,0x137d520a73f6,0x1b2b74ecd87a98,0x13df6b682ac0,0x1aa5721872a3f6,0xd797f42aa40858,0x137da13f5ae0,0x15a35cf8a426d58,0x137d6678481e,0x1aa572187290d7,0x137d667846bf,0x137d520a4017,0x1aa572187290d6,0x85dfd21fafd6,0xeb63d9973e4838,0x62098389322819,0x1a4a93a182c069,0x62099f7779f559,0x133aefc32999,0x6209efd385dc05,0x4816de4808e5,0x62099f775a2e9c,0x62099f7758542d,0x62098388eb24ad,0x622165e2c509fc,0x1a4a93a1611f7b,0xac2bc6a63655,0x47b537f1880b,0x62099f775a6289,0x620a43c290c59b,0x62099f775a41b9,0x9dd7370ed5ab,0x62099f775a4731,0x133aefa37b71,0x47b51e547679,0xe10c6c659,0x62099fc68f4973,0x47c6d1517653,0x47b5591b7203,0x47b51e545f42,0x62099f775a32b1,0x47b51e5461f9,0x62099f775a32c1,0x47b509e65b51,0x47c6821c5f90,0x133aefa3672f,0x135df4c65849,0x1a7a7492bcca7d,0x15a35b0184b5475,0x1384635e6be5,0x135df4812f3c,0x1a7a74489e8a8d,0x135de52a020d,0x1a7a74489e8a7c,0x5ae2024ba97c,0x64d30c366212895,0x13df26b11ad9,0x1a4a93c2e100d1,0x15a357125458199,0x1a4a93a1a822c0,0x1a4a93ffef4895,0x3acbdade8fdaf4,0x131f017b5c60,0x131f017b6076,0x1a246406a841b4,0x4d1c05560b4,0x1b2b82d22f42c5,0x15a36314a361705,0x1c58234889df75,0x1b2b327603955c,0x1b2b1687948b6d,0x16de50133968c3c,0x1a4a941c0da346,0x1a4a93cf62f215,0x1a4a93cf630539,0x133aefc5097b,0x1ac21b564661b9,0x13925d233c25,0x1b396b23fe3c19,0x1b398712531ef5,0x13e9a1bf8df5,0xd797b1b3e76fc9,0x1a4a93a17b4660,0x1a4a93a17b4a76,0x1a4a93a1611f68,0x1a4a93c299fd55,0x1a2463c952f685,0x3acbdaa13a8fb4,0xd798020ffad085,0x14ec2e789a95,0xd797b1b3cf231c,0xd79795c560192d,0xd7af781f39fe7c,0x15a35dd6f993585,0xfd9bef8cd825,0x1a4affebfbd6ac,0x1a4affebf9fc3d,0x3b5fe87cffd79c,0x15b723538110,0x1ec570c4d6d8a5,0x138b4bcf104c,0x138b4bcf1462,0x1ab871a5183e5d,0x138b4bcd35dd,0x131f013459d0,0x98df5ec55d5c,0x4d9d8de3bf9edf8,0x1a4a93a1e98ec5,0x15a358d13f41d35,0x133af029f7f5,0x15a358d136d881c,0x15a358d136d8c32,0x15a358d136badad,0x15a357124fe7e2d,0x15a4d537ed8637c,0x1a4a93a161202e,0xdfcdf3c25,0xfd3a1b2b2a82,0x15a357124fe7e1d,0xfd3a1b294bfd,0x133aefa37084,0x1a4a93a16128cf,0x133aefa191ff,0x1a4a93a16128df,0x131f0134627f,0x1a4a93a16128ce,0x2b015b0e47ce,0x133aefa36716,0x133aefa72813,0x1a4a93a166bee2,0x2b015b13dde2,0x133aefa39985,0x1f165533c33715,0x18e74b1a0134a15,0x1a2463a5917e3d,0x3acbda7d79176c,0x133aefec4d0d,0x1f165533c15cad,0x18e74b1a0116fad,0x1a4a939ed8851d,0x131efeabbebd,0x1a4a939ed8850c,0x2b015885a40c,0x1a4a93a1612041,0x1a4a93a1611fbf,0x3acbda7d792d4c,0x131f013471f6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelNA s14_T 7 s14_d_7_2 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 2969 [0xe2d8ae2d09e2de2d84e3c72dbb1a3e3c,0xd72dbd3cb959d93c72dcbf9cbf91ae2d,0x79c97d3c079e73c379202d886bed3c72,0x197979d99b4019662c790a7909fb29c9,0x5cf037909fd3c3b190a09798979b979,0x9e3caa24d0499b3c07919453c2afd5da,0x98de3caa7908be3c24d24dae3caa24d,0xe3caaaa224d9bab3c01daa083c553caa,0x95bda79b979de3c0a79183c505791b0,0xe3cb9790a7979090da0b9096b5079079,0x9b934fc3f0aeb0ab9b90a79fe3c0a091,0xb1979cd3c0a8909b909b9b979095bda7,0xb3c8989cfd2e8908b4e3c092e3c89b93,0xb9653c24dc9d5795e3c0e89dd3c4989b,0x4151d8880d80f3c31d66595989cb3c79,0xd75d64f3c5914182f3c140f3c197cf59,0x40bf0d497951df0dd1d79d92f3cd1db0,0x3cb916d5959d944923663f3c229b480d,0x41041b195f3c025d85f3cba898a8a4f,0xf3c1417f3c0b0d800d41f3c198cf44f5,0x91916f3cdfdaf3c11b19b0d26d9cf588,0xc91140b0d25d588cf3c11bf3c59491b1,0x9d1dd94194441d1d4441ddd1d2929d29,0xd365d2b7f3c22004cd1dff3c4165d194,0x449205b9f3cb974d02ad1d3b8f3c0b31,0xf0d44a379363f0d295af0d44ef3cb99b,0x929c9091104c31d490909f0d104c31d3,0x79790949130909d9499b411191793297,0x1d4989895078d8979001d0792dd4903,0x34a3f0d37936290af0d33b38978d8989,0x4c492a31d8982490909f0d204c8f0d3,0x98404c7909096335af3c85d304c57dd2,0x929c909c4d1b0d1b0d85d304c79090a7,0xe0988604cd949799b4d1d1963d09290,0xc49604c6323bf3c65d2a3d33c93c9293,0xcf54fea404c9921191110aa04c0a3904,0x19b4494988b04c1904c49704c591191a,0xe04c1349804c6a141072cefda9504c33,0xd790936d497979d91944ab29c9c97988,0xa95d5b090979091bb04c0a4989cf3cc5,0xa04c492a20d09df3cd1d5953d0960963,0x5d0957950a8d497949797909091b0b,0xc0cac0c09791bd04c0a490979b90004c,0xd4df0d00962a1a2a2a1a4966b1a2ad9a,0x4cd94909d919440b130c0909290929c9,0x4c6ac6d1214cfaebd3114c620e098811,0xa225a209498200909818d049414c4931,0x31d8514c10d10d19269904c10de91e25,0xc51d21aa04cc2db3dbc0c3a6bc0c631d,0x4d3b037f00a94d30f0d714cc2dc2d514,0x14c01d01d614cb9201df901daa94d059,0xc22fe9a2dca20d59ca20d59fa0cfa0c7,0x4c32f1692814c2a2a514c51d192ac04,0x50dfbd6990d89b9b989b98969914c69d,0xca596a0b0c0b0c814c8989614c3b1989,0xc2a2ac2d51d42af04c07fa9f2d4b592a,0xb98989b9893901d39014c17f49393a14,0xc31a14c898901db948930d20f39bb89,0x79414c19d99b4d91491972c29c974f1b,0xacaeb63a1b0cd92ab14c51d1b0c49130,0x14c2a2ac2d51d492a2aa72c2a1a09592,0xb14c09b90e8950ab790b72c07937949c,0xbb1abc0cc14c898901db949898928d89,0xcbf91a27d0978d78dbb1ad14c1a09dcf,0x99b4420793080b0b0b8714cb951dd93c,0xa7908224c94d94d0124c49024c250f07,0x4d050d14c01d01d914c294d01d0901da,0x98a0979890950790897989da790424c9,0x14c498279524c94d84f097989eb0a497,0x4c41d824c41d724c6568b659624c079f,0x24c1e21d654d641d5954d654d54d5992,0x724cfb2e93c0b5941d41d21db24c54da,0x6e24c9a9ad24c66c24ce0d0b59ab65b7,0x775b75b75b757e0d5b76598b62f24cab,0xc31d29e7f31d31df93c0b0e59034c75b,0x4c7434c0a3c8234c9a31d31d9a9a5134,0x24c41d8b68b62595958b60b5941d7653,0x734cb2d5959634c59b2d0e8b68b67b7c,0x9590b590b593a3a8b6db26934c659598,0xb79a1a3c78b68b34ce95959a34c68fb5,0x34c6a939634ca9a24ca9a97cba9d34c7,0x5044c5b2db2595b7659f34ca9e34ca9a,0xc59144ce959e34c8b6e9591bb24c0e59,0x644c5544cebf95734cf941d8344c5244,0xcf9144cf92bb34c60b8f24cf9f92a3c8,0x37d4040190f3c80d75006944c621d844,0xc541d14119d1d4a44c1f3cb0dd1d1b56,0xc44c46d0b41db0d000db44c00d00d844,0x44c7ab0db0d1d44cb0decf5624c5000d,0xc00d254cb0d154c0054c00db0df44c4e,0x9944c0e59054c80d19b2dfcf541d8354,0xf754c5959654c59554ccb0b44c159195,0xc6a13da939b5d106554c621d154c22f7,0x41d0195959354ce9f4dd97982396a654,0x54cf6d541d79d9854c1208a8a454cf95,0x7ac54c0e21d61e21db54c7aa54c7a0b7,0x24c21d7a7ae54c21dd54c21d21d621d6,0x364c1d9264c198064c1e14b954c282c7,0xf54c590b1921d8964c1864c188564c18,0xc21dd1dd64c51dea0c8b64c5959d0dab,0xd1597a7a1e1841d0d0c79fc0cd0de64,0xca54c8b17af64c0d0c10b191191597a8,0x4c00d41dd0dd0d0e00d7a7a064c19074,0xd164c00d1d0d1919d0d59d0dd9382c82,0x274c00dd0dd0d174c00d7a1d0dc64cd0,0xd00d7a00d7a474cb54c1e841d00d41d8,0xd674c7a7a00d7a00d7a574c7a00d7a00,0x1d7a00d00d7a874c41dd0d7a7a774c00,0xd0da74cd0d974c00dd0d0df7a7a924c4,0x74cd0dc74c7a7ab74c7a00d00de83c7a,0xdb74c47f41d21d084c7a8e74c00d00dd,0x595980d5959574c14bc54c0e59795980,0x84c0a09197a7a797909384c0e598184c,0x74c7a174c7a764c0ef7f21d7a7979094,0x4c21d584c19621d60a184c21d60e21dc,0xc8bd0d784c116a8bd0d11d0d117a7a68,0xa13d6a0b284c13d6a0e13dd54c1dfa24,0x74cb24cd95919f7f88884c13d584c196,0x54c782ca4d597959791920db84c0e59e,0xb684c19a4d59a4da4d596b3b1b5b8be,0xc841d1d0c19b979597a5917a8c84ca4d,0xd0c984c0b198a7a8a7a09084c7a8b964,0x41df6d191b7ad97ad97ad0d7a7ac84c1,0xf6da84c0b197a384cf6d7af6d7aa64c8,0x8f84c4e84cf54c1e1882c595917ad84c,0x294c59591264cd959c24c6194c159591,0xc594cd24c1a44c0b294c91d394c3a3c6,0x91d9f84c8364c1694c194a3c112df590,0xc10d10d0e2d0c88894c111b494c5911d,0xdd9794c210d210d094c5a764c10d25a3,0xe59e24c191d92d0cc94c10db94c10d10,0x4b596a3c4b593df4b594594d9fad94c0,0xc12d0ce94c2a2afab94cd9894c2a864c,0x91a4c894ba94cb989964c7a3c4df1f94,0x9b989b9194c8989b98a3c8989f24c898,0xd95900de84c197a6589e94c8989c94cd,0xc15959182a4c1b64c49c82c595910159,0x4c225a2491d7586a4c00d5a4cb0d74a4,0xa4c194cb9b9034cdb117a94d0d3a4c09,0xb5a05a225a63f3c625a5ac95ac9295a4,0x59ea59992119119a4c2b5a5a8a4c45a2,0xa4c591598a4c460d11fb59191911d82c,0x7dca4c790ba4cda079b9e82c517945aa,0xc4e2d89b9b9da094f3c8ab9e2d5da504,0xea0cda4c9a3c31d51d31de2ddada89a4,0x9d92a4cd64cd1daa3c6134c49d1dea4c,0xcca3c234c5944933a4cba3c3ea4cd1d7,0xd1b0df8d6b8d541b4c40b4cd0d9b4a4,0xc334cd1d3b4c445b41bfa4cd1dd9d94b,0x9d9d94d9d1d145a4c4800dd44cd0df82,0x444d0d0b0b4c87b4cd1d884b4c79d1d1,0xe64c0919da3cd0d63d5df9b4c434c56d,0x1b4c88888bb4c17919419ab4cd96a4c4,0xc29c9d1d66d00d7a4cea3c6534c4d0d5,0x49d1d9b42c4c4fa3cd0d63d192c291c4,0x3c4b4c32cbab4c4b586c4cd1d883c4c0,0xd4c4c59cb4c76de9195a3c4c5abb4c0b,0x35c4c46b5b4c7a99b4d0d7459d919260,0x4c2b3c8b4c5f9eb4c1b3c7b4ce949594,0x92c295929c959122d292c5da7c4c790c,0x59119c4c47919d98c4c9b4117a1d9193,0x59f64c49bc4c339c4c610d27a3ac4c59,0xb0cc4c80db2d6df50ac4c8a896b5594b,0x59590d4c59fc4c0ec4c294c59dc4c0ec,0xc6a284c6a634ca9fc4c6184c64b21d4c,0x4c7979598b679658a8a734cf9790b0d4,0x93b0c3d4c790a79594d4c59790e8b63d,0xb2d2635a0a554c68620a80ac9290a0a7,0xfea599921e5919597b0a0ab2d85d4c79,0xa74498d4c59590b5d4c795919591597d,0xad6d6a1692ca94d4c73d6d7ad4499b46,0x7989d4cd6d86d4c79d6d16a484c654c6,0x959795959797919d99b4d9197929c9c9,0x8a0579500957d4e79599d4c7b0a79597,0x21dbd4c79090b8d4c0a7909089798a79,0xd4c5da4c4394cd1d4a44cd0d1b56dc4c,0xdd0d8df5834c5000dcd4c8adec4c00db,0xd88ed4c0cc4c00d2c4c4dd4c7a00d00,0x5959fd4c86909fc4c21ded4c2081e4c0,0x2e4cf950591e4ce979000d4c13da9391,0x440005004445001d4cf6d579854c1092,0xd00d443e4c130c1e01e40000d00d,0xfb5913e4c694bea6999269690991d91d,0xe3944939499b474496969a4d4e4c690,0x265e4c2393913d4e4c1b03913da93973,0xe96e4c196695d4cbb10d8a4c10d4e262,0xc5a3a99e4c35a10d3b3c35a3687e4ce9,0x396d4ca9584ca9a93d0c33d0c37a93d0,0x5a6e9c9292be908f2668ae4ca96e4c18,0xb94c684ce9e94b3c08fe908f04b2b3d3,0x7a73d03b0de4c26ce4ce9ae4ce98b6e9,0x95b3c073d05f973d3b0ee4cfbf900af9,0xd91d9ce4cf92b7e4c8a601dbbc94cf9f,0xb4db4d15e4c1b4d1591892c934cb4d11,0x2c86da34c61d11d71d16a116a2e1fe4c,0xc27a0f4c71d71d6e4c119bb7d4c71d99,0x83f4c7a698d4c50d57f69b92f4c591f4,0x7db34c69eb1b09b9b909fe4cb95f4c69,0xc34c64d50d50d7b7e4c8a1989aa4c898,0x8e4c64d2bd0d1d0dd9d949d91191b92c,0xb4349b459d91d0d54d0d786f4c64d119,0x897b3c97dda898a7f4c2a6b3c596f4c9,0x164dd0d49149119dfd34c64d149189da,0x6a3d0c4af4c6ad0d77188f4c64d19e4c,0xf4c39cf4c12a3b71d733bf4c449e34c1,0xae4c59171d884c71d2ad92c71d9ad2a8,0x4c67f39ff4c39ef4c13d0cdf4c71d71d,0xa89899f4c305c3988005c39ad4c30d98,0xbbe4c8a130d89aadf34c39a0d30dc8dd,0x59044c091d80d645b749151ddf4c30d3,0x598405c5908fd3d59e9144cb9eb73d79,0xcdb208f59d94cb84c0ecb04b25935a3a,0x605c59bf4]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := decSt W_tab 350 [0x1a2463a5919511,0x1a2463a591948f,0x131f0134595f,0x1a2463a591940c,0x4d15f3eb30c,0x1a4a93a16120b1,0x1a4a93a18fd605,0x1a4a93a1611f74,0x1a4add00aa648c,0x133b254e04ad,0x1bc40e4ea95155,0x144ef49273c5,0x2b015b0e3fb1,0x2b015b13db9d,0x3acbdabd56fcdc,0x3acbda7d791646,0x3acc5f44cf6bfc,0x2b4aba57838c,0x3acbda7d7916c8,0x23ee193662d943c,0x1a46019e7665c,0x131f014f4bac,0xdfd6d4b57,0x387362016,0x131fd7f90759,0x131f5d362425,0xa9e056a0fb7125,0x144b7b3bd640,0x1a2589253f2d9c,0x5f6deec4c9c,0x168ce0305d78,0x47b5f4fee69b,0x14606cc8781c,0x14606cc69dad,0x131f01345997,0x1bc4273c14bbc,0x47b50a25e8c9,0x47b50f4259bc,0x131f7be0c9e5,0x131f2f365b8f,0xa9e055c80242f1,0x131efee79603,0x1325fbc9fe26,0x4d15f7a7482,0x1322d68eab28,0x1a246080920284,0x4ce3a3f2184,0xe5bf7c9815e,0x131f01630fa5,0x4d15f7a6c65,0x4d19f1c829c,0xeb63d9b0cc7ce8,0xac055013331e,0x7dd2262dfe,0xac2bc69744f6,0xeb63d982d04027,0xac2bc6974397,0xac2bc69b00a2,0x6209c267e5fdf9,0x135de02f3239,0x6209e8d6a373e5,0x480fe165a0c5,0x620a9788bf9f05,0x14330108d345,0x6209c267c6373c,0x62512a9678d4bc,0x1a7a585514ea3b,0x6209f6d0684425,0x62098389054fd6,0x62098388eb24c8,0x620983aa2402b5,0x62098aa7066ad8,0x9dd727bb6420,0x620a27ba991d05,0x620983890cc9e6,0x62098388eb24c5,0x620983b45ce495,0x62098ab13f4cb8,0x13c332e25145,0x131f0155fa10,0x131f0155fe26,0x1326298880f8,0x4d18d38f754,0x620983b70cbe39,0x620a27bab8e3c9,0x47b50a062206,0x620983b45ce4bd,0x47b509e47ce5,0x47b53a72ada8,0xdfd390d7e,0x131f2f55f279,0x13c333021809,0xdfc786dd0,0xdfc7871e6,0xdfc56ccc5,0xe2ce4fd88,0x3b1916154,0x47b509e664d4,0x62098388eb2e2f,0x47b509e4864f,0x47b50f00f742,0x47b509e65b5d,0x47b509ea1c63,0x47b50f068d56,0x47aa93b2f122,0x131f0139f8c1,0x620a20bdb6b4e5,0x62098a8344f290,0x61fb35e6f568ec,0x1a2463a5917e6b,0x620a20bdb4da7d,0x47b509e47d12,0xdfc56ccf2,0x47b50c785380,0x47aa9124b74c,0x131efeabbeeb,0x47b18e072386,0x1325fb8e2b25,0xdfd8b3395,0x152793fd0fa5,0x7c1ac85109c234,0x9db0fddc3975,0x9de51c63c36c,0x1bef2f5e1ca0c0,0x1a7a585514ea5f,0x7ca5486f44ae5c,0x146eb0a5f240,0x1bac755418b145,0x143d7c5c6f75,0x13844eeca82c,0x13844eecac42,0x13844eeacdbd,0x131f0134593f,0x8f51a13b019c,0x135de00f7924,0x1a7a585514f38e,0x5ac60ec2128e,0x1a7a58551a89a2,0x5ac60ec7a8a2,0x123713f50d0cd,0x1a7a58528c4fcc,0x5ac60c396ecc,0x1a2463a59211d4,0x4d15f3f30d4,0x1a7a585514eb71,0x1a7a585543a0c5,0x135de00d9144,0x1a7a585514eb02,0x5ac60ec20a71,0x7c1ac86d262f5c,0x7c1ac82d4848c6,0x5ac60c396da6,0x7c1ac82d484994,0x674cc9c9fa21c,0x1a24a306bc3265,0x1a250b5d6e0696,0x131f2f8fe5d0,0x1392490b3280,0x1a250b5d6e027c,0x131f7be0dcec,0x131f014e80b6,0x13cdb36aab1e,0x579171b217a,0x131f7be0c9c8,0xdfcb26126,0xdfcb25fc7,0x400cc1246,0x1a2554ea9f06a6,0x1ac1ff90a46cf5,0xd79795f37a38a9,0x1a24a28c29e8a0,0x1a24a28c29ecb6,0x1a2463c952f6a7,0x1a83ed30ba8bf8,0x6ec3f7bfc6334,0x1a2554ea9ef385,0x131fb1ad1240,0x1b396b51e5e7d5,0xa9e055f850e235,0x131f2f362bbc,0x131f2f362fd2,0x131f2f34514d,0x1a24a28c0fc1af,0x131f0134590f,0x1364e20c6a20,0x1a24a28c0fc17c,0x51045bce07c,0x1ac1ff62bcc140,0x1ac1ff62bcc556,0x147239500830,0x1b39de6b613485,0xd798090cdd38a5,0x9db108151b55,0x139248b1786c,0x1ac1ff62a29a1e,0x139248b17c82,0x139248af9dfd,0x131f0134594e,0xa26d1c4fb91c,0xd7979ce37b5f58,0x9dad5ba5d178,0x9db0b3dbe1b6,0x9db0b3c1b6a8,0x9db0da170588,0xa9e055ca693a96,0xa9e055eb87ed75,0x1a2463c9530008,0x131f014e8da8,0x131f0134629a,0x131f226d4087,0x13261f4fa8aa,0x4d183001f06,0x1a2463a5917fb6,0x1a2e1ecedb801e,0x696711a1d575a,0x131f014e8869,0x131f0139f8f5,0x1a2463c9589637,0x131f0139f8ae,0x131f2272d69b,0x13261f553ebe,0x1a2463c958961a,0x4d18305b51a,0x1325fb8e619a,0x4d15f3ed7f6,0x1353674dcba0,0x1a2491115122fc,0x4fecafe41fc,0xe8c8888a1d6,0x4d1830016e9,0x5562694f1bc,0x9db0b3c39e94,0x9db0b8de3102,0x9db0b8e3c716,0x9da63d902ae2,0x9db126bfc0f5,0x9db0b6558d40,0x9da63b01f10c,0x9dad37e45d46,0x1325fb8e2b78]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelNA s14_T 7 s14_d_7_3 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 3782 [0x979c9597b0a705ca4de959595a2afa0c,0xf4c33d0a1e7909d8d09799b480d79292,0x50dc84c77f0790805c5908f7907909c,0x5dd4b72d89da0950d500605c88905c79,0xdf4c50dce4c8a59e94c50d50d8b3c50d,0xd9d95207903d7a790e05c2f98c05c50d,0x507ae05cf94c5015c4f05c19792c0c79,0xc199b3c87f5244c5115c6dd08a07aadf,0x5cd9bb2bde4c02d4cd98a1919017a215,0x797929c979c9098dd792c0c2344c8a80,0xc03d73d315c797909bb2f4c0a0e799b4,0x4c0903dab3c790715c7a8515c73d0415,0xb909b9b9905c03dbb3f4c273d01d9b0a,0x5c5d0c105c0b19b98941d5d0c797a7a,0xc573d1a4c5915c0815cb97908a573d0a,0xc28fb15c07a715c79a15c89ca4cb9bb3,0xbee4c8a0b9089d15cb9cb3c5544c5c15,0x3d644ce15c51bb15cb9b9f9b05c8acb4,0x9cb5f4c0a795bda507900938f0979797,0xce1509179510509605295292111b5790,0x50f15c80ea9711291a9a9a1d7a9a97a9,0x5b9fb290f9092e5b909b96b1e5050500,0x94979134090197909791f909f15c895,0x91309d949194141917909297929c9179,0x63a20dd90e3b0c49095b0938d7909794,0x2a2a20dc2d1922d090920d51d5959bdf,0xb979079b901d079796a2c9b4492025c,0x22025c8989b901d19890989b90b959f5,0x9b2d5959125c5909659597b79a098b6,0x929227a0e09225c7a097909797a17a1e,0xcb2d325c21960a0a35a10d7a62225b2c,0x6d225c111cdfa9125c73d6d144918425,0x9ab29c9c9598625cd6d1325c196ad6dd,0x425c19592a0959095959d97919599b4d,0x98a0095095009b9790790e0959625c59,0x9225c0e39110909725cb9525c1989098,0x9825cbb8b191a1a1e093939825c1391,0x25c150954a997925055096292955341a,0xa348da97909a25c110a19b0d09479099,0x8123910d325ca9d70cd70c10d310d375,0x6d0c6d0c3a6d0c3a66b2db2d8b25c10d,0xb03b000bb25cb3db3ddb21ab3dc2db3d,0xa2ad6d8c25caa3b82525c0a01d3b3e03,0xab25c591825c2addf2aa92aa92aca2a6,0x39898035c39edf391f25cd70ce25c2a2,0x989c25c01725c8990f89f15c89391e89,0x9d25c059025c09cbf909f96e09e25c8,0x197979d99b407905294b0c95e25c72d,0x90235c090aae33c790009f25c19b9079,0x507900009035caa79200979ab797907,0x35c4a954c09135c79b90079095bda51e,0x335c71e0635c60a54c5f3c725d20883,0xb54c844c84d935c700835c77735c3e,0x1e0d35cc80cc35c7b35c84d5e0a35c70,0x6969b35c69735c6997f69ba69ba269ba,0x6b3971b04a4a0e698e35c06969e9e80c,0x35c0398a9d80c394ad54c397045c394a,0x35c1a835c1a1a23d21d60e21d0e391be,0x45c1064c335c21d1a1a0bf35c021d1ad,0x114d911164c00d14da2c5000d41000d2,0x1364c70dea2c5545c800d41445c0345c,0x1119464cfc0c11435c3645cfc0c1345c,0x535c58845cfc0c11745cfc0c049245c1,0xd11fa2c29a45c29c900d1800d10564c,0x1b45c199b4d911d9400d400d119664c0,0x64cf9032b1b445c10d764c38c45c00d1,0xe64c70d5945c89a64c49049306b545c9,0xd21d7399b47112b0d09d6901109fc0c4,0xa20d1aca4b591a4b590d0c2a0d0cca70,0xd4c0d0074c635c52a1a2a2a1a020d2,0x73941139439749121119735c6901800d,0x2c29e45c29c900d52f1a1a20d835c8b1,0x48f45c04900dc0dd92e4d1d19a44c40b,0x74c7f3c5a65d21e04b0c92908155c00d,0x455c5a5a355c4000445c5a2203f45c61,0x55c591b2ca0f14bea60d99211119110,0xd8555c160d355c411b0d160d191911,0x592b2c12dca6ca63a62f00dcad9ca00d,0xa8455c41acaca20d20dca098f3ccad1d,0xcda004c6b5005500511001000755ccac,0x55cdada655c04545cda255c09374c9f3,0x5c00d00dc0d474ca35c5b0db0d935c57,0xdf3d69b35c4e69b0d169b0db0d000d24,0xa55c7d0c3973911069698855c69069f3,0xa6da6d39c5d674cc35c3975a0e394918,0xd35c1e812d12d2ecb39392b855c1b039,0xc44c7dd555441a1a1b955c1a01adb53d,0xcf80c5544d55c7dd05001e52e405874c,0xb0dd44c4443b2cb4f5f55c5044b50e55,0xd472f88165c4b0d065c0b0df44c00d4,0x444f44c1974c00de44c44b2c5465c500,0x9e08765c00d48565c0345c00d693cc0d,0xa3d43e0565c5a00c74c154ca3d065c5a,0xd1b0d1b0db0d00b65cb10ca65c5a965c,0x69694b1c69a3dd55c6960d1b0db0d1b0,0x965c694169f3db0d69b0d665c60d5b2c,0x75a82f75a7e4e65c69d65cf3dc65c60d,0x39a6d39c5dd74c254cc5d6b2c75a5b1c,0xe00d075c39f65ca6dc65cc5da65c5a44,0xb2c1a1ae55c12dca67d12d1a0e00dca3,0xdb65c1a400d793c1aca00d53d265cca7,0x50050051e014e0175c1af65ccad65c53,0x5c05d0040865cda084c454c05d365cda,0x55c693e24b224b22175cc10c075cdae6,0x10d69698275c19269e9290c69965c693,0x33937398d0c8d0c5a339310d35a39303,0xe21d39390b275c128a9190c3910d584c,0x1a455c1a1ab3d3a9d0c3a69d0c9d0c61,0xbb169790909791a1a8375c80d21ab65c,0xfb0f575c11575c4e1697909575c3b079,0x75c1194e4c71d450cadde35c61d11d42,0x7f0920d590920d59a4d59a4da4d882b2,0xc80d192ad65c2b555c2ae9f35ce9a2da,0xd1e69790e3bfbfb59169197981b1b375,0x690b775c690fb6950d69e65c69655ca7,0xc2e69b93bfb69b75c59116969992269,0xa9ca2a2a48c75c417690b875c6901949,0x74939899b4344939da96d01b102aca2a,0xfd2f11784c045c39393393911148e75c,0x2c3379f331336e493939085c11b039d2,0xd285c39185cd2f1133494939d2f1e1bb,0x45ca9f2dcb2c77dca8085c2a2a6a1e13,0xb10e3913918bb0b475c80d1825c2aa91,0xb775c1b013930d984c19d3e39285c391,0x91b139585c6af25c397333944394939a,0x91a9b39ab875c1b01390c3989a84c0e3,0xcf91af9812d091d0c1d0c1a591a2a095,0xb1ad91a1a8b975c1a080d1a175c1a755,0x12d1af6d1a591a685c2a1acabb1a63a6,0x5330e495331a8ba75c1a080d1a9b72d8,0x85cad0c49491133001e4900114949033,0x6d0f6d9b479d9854c0294b0c95505006,0x9117979091f9080df6d8bb75c019d9f,0x9bd0c894c0d798989c0d497979091309,0x33368989bd0c89c0d498a898a8909898,0x5c70d785c79594cdb3c8af9493898904,0x790a79098885c79790e0967936796564,0x5c29c9d1d11345c11694cfb3c70d785c,0xd1dd919b4b85c41d1d0c3c11fb2c29a8,0x3c333c93c929338d85cd1d11c85c1949,0x5c4970d70d6336363745cc85c2794c1c,0x990cea885c992c3d1191e10a0a70d3f8,0x498095cc3d1f85c49c3dc3d593e10c2c,0xa1e11c2c3a9985c334ad1c0d49c0d449,0x47979ab29c9c9798295c4ad13494ad46,0x89845c994c2c3c79790992f49794d9d9,0x7979497979337979090b095c0a490979,0xa798a0e85c79a94c3c3c5795009cdd49,0x9e9210dbb10de979090b195c0a490908,0x6495c10dbb81669f85c10de9e9cd0c29,0xc3c05f93ad3b0c0df900ac0d3ad30c0d,0xd0c01df901d495c8a6f9f901daac94c4,0xb92e89698695c69195c89c7f169595cc,0xd4dd18950d89495c8a150d8969eb50d,0xc0d493939b4c0d494dd13449c0dd911c,0xd890989890989893901d8939395cd7f,0x895c379498930d8901d8a40e8939a0d3,0xda890989896b50995cab790894c2c079,0xf9a95c30d898901dab4930d0e8930d89,0x15d9b4d94798949b95c4300bc0d30c0d,0x94c0d895c07d595cc0d479f94cc0d07d,0x3c79001d0c0d3ad0d95c03d3adc95c08,0x5b03d01d695c33ad0903d01daa0a4c5c,0xd1a4c07d15d0bc0d0989798e95c3ad0,0x989797989cbc0d995c07d795cc0d4c,0x93414293790989eb0a4979b989895079,0x9d2929d295a2e479fa4c29d5a444e6d2,0xb4c70d48881a5c40a5c0791b4c61dde,0x5c67979092909295a095a096441b4c99,0xdedd60d0a5c995a7dd9940e0970d45a,0xd60d4ed2c01f694a5a5ce96a5c7dd996,0x45570d65a1a5c3b35ac9355a887a5c60,0x9ca70dca3a5c0909609570d5a5a7a5c,0x795da4a5c79030350970dca098a5c409,0x7999629aa5c993b34095da799a5c4509,0xba5ce999ab2996999e999ea0e994a990,0xde9e999ea99da5c99e999ca5c99994a,0x99ea5c4a2999e9e962d99eaea99ea696,0xaa975a397b0ea975a5e4fa5c69e9e9ea,0x500b5c80ea95aea5c4a294a9a9a1d75,0xc290555f90955f909555104cda505005,0x12b4c4e9d70d577f909550b5cda2bba5,0xedd0a5c405a5a365db0db0d45d1d1094,0x1caca0970d3a5c60d60d2a5c49193b0d,0x925c3b4c6c3c77dd45765d0da7954a5c,0x5c25d2cd585d2b5c64a1b5cf0d5f55c5,0x3cf0f6d1d4f44c7c3c2cd2b5c888883b,0xc5aa3d65d65dc965dc92965d01d9018c,0x89b5c4233c4c610d20065c00a4b4c9c3,0xb0d15c2c3c1cea3b5c99279141141888,0x4144188eb5c19b5c41914c4c59119b0d,0x41495c4c6a15b4c6c2c99fa94b5c7314,0x4c5c165cac3c5b5c1465d881c5c1ab5c,0xa9fb2f19495c5cd94bc5d4460d29c9c9,0xb1bbb5c489a25c6b4cbc3c60dc5d7c2c,0xcca53d8c2c67b5c63adddd90ed1d83b1,0xb1bcb5c480d092a51d00d265cca09cc3,0xc5c079079dc3c9c2c549197965d0b2b1,0xb4cec3cda05d3cd58b5c50bad7901799,0x3ed0c82b1b1bdb5c47c4c09b90365c08,0x65770dac5c999b4cfc3c60d01f5a5c5a,0xd3c70dac5c09bb09098bc5c090960e09,0xdab4c0edb15d490949097b0c9b454090,0x970ded0cc0d0e09dc5cc0d0949097963,0xd605a3c4c2bb4c1d3ced0cc9ed0cc92,0x19090963ded0c80d5c70d8ec5c4630ac,0x3d5cc3d63d2d5c4c4c19cb4c63d99cad,0xc3ddc5c160d60dbc2ceabc5c992c3d19,0x734adfdd1e463d85d5cc3d4bec5c4fa1,0xbfc5c46a494ad5c4c1db4ccc2ca9cc5c,0xfd99b409d9409ab29c9c90987d5c4ad3,0x91e090b3b0d5c40e09fb4c2d3c0909c2,0xa0097c4c090c4c3d3c5095009dad7907,0x2aca2a7b0cdc2c6a0c09090b3b1d5c48,0x6989d5c694dc5c0ebb112acaca2ac2d4,0x9099d5c0a4c5d790939bd5c3949b4441,0xe91a0909ad5c1a453d09cb12d0909397,0xd2cd5ceada3d9b5c22e6d325a57a911f,0xdd5c13ab10dec5ce9e6de6d2e6d299a3,0xc430a2e5a35a5a605a5a2c929295a888,0x3fc5c5aab5c5a4e3030330a1e5c5add5,0x3afd0c3a6fd0c670d70d82e5c5aed5c4,0xb80bfd5cfb31ac2d4d3ccb5cb3dfd0c,0xa0e5c031d5c0a5d3cdb5c3b3e030300,0xfd0c60d0edc5d5a60d19219ff3c83e5c,0x1ed05db979053dfb5c59e9fad53d5909,0x9119187e5c185e5c99205d0c5cb9ba5c,0xc59ea9960d28ae5c19e5c3e6d112d5c5,0x119188de5c1cd5c460d1ec2cf4f11ce5,0x5c18960d596960d992260d19fbda5c19,0x80f5c60ddd5c419d5c890d2c21fc5d9e,0xd1d2c31fea5c60d61d60d111bb1bb11,0xbae5c59c3dc3d82f5c60ded5c414d5c6,0x5c091ad5c2a2d2ce98a5ce9a2d53d591,0x1bb1895f5c693d2c69bb1e6d0b0bfbfd,0x6d5c50df9d4b9a5c6990d05db91bbe5c,0xca09098b63a3a09095b0980bfb0e5c01,0x1e7909cadb1e5c09409caca092ed0909,0x9da1f5c3b04da090bd7909079796b500,0xca5d2ca9caa9cae2f1eca53d6aca4ad0,0x6d2c1b0493496f5ccaeb2e5c0942c5c,0x41f0b5cda39da3ed03905d49897f5c49,0xbd5e096f5cdaeb3e5c048d5cda3c5c89,0x5c09eb4e5c0096d3c8c5c09f909f9091,0xd3c9c5c79030309f5c090f33c7900b6f,0x98951e0500790097f5c795f5c3009797,0x90e0c210d10d6909798989049790979b,0xe1e0c6969af5c813698ab10d10d2996,0xac2daf5c22d31ac2d1ab3d1a3a61a1a6,0xad5c2ae9a2d7d2c590e4b590eab0c1a1,0xd891e8b89893e9b2abf5c2aaf5c22d1,0xb4796a118d2cbb0c169bf5c896901695,0x2aca096abb0cbb0c2a49cf5c4bb0c139,0x2adf5c2ac2d22d40e2aa9f2d9d2c2a09,0x43930d39891e397989cf5c4398939479,0xcbd0c1aca1a09caef5c1a39df5c891b0,0x92a1a0bbf5c1a022d9bcbf9812d09bd0,0x1a2a2a1a2a2e0c1aca2a092a4b8b63ad,0x1a2a2a1a4922d]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := decSt W_tab 350 [0x9da63db94205,0x16a7e8a16e85,0xb5930d9d76ed,0xb5930d9ddb6e,0xf8a82e3872a948,0xb5dff2fedd66,0xf8a82e3872a947,0xb5dff2fedc07,0xa9e0584e507fe5,0xa9e055c9007911,0xa9e056d189a20d,0xa9e055cad96186,0xa9e05684dd2995,0x1320086eeb8d,0x131f01bea6f0,0x1a246462a83296,0x131f01beab06,0x4d21c555194,0xa9e055ca4f18f0,0x7c409c5f5d74,0xa9e055ca4f18ef,0x7c409c5d7eef,0xa9e055ca4f0f82,0x131f01345939,0xa9e055c7c6768b,0xa9d2082859550a,0x1a2463a5917ff2,0x7c409c5f5835,0xa9e055ca54af28,0xa9e055ca54af1f,0xa9e055ca54af5f,0x131f0139f8df,0xa9e055ca54af03,0x7c409c631503,0x7c36262be9c2,0x131f0139f8ea,0xa9e055ca99cfe1,0xa9d208285953ac,0x1a2463a5917e94,0xa9e055c7c67565,0xa9e0562df9a9a5,0xa9e055c7c6756c,0xa9e055c7c67626,0x7c36239dafec,0x131efeabbf14,0x131f029d1645,0x131f01346294,0x131f0134628b,0x131efeb8d5a7,0x1325fb9b3dca,0x1a2463a59e9526,0x4d15f4bb426,0x131f01470e44,0x131f01470e3b,0x131f01470e1f,0xdfc6981df,0xe0185f2d2,0x131f01470e1e,0x38632569e,0x131f017f1968,0x13bc35ffe92c,0x1325fb9b3c6c,0x1a2463a59e93c8,0x4d15f4bb2c8,0x131f64defcb7,0x13bc35fe184f,0x123711152c48f,0xdfef7b8fc,0x131efeb8d448,0x383a41cc8,0x1325fb9b4082,0xa80868902,0x131f01630fac,0x13685b6307ac,0x4d19f1c8c2e,0x5562694fb4e,0x691aab119c2e,0x1325fb8e5966,0x1a2463a591b0c2,0x4d15f3ecfc2,0x131f0134c7b7,0x146769aae035,0x131efeabe4f5,0x1325fb8e4d18,0x4d15f3ec374,0x132284cd37b4,0x1a24602ed08f10,0x4cde87dae10,0x1a2dedec5aeeea,0xe5ba6080dea,0x1a2463a5971871,0x1a2463e5750342,0x131f016313c2,0x1a2463a5917fc2,0x1a88acf164739e,0x4d15f443771,0x69641467a8992,0x4d19f222242,0x69640379cc0ea,0x8fb275e206740a,0xedfc68d16,0x17ce06def56,0xdfc6255bd,0xe017ec6b0,0x131f013fe1fc,0x3862b2a7c,0x1326033e9e5a,0x1a2463ad41f5b6,0x4d166ef14b6,0x1a24647c3c0707,0x131f01d16063,0xdfc5919e0,0x1a2463ad41e9db,0x1be56277a4283f,0x146769aae452,0x1a2463e575035f,0x131f065c29e9,0x1326033e920c,0x1a2463ad41e968,0x4d166ef0868,0x13bc35ffed42,0x1237111549982,0x1326033e6bc4,0x1a2463ad41c320,0x4d166eee220,0x1320b639b0ab,0x13bc3603ae63,0x1237111585aa3,0xe069ae854,0x131f065c03a0,0x38b474c20,0x1326033e6fda,0xa8829b85a,0x131f013f9169,0x131f0139f8ba,0x1a24e86ced7262,0x1a88acf16a1342,0x13685b630bc2,0x4d166eee101,0x3862ad9e9,0x4d275cca9a2,0x4d166eee0fa,0x556269a9162,0x691aab173242,0x131f0139f882,0x132661c15b48,0x1a24640bc4b2a4,0x4d1c571d1a4,0x142885b53715,0x1afb51d3e0c09c,0xdbbf8d8ddf9c,0x1504a3910705,0x1325fb8e7cf2,0x4d15f3ef34e,0x12371166f2bf0,0x1a2dedec591066,0xe5ba6062f66,0x1a2463a59539ed,0x1a2463e56f639d,0x1a24e86a5f388c,0x1a88acf164739d,0x4d15f4258ed,0x69641467a8834,0x6969788fa92ac,0x4cde87bce66,0x556240c578c,0x8fb275e20672ac,0x1a2463a5917e2c,0x4cf985b59bc,0xdfc582525,0x157471b5ae9d,0x3ad176a1319fd,0x13bc35fe0ef5,0x132284cba5c0,0x1a24602ecefd1c,0x4cde87c1c1c,0x13ae3ecd1540,0x1a24ebe8d06c9c,0x559a27d8b9c,0x142885b35cad,0x1afb51d158266c,0xdbbf8b05456c,0xdfc5827e1,0x1504a38f2c9d,0x123711152bb3c,0x132284cbaf52,0x1a24602ecf06ae,0x4cde87c25ae,0x1237113e691c0,0x123669892f58c,0x4d15f3e9d2c,0x132284cb5d46,0x709b6a5c6,0x1a24602f1f10b8,0x131efeaf7a6d,0x1a24b7802e5fac,0x131f3e89a41d,0x1a88aceedbd96c,0x13685b612d3d,0x4cde87bcec0,0x4cde8cc2fb8,0x3839ac2ed,0x4cef75b7434,0x4cde87bcea5,0x52539db7eac,0x691aa888f86c,0x131efeabbeac,0x1325fb977e19,0x13263b6c0c40,0x1325fb8e2b1e,0x13aac2e47b60,0xa8082c699,0xe5ba60bc5f1,0xeb2f765de86,0xe5ba60bc5b2,0xc3e42e0dcc46,0x131f01958792,0x1372d6b6a3d6,0xe39adf246,0x2671711376,0x131f01630fbd,0x13685b6307bd,0x1a2463a6216924,0x131f0163101f,0x1a2463e56fcce1,0x131f021fd9b9,0x14d3b9602e25,0x4d183001574,0x1a246488fd819c,0x13685b630810,0x1a88acf1652971,0x1a88acf20acb65,0x38680d012,0x575ba1ec56,0x3fe92206,0x4d19f1c8411,0x5562694f331,0x691aab119411,0x38620ff5c,0x85a4e4ee38c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelNA s14_T 7 s14_d_7_4 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 4163 [0xc955350ef5c1b189009890ff5c46b505,0xc99022d2e0c49134d9049d9491191029,0x7206c990009106c99990000960096006,0x86999406c009000977306c0009600960,0x986969e9706c6e9869306c606c99506c,0xa9398a9706c60ea939106c7806c39700,0x98d3c206c839106ca949095b09006c,0x1d29906c29c9f2f7a9469306ce9009d9,0xcd1dc06c48a06c049d1dd9193e45e2cd,0xc4070d6370d65aa06c2004b0c9290d06,0xdb06c1999c7d130c1940070d5a5ae06,0x3d16e2cc3dea60d992130c1960df06c6,0x51e0016cc3d60d60de06c469c3dfa1c,0x16c609da09016c040e09dad06c095550,0x69e06c26929969e92216c869223e0c21,0x8a94e0c5a335a3036969e9316cfa6e98,0x9c9704398a9316c6a6a9a93910d33937,0xc009591e0991dd91909d99b400929290,0x4c10ad2bd1416c4e0c0909416c91d116,0x9f5d690516c19219069b951f6900904e,0xc3a3e0cf5d591f06c1991d616c699926,0xc69e933dd9fe955f160d6ad6adf5d716,0x6991d91dfa1991d1914bea99816c2506,0x1a16c33d5b216c09516c33d599e2c33d,0x1d11dae2c71d10b716c60d1160d5cdbb,0x698b16c71d316c6afa71d71d6cd706c6,0x90fa69016c1ad2e69a16c6ad5969fb59,0x596950dbb169992269fb696950db16c6,0x94176950dc16c690fa6950d69696ad,0xcda941768d493949a99b4344939da58d,0x892ad3e39896a39396a39806c8a988d7,0xd39d16c1733394493930db16c1b06a39,0xc953930dc16c1b06a3930d0e396a3930,0xc09516c0009d91979d99b400905294b0,0x21935e4c5a1e205adb625ac929009d16,0xcb4b1e2026c635a20ac95b2298e16c5a,0x26cfba93a970e10d5a30a8126c21900a,0x6c12275c10d6e4c9b0e11d9b11deb391,0xde9e91a226cc2de16c3a661ee96e9832,0xc299200b326cdb2375cb3d514c8b0ea2,0xaa726c699f2c3b069aa90d90d00a5626,0x7e4caa614caa1e90d69aaf9aaf16c055,0xd19210d3e269cd5c10de9228426cb92,0xb50c10d2e2a26cbb10dcd5c1e28826c1,0xdab10de26ce9299210d88b26c192626c,0x6c1310ded5c10d42d11d11d9b11d0e10,0xd4ed11d236c10d136c9b11d0e10d8f2,0xd210d316c42d3e11d10db26c10d42d1,0x3dc26cb3d826c9ee988336c42d111d31,0x2bf26cfae96e92e9af5cfd5ca2d1ee9b,0x69d26c69836cbb10d692ea996926981b,0x690b436c69069e1d690e5c90d0e6990d,0x6c90d3bd69a36c69936c6969a13c69aa,0x269495ce1d90d90d6990d69aae1daa92,0xc35a33c9293736ce1d3b036cb969090d,0x5a3c929338b36c3210d400a5a625a8e4,0xea96a9d36c6a93e26c400a35a635a5a2,0xc2d9d3cf2da9a95b1ac2db36cc2d3a60,0xe5ca0d00a35a75a3dbf26c6a3c2d2e5c,0xa0dd36cf9c36caa0501d39123c3b0393,0xe3cb036c89301d81d01dad3ca0da0d39,0x35a3338f36c5a10d435a10d5aa99e4c4,0x4e35a246c5aa9136c435a146c5a10d2e,0xf36cc2d8ea95a39fb236c435aa95a10d,0x3a9475cb25cf2da9a9f2da9a9346cc2d,0x9646c393a97395a38fbeb326c6aa96a9,0x81d39c25ca0d0e39a0da0d3901d746ca,0x9946c3939b33c39846c39eb436c1b039,0xa0da0d39246c81d046c01da0d39a46c3,0xb426ca0d1b0a0d339be4c81da0da0d39,0xe1bc2d1ab46c1a3a66f96f9546c81df,0x9cb636c0901a4e5c1ad25c7b1af9f91a,0x4cbd3cf9f914d6ef9d46c1ac46c1a2ef,0xc92952905b5b736c526c8af90f96f971,0x91e03b646c2626c03b820a8635a03b00,0xf9db836c063b00a35a4b2de4c0c92952,0xc0a726c000af90ae46c00550003b1e06,0x36c030af96baadd3c00551e03b01b946,0xaf46c6baaee4c0554e0d46c0a01d9,0x2a0951dca63a20db4dd9ca0af9eba36c,0x9214056cca20de16cca19ca59be2c20d,0x89b9f9fb98909b98950156c790ce2c07,0xba0964a79579056c89b9f16c8919fe4c,0x9c90991d7909256cba0a5794a7927909,0xd919190979599b409090d991d0929092,0x1575ca97256c314490e09356c91d026c,0x26cf25c19a50c575c1de2c71f1356c6a,0xd2a0980d09663b3a59095b098456c11,0x79197909456c20d226c09192a0959092,0x3b01909b909798979079557905911979,0xf2d0e2aca2a71d2a71d3b71d09556cb9,0x1675c2a3f2c4bd2a42d2a2a456ca9f2d,0x7d39556ca0d756c111d139656c326c59,0xdbb2e89956c89856c8939775c894f2cd,0xcb910f4c898cde7d8906d898930d39a0,0xf2c5bd1abb1aa56c59a2d591a656c426,0xe1b0950dc56c72db56cbb1a975c72d6,0x4c72d5ed72ddb72d72d056cf97b9b72d,0x79f56c22002d8d56c0656c526cb95981,0x66c20b9069b9b98f2c90d0f56c069aa0,0xc50c8919b92f4c59160d7f2cbcd9920,0xf6d090690166c19194b91b756c19626c,0x90d6990d090d02f4c191f4c2ccd58f19,0xa09aa156c566c697908366c90d266caa,0x69b9695001b856c290d3f4caa914caaa,0x1f6990d666c90d069b9c50c89566cb90,0xb901b956cb9726c0b95f4c50d89766ca,0x94f4c90ddcd68f79966c090690866c69,0x9af5ddb2e0d2e0d992e0ddb2e0d5f4cb,0xb5b2616c99d2df5df5d599a7e5c99d2d,0xa992baba2ba2ba88b66c99f5d59a66c8,0x99e50c69e50c99e66c698e5c4ae50c2b,0x76c99176c69076ce50cf66c3b5b2616c,0xcf50c1e1f66c11d11da66c11d11d5e12,0x59a2da2d88376cf50c3111d11d191716,0x5920d076ca2da2d2aa2d59f5d59f5d0e,0xb376c2a3a59a2da2d19592aae5c5920d,0x90d90dc66c876c5916ad19b999226981,0xb476c090d6ad03f89be5cb9b9176c69,0x90d90d8990d976c6ad896adb9b90e90d,0x576c890b990d90d19b98903f1eb9d66c,0x20d2ade5ce9a2db4db4d59b4d776c03f,0x5c2169a76c2a826c20d2a19bf2c20d59,0xaf1eb98950d6990db76c8969cf2c69ee,0xbad76ce94ac76c2a76c89926cb989192,0xba99888f76c79e76c160c4abaef1c692,0xce9e962d99eaea99ea99ea2ba2e92ba2,0x8486c69e9e9386c4aea99292e9869fe5,0xb91d190e91d1933def1c33dd76c1c76c,0x91991d33d59160d33def2cea686c9926,0x1119269e76c8886c33d786ca26c09fa1,0xff2c6af111786c71d386c61d086c11d1,0x2d5933d5933d8a86cb26c1756c19a50c,0xc192a003c20d5920d2ade5ce9e9186ca,0x19b9103c6969269190ba86cc26c09a56,0xd89ee5c486c69286c90d591d86cfb69,0xd191118b86cd26c793b19102cb9986c5,0x1d1e26c469e86c160d1160db03c99271,0x694fb59bb11bb199269691911f86cfa7,0xc2aab4b592a2a71d71d592a6969096c1,0x6cf26c6a12a2f5cc03c2ab90c0e2a096,0xf5c8b893f5cd03c8b1b160d11d60d119,0xfab93d0e89f86c898b89b989898296c1,0x60d6b61d61d2e1196c036c1b189a8fc1,0xd11160d111496c42d60d11d4160d020c,0xc60d71d136c4160d596cf03c60d11d71,0x6c4160d71d60d11d013cb5f2e160d696,0x42d0e2a2e71d2a71d71d2a60d8796c23,0x13c42db90c2aa86c2a376cb90c796c2a,0x75c60d18996c336c42d6a2afa0b171d1,0xc476c896c89c96c6b61d11d11db96c18,0x6c3969b16ca8f8213cf1f93dd1f89b86,0x891a6ca8f8f96c93d898d96c89996c43,0x8d93d89a8f89576c93d696c89496c0e,0xda96ca8f536c93dbb89b91b12a6cecd,0xe50d2a4a6ce9a2da2d3a6c59a75c595,0x9695b4f5c8513ce1d55d72dc86c676c,0xce1d6a6c55d72d5a6c50d50d996c636c,0xe1d55d72da76ce1d776c55d4e50d87a6,0xc69697b196c736ce1d8a50db950dfaab,0x9d86cca6c0b020c69269ba6c696989a6,0x6c59992fb696bb96c0696949d695f5c6,0x94a6c60d69416969595c69696ad169da,0xc90d6969ca6cea6c69813c90d0b020c6,0x6c28af50d6919fa6c50d876c50d69913,0xc96c836c05950d6950d160d713c9920b,0x92b6c691b6c890e6990d696950dfa50d,0xd90d695be96c6900e69b9b98b8969b96,0x695b6c69aa6983b6c90d90d6990d6990,0xd26990d69695c49daa49daab76c6b6c,0x6ad69696ad90d69696a6c49dbb296c09,0xb6c0e69b969e1d0a6c69690996950d69,0x97a6c396c6906969795c696ad8969697,0x18950d9af6990d8990db91e89695b6c8,0x98b6c50d976c50d69cb8a6c8989936c0,0xc050d89ab6c6990d9b6c90daaf50d69b,0x950d59169992269fb6950d50d1a6ca36,0x4d50d2a6c6906950d691bba6c2e69b9b,0xab36c4ca09590ecab13c63a2ad92a2a6,0xf5089790cb6c079c13c403bb6cca20d2,0xb6c89b989c36c4da09b9897f4c8989d5,0xc75cdb6c194d13c797297929c90998fb,0xc40437979094e86c0a0949d9794794d9,0xab9da5030d6ed790daeb6c079cf5ce13,0x29c90918a30ddaf86cd36c4da0989dad,0x1e094913d94794949d94911911092909,0x409092a2a092a22d094b8b663b3a095b,0x907989795579040e79479092a2ac2d09,0x812dd94ddca1a0989eb3b04890989097,0x2d092aca1aca096c1a4ca090eca8b66b,0x30d88fb6cbb1a5b6f5cf13c1a092acaf,0x14ced3c81de5d39dbb6ccbf91a0e2b09,0x5c07935a793333c2c6c196ce36c896aa,0xf449da023ca0d0349899b4379449397f,0x3979084c6ca0da0d393c6ca0d09b43ea,0x3a0d01d69d01d0e3ceb6c09cb6caa01d,0xda7989daa0d798989039da50fb6c296c,0x6c1b040e39da3979397c6c396c6c0e39,0xe5f39bb89bb89039898901d8900c6c39,0xd0bf79891c6c898901d0498930d8989,0x90e39891e39da333c0799b4344989daa,0xa9331335e4981d496c3939543930d398,0xe498c6c8a9a911332949a9a91e1a933,0x31939ac6c5ad141323ca99c6c335ad14,0xe0c141a939333939142e4988bc6c5ad1,0x23c5ad1dc6c49493939ec6c1319396a6,0x92a2a5ad2a6a2a0d6c45ad1349fc6c44,0x1d6c2aeb592a4523c0e2acaec6c2aa9a,0x8901d83d6c39623c89398939342d6c49,0xb9894f5f890d6c8989cc6c898c6c3989,0x2a823ca90e2aca6a2a2a64d1d6c8901d,0x6d6c3989923c4135d6cca2af36c2b4ca,0x8989046c894da899f4c1bf391e89da39,0x18a23c7a97d6c7388d9ed3e4fc6c5d6c,0x89d6c88d596c146c488d496ae75c8d6c,0x90d6cda398bd6c39ad6cc23cda439349,0xd696c246cda4da8939a0d30d6bd30d8,0x332949a9a91e1a1d33a9331335e49da3,0xa9fd6c3388d1ed6c40e49dd6c8a9a911,0x1ed6c4980e6c88d13496a488d111d23c,0xaa9a92a2a88d6a2a4392e6c134913939,0x43e6c2ac2d092a42ae23c2a2e6cca0e2,0x89dd6c390e8901d4394daf23c393939b,0xa0e4dd3e6c89ab7989406f89891e6c0e,0x6c346c2b4ca2aa9f2d133caed2e6cca6,0x43930d39891e39da490e395bca4e6c79,0xa09896b508939a0d790394e6c896c1b0,0x6a30d30d89a0d489da898930d39da89d,0x83e6c0e30d6e6c2aa9f2df2d5e6cca2a,0x6c446c0939385ce25c8433c81de5dbed,0xe30d8ae6c81d9e6ce5d87e6c30d30d99,0xa0d0b6a30dd5d81de5d2b1d6c81de5d4,0x33c89a0d395a39a96cfb546c81d8a30d,0xc390f6c395a3fe6c39398de6c39ce6c8,0x9b5e6cb96c0393969d39035c3901d1f6,0xc3bf732f6c323f894498939933ca0d39,0x6e6c1fb646c0660c189ff4c6a3989633,0x3933f44930d39a33ca0d39391f6c135c,0x3930dff4c1ef4c733c733f6c3322c30d,0xf6c39890e390b6a30dc96c746c06a30d,0x89397e6c891b0490e39bd6c893989394,0x2cb8fda30dda8939a0da0dda4d6c5f6c,0xf6ca0d39a0d398e6cd96c846cda79452,0xaf6c399f6c395f6c3987f6ca0da0d396,0xa0d339a0d39005c69dcd6c01d6d6c01d,0xd39890e398939399e6c69df96c856c0,0x3939bf6c0e39893981d0a6c391b07393,0x9ae6c891b0139105c39398939398cf6c,0x39a0def6ca0d59dda89660c89399f6c8,0x9dbbe6c556ceb946c0f25c305c30d16f,0xc39a0dff6ca0d4bf30d3953fda8930d3,0x3944930d30d1a6ca46c030d305c89205,0x3930d3989fe6c3e39890b6af25c1733,0xabb1a3a09f909f9007c090930d2a6c1b,0x8f095b09095e6c3a6c01a1abb1a1ebb1,0x9dbb46c0ef5c590909ca0e0963a3b3ac,0x12dca1a22dca107c8b63ad9ca096e6c0,0x3a3b3a2a5b09bb1aca4a6c1a4cacabb8,0x7b1a09092a2ac2d491e092a09592a096,0x3dbb1abb1a092b7b1a207c7b1a14d2b,0x6cb56c03b3a2b7b1ad14c3e3c0903d09,0x307c1af9f91a1a8abb1a1a9e6cfb6c6a,0xe09ae6c72d1a059812d5d0c9b72dbb1a,0x46c00909407c2b14dbb1a63f1e0972d0,0xa607cbb1a507c1af91abb1abe6c09ebc,0xe09607c0e090c6c7a6c1a0ca812d07d1,0xa6cd46c0090972d5e3c2b14dbb1a73f0,0xa7e3c707cab3045d22045d220091c6c8,0x6c807cd56c009f08f5c000aad05c000a,0xc093b3a3a0e1f0903a3a030092007cce,0x6c0000900003d009009a95c090098c05,0x3ce1f03a03000a07c820907c09de6c9a,0xd0009f5c08d07c00235c08b07ce14c8e,0x2d4b5e08f07cee6c2c6caa6ce56c0003,0x333cba6c02d4b3e0f909000f909f14c0,0x79ab35a07900a07c09045d00f909fe6c,0xc00e1f090707c0090f6c2f56c0798279,0x5a03a091f6cca6c03a7907935a792e05,0x7979ab35a07900945d79079d33c79794,0x4040529c957905a0092f6c2066c07982,0x9c955050107c41166c044919015cd919,0xdd07d4da6c049d90d944015c19f05c02,0xa6c04095bda004c79555005490490004,0x1f090117c79079043c797945a09da79e,0x3a093f6c0b6c03a7907935a792115c0e,0x79d0079d008b5ab22c79215c82a22c50,0x417caa315caa124cae3caa317c0217c0,0x617caa266caa4b0c95c09f615c517caa,0x900fcd0900090090207c09f6f6c3c6c,0x9615c717c92d415c03d03d09224cbe3c,0xcfb3b6c366c4b0817c92dd95c03d03d0,0xe3cfcd0b17c0a17c0917c92d03d097f6,0x27c8f6cfb4b6c466c4b0888c17c324cc,0x66c00790979227c07900a17c09079d80,0x79aaee3c0079b17c090217c099f6c795,0x15c00fcd090317c097901d5b6c307909,0x1e058e07909af6c6b6c0079327c79aa7,0xb90f9f9bf6c89b9b900290f9f91e6b5,0x307c8989b901989090e6b500500]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := decSt W_tab 350 [0x2a18c38b9e5bc,0x1ecac081a1c,0x55626c3a885,0x4d19f1d2968,0x69697898a7da4,0x4d15fce8824,0x4d2a138c9f4,0x259e52b2c359c,0x5562694f1f4,0x5562696c550,0x691aab1224e6,0x8fb275e2ff0a84,0x8fb276c572761c,0x4d242aaa09c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelNA s14_T 7 s14_d_7_5 := levelStepA_fast (nl := 1606) (nx := s14_x_6) (decHints s14_P 218 [0x901989da895d0c8a0e6b5500550052e0,0x89527c1e6b51e058e0427c5d0ccf6cb,0x9b989097979898627cdf6c89b9b90019,0x9d07900009791b1eb0a09b9797989797,0xc797909ef6c79666c00790979827c097,0xb9f22c89d508979b9da790227c79827,0x407cda766cdae46c4e95c424c927c09,0x6ca27c866c04915c09b9dada5005891e,0x48adada915cb9815c0055051e0507c6c,0x607c4898904950589b27c07deb7b6c0,0x9798989049790979898909890079,0x6c9b6c0079d27c79aac15cfcd090c27c,0x27c79d27c7bf79d15c0aa232c57909ff,0xcf46c407d009e27cb907d5019f797903,0x7ddadaab6]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := ((s14_d_7_0 ++ (s14_d_7_1 ++ s14_d_7_2)) ++ (s14_d_7_3 ++ (s14_d_7_4 ++ s14_d_7_5)))
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := (LevelNA_append (LevelNA_append s14_l_7_0 (LevelNA_append s14_l_7_1 s14_l_7_2)) (LevelNA_append s14_l_7_3 (LevelNA_append s14_l_7_4 s14_l_7_5)))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 1214 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := decSt W_tab 350 [0x1a24949268d561,0x131f0203cffd,0x131f023a04f1,0x1a2463c970da99,0x131f0152411e,0x1a2463ce6f6765,0x131f2789a7e5,0x4d1881c8664,0x131f24fd5fb2,0x133aefa378b2,0x47b509e66d02,0x131f0152d4c0,0xe4154e000,0x131f0152fc66,0x7dd22616c0,0x135de00f8152,0x131f014e95d6,0x9db0b3c3a6c2,0x7c409c5f65a2,0xdfc58bce8,0xdfc58a751,0x131f01523d03,0xdfc74b0c3,0xe019121b6,0x131f01523d02,0x3863d8582,0x1a2590223bbcd9,0x1320f38b36ad,0x131fdcfd2fb2,0x131fdcfb512d,0x5fddbceb4bc,0x1a6275fb3b0f8b,0x1a62761f03f595,0x1a6275fb3b305b,0x131f01cd9b09,0x1a6275fb552bb9,0x13fb19f59245,0x1a6275fb3b049e,0x134c67d96b42,0x1a6275fb3b049d,0x134c67d78cbd,0x42e3b4e8239c,0x134c67d9672d,0x134c67f393b8,0x134c67d967b5,0x134c67d96745,0x47b52b1b7990,0x134c67d9d73e,0x134c67d97a46,0x9db0d4f8b350,0x134d08d59100,0x84cf087ee0,0x134c67d96728,0xe1d8dc976,0x134c67d96727,0xe1d8dc817,0xdfc58a72d,0x134c67d96726,0x30ecc4afa6,0x47e9f142984e8b,0x47e9f166613495,0x47e9f142986f5b,0x47e9f142b26ab9,0x131f01c263f1,0x47e9f14298439e,0x34998ed1a3c2,0x47e9f14298439d,0x34998ecfc53d,0x348f189899fc,0x34998ed19fad,0x34998eebcc38,0x3499a33fa7b8,0x34998ed19fc5,0x47cd86a5b150,0x34998ed1a04b,0x3499bccddc68,0x34998ed1b2c6,0x9dc93082eb10,0x34998ed2078a,0x7c59191ea9f0,0x34998ed19fa8,0x2679180136,0x34998ed19fa7,0x267917ffd7,0x26791bbce2,0x34998ed19fa6,0x2671711376,0xdfc58a734,0xdfc5967c8,0x136f58456fc5,0xe371fb9cd,0x9422f6393525,0x6c524924b5,0x131f24fd58df,0x133aefa371df,0x135de00d9bfb,0x131f226d41e3,0xa9e055ca4f1a4b,0x131f013463d2,0x131efebab011,0x1325fb9d1834,0x1a2463a5a06f90,0x4d15f4d8e90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelNA s14_T 8 s14_d_8_0 := levelStepA_fast (nl := 1214) (nx := s14_x_7) (decHints s14_P 4371 [0x92420e19f0d2f0d2293295b2c9321919,0x332192306d36f0d2f0d22949295b2c94,0xd962266244c94194be29c91e2975d31d,0xe2916d5661e422292966444666044466,0x51e6d9649241e266225b2192ae29c91,0xd5729529c98c9135066826d1e2292966,0xd6055099b44529529442785d1b55598,0x3e19c91e19c9c9191b570d775c4d5037,0x1d3dea222ea2221222ea222ea2221222,0x9336d69e9d3de3d11e2c9ebe9d3d1c4d,0x3a1d1e3037629294492491ab29293c9c,0xa97133737726d76a4949344731737313,0x1d3a97a1d313373734749313a931395d,0xd3c930ea9774da9a976aa9391a91a97a,0xd0050505500505050a8d80ea97e3d1a1,0x8a55516d5f9b975d6b5552d05552d052,0x225edbf9f9895d5536d6b504b0f9f955,0x7d11361313104df0d2d4df0d22935b23,0xe198846d31d131337d21919e4d31d532,0x66156d11b8d5912e62962960b4e647d5,0xd1e19888ad8b6657d166191b5866d8b6,0x5505154d2902905b20822552520e1947,0xd54d6dd152191b5065054d5505dd5d8d,0x666e2952221e622662225b219250508d,0xd4de0d38f56628f129291e2665901c76,0x68862fe0d0e29666552f2929665e0d66,0x665e291e653e266225b219267d529296,0xd660ba6604dba5566877d29291e26655,0x11292997d0668876dba0e29660e290f8,0x1153aad1661313e6296e611131911663,0x275156d11b0d18add191825d13661366,0x819d67f8d5552f570d5901c72996d295,0xa2f70d29d148f7121c5cdd1570d51517,0x129325001e535531b51b55051131b2f5,0xd91d5350ddd5a0c13551153650551513,0x66650bad50566296298e6501b50566e4,0xa2123e19c9191b5050668cad66edd91d,0xc2f2c919eddd3d1cdd1d3d76dea262fe,0xd21ed292961e29c9292988eadd3ddad1,0xe2f56684bc2f2c929665121c66526637,0x91328f3e131151133ed1632912311193,0xed711cada91329d113a9186d71b72f7a,0x9a96dd157d14ed12bd1a9111881bda92,0xbda90bda9dad1c91fdda987da91b82fa,0x20d0b60ba2f2e68dd20d46d20d6e6883,0x55029558f2005ed519081b3b1bd66ead,0x997d0505e506b59adb9b5db9141c5601,0xe7df93bf2f550ed6b50f9550b2f525df,0x955bc8db9f4db988f578f55341c568f5,0x55bdf93b2be2f5fadb9c9509df967d5f,0x3495495a9b470d6491414554429429c9,0x50566551b54918e29c93e29570d9b441,0x598f4913f129292e6d964949566c99b4,0xea992ea9921222121192112121250665,0x9e9cb1e162d25b2e9cb1113f111fa2e1,0xa93313349b449c9499b49b44c9496ed6,0x9a9494998f0e496a491e14949149a933,0x5500505005039d8a9a949491133c94a,0xb0558a51ef9556b5898955052d005505,0x222292295b2c9f9f95539d896ed89504,0x32582229292192197edc1d2d99922299,0xed99c1d7222998edc1d79b4c1d219c1d,0xb4f0d1932f0d33229329c93c933f0d39,0x3f0daed51d36bd2929493aab33d9d939,0x52225222292295b2c9d5df0d51d33bed,0x222055523f822ab292921921943dd932,0x3f41947e29d929d929c91e295543df7d,0x8f2929664466604440b6d96523f66443,0x55fb35729529c98c9598d43f5661e48b,0xc8f555039b42929543a4f1dd951753f2,0xed1e29d929d929c96e2955f1d77ced50,0xd960c8f5493a43a6650553a193a661b8,0x292c95b2503a3a6688863f29296660b6,0x2ea2262d222d8f2929193a3a22d92729,0xa1b8f692ea99219219fa2bed29922299,0xfa2161cea262d2e8f99faf51c29963ff,0xa9962d2fa22ea9962d2289d19279d992,0x5b2ea997bd80efa69ced19959d8fafae,0x229293c9c93ded69ea99fafa8f8f62d2,0x77333a933a1d33730329294493497d97,0x3eed76af8f3773f6a374939b47437713,0x1d3a1d33a97a1d373474937373a93a1d,0x3a9745da90e6a39f7da971a96a6aa97a,0x5050505083f8a976a6a4bf51ca1d3c9,0x8a8a2b9ed52d005552d05552d0550055,0x58a8a884be8f504b05543f58a8a556b5,0xee0d22929e0d993a219fabe0d59d925,0x1d7e0d2e0d992c1ddb2a3fe0de0d93f5,0xd2d3f99c3fc1dc1d599ab3f7997c1dc,0xda3fe0de0d88071c99c1d598bd7e0d2e,0x1d32fd31fd351d0fde0dd4d8e0d51d51,0xd0e51d5389bd2933ae3f51d3d90b51d5,0xff0d51d51d4fd3bbd3a9de0dabdf0d08,0x9666e0d253a3a20b6d9614f3a3a288f3,0xd9ae0d23a20e296665cbd292966520e2,0xa243d59d9224fe0de0d27fd52929666f,0xd43d595e0d5e0d52db2e0d22929e0d53,0x59dbd9ae0d2e0d2b6d55543d5950958f,0xd5e0d1e50e80d0fde0d9fd5981c543d,0x5d95080d580d550bfd5afd55055580d8,0x580d80d8834fe0d2902903a5005550d9,0xb6d9658fd0e29661fd739f0e3a50505,0x4f73a3a844f0e29666570e2966650e3a,0xbdf1d097bb3f7864fe0d7efd52929665,0x7f1d72929c6d53a7f1d09d9750952f5c,0x974f720f78800f5ffd55f1d09518d55,0xd53e0d5501e522d22d39a28d549f5f1d,0x933a500553d95d95055518d53522d322,0xe3a66abc3f53505522d22d30f3d9d9a2,0x6d96d965ffd5292950e3a665550e2950,0xabd3f5529293a3a6688840f0e291e60b,0x6688860f6662929000f660e290b6d66,0xf3ae0d99fa2d959e0d2a4fe0d292938d,0xd2fa59fa2a9de0de0d25269fe0d29259,0xd9944ffa5934fe0de0d262feae0d99e0,0x80f99fa5948d9a60f9940ffafa599afb,0xeadfdfafae0db0fea84b1cfafae0d888,0x1c8fafa879fc9fa0cdea50f0efa3b10f,0xd757e0f3297ab36a7d93d0f7e0d3889b,0x354f76a36a7cfd9a72f79a6a6abbd38b,0x76a6a79f9a70f75a1c0e6a30f374f7a9,0x2fa96fd6a6a899fa93c1c6a6a8888d4f,0x96a6a7b48dc96a1cda984f0e6a5bdbd8,0xb071c11f2929c91e29e4f2929886c1ca,0x666b3b7b80fc929666549f665981c66c,0x1f3a0021f8a55d9005f550f4f550b9f5,0x28d5558a09509fd1e58a09cbfed2953,0x5558a096b3b7b4b38d05055508a58a55,0x57fd8a8acb99d53d1c541f8a5f9d515f,0x9b9f58a8a6b3b7ba0fc955efd8a8a67d,0x90822c9f40d262299299222292295b2c,0x299599b4994740d21940d32292921921,0x2f0d329329c93c933f0d39925f40d722,0xd51d29294935f0a330a369b4f0d19323,0x25222292295b2c9f0d45f31d334cd3f0,0xb2d0ad22203b04b21982b2d632225,0xb40370d601751f2035050295294b0c95,0xd9f4194be29c91e290070d7755f000a9,0x8e9f29296604466c944466d960866444,0x1ad99224b262729292c95b26cd0661e4,0x92e924cd222992992ea2262d22292919,0xd29968de958d299591e9fea992192fb6,0xea9962d2192f9f9922ad2e927cdea262,0xcb1995cdea6955fe9e962d22ea9962d2,0x9961f69e9e9865f62d25b2ea99faeae9,0x3373292944934903767229293c9c93ea,0xf376a4939b474373771373373a933a1d,0x97a1d347493737373a93a1d3771fa965,0x6a1ea971a9390ada9a9a1d33a97a1d3a,0xc94b00a9775f8a9a94b58da1d3c93a97,0x900b90f9f91b25f5000500050004b7e0,0xf9f9884b68d004b0008a0006cd0f9f,0xba2929ba99ba29cd00eba2881fbaba62,0x74accd7bcd2b7ba992ba2acdba291fba,0x40ddcd7ba2ba2d3f9940da1f40d991af,0xdba4afba3af31d91fbaba85f99885f1c,0x2c038895f3631d3cf1c35af331d04df0,0xf3b5f3c1fbaabdf0d31da5f31d293800,0x8afba6668bacdba902cf0d88d1f31d7a,0x291e6088212c6e68baf95f8889af2e68,0x962c12cbaba266888812c6688fafba29,0x7903b0794a09ba820ba0ba2ba2d12c0,0x122c02bf0f12c0906f4aba2ba2b6d03b,0xc0322c3e03bf34d2e0ba088afba4afba,0x88522cba2902904b00062e034d000422,0x66ba24b0ba21e6922cbaba23e05bf34d,0x22c4aba2ba20e2966292908660e29082,0xa95f3ba4a9af663bcd4a2929b22c066a,0x4a29666038e22c4e6d22c3e1f3e63bf4,0xccd78532cba796688232c3666bf3032c,0x32c0e1f78bf09679f8d03b079baf098b,0x56f0946f79bf79826f00f03b0790708,0xc0d22c3b9d03ba4e0caf4a34abbf0abf,0x66f3f1f4a2934b00362e0b9d03000832,0xe2908668b1af78342cba7031e076fb9d,0x8642c0e29660e29007664b0542c71e60,0x660066dba1f2929a42c066942c7842c7,0xbf2962960b5e600b42c066006600ba06,0xebfbaba26e9ba2052cba00660066888c,0xa2fafbae92c1fbaba22928252cba9982,0x642c4a26f4ae976deaba99ba2522cbab,0x81cf9988b6fe9a6f4a60f99e9cbfe999,0xa5b4b8b032ce9ea8b52cbaa52cbae9ba,0x2cea880dde982cfc9ba0cdeae986fe9e,0xd7297662c307e6f3462c7634cf7ba326,0x6f76bf3a9786d74a16f4ae5fa9b5f3dc,0xfa92cf4a70f7a9dbfa9a93942c766f34,0x91b7b5b0bfa9a98881dda9887cf7885c,0x8f6fa98ba6fc9bcf1cda9a996fa987da,0x6663b56f6667bf12cfb5f1c6e6ccfa98,0x60972c00027f0006682b9b6b8bb6f0b,0x7bf092e02bf0f5f09fbb1fc94b00a72c,0x72c00007f099b6b8b02f2e0f92e0abf0,0x97d0eb1bff9fb2afc952d0dcf0c72c0b,0x7ff99b6b8b0cf4b038d0f90a42cfcdf9,0xc66fb85fc9292961e29f72c292937f01,0x937f0669b6b8b1cfc929660bbf660122,0x6ecf4292919196654665e293e19c9292,0x940d5b219fc1d7edc1d22140e19fcf56,0x914411441919d96e1981f40d229282c2,0xc419191df2080df59382cc1dc1d5914d,0xdc9f284df2140e1988882c59c1d59782,0x88885df41919f82c28d82c14143e198c,0xdf1eab2902905b29cd00822582040e19,0x82d04908df04400044692c145e197,0x2540e191e0992c82d892c419198200d9,0xd92c49df141919b92c1e1957f8293f5,0xe191a2c00a2c82df92c4191967f2082d,0xc3e9b449b443e1991f32a3f320e9b440,0x20e198887faa0c499b4419193277faa0,0xf2e19d919acd40d26a2c40d2c1dc1d21,0x591ddfd0dcdf491597a2cc1d11594b7d,0xc59c1d59ca2c11919fdf2edf59c1dc1d,0x1d94bcd40d3493c1dc1d311311488da2,0x1d59114914917a2cc1d1114b692c1141,0x4482b2c149c1d5911141b2c3490b2c1c,0x403e48df1e4ccd75ab3f75a444b0d714,0xb2c83d5b2c44b0d1ddfb0d14b2c4b0d4,0x1d691d63a8897f83d44b0d1447b2c5a6,0x91d09382c7b91dd9d3fbb2c992a1f7b9,0xb2c7b91d19c1d77f91d0091d19091900,0x2cc1db7f91d91ddb2cc1d599b4cb2c46,0x2267f81e27b1df2269e25b25b22928fb,0x192db2c40d37b2c5a1b2c35a22fdf223,0x113ecf4a91e41ae488c7f40d1c2c31e2,0x2c115b892c1e47b782c1e4dcd738bd73,0xd885c2c44d11441c2c3194b7f44d11ca,0xdc1d59c1d59d9c1dd959c1d5959c1dc1,0xc0c20d20d8b620d620d3a5959c1d59c1,0xd20d5b992c0e20d595f1c40d8c0c40d8,0x20d59c7f40d19592a97fca20d5987f20,0xbc2cb979191909922881b5c2cca20d59,0xf24dfed6b56b50dc2c59149cc2c43b19,0x8badfb900b9b979b98b2dfb9098b1f25,0xc2cb9b92bfb2ce2d89842fda2b2cb9b9,0xdab9b91d2cb90d2cb90b98ec2c24d0b6,0x924d0eb9fcf6b5b90b93d2ce2d2d2c89,0xb9bdfb9b98b3dfb9b98ab999d9ed24d8,0xc891eb94c2c24d19b93b2c89dafa2cb9,0x9c2ce2d7c2]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := decSt W_tab 350 [0x1a4a93c52a1035,0x620983acb41595,0x1a249492651859,0x13df266bf1c5,0x1a2494ee4cbc85,0x131f5d362425,0x4ed23b7aff605,0xa9e055ee180055,0x131f24fd49dc,0x131f24fd4df2,0x131f24fb6f6d,0x131f01345919,0x1356e84799e0,0x1a2494924af13c,0x5024bf8103c,0x137d66784818,0x62099f775a2e95,0x47b51e545f3b,0x135df4812f35,0x1a4a93a1a822b9,0x131f017b5c59,0x1b2b3276039555,0x1a4a93a17b4659,0xd797b1b3cf2315,0x1a4affebfbd6a5,0x138b4bcf1045,0x15a358d136d8815,0xfd3a1b2b2665,0x133aefa362dc,0x133aefa366f2,0x1a4a93a1611f3d,0x133aefa1886d,0x1a4a93a1611f4d,0x131f013458ed,0x1a4a93a1611f3c,0x2b015b0e3e3c,0xdfc5972b8,0x131fd7e0baa5,0x14606cc87815,0x47b509e686ff,0x1a2463c9532233,0xa9e055ca4f3b1b,0x131f013484a2,0x131efee78c71,0x1325fbc9f494,0x1a2463a5cd4bf0,0x4d15f7a6af0,0xac2bc69744f0,0x6209c267c63735,0x62098389054bb9,0x9dd722a0cd95,0x620983890cc5c9,0x131f0155fa09,0x47b50a061de9,0xdfc786dc9,0x47b509e6572c,0x47b509e65b42,0x62098388eb249d,0x47b509e47cbd,0x47b50f00edb0,0x47aa93ad517c,0x131f0134591b,0x1a7a58552f1119,0x9db0e1bfcc4d,0x1a7abda2cd3945,0x13844eeca825,0x67e64d0630385,0x135de00f6b7c,0x135de00f6f92,0x135de00d910d,0x131f01345949,0x1a7a585514e9fc,0x5ac60ec208fc,0x1a250b5d6e0279,0x131f7be0dce6,0xdfcb26120,0x1a24a28c29e899,0x131f2f362bb5,0x1ac1ff62bcc139,0x139248b17865,0xd79795c57a4039,0x9da63da4b259,0x9db0b3dbdd99,0xa9e055ca693679,0x131f014e8000,0x1a2463c952f676,0x131f014e8416,0x131f01345908,0x131f226d36f5,0x13261f4f9f18,0x1a2463c952f674,0x4d183001574,0x9db0b3c390ec,0x9db0b3c39502,0x9db0b3c1b67d,0x9db0b8de2770,0x9da63d8a8b3c,0x131f0134596e,0xb5dff2fedd60,0xa9e055ca4ff50b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelNA s14_T 8 s14_d_8_1 := levelStepA_fast (nl := 1214) (nx := s14_x_7) (decHints s14_P 4346 [0x9415d2c2e193afd4d4d2cf0d251d6219,0xc51d17d2c49149d9d911d9d91496d2c5,0xcf0d24af0fd52198bd2c51d1119888d2,0x1180d498ed2c4119195d2c0e1904ddd2,0x199b9d2c51dea0c4904982e2c1080e2c,0xc4441195af2fd4938e2c4341885e2c11,0x49491338ae2c9b4413497949099b49e2,0x1e491e1494914995f332949c94951d33,0x4951d51d494911334949ce2c4951d51d,0x1119491ef1c9bd4938fe2c3218de2c49,0x3f2c492f2c49131e49091f2c51d49194,0xa33fd6bd3295f2c290ac93493bb06d38,0x80e2c17d2c13e2c6f2c19149b0d16af0,0x309797f2c09d9794949794909199b479,0xf2c79cf2c09bf2c79af2c499f2c18f2c,0x49001149492949c9490335334949533d,0x4900ef2cac0c494911334949d949001e,0x977f91dabdff2cf0d2a5f51d63ae4d49,0x9103c09003c00951dd90b51d9b49d2c1,0x93233228603c51d888203c51d51d4904,0x2c33362e34e2c2ad2c23223233235b22,0x988903c31d1e3803c2192203c31d338f,0x1f4cd2a9dbed21122121e1941e1941e1,0x803c21919303cfa0c119f2c111fa2e1c,0xb44919499b44199b44988c03cfa0c1e1,0xe496a491e1b5f33bbd33494934913349,0xb0c49491133194403c0b0c4949af2c0,0xc49d94919499b449492949c94988f03c,0x49491497af334fd33494913300e49213,0xc1b0c494911331949503c1b0c1e491e1,0xdbc0c46d31d20d51d51d0b7e51d88313,0xd87f20d20dd1f31dbc0c631d3abc0c31,0x3c31d1951def2c2a7b3f2c2a3b5e2c20,0x19f0d32881b313c2af03c2ac03c20d90,0xf50b5db13c51d4949790a13c09b4913c,0xe2c09893b6e2cb9adfb98ecd45f94d04,0x4d0b2b1b1b2b603c78d0089df2c795bd,0x23c78d123c890023c898e13cb98c13c9,0x9b95fdd5d94d589094d8994dfb75db92,0x19323cee2c898a78d8978dcd2cb9bdfb,0x713c78d513c89113c89e03cb9b03c94d,0x723c59623c668423c8b6664d2c6a2c59,0x688e23c8b66658c23c8b6668a23c6688,0x23c5280d47d1921d198233c66133c8b6,0x33c11533c11e195d2c196433c628af54,0xd908933c5980dd980dd980d80d591886,0xf7f88d33c80dc33c19b33c0080dd980d,0xdf7fb02c21df7f523c21df7f0e80d21d,0xd7a8888543c7a888143c80d80d043c21,0xdd980dd980d80d88a43c80d80dd93e80,0x3c7a253c7a8053c80d80d88d43c21d80,0xa2c1119af62d0c61623c62d0c6116135,0x8553c1191192e1453c41143c1e119117,0x8b62598b53c118953c1e1853c61753c1,0x3c5915959d9195919aaf723c5b75a8b6,0x98e53c591453c591d53c59191959d924,0xc94b8d71363c5959263c59598063c595,0xd2c44d94194e02c75ac1d75a44294294,0x9444c1d4440444191944d94533c15916,0x51d18663cc1d591e4563c1463c5ac1d5,0x53c5911343c11cdf11d5f628823c31d3,0x56dd63c1c63c51d11b63c188863c51de,0xd88f63c19baf52fa23c53f1d6e63c62,0xc4594373cf1d273cd9443c091ddfd0db,0x888873c079f1d773c19b4f53c4188473,0x43c7a1e162caf5b23c5322d18c73cf1d,0xb0e73c1d91d922d773c19b41e1191195,0x62595918183c22d11083c49491f73c1c,0xc59d959d9190e59212cc23c59b2d868b,0x8383c0e5919d959d9863c591598b8a43,0x3d0ab2d0a66db2d0a783c0e59683c598,0x98d2c59daf0a7929883c290ac97943d4,0x43d59c43c8933c79d943dd9591979595,0xa43d09791959d979e73c7949983c479,0x7adf83c79e83c7943d5988b83c59a83c,0x653c0e80dedf6093c62eaf5d23c5080d,0xd88eb8383c5980d80d59188193c7b8b,0x9d2c91d2902904b1e051e050088793c8,0xe080d0490a93c0400080d80d0080d80d,0xb6293e6e7f661e080d80d88b93c91d1,0x66d43cb33c2666ad2cfdf2e7f66c9e7f,0xd9608b3b583c6666b873c35b1b7b853c,0x19d919195a3c1e198881a3c6688e93c2,0xfe9262fe23ceae922fafa2120e19d91e,0xbb83c59fafa591973c11563c591159fa,0x6287a3cfa59fa596a3c1e93c2d9194b8,0x1ba3c14aa3c4491496ad9d919a3c1119,0xe43c111ca2c11e5f72ff23c736a13d0c,0x11bebc83c6a1b73c4919b4263c41116a,0xb3c14fa3c4916a11ea3c11a918ca3c6a,0x93d0c82f033ca9a933d0c0e6a57da910,0x15b7b5b683c0e6af43cc33c16a110bfa,0xb6e7f2598881b3c6a6a6a3c10a3ca9d9,0x133c59e91e596b3c19195915b3cd9d98,0x598b793c5959c63c597b053c0e59812c,0xcd9fa59296bc9c98b3c08f7b3c591b3c,0x8f8ade9cb0598ab3c1920d59495949b3,0xfa59bd2cda2c59912ce908ffafa59e90,0xfa593bc73ca53cfa59153cd33c5959fa,0x88cb3cfa594bca3cfa592a3ce9d959fa,0xcb02c3c8a1c3cd918fb3c19197a6e7f2,0xea2c8f5ff98b5233c508a9ad83c3c790,0x8a3bd73cde2c9b7b253c7ae33cb9098a,0x3dcb3c8aab2b3a3c007bf83c79783c1e,0x98cc3c08ac3c8a8a8886c3cb9f95c3c7,0xcb967d333c5f9073d0e8af973dc8df9b,0xcf9d98aee2c4b2b5bc53c2e8acd2cfa2,0xe19c929294b7b3c8a8a5b3b8a3cb94a3,0x566fc3c129291919665ec3c66c94e293,0xe19c12c3224f322949c90e490e190d3c,0xc3b0c49492d3c0e49d949491d3c1e499,0x3d2120e19884d3c3b0c1e491919323d3,0xd95e19d12cb2d2297d3c29b2d5b243d4,0x3d590943d5910949145911598d3c1919,0x9bd3c5943d59ad3c119199d3c25b094,0xe01098d3c1e19082082582820e19cd3c,0x9521ec3c1531e0ed3c09dd3c11919826,0x911d3c49142d3c791194197909fd3c7,0x63a7909179113b0109790110e3c79119,0xcb0090190009d93d3c09b6d08205565,0x3c2623be25b25b229200091e3c91d090,0xd2e3c10d1e219203b00a10db2d83e29d,0x11fc3c1a9134e141491114e3c03e3cb2,0xc1e1ad3c11106f0add70cdbdf7dd70c1,0x85e3cd6d1e12e3cd70c1911e3cd6ddd3,0x959095943d5959d95943d595943d43d8,0xcb2d09b2d6d0c20d20d8b620d620d3a5,0x592a09ed3c0e20d594d3c20d20d59f12,0x8e3c095e3c2a20d5920d593e3cb2d19,0xbf0001e5007901079191909e3c790822,0x96e3cb979007907900009795d3c792,0xc6b5500790790b97900b9be3c790ae3c,0x3c098a796d3cb9b9799fd50506b500d3,0x3c890eb9794e3c01908909b909b9b9cd,0xe3c21d0ba0ab433cbadd2cba8e3c097e,0x8fe3cba2e060021d3e0ee3c0de3c1e0c,0x80d116ce3c633bf5280d13e02f3c21d8,0x180dd980d4983f3c411180d1e119143c,0x8af3c180d119f3c4904987f3c1085f3c,0xc80d01443cb0d2e2c19f8d0030555825,0x1e051e0888df3c0009fc0c9b40400cf3,0x190080d2e04011100190543c1e12e05,0x3c1e0500558251e0104c0d0c1e100019,0x1900204c80d01643ced2cb0d2e2c19de,0x8d5000888304c0000dfb4e03f3c00d19,0xe2c4194322c00afd505444294294c94d,0x19191e4704c4d9401fb633c1fd2c4443,0x4c00d1e4904c1804c00fb01e44f3c444,0xdc04cb0dee3c5e0500500500b04c0a0,0xd1e0fb00fb1e0d04cfb0b0d0fb733cb,0xbfd50214c545dd52e0114c00d88e04cb,0xc04414c40b0dfb833cb0d314c4422c00,0x814c00d714c4614cb0d514c0000dd92,0x3c24e2c24b05b229082082820822914c,0xd030514c0804c1e09f3c21d822d43cb3,0xc6e191e0d14c21d88a14c21920060021,0xea6922522c69234f69212e14c1e19e14,0xa4d116b3b4b304c11df3c1a4d76dfe3c,0x4df14c1a14c21919b93c69faa4d69a4d,0x90111324c111b52224c69124c69024ca,0x3c1186d0f3c7316fcfd18d0c14044914,0x3c6a4b4919b4504c4111ff3c113d11e4,0x4c4913911724c11139188424c1b14cc9,0x93394bf3939c9d398d0c6dd391439882,0x913d13ddd3c11f43cc33c187d1f3ca93,0x24c13df14c1c14c39191d93c396a13d3,0xd0c8dd21d20dd9be80dc24c39b24c39a,0x20d62f3c621d3a9d0c5bf21d9d0c21d9,0x5b5b2b3b104c1a004ced3c20d20d5e2c,0xc1a4b2b024c20dd14c21d1980def2c1a,0xe051e0500192e011e0191e0e24c1ad24,0x4c0af3c1d0c253ce33cb96e2cb997d2,0x1d0c4b2b124cb900190008a000914c0b,0x90f24c4900409e3c00290c94b1e0d24c,0xf33cb97e2cb900051e05001900034c0d,0x4cb9001900f6d1e0bf3cf6d00b90353c,0x414e1f493f1d6464100e24cf6d4b2b22,0x3134c49f1d441349799b444f1dd94911,0x911149491114949d22c33494922d3313,0xd949d94949234c1e49d94922d22d4914,0x3f1d14949334cc0d494922d22d113349,0x9d949d9409491492e1e22c34936434c6,0x634c49534cf1d49130e49f1df1dd90e4,0x3329734c290ac93f1df1d3493aad70d3,0x3c18834c191753cf1d1490b2c1f22c0a,0x979234c494979d9f1dd99b479490985f,0xd09c34c49b34c1a34c3f1d0979f1d09d,0x9c9490335334949533e34c79d34c79f1,0x22d49491133003e49194900114949294,0xc6631b2c33660b6293e636649490022d,0xd9633a34c3663336669f3c10d3323853,0x210efa1e1199e18044c336633f34c10d,0x9111b34c1fafa111fa11032ce9cd0c11,0xd99b4499b4498244c11fafa11f34ce9d,0xf3349493496a33133444c449d9499b44,0x3d944949c34c496a6a1149491491116b,0x914919492949c9498544c49496a6a113,0x232c336a33494913300e9b44949d9494,0x491133d9496a6a1e496a49492e149149,0xd949b44c4c0da44c163388744c6a6a49,0x2c87bff93ad508a25d4949790c44c08a,0xcc0d89134c098aaf3c89de2cb9b53c2b,0xc8a1b0b044c0089e34c79634c8a8a334,0x90154c8a8a8988e44c89f9d44c3ad744,0xb2c895f902b0e8af93ad09dab89254c8,0x44cf9d91e8aee2c89b989c53c8a8a893,0x55a2e455a844c898a8a644c89344c891,0xd544454c50555a044470d6514354c455,0xc464579e63c0996d55a444554c444570,0xc51e48754c579542c55c6d55a53e4654,0x295fd3c660e298e2c4b54c5a54c09954,0xc5662929e54c48c54c66c92e29546629,0x532c64f96d064c53554c4354c4addf54,0x4c079473c09264c2e4164c479073c3e4,0xc29864cc965d14a7d85d188564c44836,0xb2c4b0d4632c51f65debd53f65d29964,0x141918df314c442e2c0e3c10bf63c114,0x1d192e2c2d3c6f2c673ca64cd9d1d114,0x8174cd1d88e64c4d64c1c64c65db64cd,0x3c4164c409c6d095309654c470d419d8,0xed0c0e09448474c07979094e4473c127,0x9674c2970dc909f1df1d0970d492f70d,0x4c1909373cf1d099e2c5b2c48bfbb092,0x98874c4d9f1d44f1d44cf3c09673c77,0xf1d09d74c488a74c4b5b09f1d0909f1d,0x4493832c03359b454345f74c09e74c09,0x4c4413490907b0c9b4874c4491019b41,0x449491144144494918d332e413349008,0x35045034949184c7b0c1e41133499b1e,0x74c09449b0d000773c1264c449300350,0x3a504900484c09384c4284c103490009,0x9b40009d9016b2cb64c0900f00305656,0x98dc9329598d350009684c09584c0009,0xd37b2c5a7b364c25a98d3098d3533c9,0x784c4303b03335a4b474c65a00a873c7,0x41598d31c84c0b84c70da84c3984c5a8,0x4c992cdd1c4d1079109b0d4914191194,0x73c11b0d117b464c11911926ffbd3b75,0x94ce6d8e84c14b784c11b74c59df3c19,0x4c2e6d1294c1c3db0d11191194c60d10,0x36f55fe6d10fcede6d1e6d3b854cea45,0x6d41584cc3d284c11160d5b574cfa60d,0xc9c94488594cc3d494c1394c60d884ce,0x7920f75a4448f75a9b1e4d93e4194294,0x440979384c2e4ef3c79a73c094449bf7,0xe4b0d444994c79894c09444b2b984c5a,0x64c44446f7374f73e54c4a944429d737,0xa84c344684c4add74c444ff3c1b73c1e,0xd0909f1d09f1df1d88a94c4ad44494c1,0xc670d3a09a2f70dfd0c0e09f1d5b09f1,0x97fca9b664c20d0956fbb0970dca6a54,0x95b1bb84c70d4091b8084c004c09ae2c,0x49490790098d30d94c09a94cca894c0,0x907942f274c79abf0005550057909b44,0x97900e94c009b94c79694c0079000097,0x2bb54c5500b2f5079049790049f94c7,0x9d73c09be2ca7fdaab764cb97928d505,0x994c796b1bc84c040134c09f74c098a7,0x83c10d33c93299e3d94c09c94cda,0x1a4c1e0c330a4c10d49333630004e323,0x4e121f1f6969d9d690e0c1119ae13300,0x4cab0c110a4c6949111fa169ab0c284c,0xe9b4449494a4c49b49b449113a4c692a,0xc49491492e1494934966f3330f331330,0x4c395a4cbb0c11339b449496a4939bb0,0x6f1a1a2a1addd6a0c2ad9ae22d49496a,0x84cef2c2a20d2a104c1a0eeb62a6b1a7,0xa4c1a5a4c2a2a4c2a1a4c1a4922d1b80,0x891e051e050043e0409a4c2e08a4c2a7,0x900490008a0334c89bd0c00b90283c0e,0x9492949c949007a4cbd0c6a4c893a4c8,0x3533494953344949aa4c49d91e491491,0x494911334949004902e4900011494903,0x2e600ba4c00066ff2cbb2c008a4c2e0c,0x56563a661e066888da4c2e600ca4c000,0xcb0091e009d9009d91b4c09ba4c08205,0x92b4c91d0900]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := decSt W_tab 350 [0xa9e055cad95d69,0x131f01bea6e9,0x7c409c5f4fcc,0xa9e055ca4f0f5e,0x7c409c5f53e2,0xa9e055ca4f0f5d,0x7c409c5d755d,0x7c3626264a1c,0x131f01345944,0x131f01346270,0xdfc58b4b4,0x131f0134626f,0xdfc56d62f,0xe01734722,0x131f0134626e,0x3861faaee,0x131f01345902,0x131f013458f9,0x131efeabc00b,0x1325fb8e282e,0x1a2463a5917f8a,0x4d15f3e9e8a,0xdfc58af75,0x131f0139f8a8,0x131f0139f89f,0x131f0139f883,0xdfc5c6c43,0xe0178dd36,0x131f0139f882,0x386254102,0x131f017f1961,0x13bc35ffe925,0x131f0134591c,0x1237111549565,0x1325fb8e26d0,0x1a2463a5917e2c,0x4d15f3e9d2c,0x131effe7a115,0x131efeabbee5,0x131f64def325,0x13bc35fe0ebd,0x131efeabbeec,0x123711152bafd,0x131f013458dd,0xdfeeaa360,0x131efeabbeac,0x38397072c,0x1325fb8e2ae6,0xa80797366,0x131f01345a51,0x1a2463e56f639c,0x131f01630fa5,0x131f01345914,0x1a24e86ce7d2bc,0x131f62529515,0x1a88acf164739c,0x13685b6307a5,0x3861fa2d1,0x4d16004bd18,0x4d15f3e9c45,0x4d19f1c829c,0x4d15f3e9c06,0x5562694f1bc,0x691aab11929c,0x131f013458dc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelNA s14_T 8 s14_d_8_2 := levelStepA_fast (nl := 1214) (nx := s14_x_7) (decHints s14_P 2863 [0x9d9009cb2c3b4c09ca4c1e056563a5,0x94bad5000095b4c094b4c00091e009d9,0x94446b4c4194b42c00f1d5044294294c,0xc0009044f1d44d9444f1d4d94009f1d0,0xb629604e6066ab4c0f1d091e4887b4,0x1e6307b4c0006608200066203cdb2c4b,0xfad991dfb4c603a91d1e066888bb4cd9,0xbffaedd91de991d190190c4c0991d009,0x91dfb6991dfafa303c91d60fda4c992c,0x2c4cfa4bbb4cfa5918b4cb93c6991d19,0x7c4c696c4cfafa91d5c4ce94c4c3e0c8,0xea4ceae926986f8690efae93e0cfb698,0x4ce9d91efa1693b4b4c69584cfafa0cd,0x9dc4c91d63acc4c69bc4c69fafa8bbcb,0xc73dbf6aa94e0ccad4044909490096ad,0xb4c439684c6a6ac93c1403cb7f70ffa4,0xca94e0c8ec4c6aabdb4c6a6a49399b45,0xfdda94e0c439493d4c392d4c6a6a80d4,0xe3c6a6a1cd0b4ca9a933996fa9390e6a,0x6a7b1beb4ca93b1e6ad93c3912b4c391,0x51e0500d91e0d95e05d4c394d4c396a,0xab4c08a0900b908a09603cfb2c38d2e,0x90290c94b1e08a094b1b7b2c4c00d900,0xc2c00051e0500d9008a00490406d4c01,0xb3c4c00d90008a0008a09008a09703c0,0x22262227d4c25b2292922008a094b1b7,0x9a14c222e93c222803c8e262d4e28d4c,0xd4ce99d4c10d192bb4cbb10d784c10de,0x62d262d262d2ed4c2e92dd4c2c2f288a,0x925b2cb4ce90a4c884cf34ce962d262d,0x4c3634e4c323c93293881e4ce98fd4c1,0x3a93b14c10df93ca9331c2cbe303335e,0x3886e4ca9fd4c10d43db4ca933a84c33,0x1da1d3a1da1d3a1dbe4c3ae4c39e4c33,0xa1d3c93eb4ca9c14c2e3c0a3ca9a1d3a,0x3cc7f3dd1e63dd8e688ce4ca95b9d4c,0xb3b5bad4cd960b61a4cb84cd14c3e3c9,0x2f4c06030001f4c8204b029290081b4,0x44cf9004e3c03a3cf9a03cd7f52dae,0x37f0fe4cf94b3b5bbd4c1e0f9000c84c,0x4c2c52d050552d055f4c04f4c03f4c00,0xb3b5bcd4c52d04b0144cf94a3cf9b03c,0x40e19044414d94194ab294c940f4cf94,0x1e419195a3c191940e19052c72a4f724,0x5b2886f4cb4d4419197d4c244fb4cb4d,0x4c09d97949147919e14cab29299f4c0a,0x109e14c4e19ebf4b269fd8f2120e19af,0x9bf4c119198d4c29e3c790933d791179,0xc1116a111a1d39e141491df4c79cf4c0,0xa6f58d11d48df51c11ddad1e3d2e1bf4,0xd9d4c11d1911c4c71df14c1116a3c111,0xfafa59fa5959fafad959fa5988ef4c71,0x20d596f4c20d6593dd3a20d20d59fa59,0xe9a2dead20de9e920d5920d59cf4c20d,0x24c20d20d59c03c20d20d59b6fe9a2d,0x9790b9081bef4c2aad4ce919592ae84c,0xc5918505cb9405c19fb699922305c191,0xb900b9df4c79b9b909b97f4c500b9705,0x7a3cb9d03cb9802f68d90d90f0edb969,0xbff4cbd4c2c4c50d89f84c124c691eb9,0x5c50d898a05c0eb98805c90db9b90b90,0x36d2eb98a0eb98f4c6b5b952d0b9b9c0,0xc0eb9e03c0eb9a0fe8f90d8990dfadb9,0x205c50d005c89cd4c90d19b98950d8a3,0xd1094c1f5d3e19e05c62d2d05c62d212,0x112288015cf5df05c1c91962d24c4cf5,0x2c7cd2b4f161c2128e1911194c111fa1,0x315cb4d11dd4c21919115c4cb4d1e195,0x8a15cfa33d11194c8815cea8615c2288,0xd11294c133da52c2ad2b0f89d2127e19,0xdd15c1ed4c21919505cc15c6c4c33d33,0x225c111125c111ea1211911188e15c33,0x1171d12cf65f11d79ff8f11d1111d9e1,0x88325c71dfd4c11d419c4c71d11494c1,0x15c171d1f05c11d825c1725c1625c111,0x1191ac4c71dd6f0af11dc4f561c11d1d,0xe9015ca2d6efa88925c71d0e4c11da1d,0xb594c0dde9a2de9a2d20de15c20d315c,0xb9224c6981b4b325c1e4ce9d9fa19fab,0x135cfabb18f25c69ea6962d2e25c6919,0xdb9698f15cb950db9415c69115c90d8,0x244c50d83cf61f6990d6989f6990d699,0x2e4c690b9bc4c6950d50d3a4c698694c,0x5c50d888435c90db95bc25c50d4b425c,0xd90d6ed90db950db9515cb9215c90d83,0x5c3e4c90d52d3b19935c344c50dc0fde,0x4cf73d0f7344294c94113d25c50d4b52,0xdc4c64d3e41444d941944119a3c111e4,0x6a73443ed7388a35c64d44194114e4c3,0x92e4324c1441946a1444462c73294c94,0xa44125c15e4c344d35c46a6a4a4c444d,0x49149194929294949c9498e35cd946a6,0xe14914e6f33e0f339b4133045c49d91e,0x9145c099b4113349490979499b449b42,0x400ba3c144294c9400350344503245c7,0xc4dd44225c10344d94004e4444c1e419,0xcca20deb6a93a2a8e6a3b0e6a4400345,0xda9a9f2dca1bda92a345cca145c2aa35,0xaa94cca424c2af03c2a5c2cca5cfa9f2,0x79494908445c325c2a6e4ca946a5a4c2,0x945c6a4949845c4439745c1733645c44,0xa0df2f00da245c7989e35c09b35c6b50,0x30d524c89013c6c2c812f71fa0de9d39,0x5c7e4cec4c30d6a4c39898b94cda544c,0xcdac45c898a45ca0d994cda089445c42,0xc35c89b9895da089f45c30de45c89d45,0xda0d39d89a0ddac7d95d89f35cda8a89,0x4c8930ddada3c89113c897c2c892cdee,0xe4344545c30d525c898e4ca0d4055c64,0x9391a91443444344434a933a933a9333,0x55c31e49155c8a9a9625c14433294a9a,0x49555c449144449455c0e49355c0e492,0x449490d4c5ad1e18cf331c1c33133449,0xf7344341131e411e488655c5ad113319,0x441d4c64d4414441411ea3c119cf73f0,0x446a444555c44488955c64d44119e4c3,0xa724c144146a11dd7344346a732bd734,0x8d55c446a6a725c1ae4c31e4c55c46a6,0x9b4499b449065c0e4910e49f55c31e49,0x492d4c88d2e12dd3399f33133165c444,0x734ed73165c6e488265c88d11339b449,0x6a4394dd44143910b3c14434acf73a9f,0x4c9444665c39565c4dd825c1be4c31e4,0xf336a339b444133449b444d944419429,0x6a6a11336a6a9b4449b4441e19b444bc,0xa9f2d1b7b1b655ca9f2d6e6a765c055c,0x4ca93b6aa1d6aa24c5e3cf6fa9f2d3bd,0xd3b65c394a65c49398865c925cef4cce,0xb755c39a0d8e65c6a398c65c18a939a1,0xcd39a0d4bd39a0d665c3984bd55c30d1,0x24c3986e3c3b3c30d822f75f39a0d393,0xa25cff4cde4c1b0055c4d4c3930d30db,0x5ca0d675c30d888275ca0d86b865c30d,0xd01f83fa0dd7da8da0de55c30d1b5b15,0xc005cee4ca0d52d765ca1d775c4b3c30,0x6093dd3a875c1a5b098a09965c30db25,0x98a098a8ab75c09a75c1a975c0920d1a,0x9f914d09f91ae7df91a8a098a09098a0,0xad94c09d24c1a8e3c09613c8c2c807ff,0x8a865c445cc25c105cfe4cf90097a4c1,0x4d5bdf914d4e8a888d75cf9c75c14d8a,0x25c205c0f4cf9ab8ad98a713c9c2cf91,0x20485c0008285c2e0185c00965c545cd,0xeb3c09813cac2c685c03a03000585c8,0x5c305c1e003d000e94c0944c0900ae3c,0x5790792e0585c00875c09b65c645ce2,0x79b9079790979785c00079b72c00051e,0x5c9885c4b05ed5009c65c79405c00790,0xb979fb3c09913cb927f00f4f505029,0x9a44c0919b9794c3c795b0949794985c,0x745c1979505cb91f4c002c0c799a4c07,0xd94a85c4194294c94be3c0975c09d65c,0x4000c3c07d44000500445009b44b85c4,0xa75c07d44f25c605c0044001e4b44c4,0x9b9cc2cc72c00051e05791e079003300,0x845c035c0079c85c0797909000790797,0x972c3305f332949c949c90e491330979,0x7941e49d94e49101114949194949149,0x7907900685c00f94c0b75c091e491133,0x7979d85c07979b91c3cdcf4e05505000,0x50141c507909e65c135c08a079000790,0x3cdc2ca72c00295c9e85c4b021f8a550,0x95c8a090794c3c7919f85c2c3c8a09b1,0x5c705c2f4c0d98a79008a79079497940,0x2d0195c52d08a0d9798a09f65c945c23,0xec2c695c0595c0495c08295c52d52d05,0x35c805c4b052d0d44c03d5c3c03dc13c,0x5000500051e058e0c75c03d275ca45c4,0x5c905c1e0290f909f909d13cfc2c5000,0xc1e0895c000795c2e0f909375cb45c53,0x895d0c6c3c1e6b51e053e0b92e08995,0x495c0d75c5d0c475c89b9b9001900,0x5552dc95c0068f50792c0c0b95c790b9,0x9123c798d95c7c3c09e13cb915f5050,0x79a05cb93f4c09e3c0e44c09dc3c798a,0xa5c000f95c4e0e75c09575cc45cdf4c,0x4cda8c3c07df13cda51e051e01a5c4e0,0xc0f75c07dd45cda635cb05c0040008f4,0xa5c005078f507901a5c00b95c7900595,0xc09123c79b989892d2c89f9d505552d2,0x9735c894f4c0490254c798a0989099c3,0xa007907900695c0085c09245c79e45c8,0xc3d2c5552d3a5c0041f8a5505088f508,0x85a5c8a09dc3c79b94a5cac3c8a09223,0x9675cf45c835cc05c5f4c08a0254c79,0xd90490409e3c0190290c94b008a798a,0x900b908a09323cb9485c2e051e05008a,0x9775c055c935cb91e08a000c85c08a0,0x8a]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := (s14_d_8_0 ++ (s14_d_8_1 ++ s14_d_8_2))
theorem s14_l_8 : LevelNA s14_T 8 s14_d_8 := (LevelNA_append s14_l_8_0 (LevelNA_append s14_l_8_1 s14_l_8_2))
def s14_x_8 := toC16 s14_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_8 : 268 = s14_d_8.length := by decide +kernel
def s14_d_9 : List (List Nat) := decSt W_tab 350 [0x131f01523d01,0xdfc58bce2,0x131fdcfd2b95,0x134c67d96725,0xe1d8dc970,0x34998ed19fa5,0x2679180130,0x131f013463cb,0x131f24fd49d5,0x133aefa362d5,0x131f0134849b,0x47b509e65725,0x135de00f6b75,0x131f014e7ff9,0x9db0b3c390e5,0x7c409c5f4fc5,0xdfc58a70c,0x131f013458de,0xdfc58ab22,0x131f013458dd,0xdfc56cc9d,0xe01733d90,0x131f013458dc,0x3861fa15c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelNA s14_T 9 s14_d_9 := levelStepA_fast (nl := 268) (nx := s14_x_8) (decHints s14_P 1027 [0xd2951961906dab290ec9290ec9293ec9,0x9c90b66526d66292916d0e29d90e2975,0x8d1995d1936d19e3d566885d292974d1,0x947d19f4d68837d6e4d29804d296298a,0x9129c9c9292ec929c9c9887ad688b8d2,0x9c8d0e29d929499ad6651662929ab294,0xec96dd56629295dd49d8d1c90b66292,0x8f2929ab29d9d988dd293ec9290ec929,0x292962f290ed9552f292938f29d9d952,0x986dd9d9889dd52929d9d988872fc9c9,0x7d29add0ed9825d29aadd9d9887d04d2,0xec9290ec9290ec988121c29d9d98888a,0x90bad662929ab290ddd668a2f0ec9290,0xd066888cadc9c92929d929662929edd2,0x6298883ed6e4d298881ed680ed2929ea,0x19c91958f2988e7d68884eda7d2962bd,0x19d9198ba2f29b8dd2140e19141cab29,0x191998f191913f1919878f1e19868f19,0xdc1d9ed41e198ed27edc1d139d46ed14,0xb2f39b901c32949c934936b06d19886b,0x51d49f7d4951d23f19d5d1913f19198b,0xf49ced19c8f353f51d43f498833f490b,0xe7f0ed96e7f95d6198873f51d7bd4963,0x190ed97b98f191ed6e7f04df51c296c9,0x688883f0ed98ded33f88879dd9d98e8f,0xdab2919c919888071cd9d988c3f19b3f,0x9d9192fd0e199bddd2ab28f2120e191f,0xe19abd208d43d13fd143d9bd3e19e3f1,0xbd0097d5050a8d51988bbd43da9d11,0x80d9bd19198e8f1923f19e4d04f2904b,0xa3f0d980d080d80d43f08888cbd085fd,0x6337d6334f0bfd0afd80d88dbd19b6d0,0x919179dd9d9496ed13ed63296c930ed9,0xfd49839fd9d9c9d49cfd0ed95fd133f4,0xb26d98d88ebd49d9d964f49efd154f6d,0xbbad98dbb52f98d9ad4800f29ffdc94b,0x874fd947b3fddedf1d7b39d4810f194c,0xd0cd460f48850f98d40ff1d8828dcfd4,0x2949c93f2f0309d53493b5d538870ff1,0x88fbc9d4922d43f49191cbd01eed1491,0x8d22d69f4959f1a4f3dfd49d922d022d,0x2964b02bd600ed960f4d6090f4980f04,0xd9d9a3f019b4f008dd9d9bb7eda7da0f,0xf0d9d98888b0f60ed9dfd084b1c040f,0xf66bfb54f6bbcbb3f6bb8ed8ec9d0f0c,0xb2919c9c91919881c1c6888e0fc9c9b0,0x21247d1974d2e19a9f0e19d90e1999fa,0xdbd0e19c3f0e19ced0e19ebcad2db72f,0x62d883cdfa6c1c1e0f279ffa15a1c1fa,0xdb82ffad8d62d19f4f19fa19b9f1911f,0x4f62dc919c4ffa5b84fefdfaebfdd62d,0xc4d94941f41949294c9498831ffa8dbd,0xb67d35dd49a1d4eb85d325f4c9f493d1,0x4f496a4981c1d3f163f499ed4ebc2f3d,0xd8835f6a05f1e9d39b1c6a69f490cd46,0x1ddb77da1debc4da1d88d9f6a880ada1,0xb2cda1dc96cd89f6adbab8bd6aebdada,0xe7d63dd63dd7ad63dd6ed9881ad6a6b4,0xb8b5b6b4b1c1c6c9d94b70fdbbbddbeb,0x81fd908861f0865f190290c9c9f9f081,0x9d8adbdb8fbead052d048f505057d508,0xf0c0f08a8a80f081cdc6d8abfd089b9,0x2da1f8a888889cd52d7cd8a8b5b6b4bf,0xa0fd8adbbedfb9dd52d6dd52d8ade3d5,0x2ad8a8b5b6b4b3c1c52dc9dcd18d8]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
def s14_x_9 := toC16 s14_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_9 : 24 = s14_d_9.length := by decide +kernel
def s14_d_10 : List (List Nat) := decSt W_tab 350 [0xdfc58a705]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_10 : LevelNA s14_T 10 s14_d_10 := levelStepA_fast (nl := 24) (nx := s14_x_9) (decHints s14_P 33 [0x8895dd988885dc9826dc916dc9806dc9,0x8856dd9888846dc937dd98804dd9]) s14_cfg s14_l_9 s14_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 11 := lowSearchA s14_B s14_l_10 (by decide +kernel)

def s15_T : Nat := 93867936994636
def s15_R : List Nat := [0,1,2,3,4,5]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (1085102592571150095,11,[1,3,0,5,4]) := mkSliceA (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(1085102592571150095,11,[1,3,0,5,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[2,3,6,8,19,28,32,33,44],[0,1,4,9,18,20,23,27,37,41,45,49,51,60])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,256,524288,268435456,4294967296,8589934592,17592186044416]
def s15_QM : List Nat := [1,2,16,512,262144,1048576,8388608,134217728,137438953472,2199023255552,35184372088832,562949953421312,2251799813685248,1152921504606846976]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_11 : List (List Nat) := decSt W_tab 350 [0x6832baf283165]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_11 : LevelNA s15_T 11 s15_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1dfe0]) s15_cfg (LevelNA_nil s15_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 12 := lowSearchA s15_B s15_l_11 (by decide +kernel)

def T_raw : Nat := 93867936994636
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s15_B (by change LowNA s15_R s15_T 12; exact s15_L) h hlt

end PEqualNP.Outside.V_meta_127983__k12

theorem PEqualNP.Outside.V_meta_127983__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93867936994636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93867936994636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127983__k12.upper, PEqualNP.Outside.V_meta_127983__k12.lower⟩
