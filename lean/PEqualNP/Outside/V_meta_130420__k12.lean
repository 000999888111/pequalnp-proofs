import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130420__k12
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff,0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0x5555555555555555,0xff000000ff000000,0xf0f0f0f0f0f0f0f,0xffaaffaaffaaffaa,0x3333333333333333,0xffffff00ffffff00,0x303030303030303,0xccffccffccffccff],[0xccccffffccccffff,0xfff0f0f0fff0f0f0,0xffccffccffccffcc,0xfffff0f0fffff0f0,0xa8a8a8a8a8a8a8a8,0xff000000ff0000,0xfff0fff0fff0fff0,0xffffff00ffffff,0xff00ffffff00ffff,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xffff00ffffff00ff,0xfcfc0000fcfc0000,0xffaa0000ffaa0000,0xfafafafafafafafa,0xaaaaffffaaaaffff],[0xaaffaaffaaffaaff,0xff000000ff00,0xfc00fc00fc00fc00,0xffaaaaaaffaaaaaa,0x55005500550055,0xabababababababab,0xaaaa0000aaaa0000,0xeeeeeeeeeeeeeeee,0xffcc0000ffcc0000,0xaaaaffaaaaaaffaa,0xf0f0fffff0f0ffff,0x5454545454545454,0xffccccccffcccccc,0xfffaf0f0fffaf0f0,0xfc00fc00fc00fc,0xfff00000fff00000],[0xfffffcfcfffffcfc,0xaa00aa00aa00aa00,0x88aa88aa88aa88aa,0xff000000ff,0xccff0000ccff0000,0xfffcfffcfffcfffc,0xccffccccccffcccc,0xffff00fcffff00fc,0xf0fff0fff0fff0ff,0x5500550055005500,0xfffcfcfcfffcfcfc,0xff00f000ff00f000,0x33003300330033,0x303ffff0303ffff,0xff00aa00ff00aa00,0xfcfc0000fcfc],[0xffffffaaffffffaa,0xf0f0f000f0f0f,0x5555000055550000,0xfffcf0f0fffcf0f0,0xff00cc00ff00cc00,0x5555005555550055,0xfcfcfc00fcfcfc00,0xaa00ff00aa00ff00,0xaaff0000aaff0000,0xffeeffeeffeeffee,0xff03ff03ff03ff03,0xfffcff00fffcff00,0xfefefefefefefefe,0xaa00aa00aa00aa,0x333300003333,0xfafaf0f0fafaf0f0],[0xffffffccffffffcc,0x55ffff0055ffff,0xfff0fcf0fff0fcf0,0xf0f00000f0f,0xccccffccccccffcc,0xffff0303ffff0303,0xfffafffafffafffa,0xffccffffffccffff,0x555500005555,0xff00f000ff00f0,0xff00aa00ff00aa,0xccfcfcfcccfcfcfc,0xfca8fca8fca8fca8,0xccccccffccccccff,0xcc00ff00cc00ff00,0xffaaffffffaaffff],[0xa0a0a0a0a0a0a0a0,0xf000f000f000f000,0xfc000000fc000000,0xff00fc00ff00fc00,0xaaffaaaaaaffaaaa,0xdddddddddddddddd,0xff00fc00ff00fc,0xffff0000ffff00,0xccffffffccffffff,0xff030000ff030000,0xffaaff00ffaaff00,0xfcfcfffffcfcffff,0xfeaafeaafeaafeaa,0xfffffc00fffffc00,0xfefeaaaafefeaaaa,0xf0ff0000f0ff0000],[0xfcfca8a8fcfca8a8,0xff030303ff030303,0x3ff03ff03ff03ff,0xeeeeffffeeeeffff,0xaa000000aa000000,0xfcfcfc00fcfcfc,0xfffc0000fffc0000,0xff55ff00ff55ff00,0xff00cc00ff00cc,0xfffffff0fffffff0,0xf000f000f000f,0xaa00ffffaa00ffff,0xffaaf0a0ffaaf0a0,0x5555550055555500,0xfefe0000fefe0000,0xffee0000ffee0000],[0x55555500555555,0xfffcccccfffccccc,0xccddccddccddccdd,0xaa88aa88aa88aa88,0xccffccfcccffccfc,0x4455445544554455,0xabab0000abab0000,0xffeeeeeeffeeeeee,0xffeeccccffeecccc,0xf000ff00f000ff00,0xaaaa00aaaaaa00aa,0xdcdcdcdcdcdcdcdc,0xccccddddccccdddd,0x5554555455545554,0xff0000ffff0000ff,0xddccccccddcccccc],[0xf0f0f000f0f0f0,0x33ffff0033ffff,0xffaacc88ffaacc88,0xfffff000fffff,0xffeeaaaaffeeaaaa,0xffaaeeaaffaaeeaa,0xfffaaaaafffaaaaa,0xfff0fffffff0ffff,0x5500000055000000,0xf0fff0f0f0fff0f0,0xffa0ffa0ffa0ffa0,0xff0fff0fff0fff0f,0xa8a8fca8a8a8fca8,0xaaffaa00aaffaa,0xfcff0000fcff0000,0xa8a8fcfca8a8fcfc],[0xccfcccfcccfcccfc,0xffffeeeeffffeeee,0xfffa0000fffa0000,0xfffffafafffffafa,0x33333300333333,0xfff0aaa0fff0aaa0,0xff00ff55ff00ff55,0xfcfffcfffcfffcff,0xffaafaaaffaafaaa,0xffff5500ffff5500,0xf000f000f000f0,0x303ff000303ff00,0xfcfcfca8fcfcfca8,0xa8a8ffa8a8a8ffa8,0xff550055ff550055,0xff03ff00ff03ff],[0x5555545455555454,0xfcffff00fcffff,0xa8fca8fca8fca8fc,0xfcfc00fcfcfc00fc,0xfafafffffafaffff,0xff55ff00ff55ff,0xffccf0c0ffccf0c0,0xff33ff00ff33ff,0xffccfcccffccfccc,0xff0fff00ff0fff,0x55000000550000,0xffaa0000ffaa,0xaaff00ffaaff00ff,0x5500ffff5500ffff,0xf050f050f050f050,0xff55ff55ff55ff55],[0x88ab88ab88ab88ab,0x88a888a888a888a8,0xccff88aaccff88aa,0xccffcceeccffccee,0xccffc0f0ccffc0f0,0xf5f0f0f0f5f0f0f0,0xffff0055ffff0055,0xfe00fe00fe00fe00,0xfffef0f0fffef0f0,0xeeffeeffeeffeeff,0xaa00aaaaaa00aaaa,0xffccaa88ffccaa88,0xffcceeccffcceecc,0xfc00fffffc00ffff,0xab00ab00ab00ab00,0xfc00fcfcfc00fcfc],[0x33000000330000,0xfff0ccc0fff0ccc0,0xcccccfcfcccccfcf,0xaaaaaaffaaaaaaff,0xf0f0fff0f0f0fff0,0xff00ffaaff00ffaa,0xffffaa00ffffaa00,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xf5f5f5f5f5f5f5f5,0xafafafafafafafaf,0xeecceecceecceecc,0xfcccfcccfcccfccc,0xff030000ff03,0x303ff030303ff03,0xfffcfc00fffcfc],[0x3333332233333322,0x30303ff030303ff,0xfe00fe00fe00fe,0xaafeaafeaafeaafe,0xcccfcfcfcccfcfcf,0x11001100110011,0xfffefcfcfffefcfc,0xfffafcf8fffafcf8,0x5500ff005500ff,0xaaa8a8a8aaa8a8a8,0xaabbaabbaabbaabb,0xff00ff33ff00ff33,0xaaaabbbbaaaabbbb,0xcccfcccfcccfcccf,0xff00ff0fff00ff0f,0xfaf0f0f0faf0f0f0],[0xaaffffffaaffffff,0x5500555555005555,0xaa00ff00aa00ff,0x55ff00ff55ff00ff,0xffaaff00ffaaff,0xff005500ff0055,0xaaaaaa00aaaaaa00,0xaaaa0000aaaa,0x8888888888888888,0xfa00fa00fa00fa,0xf0faf0faf0faf0fa,0x5f5f5f5f5f5f5f5f,0xf0a0f0a0f0a0f0a0,0xaaa0aaa0aaa0aaa0,0x5050505050505050,0xccffff00ccffff00],[0x88a8a8a888a8a8a8,0xaaaa00a8aaaa00a8,0xaa55aa55aa55aa55,0xccddffffccddffff,0xffab0000ffab0000,0xf0f0f0a0f0f0f0a,0xfcfc00fffcfc00ff,0xff005400ff005400,0x5455545554555455,0x5454555554545555,0x300ffff0300ffff,0xccffcc00ccffcc00,0x3300ffff3300ffff,0x3300333333003333,0xaaaafefeaaaafefe,0x3303030333030303],[0x101ffff0101ffff,0xfefefe00fefefe00,0xeeff0000eeff0000,0xeeeeffeeeeeeffee,0xfafffafffafffaff,0xaaffaa00aaffaa00,0xaaff0055aaff0055,0xfca80000fca80000,0x357035703570357,0xffaafca8ffaafca8,0xffabffabffabffab,0x50f0f00050f0f,0xfffcaaa8fffcaaa8,0x303575703035757,0xffffababffffabab,0xffffaaffffffaaff],[0xf0ffa0aaf0ffa0aa,0xfeaa0000feaa0000,0x3ff000003ff0000,0x3ffff0003ffff,0xffaafeaaffaafeaa,0xfca8a8a8fca8a8a8,0xff54ff54ff54ff54,0xffff5454ffff5454,0xfc00ff00fc00ff00,0xfc000000fc0000,0x3030300030303,0xff00fffcff00fffc,0x30f0f00030f0f,0xffcc0000ffcc,0xffffccffffffccff,0xaaff88ccaaff88cc],[0xf0ffc0ccf0ffc0cc,0xaaafaaafaaafaaaf,0xfffff0fffffff0ff,0xaaffa0f0aaffa0f0,0xaaaaafafaaaaafaf,0xaaa0a0a0aaa0a0a0,0xeeffcccceeffcccc,0xfcffccccfcffcccc,0xaaffff00aaffff,0xfffafafafffafafa,0xf0f5f0f5f0f5f0f5,0xffff00aaffff00aa,0xecececececececec,0x5f005f005f005f,0xf5f0f5f0f5f0f5f,0xddccddccddccddcc],[0xf5f0f5f0f5f0f5f0,0xfff0fff0fff0fff,0xfac8fac8fac8fac8,0x5577557755775577,0xfaeafaeafaeafaea,0xffddffddffddffdd,0xa888a888a888a888,0xf555f555f555f555,0xf0c0f0c0f0c0f0c0,0x3ff030003ff03,0x88aa88a888aa88a8,0xccff00fcccff00fc,0xbbabababbbababab,0x3303000033030000,0xaa55ff55aa55ff55,0xffab0303ffab0303],[0x54fcfc0054fcfc,0x303035703030357,0xaa550055aa550055,0x55ffaa0055ffaa,0xccdcfcfcccdcfcfc,0x303fcfc0303fcfc,0xfcff0000fcff,0x33ff000033ff00,0x5555445555554455,0x5555505555555055,0xaa555555aa555555,0xdddcdcdcdddcdcdc,0xffeef0e0ffeef0e0,0x11ffff0011ffff,0xffeeffffffeeffff,0xeeffeeeeeeffeeee],[0xee00ff00ee00ff00,0xfffaccc8fffaccc8,0xfffeccccfffecccc,0x5ffff0005ffff,0xfaff0000faff0000,0xfa00ff00fa00ff00,0xaa00aaffaa00aaff,0x55337700553377,0xffeefcecffeefcec,0x550f5f00550f5f,0xaaaaa0a0aaaaa0a0,0x11333300113333,0x50f0f00050f0f0,0xffaa00aaffaa00aa,0xfffcffa8fffcffa8,0xfffceeecfffceeec],[0xffaaaa00ffaaaa,0xfffeff00fffeff00,0x300ff000300ff,0xff03ffffff03ffff,0xffffff03ffffff03,0xff000300ff000300,0xaabb0000aabb0000,0xaa88ffccaa88ffcc,0xff003333ff003333,0xf030f000f030f,0xaaffaaeeaaffaaee,0x3333300033333,0xaaaf0000aaaf0000,0xaaa0fff0aaa0fff0,0xff000f0fff000f0f,0xaaffaafaaaffaafa],[0x5550505055505050,0xeeffaaaaeeffaaaa,0xfaffaaaafaffaaaa,0xf00ffff0f00ffff,0xf0fffffff0ffffff,0x5555ff555555ff55,0xf0f0f0fff0f0f0ff,0xcc00ff00cc00ff,0xf000ff00f000ff,0xeeccffcceeccffcc,0xeeaaffaaeeaaffaa,0xfaaaffaafaaaffaa,0xfcccffccfcccffcc,0xfafafffafafafffa,0xff00ee00ff00ee00,0xff00fa00ff00fa00],[0xfff0faf0fff0faf0,0xfff00000fff0,0xaaaaaa00aaaaaa,0xffffffff00000000]]

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,5,1,4,11,8,2,10,12,13,6,7]]
def s0_d_3 : List (List Nat) := decSt W_tab 405 [0xcc3de,0xe7920,0xc8547,0xc8534,0xc91e7,0x5160e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 6 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 405 [0x13cebc3d,0x143055e0,0x13cebba5,0x7acb7627,0x13cebb51,0xc86d4,0x13cebb4f,0x283ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 6) (nx := s0_x_3) (decHints s0_P 10 [0x2518816800]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 8 = s0_d_4.length := by decide +kernel
def s0_d_5 : List (List Nat) := decSt W_tab 405 [0xc8534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelNA s0_T 5 s0_d_5 := levelStepA_fast (nl := 8) (nx := s0_x_4) (decHints s0_P 12 [0x88848885b8880]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 6 := lowSearchA s0_B s0_l_5 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := decSt W_tab 405 [0xc8534]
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
def s2_d_3 : List (List Nat) := decSt W_tab 405 [0xc8534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 10004899234850573016
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (3689348814741910323,6,[0,3,2]) := mkSliceA (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (71777214294589695,4,[1,2,0]) := mkSliceA (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (17361641481138401520,4,[1,0,3]) := mkSliceA (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(3689348814741910323,6,[0,3,2]),(71777214294589695,4,[1,2,0]),(17361641481138401520,4,[1,0,3])]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(1,3,1)]),(1,[]),(0,[(1,0,2),(0,3,1)]),(2,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(0,0,1),(1,0,1)]),(0,[(2,2,0)]),(0,[(0,2,1),(1,0,3)]),(0,[]),(0,[(1,2,1),(0,0,3)]),(0,[(2,0,0),(2,2,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,2,0),(2,1,0)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,2,1)]),(0,[(1,2,1)])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[3,4,6,7,9,11,15],[0,1,2,5,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,64,128,512,2048,32768]
def s3_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 20 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[3,1,9,4,7,5,0,23,27,28,31,17,20,21,24,26],[29,32,37,18,22,25,30,33,34,35,36,38,14,16,2,11],[12,13,15,39,40,43,44,19,46,47,52,53,59,60,61,62],[65,68,69,6,8,10,41,42,45,48,49,50,51,54,55,56],[57,58,63,64,66,67,70,71,72,73]]
def s3_d_4 : List (List Nat) := decSt W_tab 405 [0x265c739fa,0x265bd38ad,0x13cebc82,0x3574f7733,0x13cebc3e,0x12dea74d96,0xbee40e5,0xce03af2,0x14cb8447,0xbee4f22,0xdbef9a5,0xce04605,0x14cb8f5a,0xbee4f29,0xbef6bed,0xf04579e,0xdbef9ac,0x40c3c9b,0x3e1daf988]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 19 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 405 [0x3cb042eadd0,0x3cafc4d6566,0x265c739f3,0x13459a064a,0x901f0a7532,0x12dea74d53,0x12dea7e2ab,0x12ced3d0b2,0x1f560edc0f,0x13468cca6f,0x3574f772c,0x1345a40741,0xc243e1ebb9,0x4b3f30ffc2,0x12dea79850,0x12ced38657,0x9042b74037,0x12e11e00e0,0x4b374fb78e,0x4b3745b641,0x4b3f30ff96,0x12dea74c7c,0x16261dacec,0x12df9a10e4,0x144ee41f3b,0x12dea74d55,0x901f147629,0x9026f5be31,0x12dfa4155d,0xbee1304,0x12dea74d56,0x4b2c211b7fb,0x12ced3457a,0x1f560e50d7,0xbee130b,0x12dea75869,0x162a1351a0,0x12dea757a4,0x4b2c211b802,0x12dea75775,0xbe37d08,0x12dea75770,0x13cec65d,0x12dea8a3a6,0x3d13feaeb17,0x1f560e5401,0x12d0f25738,0x3d13fe0e9d1,0x12ced3489f,0x3fab78c,0x12dea74ca5,0x12dea74d02,0x1f560e4c60,0x1f560e4cbd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 19) (nx := s3_x_4) (decHints s3_P 73 [0x79543d96685873186a78184918596496,0x8829338afb7a0988809233238b608c0d,0xa09aa9108b042a99b1399a96b0329888,0x13]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 54 = s3_d_5.length := by decide +kernel
def s3_d_6 : List (List Nat) := decSt W_tab 405 [0x12dea74cb8,0x1345a4073a,0x12dea74c89,0x4b374fb787,0x12df9a10dd,0x901f147622,0x12dea74c60,0xbed7342,0x12dea74c62,0xbe371f5,0x12dea74c5d,0x13cebb4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelNA s3_T 6 s3_d_6 := levelStepA_fast (nl := 54) (nx := s3_x_5) (decHints s3_P 202 [0x890202007aa8bb4a8869074a884913b2,0x11a5a0a111fbbb015b29900aa290e910,0x9f0d1b988ba393a082a6b26b2eb1ebeb,0xd1002007bab3bfa1ea1b9da10b97b218,0x1b3b791e341d10821d311d2010d0fa00,0x8840d33231bda1e3888851d33820d32b,0xc1d080d440d0ea040094b1d042a1d08,0xd1218890d446b20d20442b1a444d1d04,0x9555112d1512b90d5cb10d151ca150f1,0x2b80d557b30d21552b1]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 12 = s3_d_6.length := by decide +kernel
def s3_d_7 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelNA s3_T 7 s3_d_7 := levelStepA_fast (nl := 12) (nx := s3_x_6) (decHints s3_P 19 [0x8881922888db1e28889b222]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 8 := lowSearchA s3_B s3_l_7 (by decide +kernel)

def s4_T : Nat := 795741901218843403
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,8]
def s4_QM : List Nat := [4,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 405 [0xc8534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 405 [0xc8534]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10014469530089851642
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s6_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3,4]]
def s6_d_3 : List (List Nat) := decSt W_tab 405 [0x13cebc86]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 405 [0x14c17fca,0xbed7342,0xbe371f5,0x13cebb4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 1) (nx := s6_x_3) (decHints s6_P 1 [1]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 4 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 8 [0x83088000]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 781386458359925464
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (71777214294589695,4,[1,2,0]) := mkSliceA (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (3689348814741910323,6,[0,3,2]) := mkSliceA (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (17361641481138401520,4,[1,0,3]) := mkSliceA (w := 4) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceDA := [(71777214294589695,4,[1,2,0]),(12297829382473034410,4,[1,3,2]),(3689348814741910323,6,[0,3,2]),(17361641481138401520,4,[1,0,3]),(14757395258967641292,4,[0,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2),(0,3,1)]),(3,[]),(2,[(2,1,0)]),(2,[(0,0,1)]),(2,[]),(4,[]),(2,[(2,2,0)]),(2,[(0,2,1),(1,0,3)]),(2,[(1,2,1),(0,0,3)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,0,0),(2,1,0)]),(2,[(2,0,0)]),(2,[(2,2,0),(2,1,0)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(1,0,1)]),(2,[(0,2,1)]),(2,[(1,2,1)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[3,4,6,7,9,11],[0,1,2,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,64,128,512,2048]
def s7_QM : List Nat := [1,2,4,32,256,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 20 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,6,3,7,4,8,13,21,32,24,25,26,27,30,33],[36,37,20,22,28,29,31,34,38,40,41,42,43,44,45,47],[51,54,55,57,23,5,39,46,48,50,52,12,53,14,58,18],[35,49,11,56,15,19,59,63,64,65,66,68,71,72,2,9],[10,16,17,60,61,62,67,69,70,73,74,75,76]]
def s7_d_4 : List (List Nat) := decSt W_tab 405 [0xbee42d9,0x4b896a4a,0xf095f5d,0x13cebc3e,0xbeecdb9,0xe079038,0x2f8b42b4,0x14c181e1,0xbed7612,0xbee4281,0xbe6c058,0x13d209ad,0x4b485787,0x4c3082de,0x14c1819a,0x4b44bd30,0x50ad73e6b,0x4b42c94a,0x4b47cab7,0xbed801e,0x4cc1b17e,0x4cc1acc8,0x4b404bb6,0xbe6011d,0x4b47c049,0xe000c78,0xbed7615,0xe0a15ae,0xe0a10f1,0xf15e2f9,0xce03af2,0x14cb8447,0xdbef9a5,0xe0293e0,0xce04605,0x14cb8f5a,0xdbef9ac,0x40c3c9b,0x3e1daf988]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 39 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 405 [0x3cafc4d6566,0x77109e6152,0x901f0a7532,0x12dea74d53,0x12dea7e2ab,0x12ced3d0b2,0x1f560edc0f,0x7710df787c,0x13468cca6f,0x3574f772c,0xc243e1ebb9,0xbeecdb2,0x12dea79850,0x12ced38657,0x77343c2e55,0x12e11e00e0,0x4b3745b641,0x4b3f30ff96,0x77109e6175,0xbed7552,0x4b485780,0x905e69c5d4,0x7710a06646,0x77109e60fa,0x4b42c2f4,0x77109e60fc,0x4b42be37,0x4b47bfa4,0xbed750b,0xe0012c2,0xe0a15a7,0x12df9a10e4,0x144ee41f3b,0x12dea74d55,0x901f147629,0x9026f5be31,0xbee1304,0x4b2c211b7fb,0x12ced3457a,0x1f560e50d7,0xbee130b,0x162a1351a0,0x4b2c211b802,0x12dea75775,0xbe37d08,0x12dea75770,0x13cec65d,0x3d13feaeb17,0x1f560e5401,0x12d0f25738,0x3d13fe0e9d1,0x12ced3489f,0x3fab78c,0x12dea74ca5,0x12dea74d02,0x1f560e4c60,0x1f560e4cbd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 39) (nx := s7_x_4) (decHints s7_P 150 [0x288291394291885ca188810009b918a9,0x95bd941887913b4b091888884bcb2560,0x4452b0a2e921883b992696b798889921,0x97a90d1487a2fa106a6b81052bea2f92,0x8aa0d10d20d4810d20408281d791bbb1,0x7ba6b30999ab0d8940d89a708940d30d,0xdba1350d50d3a62a61abaab10aa30d0a,0x60d55a3250]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 57 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 405 [0x12dea74cb8,0x1345a4073a,0x12dea74c89,0x4b374fb787,0x4b42c2ed,0x12df9a10dd,0x901f147622,0x12dea74c60,0xbed7342,0x12dea74c62,0xbe371f5,0x12dea74c5d,0x13cebb4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 57) (nx := s7_x_5) (decHints s7_P 240 [0x5902020300088bc0d8880930c0da9182,0x79da191e100b31e94126903db00d9108,0x82bf914b090889eb0080d0202f910081,0x21c990d18170d00d47a18884a4881a14,0x40d1bd0d120d170d8a131a170d10d18,0x290770ba030b0d4023aa3d0d9a13822a,0xb5b5a1e7d1d0c1d0b1d70860d74a0190,0xd35b6a363fb6e1d38203888f0d77201,0xb60d23fa661b7966602d363f1d331d6f,0x58baa17a1519918322d822108841d664,0xd555be0d21552b49555142d15512b41d,0x2b31]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 13 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 13) (nx := s7_x_6) (decHints s7_P 20 [0x888d9228888291e2888cb222]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 8 := lowSearchA s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 119347211219239336
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (3689348814741910323,6,[0,2,3]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceDA := [(3689348814741910323,6,[0,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,128,256]
def s8_QM : List Nat := [1,2,4,16,64,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_6 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x5fe0]) s8_cfg (LevelNA_nil s8_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 9870352142957185274
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s9_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := decSt W_tab 405 [0x13cebb4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 1 [0]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9848115280489449643
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(1085102592571150095,4,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[0,1,3,5,7,11,15],[2,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,8,32,128,2048,32768]
def s10_QM : List Nat := [4,16,64,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 2 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,4,1,5]]
def s10_d_4 : List (List Nat) := decSt W_tab 405 [0xc2e8605,0x5b194f4d,0xbed7342,0x13cebb4a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 4 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 8 [0x58082001]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 6 := lowSearchA s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 12298392341016521388
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceDA := [(1085102592571150095,4,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s11_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12609708415564820222
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s12_QM : List Nat := [1,256,4096,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 15 12 4 16 18764998447377 281474976710655 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_4 : List (List Nat) := decSt W_tab 405 [0xbed733b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9848242810953399464
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (1229782938247303441,6,[2,3,4]) := mkSliceA (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (1085102592571150095,8,[1,0,4,3]) := mkSliceA (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (3689292520605548544,4,[0,2,3]) := mkSliceA (w := 16) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (14355442858917939,4,[0,4,2]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SlicePropA s13_R s13_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SlicePropA s13_R s13_T (361700864190383365,6,[1,3,4]) := mkSliceA (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SlicePropA s13_R s13_T (3689348814741910323,8,[2,0,4,3]) := mkSliceA (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SlicePropA s13_R s13_T (1085086035472220160,4,[0,1,3]) := mkSliceA (w := 16) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SlicePropA s13_R s13_T (2459565876494606882,4,[2,4,3]) := mkSliceA (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SlicePropA s13_R s13_T (6148914691236517205,7,[3,1,2,4]) := mkSliceA (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SlicePropA s13_R s13_T (18374966859414961920,5,[1,0,2,4]) := mkSliceA (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SlicePropA s13_R s13_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SlicePropA s13_R s13_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SlicePropA s13_R s13_T (71777214294589695,5,[0,4,1,2]) := mkSliceA (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SlicePropA s13_R s13_T (4222189076152335,4,[0,4,1]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,4,3]) := mkSliceA (w := 1) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceDA := [(1229782938247303441,6,[2,3,4]),(1085102592571150095,8,[1,0,4,3]),(3689292520605548544,4,[0,2,3]),(14355442858917939,4,[0,4,2]),(17361641481138401520,6,[0,1,3,4]),(361700864190383365,6,[1,3,4]),(3689348814741910323,8,[2,0,4,3]),(1085086035472220160,4,[0,1,3]),(2459565876494606882,4,[2,4,3]),(6148914691236517205,7,[3,1,2,4]),(18374966859414961920,5,[1,0,2,4]),(18446462603027742720,6,[0,1,2,3]),(3472328296227680304,4,[0,3,4]),(71777214294589695,5,[0,4,1,2]),(4222189076152335,4,[0,4,1]),(12297829382473034410,5,[1,2,4,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,0)]),(0,[(2,2,0)]),(2,[]),(3,[]),(0,[(2,1,0)]),(4,[(0,2,3),(2,4,0)]),(5,[]),(0,[(2,0,0),(2,1,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(0,0,2),(1,3,1)]),(6,[(2,3,0),(0,4,0),(1,5,2)]),(7,[]),(5,[(2,2,0)]),(5,[(2,0,0)]),(1,[(2,0,0),(1,4,1),(2,2,0)]),(1,[(2,3,0),(2,0,0),(1,5,1)]),(0,[(2,0,0),(2,2,0)]),(6,[(2,0,0),(2,3,0)]),(6,[(2,0,0),(2,2,0)]),(6,[(2,3,0),(2,2,0)]),(6,[(1,0,2),(2,3,0),(0,5,4)]),(1,[(2,3,0),(2,2,0)]),(8,[]),(4,[]),(4,[(2,2,0)]),(4,[(2,3,0)]),(9,[]),(10,[]),(11,[]),(5,[(2,1,0)]),(1,[(2,2,0)]),(12,[]),(5,[(0,1,2)]),(6,[]),(9,[(2,0,0)]),(9,[(2,3,0)]),(6,[(1,1,3),(1,0,3),(0,0,4)]),(6,[(1,1,3),(0,0,4),(0,0,2)]),(6,[(1,1,3),(0,0,4),(0,3,2)]),(6,[(1,1,3),(0,0,4),(2,5,0)]),(6,[(1,1,3),(0,0,4),(2,0,0)]),(6,[(1,1,3),(0,0,4),(2,3,0)]),(6,[(1,1,3),(0,0,4),(2,2,0)]),(6,[(1,1,3),(1,0,2),(0,3,2)]),(6,[(1,1,3),(1,0,2),(0,4,5)]),(6,[(1,1,3),(0,3,2),(2,0,0)]),(6,[(1,1,3),(0,3,2),(2,4,0)]),(6,[(1,1,3),(0,3,2),(2,2,0)]),(6,[(1,1,3),(0,4,2),(1,0,5)]),(0,[(1,1,2),(0,0,3)]),(6,[(1,1,3),(2,0,0),(1,5,4)]),(6,[(1,1,3),(2,0,0),(2,3,0)]),(6,[(1,1,3),(2,0,0),(2,4,0)]),(6,[(1,1,3),(2,0,0),(2,2,0)]),(6,[(1,1,3),(2,3,0),(0,5,2)]),(6,[(1,1,3),(2,3,0),(2,2,0)]),(6,[(1,1,3),(2,4,0),(2,2,0)]),(6,[(1,1,3),(2,2,0),(1,5,3)]),(13,[]),(4,[(2,0,0)]),(0,[(0,1,2),(1,0,3)]),(1,[(2,0,0)]),(14,[]),(1,[(2,0,0),(2,3,0)]),(11,[(2,0,0)]),(11,[(2,3,0)]),(5,[(2,1,0),(2,2,0)]),(1,[(0,1,0),(0,0,2),(1,5,3)]),(1,[(2,0,0),(0,4,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2)]),(1,[(2,3,0)]),(5,[(1,0,1)]),(5,[(1,0,2)]),(4,[(0,2,3)]),(5,[(2,0,0),(2,1,0)]),(5,[(2,0,0),(2,2,0)]),(6,[(2,0,0),(1,4,1),(2,3,0)]),(6,[(2,0,0),(1,4,3),(0,5,2)]),(1,[(2,3,0),(0,4,0),(1,5,2)]),(6,[(0,0,2),(2,2,0)]),(6,[(2,2,0)]),(1,[(1,1,0),(2,2,0)]),(6,[(0,0,3),(1,1,4),(2,0,0)]),(6,[(0,0,3),(1,1,4),(2,2,0)]),(6,[(2,0,0),(0,2,3),(1,4,5)]),(0,[(1,0,1)]),(6,[(2,3,0),(0,4,0)]),(1,[(1,0,3)]),(1,[(1,0,3),(2,2,0)]),(1,[(0,0,2),(2,4,0)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(2,3,0)]),(6,[(0,0,2)]),(1,[(1,0,2),(2,3,0)]),(6,[(0,3,2),(1,1,4),(0,0,5)]),(6,[(0,3,2),(1,1,4),(2,0,0)]),(6,[(0,3,2),(1,1,4),(2,2,0)]),(6,[(0,3,2),(1,0,4),(2,2,0)]),(6,[(2,3,0),(0,4,2)]),(0,[(1,1,2)]),(6,[(2,0,0),(1,4,1),(2,2,0)]),(1,[(2,0,0),(2,2,0)]),(6,[(2,0,0),(1,4,1),(1,4,2)]),(1,[(2,0,0),(1,4,1)]),(6,[(2,0,0)]),(6,[(2,0,0),(2,3,0),(2,2,0)]),(1,[(2,0,0),(2,3,0),(2,2,0)]),(6,[(1,3,2),(2,3,0)]),(6,[(2,2,0),(1,4,3)]),(6,[(2,3,0)]),(6,[(0,3,2),(2,2,0)]),(1,[(1,0,3),(0,4,2),(2,5,0)]),(11,[(1,2,3)]),(1,[(2,3,0),(0,4,2)]),(15,[]),(5,[(0,1,2),(1,3,0)]),(0,[(0,0,1)]),(1,[(1,1,0),(2,3,0)]),(0,[(0,1,2)]),(1,[(1,1,0),(1,4,3)]),(6,[(0,3,2),(1,0,4)]),(11,[(1,0,2)]),(1,[(0,3,2)]),(6,[(1,1,3),(0,0,4)]),(1,[(1,1,3),(0,0,4)]),(6,[(1,1,3),(1,0,3)]),(6,[(1,1,3),(0,0,2)]),(6,[(1,1,3),(1,0,2)]),(6,[(1,1,3),(0,3,2)]),(6,[(1,1,3),(1,3,2)]),(6,[(1,1,3),(0,4,2)]),(6,[(1,1,3),(2,0,0)]),(6,[(1,1,3),(2,3,0)]),(6,[(1,1,3),(2,4,0)]),(6,[(1,1,3),(2,2,0)]),(5,[(1,1,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(0,1,0),(0,0,3)]),(1,[(0,1,0),(0,0,2)]),(6,[(1,0,3),(0,4,2)]),(6,[(1,0,3),(2,3,0)]),(6,[(1,0,3),(2,2,0)]),(6,[(1,0,2),(0,3,2)]),(6,[(1,0,2),(0,3,4)]),(6,[(1,0,2),(2,3,0)]),(6,[(0,0,3),(1,1,4)]),(6,[(1,2,3),(0,4,0)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,3),(2,1,0)]),(6,[(0,0,3),(2,2,0)]),(1,[(0,0,3),(2,2,0)]),(1,[(0,0,2),(1,4,3)]),(1,[(0,0,2),(1,1,4)]),(6,[(0,0,2),(1,4,3)]),(6,[(0,0,2),(1,2,3)]),(1,[(0,0,2),(1,3,2)]),(1,[(0,0,2),(2,1,0)]),(6,[(0,0,2),(2,4,0)]),(6,[(0,0,2),(2,3,0)]),(1,[(0,0,2),(2,2,0)]),(1,[(1,3,2),(0,0,4)]),(6,[(2,0,0),(1,4,1)]),(6,[(2,0,0),(1,4,3)]),(1,[(2,3,0),(0,4,0)]),(1,[(2,2,0),(1,4,0)]),(6,[(2,2,0),(1,4,0)]),(6,[(0,0,3),(2,0,0)]),(6,[(0,0,2),(2,0,0)]),(6,[(0,3,2),(1,1,4)]),(1,[(0,3,2),(2,0,0)]),(6,[(0,3,2),(2,0,0)]),(1,[(1,3,2),(2,0,0)]),(6,[(1,3,2),(2,0,0)]),(6,[(2,0,0),(1,4,2)]),(1,[(1,0,3),(0,4,2)]),(1,[(1,0,3),(1,3,2)]),(1,[(0,3,2),(1,0,4)]),(1,[(1,0,3),(2,3,0)]),(1,[(1,0,3),(2,4,0)]),(1,[(1,0,2),(0,3,2)]),(1,[(1,0,2),(0,3,4),(2,1,0)]),(1,[(1,0,2),(2,3,0),(0,5,4)]),(1,[(0,3,2),(2,2,0)]),(1,[(2,2,0),(1,4,3)]),(1,[(1,3,2),(2,3,0)]),(6,[(1,0,3)]),(6,[(1,0,2)]),(6,[(0,3,2)]),(6,[(1,3,2)]),(1,[(1,0,2)]),(1,[(1,3,2)]),(6,[(1,1,3)]),(6,[(0,0,3)]),(1,[(0,0,3)]),(1,[(1,0,2),(0,3,4)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[3,5,7,10,11,12,13,14,16,17,19,21,27,31],[0,1,2,4,6,8,9,18,20,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,128,1024,2048,4096,8192,16384,65536,131072,524288,2097152,134217728,2147483648]
def s13_QM : List Nat := [1,2,4,16,64,256,512,262144,1048576,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 199 65535 14 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,268439552]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[5,25,30,0,60,29,4,8,64,28,6,24,3,118,35,1],[33,122,36,13,37,31,14,27,67,26,113,2,83,34,21,73],[61,66,32,10,103,76,23,116,63,20,102,19,108,191,93,120],[112,65,105,15,96,114,139,72,192,62,90,9,68,126,124,189],[88,18,111,117,125,143,190,89,187,174,215,101,146,165,186,218],[150,176,196,12,582,158,194,208,220,51,74,145,199,200,203,204],[205,211,216,221,246,148,214,219,223,226,229,80,82,293,300,390],[166,202,206,217,222,224,230,231,267,291,294,326,87,388,389,410],[414,157,201,207,212,225,228,233,236,239,244,249,75,278,79,304],[309,312,337,357,359,413,417,608,161,168,169,178,183,7,232,237],[238,240,245,254,256,71,258,263,264,265,271,272,77,285,290,295],[302,306,308,315,91,351,364,372,382,387,391,392,397,401,416,423],[440,444,445,446,447,495,539,584,607,609,643,144,193,213,227,234],[235,243,253,255,257,260,266,269,276,277,281,78,297,299,305,307],[310,316,317,318,320,321,322,325,327,328,84,339,354,356,358,94],[361,365,371,374,375,378,379,381,398,403,405,420,421,425,426,427],[434,435,438,452,458,467,104,475,496,109,511,540,541,567,587,588],[590,595,621,623,629,631,147,153,162,173,210,242,247,248,250,252],[261,262,268,275,283,286,292,296,301,311,323,329,330,332,333,334],[335,336,342,343,346,350,352,360,363,366,368,377,380,97,384,386],[394,399,404,406,409,415,418,419,422,428,437,448,449,451,456,457],[459,466,468,470,485,488,497,518,524,560,561,562,563,564,566,596],[597,627,650,656,661,665,667,672,180,209,22,273,274,279,280,284],[288,289,303,314,319,338,340,344,345,347,355,362,373,383,385,393],[396,400,402,407,408,411,412,424,429,433,439,441,443,455,460,463],[469,473,474,486,491,492,494,498,500,503,517,519,523,525,542,559],[568,586,589,591,598,599,603,610,616,617,618,625,634,642,658,660],[674,123,691,852,1262,1285,1526,1534,1565,1570,188,241,251,282,287,298],[313,331,341,348,353,376,395,430,432,436,442,450,453,454,462,465],[471,478,479,480,487,106,499,501,502,509,510,513,516,110,520,521],[522,531,532,533,534,535,545,557,565,570,571,572,573,575,576,578],[580,581,592,593,594,600,601,602,604,611,612,620,622,624,628,630],[632,633,637,638,645,646,648,654]]
def s13_d_3 : List (List Nat) := decSt W_tab 405 [0x1fd534ce,0x10bcd9a4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := decSt W_tab 405 [0x1187a90b,0x6ef2db1f,0x1f560f52b6,0xbed8d26,0x10885f68,0xddd02505,0xbf50f62,0x3220e7e3c9,0x57d272840e,0x12eb0a6030,0xfeae992,0xddd0de0b,0xfeca48a,0xfec2d7e,0xfdfabea,0xddd024f9,0xfeab212,0xfde2248,0xfebc9d7,0xdde414a1,0xfdf4643,0x11b9b5ee,0xca1562d3,0xc0bbcd1,0xddc394de,0x1fd57371,0xddc3956d,0x1fd7f429,0xddd05c55,0xddd02523,0xddd025f2,0xddd218de,0x1fd53500,0x192e4b4bc5,0xddd13e90,0xbf50f51,0xbf50efa,0x10bcd8c2,0xcc7348d,0x191b3f5630,0x1a38539b31,0x143726d12f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 3 [0x843d43d]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 42 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := decSt W_tab 405 [0x4b530738bc,0x12dea8e2f3,0x191a638b4c,0x192f0c18b3,0x193e0e7ac7,0x4b530ed3bd,0x1e40e5bd96,0x191a6ca5e9,0x191a5989ff,0xbbf86ab974,0x191a598a00,0x1bbb78e396,0x1973ae9a3bf,0x662fb7cbf6e,0x193e21dda9,0x191b9ee6af,0x193e0e2883,0x4b4b377875,0x193e0e2bad,0x12ebcd9857,0x4b37575320,0x19361b0c0b,0x1955be2f6f,0x195771aafc,0x193ee0149e,0x1f560e6600,0x3eb7f664a6,0xbbf8591dae,0x12dea74dab,0x19c49c3cd6,0x120323182d2,0x19c49ec3e3,0x120323409df,0x1202a48b572,0x191dac7eb4,0x191a5d6a3d,0x192248b392,0x12eba0a30b,0x13c4603855,0xa2ea0b1183,0x191bb7ede9,0x191a6c3f14,0x191a6c40a9,0x19300b4c47,0x19300dcd00,0xa2fdd748db,0x192f842541,0x1922453da2,0x15ed662b206,0x15ede441811,0x12decf7636,0x191a641d33,0x191a638aab,0x12dea85c7a,0x12cb97e1fe6,0x7d544868d6,0x7d5431e434,0x7d6fe964a8,0x7d5827cae3,0x7d54322637,0x191a6c423e,0x191a6bdcfe,0x1930104db9,0xaf84ea4901,0x192f701f79,0x192245af8a,0x12dea829da,0x12dea74d03,0x8adce8edb2f6,0x16dc414402,0x1dda3eac27cf,0x12dea74d37,0x192244ddcb,0x192245e6e9,0x192244dd82,0x27b6bf798977,0x2979c3c6ea4b,0x1d23d46e8a,0x1f56776a73,0x2980b26ce8c,0x15ede440515,0x1922467221,0x3e412a4cf4c,0x12dea8ee06,0x1f5668661d,0x12dea74d09,0x15eea2f010f,0x1f560e4cc4,0x1f560fe901,0x27c336e1a779,0x191a638a9a,0x12decf5887,0x12ea925527,0x12dea84195,0x1a3bba9515,0x192e7aeedc,0x12eace666a,0x1936c03a7f,0x1ad1e0efa3,0x191a6bb0c5,0x191a59a733,0x12f2852097,0x191a59a79f,0x1a279964b7,0x13e3fbdf07,0x57c288018f,0x191a6b9f5e,0x191a7f31a3,0x194e050882,0x696e99c3e,0x191a81b25c,0x130e5d277f,0x191a6b5e81,0x12eaade34b,0x15ed66a3431,0x191a6b61ab,0x192e4b6924,0xaf7525513d,0x192ea803b8,0x325c7b110a,0x15eea250618,0x192ead052a,0x192e4de9b4,0x326070b5b7,0x191a6ba0f3,0x191a6b0cd6,0x191a6b9121,0x12eab0643d,0x12eab0641f,0x12eb739c62,0x12ea894a81,0x12eb5a9528,0x14c1c96395,0x192e4b4bc9,0x1abe215387,0x12eb7d98ed,0x2b11d9a23dc,0x3ec42c1284,0x192e7aeed0,0x199933a934,0x192e7b2952,0x32a7a9bff0,0x192e7b2c7c,0x2e97a2e33fd,0x192e269d91,0x12ea8917e1,0x19e45b29bf,0x14826f18c5,0x1a3b77193a,0x191a598a04,0x12ea883b0a,0x8aefb3c64409,0x57d293235d,0x12eacee028,0x12ed17f621,0x12eace665e,0x27b6cb7fc987,0x1ded0984b8e2,0x12eab0462c,0x133dd6c82e,0x12eace9f4b,0x12eacea275,0x192e6c21d6,0x3290447e9e,0x3290498010,0x328fea649a,0x132fd208de3,0x132fd0a0941,0x12ea883b3e,0x13318c189b5,0x3ec3d6e29c,0x192e25cbd2,0x2728937ed89,0x3220e7ea1e,0x13301058968,0x13300ffeff0,0x132fd0a4b44,0x192e26d4f0,0x12ea894f40,0x192e25cb89,0x1336018b8e7,0x192e4b4b4d,0x13301118012,0xaf84ea490e,0x192f701fda,0x15eea24e86a,0x3220e776a1,0xe18e1bdb9a,0x171a147dff3,0x19f815999f,0x171a1314ccf,0x17199487f6f,0x19f81aa7b5,0x171a1594d4c,0x597608287a,0x12f2859a55,0x1501239515,0x57c2888e49,0x192e25c077,0x1ad1e0ef97,0x191a6bb0b9,0x191a599437,0x12f285208b,0x27b6cb5a777e,0x2979cfa7d852,0x1ad1e0efb4,0x2cbbfe33c36,0x1ad1dbefb7,0x2ca2808fac3,0x191b5dd3e5,0x12f29b8f57,0x12eb8c858d,0x191b3d4ae7,0x12ced3f1e7,0x12eab04606,0x3ec3feedcb,0x192ed508cd,0x57c2880183,0x191a6b9f52,0x59072a25b2,0x57c29bf12b,0x191b424bf2,0x57c28838df,0x57c28801ad,0x57c2883c05,0x57c2899028,0x57d27283d7,0x192e4b4b1a,0x57c2883f2f,0x192f0e834a,0x191bb5afa2,0x192f81e6fa,0x12ebe4614a,0x1d23dbf0b5,0x21ac6c90016,0x1912d9f2fe,0x12cf3c6d4e,0x191a6b240f,0x192e4b8d5e,0x32214ffb86]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelNA s13_T 5 s13_d_5_0 := levelStepA_fast (nl := 42) (nx := s13_x_4) (decHints s13_P 74 [0x953d53d30003381b31b33a43d43d7983,0x5b3a63d63d77394d94d57d57da5da5d2,0xd88a4d8a4d3b2983d873d2b292973d49,0x2fd88b53d2914f14fb2db2d53d0b08b5,0x363db95ad8b83a57d57d770b]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := decSt W_tab 405 [0x191a6b25a4,0x191a59cb60,0x12eab08867,0x12cf3c60df,0x2980b2e50b7,0x2980b1cd856,0x191a7f1ea7,0x194de6ffd6,0x66765e422,0x191a819f60,0x130e3f1ed3,0x191a6b2469,0x191a6b5e75,0x12eaadd04f,0x15ed66a3425,0x191a6b619f,0x192e4b5628,0xaf75255131,0x192e4c1bc0,0x192ea7f0bc,0x325c5d085e,0x15eea24f31c,0x192e276028,0x3e41e85bd53,0x192eacf22e,0x192e262ba9,0x192e4dd6b8,0x326052ad0b,0x191a6ba0e7,0x191a6b9115,0x12eab05141,0x12eab05123,0x12eb738966,0x12ea89dc0d,0x12eb5a822c,0x191a6b2409,0x192e4b83e0,0x322140f730,0x191a6b259e,0x191a59c1e2,0x12eab07ee9,0x12cf2d5c89,0x2981ee9049b,0x12ea883b10,0x1a3781748d,0x15ed658b0b1,0x194dd57af0,0x192ea2f8c8,0x15ece6ffc98,0x130e2d99fd,0x21ac2cf2dcb,0x21ac2ce94db,0x21ac6c43907,0x21ac2ce945b,0x662fb7cf862,0x191a7f4c88,0x194e2f94cb,0x6da398bbb,0x191a81cd41,0x130e87b3c8,0x2980334192a,0x12ced34f9f,0x1a3795643c,0x12ced34fcb,0x21ac2f666ff,0x191ad6c167,0x191a7f6119,0x191adbae51,0x130a37f517,0x191ae0afc3,0x194dd61904,0x194e22fca6,0xaf753940d9,0x194e501e30,0x10564f50,0x19e05647c8,0x6441e938c6,0x19e8419122,0x1951cb1f74,0x6a8586be77,0x191b44ccab,0x191a59c805,0x191b2bc571,0x130e2de427,0x130e789ae9,0x130e2d99df,0x144305c67a,0x12cf376bdc,0x141b6d57b8,0x15ed66a4bd9,0x191a6b5b71,0x191a6b5b58,0x12eb0564db,0x191a6b5e9f,0x12eaae12c1,0x12eb0a5ff9,0x325c4b84ff,0x15ed66b313e,0x191a6c3dac,0x12eb0f616b,0x3260412817,0x33951954b2,0x32214afa14,0x336d80e5f0,0x192e4b4b99,0x192ea816b0,0x325c991362,0x192ead1822,0x15eea4a72e0,0x192ea2eab4,0x192e4cb072,0x15eea4a7309,0x15eda5ff086,0xddd024f2,0x192e4b989a,0x192ea7e5d2,0x325c4bc42c,0x192ea2ea9b,0xaf75258bb3,0x192fe5d792,0xaf850fd385,0x192ea8332e,0x325cc626b8,0x192ea2ea8c,0x202cd3c8,0x192e29e735,0x32eecc5050,0x325c4b8511,0x33bcb1c374,0x15eebb55ba9,0x193008d20b,0x15eea267d09,0x3220e6de03,0x192eace744,0x3220e6ddd7,0x3220e87a14,0x3220e6de7c,0xaf75258edd,0x192e29e8ca,0x32f6b799aa,0x27d601ba388c,0xaf8512543d,0x339123b005,0x3260414475,0x64b988e16,0x32608c3755,0x3260412835,0x191a6b0cc5,0x12eab0468e,0x12eab04636,0x12eab1ef81,0x12eab08538,0xbf50ede,0x12ea892f9c,0x12ea88a5f9,0x192244d360,0x1a1bb863b4,0x1aa01bb0008,0x1a9f9d232a8,0x1959b412d1,0x77090fc098,0x1f5672c004,0x7718801302,0x1a571d09d7,0x207f7f5d567,0x207f00d0807,0xa9356c4089,0x192246f0b1,0x1955be39ea,0x70ccf6e376,0x70c50e1616,0xaf7909660d,0x192246f246,0xaf790bed1a,0xaf7a53b871,0x191a638b58,0x70ce5a3d67,0x1955be2f39,0x1955c410f2,0x1956e8033d,0x1955c553ae,0x1956e80344,0x1955d24606,0x191a6da01f,0x70cd0aef92,0x1912824bb2,0x70c51f9b25,0x191c942be6,0x12cee524b2,0x191681f343,0x70c91f42b6,0x12d2e4cc43,0x64b983bd2,0x16559763be,0x70c50e7e80,0x12dea757d2,0x15011c12f1,0x15011c148a,0x15011211a4,0x192244dd83,0x1922476490,0x191270ceb2,0x1924c308bc,0x57c35a2820,0x19127161fc,0x12e00d33b5,0x1923aac478,0x12e00d3ec8,0x1c1e76038e,0x15dad87dde,0x191b3d559c,0x191b3eddf4,0x132fdedcaa6,0x27b817f8732d,0x191a5db4a5,0x143724e6b0,0x1922453db4,0x38941ea17a,0x1922f19552,0x191a59f44d,0x1913bb2db4,0x19131aff74,0x4dea341b304,0x19226a5b90,0x1f5758ab7d,0x1922453db2,0x1f56b87d3d,0x191ac037c1,0x1371463048,0x1ff88133c1,0x12df540fa2,0x6ea061b8b,0x130e2b43c6,0x12cf7d79c4,0x1f9170aa77,0x1f95664f23,0x24054c36fd3,0x12decf5698]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelNA s13_T 5 s13_d_5_1 := levelStepA_fast (nl := 42) (nx := s13_x_4) (decHints s13_P 103 [0xd010c8b0db0d888e3d29298e3de94b77,0xd2b03a6b31d30d891d8872d31d110c72,0x4d14d8d5d8804d8c4dc4d10db3d30db3,0xdbb72d6e3d824d73de5d24f6ad6ad6ad,0xbba6ab3d5b490ba3b006a67d5b024fe5,0x4d398ad67ad66aea80b24df5df5db2db,0xb7b22d88877d5ad06d06dab53d86b2bc,0x7b0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := (LevelNA_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 478 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := decSt W_tab 405 [0x229fcf7cb0a2,0x8ad254a0d660,0x27b6bf79517c,0x2abf7fc6122d,0x20d687919129,0x27bae8a15b85,0x2fb31fdd91a9a,0xc9553eca601f,0x302e1a7eb99c,0x2815c6ee884a,0x2c901c8919d1,0x2c90f259d64f,0x2ac5bb784e89,0x2ac5c36397de,0x27b6bf7951c9,0x4f48ef8e7cede,0x2973705560ca,0x27b6afa54d93,0x2dd6a8e009412,0x2dd77153b978b,0x1dda3ead3188,0xd967f2ea43239,0x6458623aa737a,0x2816bc6c6a30,0x2af7d8647c11,0x2af7e04fc566,0x543d6ba8bd706,0x28154049a977,0x27b74a0ed454,0xb274dcede25f,0x18c6d13d8894b,0x27b876fbb779,0x20918ff8ced0,0x27b6c22714da,0x1ddd5a8793f0,0x27b6bfdb4075,0x27c773c80a49,0x367e374cb267,0x27c3d1d10680,0x27c8a4aa9252,0x27c4fe36c2d6,0x34638061c8f1,0x1ddfb06bb5fb,0x1ddad9159dbe,0x1dde7f892df2,0x27b6cba56a48,0x27d678a5314f,0x5009f5b1e83b,0x27b6cba56bdd,0x1ded80733104,0xc734448303c2,0x10f8f46c32e75,0x304d6c925611,0xc64656d8add7,0xc646a9b41a65,0xc6728302c22a,0xc64ced543224,0xc646a9b6ac74,0xc6e34416289c,0xc6f59827f477,0x3053b02fdbc2,0x2ba0fa0b98a2,0x2ba101ecdf11,0x27b6bf7951cf,0x64f68e815728d,0x29c4ef2bc0a5,0x35e3f3881b731,0x35e4bafe624cc,0x6595823ea0b62,0x13355687b1854,0x2228cace569f,0x30603f4c2f33,0xab933e6dde682,0x701d6d32d84a2,0x267d8ab533e0,0x1e7d2c7fae11,0x27e298c84457,0x772a5a6c4c61,0x28c436ab45f0,0x770af8fc7b05,0x191a638b00,0x1dda3f2422e3,0x27ef1821bc15,0x76fe811e199c,0x778850a721c0,0x27b6bf799cdc,0x164d5c609bd02,0x8ad6e89d3d49,0xb274428498ad,0x1df9a09377b9,0x27b6bf7951d2,0x27b6bf79c0c0,0x1dda3ef95f3b,0x27b6bf7b0511,0x27c3372de04f,0x27c33791fd27,0x31939f53500e,0x27c33993114c,0x27c336e10ada,0x319325c5b745,0x1dda3eac89f1,0x1dda3eac3792,0x1dda3f1031ac,0xf7df932f2b4d,0x2814d170a689,0x8b08e5e646ad,0x2814d1822b98,0x28472585bfaac,0x27ef20033e45,0x27e298c832f0,0x772a5a6c3afa,0x28c436ab45e5,0x27ef20033e43,0x770af8e0f312,0x27ef1821bcb0,0x27b6bf7b06c9,0x1dda3f089af0,0x27ef6f3de29e,0x76fe811d8810,0x778850a71059,0x27ef2003045a,0x78765a08ae16,0x101c2f9f64c1e,0x102c9d273f058,0x102653599808a,0x101bc13fc672b,0x288576c78c42,0x164d5c6097112,0x283400c2b9ce,0xc67eb728ced1,0x27eff9dae84b,0xc6ef5c84b488,0x2ab2f0b140e7,0x27bb00633793,0x27e3f542950b,0x27b6bf795184,0x29ea84da50ab,0x20018ca5cfa7,0x1e5e2d513ea37,0x27f098352128,0x1e6537a6fcfee,0x2e8a6844bc49,0x27b958b76344,0x27ef2bee0ab7,0x27b6cb650d6d,0x28f630d5ea3d,0x27b6ce14867e,0x27b71f67018c,0x27e2a58f2732,0x27b6cb5a3f8b,0x27b81be9ebf2,0x27d76dfd885e,0x1dee75c9075a,0x1e5e2d51b6c62,0x27f0983ca353,0x1e6537a775219,0x2e8a684c3e74,0x2915a5ab0fbd,0x2915a5bc94cc,0x27ef33cf3b14,0x27ef2be3f1c3,0x27e2a4a8e66e,0x772a664cee78,0x8b798b49ae6a,0x2d4b1380e2a9,0x2d4b5ac676d3,0x285fd92b20cb,0x285fecf75823,0x27b6cb5a3ec4,0x1296000af58fb,0x27b6cd08b92b,0x191c080367,0x284401fae4b02,0x28440337a825a,0x27ef1817f34d,0x2e90abd840b8,0x27ef102f0640,0x27b6afa55326,0x76fe71495b30,0x27ef18295581,0x27ef2c097c88,0x193e0dedfa,0x27ef2be3f1c1,0x771dc35ce968,0x191a6bd9d4,0x1ded09849146,0x27ef18295716,0x27ef6f4564a4,0x76fe8cfe7617,0x76fe8d265231,0x77885c87c3d7,0x3b76ffe389c45,0x2814ed3eada0,0x28c45262c67b,0x294e0634c2f6,0xc73467e4bb0d,0x2c1e65fcd2eb,0x28c452794cfc,0x284405f0895ce,0x294e2202ca32,0x294e791ef110,0x28a4e492a977,0x28a4c8db28d6,0x27ef20030436,0x1969aff99a964,0x281ae97da7e2,0x27ef102f0023,0xbc959b428f38,0xbc69c1f41083,0x770af884af58,0xbc95ab16c26c,0x36860913d594f,0x28c52c2927a6,0x2c8f270b37eb,0x10c031e39c2e6,0x10bdd8086d283,0x10bdd6cba9b2f,0x10bd0e57f8fda,0x772a5a6c00b9,0x29abfc6f9855,0x29abfd14c807,0x27f01d6c2eef,0x27ef2003045c,0x29542e15c832,0x789befb9d03c,0x10babf22acd23,0x10cb2caa8715d,0x10c4e25e2b83a,0x10c4e2dce018f,0x10ba50c30e830,0x1295ff4ce6b3c,0x2d51571e685a,0x10baed2a472d5,0x2d536da83f95,0x2b3cc0293aac,0x2b3cc8148401,0x27b6bf7951d3,0x5b0d964cd623d,0xc6c3a6ddd838,0xc6c3ee11e753]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelNA s13_T 6 s13_d_6_0 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 213 [0xaa67976a6ad92973888f9791a7914929,0x3d53d5d929192943d281a6b15b492971,0x196c9088b1888902b22219243d0b43d5,0x39920c79eb392b69620c8369795b1b11,0xb890d20c849c20c029b20c94d6b1a20c,0x898130c73d030c063df20c089011693b,0x39613d396913d3f9688a4d1a08983d89,0xc6b13a2fd093d6b16814f393960e3979,0x9803310d8630ce3d30d530c8c5d89430,0xc8a3d295ad3297b94d22d30e4b34b32,0xd29e3d3393969792939cb6a930ca3d83,0x96f3d849f3d3b30c2b73d63a30c72d72,0xf9791a798966849e92e8966b30c684]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := decSt W_tab 405 [0x2835e2f1f336,0x2814d170a664,0xc8548e3f4478,0xc854d5735393,0x29c6ca535f76,0x28c436ab45c0,0xc6a454ca3bc3,0xc67eb7214e46,0xc67ea34b140c,0xc6721c1008b7,0x772a5a6c00be,0x2c2aed37de4d,0x2814d1ff4f95,0x27eff9d367c0,0x27ef2003045e,0x291bcd8c14f9,0x78638f301d03,0xc7540138ea3a,0xc6ef5c7d33fd,0xc6ef645e7a6c,0xc64642c1610d,0x1295ff4ce6b41,0x307945e0fde8,0x28c5f618f61d,0x2ab2f0a9c05c,0x2ab2f88b06cb,0x27b6bf7951d5,0x4d6d4104a4bcf,0x2814d1822b73,0x281518b63a8e,0x2814d170a66b,0x2814d170a804,0x2814d16ba68b,0x2814adc8dc95,0x27ef1817ba8c,0xb2acaaf6c897,0x28c4131a00ba,0x27b6bf795109,0x2bec256ddb4e,0x27e298c8ae56,0x772a5a6cb660,0x281554316732,0x2916286bd08b,0x28bdf308c03b,0x28bdd7513f9a,0x27ef20030449,0x1be3ee06bad78,0x2814d1822b7a,0x2814d1822d13,0x2814d16ba69d,0x2814c9805d50,0x27ef33cf3b47,0xb2acc6ae4952,0x28c436bccacf,0x27ef33d93c97,0x27ef20030ecf,0x27e298c8037a,0x772a5a6c0b84,0x27ef33d1cd30,0x27ef200595dc,0x27e298ca8a87,0x772a5a6e9291,0x27ef102efffe,0x27e288f3f4a9,0x772a4a97fcb3,0x27e298c7f8e0,0x27ef21074d39,0x27ef102f1508,0x27c336e06d3e,0x27ef20030442,0x770af88474de,0x27c336e06cc5,0x770af88474cf,0x27f1c12c5fd7,0x27e298c82972,0x2bec2d4f237c,0x2bec41255c09,0x6339081b8756,0x27ef33d93c74,0x772a5a6c2fe7,0x772a5a940a67,0x772af0ec7369,0x778850a6d5d0,0x8ad757803fe2,0x8bde2ffde41c,0x8b798b422c46,0x8b798b422ddf,0x8b798b382af9,0x8ad071865aef,0x28547a273981b,0x28c436ab4729,0x28c43739eef1,0x28c47df0d9ea,0x28440c9f5f3e1,0x28c436ab45c7,0x28c436ab4760,0x28c436a645e7,0x28c413037bf1,0x27ef1817bb66,0x1c827d0b4e523,0x27ef200303bc,0x27e298c7f867,0x772a5a6c0071,0x284e2fdaddef8,0x28439e3fc0eee,0x28c495b2b5f8,0x28c6259cae39,0x2d4d02724b22,0x2afe1c0201c2,0x2afe23ed4b17,0x27b6bf7951d7,0x54dbfb2c0580b,0x28c5aed361f3,0x28c47df0d9f1,0x28c47df0db8a,0x28c47debda11,0x28c413037c1e,0x285fd92b21d8,0x1c89891c84b95,0x19c4a131a3,0x19c4a1333c,0x28c413037bd2,0x19c49c31c3,0x28c413037bd3,0x120323177bf,0x285fe116752f,0x27b6bf795bd0,0x1295ff4ce7607,0x285fd92db2e7,0x285fe118fc3c,0x27b6bf7be2dd,0x1295ff4d0fd14,0x285fd142665e,0x27b6afa54cff,0x1295fe4fa6736,0x27c336e05078,0x1296c6c356aaf,0x27b6c2018a03,0x27b6afa5be6d,0x1dda3eac4818,0x1dda3eac4764,0x1295ff4f674ea,0x129608b4eddec,0x3b76ff257ae3e,0x27ef1817bb50,0x2844027999f66,0x191a638c73,0x284401fb0dd1e,0x28440279c2673,0x2844017c59095,0x2844027bf1d91,0x76fe811db132,0x27ef20036a7f,0x76fe811dbf6f,0x27ef20030ecd,0x770af895dd64,0x1dda3ebd8542,0x27ef6f3de280,0x778850a6e0e3,0x3b76ff257b951,0x27ef14402c8c,0x27b6b3b67972,0x76fe755a817c,0x27ef200595da,0x770afc9584f5,0x1dda42bd2cd3,0x27ef6f3de419,0x76fe816b0068,0x778850a967f0,0x3b76ff25a405e,0x27ef4b91171e,0x27ef102efffc,0x76f1ee1a6cbf,0x27b6aff2e339,0x27b8b2605d9c,0x27b6afa54d68,0x1dc13442149d,0x27ef1817e9cb,0x27ef6f33e133,0x29fd47c79869,0x76fe71946a8a,0x778840d2d212,0x3b76fe283aa80,0x27ef1821bbe2,0x76fe811d89a5,0x27ef200373fd,0x770af8d1eebc,0x27ef208527a5,0x770b33e6776b,0x27ef208a2917,0x770af88471a5,0x30989fd5e26c,0x3193249e930a,0x27ef20033320,0x770af8cf6e03,0x3b77c69beadf9,0x27b6bf79c0e3,0x1dda3ef9969a,0x1ddc4166e7f5,0x1dda3eaced81,0x27b6bf7950bd,0x1dda3ef715e1,0xf7df932f16a1,0x27ef6f3de297,0x1295ff4ce6af4,0x770af884c0bf,0x76fe814562ae,0x778850a70546,0x76fe811d88c5,0x770af8cfd66d,0x76fe811dc758,0x76fe811d97e2,0x778850a6d685,0x778850a813cd,0x3b76ff257aef3,0x8ad086184982,0x27b7e8708f32,0x27e3c1bf36f7,0x1dfac98ab5f3,0x8ad7de1b1f03,0x27b7e8708f30,0x1fb00dd1fa03,0x299906067b17,0x1159570fa2d49,0x299906067b08,0x1f5253476f4,0x284087dd3bcb,0xf7d444bf248a,0x28164998c297,0x281649aa47a6,0x2a423777a06b,0x27e298c7f92b,0x4249e75e7e14c,0x285fe1166a1c,0x4247f14003930,0x1dda3ead3647,0x424fc6c22b6ab,0x27b6bf798b4f,0x27c3373ceb3e,0x2815307816c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelNA s13_T 6 s13_d_6_1 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 153 [0xc08f20c0043d03d2181a6b111979890,0xd22c4d8d4dd4d404d63d19b3d28b3d13,0x5d11d18a7979f9791a791814d81b2273,0x7d1a0be5d11af4d89e4d11d18924d8ae,0x9f4d00de4d00d24d7e5df980b24d1f96,0x239d92914df2db9f5d79a4d67d09b910,0x3c99a19093d30d1a90d87ad89687ad39,0xab4d19a3dc922d190a240e3b7097666,0xba7b81a722f3d28bf9227972dd5d5b44,0x21a41dbaba8a9]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := decSt W_tab 405 [0x288576c7c6cb,0x27b6bf798b75,0x164d5c609ab9b,0x2814a5e04e5e,0x27b6afa5793b,0xb27442848746,0x1dda407fcff7,0x27b6bf79ed31,0x27c338b4510b,0x31960903a97a,0x27c337d84bec,0x1159a7bcc9ce9,0x27c3372b5f86,0x31939b5dab61,0x2bb3c4ebaa40,0x2e9d331d4d5c,0x27b6bf795189,0x2a67cd28c27f,0x207ed4f4417b,0x101bc1fe76f81,0x27b6cb651d3f,0x27b86b6fe066,0x2e9d3324cf87,0x309edb99a239,0x27b6cb5a3f90,0x27b86b1ac976,0x27d7bd2e65e2,0x1deec4f9e4de,0x101c32d6fa8e7,0x27b7a5209fac,0x1f45ac1112f0,0x101c24faedc33,0xb1c475d362d58,0x101c247c5ef26,0x101bc04286976,0x27b6afa5535a,0x101c24fc03e67,0x27b6cb5a3ecd,0x101c263a0656e,0x27d601b8e194,0x101db563bf7ae,0x27d601b8e192,0xa2e9f4a2b0,0x191a6be9a6,0x2bba08892ff1,0x101c3511272fc,0x2ca1ce3bff15,0x7e5b8a87e1c5a,0x10fa2119bbf88,0x10ba5f1d8371b,0x10c350f83e70d,0x30a51f2fa5bf,0x2bb3c4e429b5,0x66d23d0b2f59c,0x101c28b184939,0x101c28b184ad2,0x101c28b134959,0x101c24faea372,0x27b6bf7951dc,0x2ca811d984c6,0x7efa1a0b29d5f,0x27b6bf795c34,0x292e9864b100,0x1f45a0302ffc,0x27b7a52331c8,0x1f45a032b709,0x1f45905c212b,0x1dda3eace598,0x270746afa0c54,0x1f45a0582edf,0x101c2579a5365,0x27b6bf795bd9,0x27c336f1d590,0xb26305d5602c1,0x101c88b74ebaa,0x27c336f1d58e,0x2bba0881adcd,0x101c24bd71572,0x101bc08398fc2,0x27b6b3b679a6,0x27b6bf7be2e6,0x27c33af17d21,0x101c88f74933b,0x27c33af17d1f,0x2bba0881af66,0x27b6afa54d08,0x27aa2c7664eb,0x101af80f97b05,0x27aa2c7664e9,0x101bc43801f00,0x27b8d9f8cc5e,0x2bba0877ac80,0x27b6c15edb0a,0x101bdbbb23c79,0x27bb240601a8,0x27b6c1615bc3,0x1dda3eac55a1,0x27c3372de094,0x101c88c151395,0x27c337d81163,0x27c637049439,0x10466de0e533c,0x2eb64974ac2f,0x27c63afa38e6,0x3193249ee878,0x101c8cabb2a5d,0x27c56133d7bb,0x27b833b5c955,0x44233c0f2fa38,0x27e30f9b45ec,0x27b6bf796eed,0x287f332a24a0,0x1e963af5a39c,0x297fff8327ee,0x8ad0d097cc39,0x27b6bf796eb8,0x28599d79027a,0x1e70a5448176,0x27b7c4d7c669,0x27b6cb645791,0x27b6bf796ea9,0x27d611b295cc,0x27c3370fde10,0x4f6717e1e1fc,0x27b6cb645926,0x27b6bf796eba,0x1ded19809581,0x1dda3edb5eb1,0x2814addf6171,0x8ad0855c9362,0x8ad6c8fa1913,0x27b6bf796e92,0x27e298c81657,0x1df9a0939553,0x8ad6b523fe63,0x8ad0718678b3,0x27b6bf796eae,0x27b6bf796e90,0x115944021a69e,0x1dda3edb5ce3,0x27c3370fddf7,0x1159448030ca9,0x27c3370fdde8,0x1f563dd9d4,0x27b6bf796e9c,0x2840872185ab,0x1dda3edb5e93,0xf7d31bc803ea,0x283400318feb,0xe401a2283017,0x2834008ba9e8,0x8bea4c5d14dc,0x28d09a500ab1,0x28d0ae0abe95,0x27b6cb5a3f06,0x1dbc174606b55,0x283413a8bb5f,0xe401373fdceb,0xe4206d9e749f,0x2833ffee15b1,0xe4013767dd68,0xc64c7f86eafd,0xc64d9f849246,0xc64c7eb9afc2,0xc64c7e739d50,0xc64ce56656aa,0xc646569f1b9f,0xc6464ea24eda,0xc67227f0f69f,0x27b799513519,0x1f32e13881dd,0x7d582c8874,0xc64c923fdf8c,0xc6464ea259dc,0xc64c7e853849,0xc64c7e739d41,0x27b6cb5a3ecc,0xc64c92655f50,0xc64c768adaf4,0xc6e2e9045d11,0x27d601b8e193,0xc6658500f190,0x4422de4482e06,0x29807e37bd7b,0x27b7364c9e2c,0x27bb27fba655,0x27e4349cdfdb,0x2a4ebeb2abbb,0x2065c67e2ab7,0x27b833b5c949,0x20272256f1cd,0x27e30f9b45e0,0x63f504650cb0,0x27b6bf795bf1,0x287f332a11a4,0x1e963af590a0,0x27b6bf79518e,0x1dda3eac7b99,0x287f332a06a1,0x15af9453befc8,0x27b9db619d91,0x284105d61b38,0x22c5652dd2c8,0xf89b8f789bfb,0x2a8d5af89c9d,0x2a8d62d9e4a5,0x27b6bf79518f,0x49b5e3f0f45b1,0x191a638a8b,0x28f637dafdc7,0x2173739ba8e7f,0x21743b1218327,0x27b71e8ac21e,0x1ded7869f6b4,0x2a5b45edb71d,0x20724db93619,0x29817ba0e8bb,0x29801b3aa896,0x297fff8327e2,0x2f13c8e3d99da,0x8ad0d097cc2d,0x8ad071865adb,0x8b734f85ee9d,0x1e70a5446394,0x27b6bf795bbc,0x28599d78ef7e,0x1e70a5446e7a,0x3ed41ceaec9b63,0x27c336e0a8c4,0x1dda3eac27c0,0x1e70a5446376,0x11f837400e9b9,0x11f837400e9aa,0xf7d37ad9575d,0x1e5aa748a3705,0x1e5aa60b3fe64,0x1e5d63a02a629,0x27b837ab6df6,0x2ed0d01ce071,0x1a9a76ef93]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelNA s13_T 6 s13_d_6_2 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 256 [0x93969369339796c906b19690a2f9091a,0xd30d896b1677d898984906d0296b8397,0xb3a7d6a883fd8039f93d97d316d10d87,0x16d3399b3979496964b87d349806d381,0x3fd4439f1997d197b77d19d96896964b,0x37349297540c3f949298111733889ad4,0x6d49e9e936d3775fd29d9d9294fd3773,0xba8a9baba6b1b16fd9b49d92981a7f93,0x6a49492929f96aad09008a3849f41dba,0x8ad7d3c7d57d8b7d640c6aa6aad6796a,0xd2929cad8a8cadf0d1b7df0df0d7f966,0xfd7ad90979dad0c7d79301c7974949e7,0x92929a63336a6a9fd7af7d7a9fd097a8,0xead3ba808d808d23d3918a39f908a6a4,0x10e8a5e01c6a4fad105dfad4929805d8,0x9a28d8ad7d]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := decSt W_tab 405 [0x192244d2b8,0x191a638aae,0x1e5b0a4518f16,0x192244d26f,0x27bb37d23909,0x27e39e266e2d,0x27b6d34f8947,0x27b6d34f8941,0x2a6e08e50021,0x2979d79d22e5,0x3ed41ceaec511a,0x27b6bf7950e1,0x27e298c7f871,0x1df9ac7e7fe5,0x27b7c4d7c65d,0x27b6bf79514d,0x2960b550d375,0x1f77bd1c5271,0x8ad6ad42986f,0x8ad6ad429869,0x8ad6c10ee761,0x27b6cb64d2e4,0x27d6118d2f58,0x1ded1958ae54,0x2edbd7448670,0xb75781718b7f1,0x27b6bf7992e3,0x1922451480,0x27b6bf7992e4,0x12dea78ed0,0x2979bbe5a231,0x27c336f1e378,0x1dda3ebd6274,0x27b6cb645785,0x27b6bf795bad,0x27d611b282d0,0x27d6df726b1d,0x27c336f1d564,0x2bc054008699,0x4f6717c3d950,0x27b6cb64591a,0x1ded19808285,0x1dedafcee8a3,0x205f82e0b019,0x27b6bf7a22d6,0x27c3373a63dc,0x1dda3f05e2d8,0x27b6bf798a2e,0x27b6bf7989e6,0x27b6bf798965,0x1922450b02,0x27b6bf798966,0x12dea78552,0x2a3bebf8d299,0x2980b26ce85,0x2e753960918d5,0x27b6bf9edb51,0x27c37245048c,0x319324b4e880,0x27b6bfa15c0a,0x1dda7e062835,0x27b6bf79511e,0x27b6cb649207,0x1ded197df6b9,0x22b09360e74c7,0x1dda3eac1005,0x27b6cb649531,0x27b9746ee3ff,0x27c336e161dd,0x27d611b277e6,0x27d6120f127a,0x4f675316fa64,0x27d7b938c135,0x50acd3b17c35,0x22b287c3721ea,0x27c33915ed2a,0x15ede43fa02,0x3193249ea2dc,0x2b87f376c84d,0x3e412a4c439,0x681023882f761,0x27d6121413ec,0x2c0b7f62bfd2,0x27d611b4f876,0x4f67570c9f11,0x505521142c87,0x42e680c34ba35,0x27b6bf79510b,0x27b6cbc37489,0x27b857602ed2,0x27b6cb643feb,0x27b6cb64c4a7,0x27b9e34ce6eb,0x1ded1980a6e3,0x1dda3eacc2ca,0x1dedaff6e920,0x1ded198077ab,0x1ded1980778d,0x205f8ee99e9d,0x1ded1a43afd0,0x1dedafceddab,0x1def27f6f9c3,0x205f82e0a521,0x24ff6e2c58b3,0x1ded1958ab2a,0x1ded1a2aa896,0x22d1ec68de2a,0x27b6cc4f83c4,0x44233c0fa7c63,0x27b71ed5d7b5,0x27e2a4fdfd5b,0x27b6cb5a5cf4,0x27d68856573b,0x1ded9021d637,0x297fff8aaa19,0x8ad07dad5b60,0x27b6cb5a5cbf,0x27d670947b2d,0x1ded785ffa29,0x29158219caca,0x8ad08564158d,0x8ad6c9019b3e,0x27b6d345a5ea,0x27b6cb5a5c99,0x27e2a4a9045e,0x1df9ac74835a,0x27b6cc096f88,0x8ad6ade7c80a,0x191b08b9c4,0x8ad6ad38b512,0x8ad6c104ec6a,0x8ad07d6766ba,0x27b6cb5a5cb5,0x27b6afd4e0c2,0x1912a0625f,0x27b6afd4e0c3,0x12cf02dcaf,0x27b6cb7fe75e,0x191a6b23f8,0x27b6cb5a5cb0,0x27b6cb5a5c97,0x11594402928c9,0x1ded09b3edf6,0x192e4b68fb,0x27d601e86f23,0x27d601e86f0a,0x1159453e3fab0,0x27d601e86efb,0x3221166ae7,0x27b6cb826818,0x191a6b258d,0x27b6cb5a5cc1,0x27b6cb5a5ca3,0x2840872907d6,0x12eab06404,0x1ded09b3efc4,0x1ded09b3efa6,0xf7d327a8f1f1,0x229fdb5d9ea9,0x30b1a672334c,0x8ad254a8588b,0x27b6cb5a3f83,0x2abf8ba70034,0x20d693727f30,0x27bae8a8ddb0,0x27b7dca13c4a,0x27b6cb5a3f55,0x298657086e79,0x27d601b8e21c,0x2fb44c8b1abad,0x27b7dca13ddf,0x27b7dc8fa153,0x1f9d5ed66e2e,0x1f9d42f96abe,0x27bb28032880,0x27e434a46206,0x27b85b4436c2,0x2a4eca9399c2,0x2065d25f18be,0x27b6cc4f83b8,0x27b833abc800,0x1dee8d8ae368,0x442348addc72a,0x4422d915dbd2d,0x44233c0fa7c57,0x44233c0e8f8e3,0x44233d4b5303b,0x28f63044c05a,0x21737b083cfb2,0x2980139a74ea,0x27e2a4fdfd4f,0x27e30f914497,0x634c59913f4b,0x27b6cbaf559b,0x27b6cb5a49f8,0x27b73642a7d3,0x27d68856443f,0x1ded9021c33b,0x27b6cb5a3f95,0x27b6afa5f144,0x1ded09850cac,0x2979bc30b7d8,0x287f23560927,0x1e962b218823,0x192e7aeec9,0x27d68856393c,0x50230427feff,0x27b6cbaf6ec1,0x27b6cd5b5104,0x28409b38d2a7,0x1ded9049c3b8,0x1df03536b7b7,0xf7f2e4a4ce96,0x28f6309eda57,0x8da70d0d28f3,0x2a8d5b001ec8,0x2a8d6ebad2ac,0x27b6cb5a3f96,0x49b5e4af033b8,0x191a6b0cb6,0x28f643bbebce,0x21737459b7c86,0x28f63001448b,0x28f643e16b92,0x217567bfa143a,0x28f630014620,0x28f62fefa994,0x2173745c37d03,0x2173729e67993,0x1e5b09d79888e,0x27b8632f801c,0x2a5b51cea524,0x2072599a2420,0x2980143aa32a,0x1e5b1bd772fd7,0x29801b422ac1,0x297fff8aaa0d,0x297fff792699,0x298013455df1,0x27b6cb5a3fe5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelNA s13_T 6 s13_d_6_3 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 509 [0xa538d34f9a38d46d398391b09028d104,0xa15da44fda1b7d8a5b190a2b24f34f11,0x603c7d1a2bad69797957d57d844fbfdd,0xd71bdd9291a3cad2929d90bdf0d796fd,0x9d99a3778a981bd9b49f934949e9e9e7,0xd3bd31d48d159f494b71bd8854f29d92,0x10cabb0dcfd1a66d2911afb31d48d191,0x5da34d56d0edacfd9bbb4917b91d3bd0,0x96b974f4fd8b49095b19cfd48d3a274f,0xb2d5fd58deb0ea2b090958d04b25b197,0x2bd106aeadfd0a150cb2d54f2b2d0a5,0x9225b19ba0a1b0984f505b5ba0a69f09,0x915d36d226c968d68d4a697994f44d84,0x492925d1a71154d13d113d3362815d84,0xa29879f898ffd894978d29713d54d3f9,0xf13d13dffd0e13d71e13d3f94964d1,0x1a7bd31d98d10ba4f4988d2976d6b188,0x98bd91d8a8d31d1b29131d31d3bfb31d,0x34b32929a8d91ddb49191d2be97b91df,0x33889f796d2998d3298b25d10f32974b,0xfd99b7bd0e29abdd90e298b8d29ba96d,0xb4929babbdebdbadbd29299bd3bb8dc4,0x9ab86d3493b78d34920f71b349a8dba5,0xe9ab8bd0e491cd9b49835d1b38441c74,0x70736949699f807698490cd830ff935d,0xc03692cd62cd6799f7750fd9d92950f,0xf1898a3670f8945d36650c0060f8955,0x4fb900d8b4929a6d3a73690f18a54d08,0x4f80bd4f000b80f3cd0025d60f0830dd,0x39f96a0f09008a313d666690b70f06ae,0xff1d0792981d8b0f8b0f8a3918a39393,0x89c8d6c8d49621da0f621d49ba7a2905,0x9015f8936c0f0]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := decSt W_tab 405 [0x2f13c9a1e87e1,0x1e5b09cac4d53,0x1e5b09c663ae1,0x1e5b10358f43b,0x8ad07dad5b54,0x8ad07d6748e2,0x8ad0d08dcae4,0x8af022a16750,0x1ded785fdc47,0x27b6cba05145,0x27b6cb5a49c3,0x27b71e80cbc5,0x27d670946831,0x1ded785fe72d,0x27b6afa59d9c,0x30be2dad3eae,0x27b6afa59d6b,0x3ed42fb5c52c76,0x27d601b939d7,0x1ded0984b8d3,0x28598da4e701,0x1e70957065fd,0x27b6cba068d6,0x27b6cb5a3f9c,0x1ded785fdc29,0x27d670b9e7f5,0x27d601b8e263,0x4ffd6e76dce8,0x4ffd6e76dcd9,0x27b6cba06a6b,0x1ded7887e7aa,0x12eace6657,0xf7d327eee684,0x1e5aa7491b930,0x1e5aa6c94ec6b,0x1e5d645e39430,0x27b837b2f021,0x202d71d56585,0x2ed0d024629c,0x1a9a7e71be,0x192e25c0bf,0x2728937e276,0x1330104ad81,0x191a6b0cd9,0x1e5b0b0327d1d,0x1e5aa6c94f76d,0x1e5b09c77d5da,0x1e5b09c663ad2,0x27b6cb5a3ed9,0x1e5b0b057fce1,0x1e5b0947d7885,0x1e64706f6faa2,0x27d601b8e1a0,0x192e25c076,0x1e5c9a2f38f21,0x291604b27ff5,0x27b6ce37909c,0x28856edc42f1,0x288582a87a49,0x164d5d1ea5f19,0x29158219cb9f,0x8ad78b0b21ba,0x29158219cabe,0x27b6d34588f7,0x248c4268d3fe6,0x8ad78af99cab,0x19f81a8e6c,0x19f8158e8c,0x2915820345d0,0x171a13141bc,0x8ad085641581,0x8ad08552920d,0x1df9ac746578,0x27e2a558174c,0x8ad6c9019b32,0x8ad6c8f017be,0x8ad6c104ce6d,0x27b6d3570b72,0x27b6d34592ee,0x27b6cb5a499d,0x27e2a4a8f162,0x1df9ac74705e,0x27b6d3570b6c,0x2a6e08ec824c,0x2979d7a4a510,0x3ed42fb5c4e22d,0x27b6d345c0cf,0x2a6e08dafedf,0x2a6e08f183be,0x1ad1e0ef90,0x2979d79321a3,0x27b6afa55319,0x27e288f3fade,0x1df990bf79da,0x191a6bb0b2,0x27b6cb5a3ee8,0x191a598924,0x1ded09847cb5,0x27e2a4a8e678,0x634bd2f3e75e,0x27b6d3572498,0x1df9ac9c70db,0x12f2852084,0xf7d32fa5a0b1,0x27b6cc096f7c,0x27b6cb5a3f54,0x27b7c4cdc514,0x27d716e16180,0x1dee1eace07c,0x8ad6ad4a1a9a,0x8ad6ad38a216,0x8ad6c104d96e,0x8ad07d6753be,0x27b6cb5a49b9,0x8ad6ad4a1a94,0x8ad6ad38cff7,0x8cd855ad69b5,0xe708abed98506,0x8ad6a54fe2ea,0x8ad061b25d3a,0x27b6afa55335,0x8ad6ad4a322b,0x8ad6c12a5932,0x57c288017c,0x8ad6c104ce6b,0x8aefb3c5eb72,0x27d601b8e16d,0x191a6b9f4b,0x191a6be83b,0x2edbd74c089b,0xb757817203a1c,0x191a59cb2f,0x27b6cb5a80ea,0x192e260287,0x27b6cb5a80eb,0x12ea887cd7,0x2979bbed245c,0x3545c7c0e63df,0x27d601ca748b,0x1ded0995f387,0x2979bbdbabfb,0x3545c7bfceb7e,0x27b6afb6d816,0x19128259b3,0x27b6afb6d817,0x12cee4d403,0x27b6cb7fd462,0x191a6b23ec,0x27b6cb5a49b4,0x27b6cb5a499b,0x11594402928bd,0x1ded0995e54a,0x192e4b55ff,0x27d601ca6677,0x2bc05fe174a0,0x27d601ca665e,0x1159453e3e7b4,0x27d601ca664f,0x3220f8623b,0x27b6cb82551c,0x191a6b2581,0x27b6cb5a49c5,0x27b6cb5a49a7,0x2840872907ca,0x12eab05108,0x1ded0995e718,0x205f8ec19e20,0x1ded0995e6fa,0xf7d327a8def5,0x27b6cb5b10dd,0x27d60212f4ef,0x1ded09de73eb,0x27b6cb5a7835,0x27b6cb5a77ed,0x27b6cb5a776c,0x192e25f909,0x27b6cb5a776d,0x12ea887359,0x2e9d8c2901d27,0x2a3bec0054c4,0x2980b2e50b0,0x2979cfa7d840,0x2e753a1ea06dc,0x3545c8fc917c3,0x27b6cb7fc958,0x27b6afa55330,0x27d63d1d959f,0x27aa2c8067a3,0x4f4e0d526b8f,0x27b6cb824a11,0x27b6afa55341,0x1ded48deb948,0x1dc1344be844,0x3545c7bfd1952,0x27b6b1a652a4,0x27b6b0f21e9c,0x27aabaeb14a6,0x1dc1c2b693a2,0x21ac6c90010,0x27b6b0009cd4,0x2e90abd879ac,0x27b6b0002aec,0xb1c475d36664c,0x27b6afff9af5,0x27b6afff6d0b,0x1912caeea8,0x27b6afff6d0c,0x12cf2d68f8,0x3545d991830e3,0x2e9d8c27e99ba,0x2a3bebeed157,0x2980b1ccd43,0x2979b3f2eccf,0x2e75386351b6b,0x27bc748badd7,0x3545c74142c52,0x354563076a6a2,0x27b6aff2d4e6,0x27b6eb09f92a,0x191a7f1394,0x27b6afa55317,0x115944017a549,0x1dc1344be676,0x27aa2d7abdfb,0x27aaa71edd45,0x194dd57ac7,0x27aa2c80678a,0x11594382ef130,0x27aa2c80677b,0x64bae6367,0x27b6aff0542d,0x27b6eeff9dd8,0x191a81944d,0x27b6afa55323,0x284087178456,0x1dc134c196aa,0x1dc1aaf4b794,0x130e2d99c4,0x1dc1344be826,0xf7d30bf3e871]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelNA s13_T 6 s13_d_6_4 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 871 [0xda69c50c494cd2b3a7380bd0f888b9f6,0xc6d860d10d6cd4bb9b6d09d0f825f00d,0x1f7a35ff50c8cd05cd1f0f792b2b15f,0x8b6dc0d4cd70f6678dc0f2e6cb6ae8d0,0x8b8ad7d890f9668ad7d3821f57d8884b,0x8d1a0271c101a0008271c8ad7d18ad7d,0xd18a9cdf0df0d8f8df96acd1f96f966f,0xcd0bbcd88d9f8a39839393398a8bcdf0,0x1c24f6dad021f6b0dad5b29f0dacd0bc,0xfb2df7db2d1becd51ff7d51f29888b17,0xa65f65f2b24fdcd12b24f2b24f880b41,0x11d896460c71f0089360c693260c890b,0xa55d11d18a11d88a11d8932d19d8945d,0x932d39d32d874d1a055d101a01a065d8,0xa3885fffd8875ff974d32d65d1f932df,0x5fda83965d49bb55d29891f3a0dd9cd8,0xf89a1f57d57d8a5f1ddda1dada694bda,0xf45d0ddab75f45d45d791e9bda89daa1,0xd79f30310db5fc1f30db1fc5f1b5f0b1,0x5bd7975d0c5f01b85f020d0007979063,0xb75d8e5f0095f45d2e011f7979d5f11f,0x1f64d39d66629d06974d6a85d21f1a60,0x8900f8382bc1f059d90f19d70f6673d7,0xf89e1f39e6d492969d0b36a4f088dd1f,0x6d02f20d4dd020dca3dd830df1f6b1e1,0xa5dd884bf1f68d1fd8df5f20d79d93d7,0x6b3dd6e6d81fe0f6969796bd36dd12f6,0xf7db33a0aff0d338806f393945f39396,0x3bcd29f9f22f29888dd3a133a3a06f16,0xd49f9349fa1c836fccd49882b8dd291a,0xa99d3a9dd9b498ddd94b316f46f31b9d,0x1d1a2b3a31d31dd948d31db9d31da9d3,0x91df983a91d2be93bd91d42f91d8c9d3,0xa9d3069da6d52f3297291af33af29c9d,0xd922f298856f29babdd33984af7bdd29,0xf296b62f884b56f66fd9bbb9d8029cdd,0x26f349c9dba6a4929addba82f92fba7a,0xa2f389d749fb32f3659d4cd349ddd749,0x86fe9fb42f498498afe936f49886f1b3,0x1dedd031d66d8b149b2f96f498d1c2af,0x2911a66d2931d66dfdd66da6f8393969,0x1edd4991dedd8aaff9edd88cd1c1a66d,0xda34d2bda2bda34d6934dcd1cf9edd49,0xa3e1c79a6f8661e1c0881e1cda34d46f,0xd7bdb6f0fddc2f04e1c00dd4f00d98d3,0xd86d679dd1ca8deacd1cc2fcaf90d90,0x2fa0da0d8bdb9aafd2fb6d9af00d6cd0,0xd30d66d6b19e1c3a6b13a9e1cdafbafd,0x6fdafdbe1fb0d1edaf3aae1cdaf10ded,0x60c3a8989ae1c3ade1c89430c899af8c,0xd8dd8166d66dc6f66d1ad9d66de6f3ab,0xeddedd010cf9f6ff9eddd6fe2f10ed66,0xd2bdada34d895b34d45d0ededd9dd0b1,0xd10d1beaf30d88eaf34d99dda0e34d2d,0xe6f30d8f1cbb10dd6f17f30dc6f18945,0x9d0f1faf1ccb30d5ad3a9f1c3afaf00d,0x2bf90d1bf1edbf1c893a8bf1c30d40da,0xdb9d030d88002c31d90dd9d881bf30d,0xbf0ed302cf2f1ed27f8b31d2ed8302c3,0xa17f00de2f10d891edc9d6a81a1edea5,0x86bf10d27f40d32f6c1fbb10d37f87d3,0xd57f91da0df6f888bf10d47fa0d8bf89,0x10d03f86bf2f10d42f610]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := decSt W_tab 405 [0x27b6cb5a3f25,0x27b6cb5aaec7,0x1ded09d1f04e,0x27b6cb7fc978,0x27b6cb7fc95f,0x191a6b5b48,0x27b6cbdc640c,0x1ded44e9065e,0x191a6b2416,0x27b6cb80c4d6,0x27b6cb8019fa,0x191a6b5e6e,0x27b6cb7fc950,0x12eaadc53c,0x22b093604737c,0x27b6cceab241,0x22b09360473a5,0x15ed66a341e,0x1ded0984a118,0x27b6cbe1657e,0x27b6cbe1658e,0x191a6b6198,0x1ded0984798b,0x27b6cd1a3e3a,0x27b6cb824a08,0x28409ae3bbae,0x1ded48deab0b,0x4f4e0d3be6be,0xf7f25e0776a9,0x192e4b7bf3,0x27d602067162,0x27d601b9f2f0,0x27d6026a8e3a,0x4f4e87f0d31d,0x27d63d1d878b,0x192e4b4b15,0x27d63d1d8772,0xaf7525512a,0x192e4b9871,0xfeae931,0x27d63eab73f5,0x27d63d9d25e9,0x192ea7e5a9,0x27d63d1d8763,0x325c4b834f,0x27d603ee7e3d,0x27d87b3fcd88,0x22b286c63166c,0x22b0f79a1f92d,0x15eea24e809,0x27d601b8fab8,0x4f4e0d3c25eb,0x2b87ff57b654,0x3e41e85b240,0x68115035b8874,0x27d602b0a276,0x27d6d7899dcd,0x192eace71b,0x1159453e3dcb1,0x4f4e0d3bfe5e,0x27d8c6787f29,0x115ad46a4f9b8,0x27d60203f099,0x27d641132c10,0x192e4dcba5,0x27d601b8e179,0x4f4e0d3be6d0,0x4f4e0d68f210,0x4f4e83fb2e70,0x32604127fc,0x4f4e0d3be6dc,0x42e7ad70d4b48,0x27b6cb82797a,0x27b6cb5a3f12,0x284087292113,0x27b6cc7a294a,0x191a6ba0e0,0x29cb2aed07a2,0x2efb295fa4e6,0x191a6b0c52,0x191a6b910e,0x27b6cd605276,0x1ded4929ba65,0x12eab07566,0x1ded098553dd,0x1ded0984c8a5,0x12eab0462e,0x12eab04610,0xf7d327d0df72,0x1deed102de75,0x12eb737e53,0x368283cbc9fad,0x1ded0c259c4c,0xb9d15c80f6c41,0xf7d327a8d41b,0x205f8ec19328,0x1df19d884136,0x1ded09e876cf,0x12ea8879ad,0x12eb5a7719,0xf7d327a8d3fd,0x1df03d220111,0x294efbb2a4dc,0x2c8f42c2b8a6,0xc6c4199ffac2,0xc78649b32b31,0x281af17063fe,0xc7ddfc507adf,0xc7344441f0ff,0xc7344c233907,0xc64642c1614d,0x196629f0ff678,0x2c1e425a08dd,0x7159c4c2f86f1,0x8ad6e8ca4886,0x2814ed282726,0x281af1666263,0xb2d88445706e,0x322c97b1a57a5,0x322c97b105658,0x8ad7ae9c66c0,0x8bbe7306eae1,0x8bbe72fce994,0x8ad7aec47250,0x8b3539f3df59,0x8b3539e9de0c,0x8ad7aefb8236,0x8ad743b909fa,0x8ad743af08ad,0x8ad6b523e0e0,0x8ad6ec92ece2,0x8ad6b523eb9e,0x8b34ab5ec0c7,0x281af951b6c2,0x8ad6a54fdccd,0x8b349b8ab1f6,0x281ae97da7f1,0x8adce8edb162,0x322d0a45a2b0f,0x294e21ec43b8,0x281af166634e,0x2a258fe86a368,0x323b768c4af30,0x323b768baade3,0x295024a9e38b,0x2b494764460e,0x2b494f4f8f63,0x5c4ab55366447,0x294e79086a96,0x28a4c0efe084,0x2a2e2ce10209e,0x1a1bbd5881,0x1a1bb858a1,0x294de28cf909,0x1aa01baf4f5,0x28a4c0efea75,0x28a4c8db33ca,0x27b6bf795c10,0x196629f10013e,0x28a4b90724f9,0x27b6afa54d3f,0x196628f3bf26d,0x1966f1676f5e6,0x1dda3eacaca4,0x1966335906923,0x322cfa2f66661,0x322cfaae1afb6,0x322cf9b0da0e5,0x281ae98f2cd2,0x27b6afb6d1f9,0xbc5d3aca610e,0x281af1707b34,0x281af977416b,0x115947f7bf162,0xbc69c2056487,0x27b6bf9ee692,0x27b6bf795c4f,0x1dda3ebdab3a,0x281af951b6b0,0x29cb2ae56c2e,0xbc69c2056637,0x3682830b3b129,0x281ae9cb2ff2,0x115947f71f015,0xbc50b789f3e2,0x27b6b1ec66dc,0x27b6eb09f30d,0x27b6afa54d7e,0x1dc134423a95,0x281ae97da7df,0x29cb2adb6ae1,0xbc50b789f592,0x3682820dfa258,0xbc5d4ab26a94,0xbc69c2416f8b,0xbc69fd58859b,0x36834a81aa5d1,0x27b6bf7b9e86,0x1dda40f2f135,0x1dda7a10cc4e,0x1dda3ead104f,0x319325280b6e,0x1959bdd4f7,0xbc69c1f447e2,0x1dda3eae1882,0xbd57db29c380,0xbc6be0667900,0xbc5d4a8d1f05,0xbce71a165d0e,0x3682830b3a631,0xbc69c257f60c,0x77187fe6b6,0x3688c6a8c0141,0x3682830b3a73d,0x10c03acb3662b,0x10cbee7001ff9,0x10cbeeee16801,0x10ba50c30e872,0x1dbc1687f7d96,0x2cc763f72288,0x8212e79b92278,0x10bab834cca3e,0x10bab8347ca5e,0x10bab47e32477,0x10c037d2fae0f,0x10c73bb93da60,0x10c73c37f23b5,0x164d5c609715a,0x10c02fa96f8d8,0x10ba51ffd1f81,0xb27466249661,0x10ba51ffd2a5d,0x10ba50c30f309,0x10bd0e57f9ace,0x1df9a093829f,0x10ba4fc5ce438,0x10bd0d5ab8bfd,0x1df990bf73ce,0x1dda3eabebea,0x6339081b5693]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelNA s13_T 6 s13_d_6_5 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 566 [0x80212c0112c03212ca1d08012c669693,0x729296a9bf1e09bf8f1c294dd005f080,0xdabf000729bbf09f1c32902f00abf300,0xd52f79d0c6d3cd79d697cd22d10f3a1,0xbbf49dbf75d5ddcbf4900cbf20daf1c8,0x12c6abf1c4abdd0e4f66aaaa3d96d49,0xc6b2d4e1c64af2e689f6812c8812cb2d,0xf0fa9f20d6979b4db4f37dd1e0aa2e1,0xd8686693a12ca12c20dcf1c80d5af7dd,0xa0080296adbfe9d883ed75de9dd6d085,0xbf0029f12c8ebf2bf39029022c0f12c2,0x2ff1d56f3e1ca22cb8d888888322c6ae,0xfe22cecd2a00fbf0009bd0c22c0b22cc,0xf002c080013f0d980922c0077f2ed062,0xf294b30fcd8cd2e80c22c0422c802923,0x9b20d0022c13f000d929f1d833f3bfb6,0x2c53fcdd20d35ff50cabd29fbf0a22c,0xbbd0b23fba8bebf881b1b77f06dd0cf2,0x87f932cf1d87f0522c302c6a82feb0ea,0xc4fb2d61f822cb2d322c04b291a8622c,0xb22cea83cf1a2cfcafb2d66f6b2d1cf,0x3cf0222c0ba8e32c1a06af101a01a00,0x7cf4bf142c76f20d01f20d7acbd296cf,0xcf0eb09bba77f8342c5b029e22c0b6cf,0xcf7a6a27f2a7af6e8d06a7a26ddbd298,0x6aeaebdba5ed80bc2d6a8eb5edeb63f9,0xf349d0d66693666ba942ceaf2f6a92f6,0x3901e3997f3969d0d6037f0ddd069020,0x8496669607bf0a2f69079fbd3606bf39,0xd8491bf9d47f39494986ed4a849f3d49,0xcd688ed6942cd2f686f635d6a7f667e,0xa7f6db57f68af861cd3e6db03f0b2f66,0x6dbe02c6bcf3966acf66b7f1e68ed666,0x894bf98a370c796dbf02c696f86640f6,0x73f8a9ed11d18a32d897911dfb83accf,0x79ed3a7f983f32d73f1f983f1a09ed10,0xcf0a28c7f396bdbb983f5bb91094973f,0xfa8a8d7f6ecf393e60c7f393900e39d]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := decSt W_tab 405 [0x26f4a33c58ae,0x10d9ad7b2581c,0x10bac84ab9a2b,0x10bac84a69a4b,0x10bab47e325af,0x29ae1eda5d97,0x2b4f8b01cbbf,0x2b4f92ed1514,0x5ce944d6ae54c,0x29abd971fdf9,0x3369c55164c3d,0x1a5721fea4,0x1a571cfec4,0x207f7f5ca54,0x27b7bce286c9,0x27b6bf795c36,0x29542e15d326,0x1f6b35e15222,0x1f6b260d4351,0x1dda3eace8c2,0x2abea3c351272,0x10bab400beee6,0x10ba4fc6e6936,0x27b6afb6d20b,0x27b6bf795bf7,0x10c41a6930140,0x27c336f1d5ae,0xbbad6e869920c,0x10bb183a96caf,0x27c336f1d584,0x2d6a41f6b682,0x27b6afa54d26,0x10c4196bef26f,0x27aa2c766509,0x10b98792dfc0a,0x27aa2c7664df,0x10ba4fca7eb9c,0x27b6b1f1684e,0x2d6a41ecb535,0x27b6bf7b2e33,0x27bb63604c78,0x1dda3eac8517,0x27c3372de0b2,0x27c339d42416,0x2f1a834d073f,0x27c33a8fda49,0x3193249f17ee,0x10bb183e2f6f9,0x27c3392c73ab,0xc6c3833b0e2a,0xc6c3833b0fc3,0x2834007021fc,0xe402052544fc,0xc64ec87bd0f5,0xc64e75554ec4,0xc64d30a68f61,0xc64d30a690fa,0xc64d30a18f81,0xc64c7e739da6,0x1955c32eb7,0x1955be2ed7,0x70ccf6d863,0xc64ccda98728,0xc64ccda485af,0xc6c38324944f,0xc64ccda70cbc,0xc6c383271b5c,0xc6c37b3bc6ef,0x4b9193b830172,0x4b9193b83030b,0x8bea4c5592b8,0x8bea4c559451,0x2b560a08f767,0x2b55d68a9ac5,0x5d87d459f6651,0x2ad27e1cffe2,0x291778e4f77b,0x2ad242bd5b38,0x2ad24a9ea340,0x27b6bf7951e7,0x50860e950d0e8,0x28155ffbcebf,0x28155ffbd058,0xb38e2d1d957b,0x28d09a489532,0x28d0a229dba1,0x27b6bf795c12,0x1dbc1687f8861,0x28d0a22c62ae,0x27b6bf7be31f,0x1dbc168820f6e,0x1dbcddfe67d09,0x1dda3eacafce,0x1dbc168a78744,0x4b91f63691314,0x4b91f6b4a5983,0x4b91f6b4ce090,0x283407dbd974,0x27b6bf8d6815,0xe4012b72fb00,0x2834d5ad407c,0xe40da2d7689b,0x27b6c1ca7a24,0x1dda3ebe0d50,0x5e2663dd3f269,0xe40da6d7102c,0x1dda42bdb4e1,0x5e2663dd67976,0xe5535ec50b80,0x5e272b53ae711,0x27b6bf7ba804,0x1dda41a4a484,0x1ddde912bc44,0xe40da2c64bf6,0x1dda3eae2200,0xe4012b5f2319,0x5e2663dd3e771,0xc6a4312771b5,0xc6a43127734e,0xc6465697a620,0xc64642c16be6,0xc6721c1013ab,0x1df9a09382a4,0xc64642c3f2f3,0xc6721c129ab8,0x1df9a09609b1,0x1dda3eabebef,0x6339081b5698,0x1df9a2a10d6c,0x271a38ed7ad4,0x28173f16a47d,0x2bc6979e0137,0x68adeb95078ab,0x2c2ac995143f,0x7296e3c9888fb,0x2814ae5c8587,0xb2752c1ebfe3,0x27b79949bf9a,0x27b6bf795c38,0x291bcd8c1fed,0x1f32d5579ee9,0x1f32d55a25f6,0x1dda3eacebec,0x252b9825c8945,0xc64c8672fda1,0xc64642d577f1,0x27b6bf8d67ee,0x27b6bf795bd8,0xc6e2dd237a1d,0x27c336f1d58f,0xbe27ac93b9620,0xc652ba39e58c,0x27c336f1d589,0x27b6c186e6a1,0x2d7d0ccf4795,0x27b6bf7be2e5,0xc6e2dd26012a,0x27c33af17d20,0xc652be398d1d,0x27c33af17d1a,0x2d7d0ccf492e,0x27b6bf7b3487,0x27b6c163dc7c,0x27b6c0c3ae3c,0x1dda3eac540c,0x27c3372de093,0x27c339de26fa,0x27c63eefdd93,0xaf79095afa,0x27c33a9c5de6,0x27c54186b253,0x3193249ee6e3,0x27c339e0a7b3,0x27c6765edf09,0x8ad6cb4642d3,0x1dfd4311a213,0x27b6bf7a06db,0x164d5c60a2701,0x8ad6e89d3d8c,0xb274428502ac,0x2815307816a3,0x28153078183c,0x2815307316c3,0x2814adc8dcf1,0x28856edc4324,0xb34301bb512f,0x28153078169c,0x288576c79755,0x164d5c6097c25,0x28856eded50d,0x288576ca1e62,0x164d5c60c0332,0x288566f38884,0x27b6afa54d2e,0x164d5b6356d54,0x27c336e050a7,0x164e23d7070cd,0x1dda3eac91bf,0x164d5c609a088,0x164d5c6317b08,0x8ad6e90b5b50,0x2815541ae0b8,0x28bdcf65f65d,0xb37b62450468,0x1be0693b84c3a,0x291790a6d389,0x291628554af2,0x8ad78b62bb05,0x291628554a11,0x28bdcf65f746,0x249cb22adae35,0x8ad7538f9cae,0x8ad753859b61,0x8ad6b523e0f3,0x28bdcf660139,0x28bdd7514a8e,0x27b6bf795c23,0x1be067fe20552,0x28bdc77d3bbd,0x27b6afa54d52,0x1be06700df681,0x1be12f748f9fa,0x1dda3eaccab3,0x28bdcf7010bc,0x1be06800a05cf,0x2814add2ea74,0x2814b5b430e3,0xb274525869cb,0x2814b5b6b7f0,0xb274525af0d8,0xb280c9bf5e73,0x2814addf6246,0x8b2e5fec6b97,0xb27466249646,0x8ad6e8b3c20c,0x8ad6e8b3c3a5,0x8ad6e89d3d2f,0x8ad6c8f017f1,0x2814adc8e81c,0x2814c9806878]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelNA s13_T 6 s13_d_6_6 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 152 [0xaf90df090fcf1009e7f8afcf11d18a8a,0x9d52c30dfb9b98fcf77f90df32de7f1f,0x8a0ad11d18ab1d0eb30d30d89e52c292,0xd11df91ad32df6d1f91ad0900ad10f6d,0xad1ad32d080ad11df908a11ad32d080a,0xad11d2f93b8adadab900d7f94b8aa9a,0xf90d90d2df68a8f7fd9d9f7f71ad32d8,0xbf7f29fd09562c8fd0909dad19301c2d,0x91b8a71f2662cfa1af7da9562c509090,0x9d69b974db910965d755d7790919df97,0x5a88762c39d262]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := decSt W_tab 405 [0x2814addf6e11,0x2814adc8e79b,0x2814c9806844,0x27b6d3459321,0xb2746624a12c,0x27b6d3481a2e,0xb27466272839,0x2814adc8dc86,0xb27442846f8b,0xb2a01bd2fae8,0x1df990bfca89,0x281504ea032d,0xb274664ca00f,0xb2fe19f69294,0xb2fe1a0d177b,0xb27442863401,0x2814addf6165,0xb27466249619,0x8ad6e8a23cfd,0x8ad6e8a23e96,0x8ad6e89d3d1d,0x8ad6ad389736,0x2814adc8dcb3,0x2814a5e01ee8,0x27b6afa549c5,0xb274428457d0,0x2814adc8e7bd,0x2814adc8e904,0x2814adc8e7c6,0x1955c33b63,0x2814adc8e789,0x1955be39ea,0x191a599403,0x2814adc8e78a,0x70ccf6e376,0x1955c0c0f7,0x191a5c1b10,0x2814adcb6e97,0x70ccf96a83,0xb27442845311,0x2814a5e01a71,0x2814a5e01a39,0x191270c6a3,0x2814a5e01a2a,0x70c50e1616,0x191c942bdf,0x27b6afa5a3b7,0x12ced39fa3,0x2814adc90be8,0x2814adf0e66d,0xb27442cf626b,0xb27481dc16d4,0x27b6bf7950d3,0x8ad0855ca002,0x8ad085529d1c,0x8ad0718665c8,0x8afc4ad50d8d,0x1df9a0938284,0x8ad085552429,0x1df9a0960991,0x1df990bf73b3,0x8ad071865b05,0x12dea74cbf,0x1dda3eabebcf,0x1df9a17c38df,0x213ad54024e4,0x15011c12ea,0x27e298c7f8c0,0x27e298c803d3,0x8ad6c8fa25b3,0x8ad6c8f022cd,0x8ad6b523eb79,0x8ad6c8f2a9da,0x8ad6b5267286,0x8ad6a54fdca8,0x27e298c7f8aa,0x8ad6b62829e3,0x8ad6a54ff1b2,0x8adce8ed76e8,0x27c336e06d08,0x192244d270,0x191a646c3a,0x1dda3eacb7b7,0x6339081ba88f,0x2a93ba4da302,0x27e298c82956,0x27b6d3506b5f,0x27b6d532949d,0x191a646c41,0x191c46957f,0x27c336f2bdca,0x1dda3ebe3cc6,0x694c7c55b3262,0x694f38ad3accd,0x27c336f22791,0x6339082d2d9e,0x2a93ba4da309,0x27b6d3599f06,0x27b6bf8d67b2,0x27e298dc0f77,0x1df9a0a78e73,0x27b6afb6d1d4,0x27e289057999,0x1df990d0f895,0x1df9a0938266,0x27b6c07d9a07,0x27b6afb6e6de,0x27c336f1f1d1,0x1dda3ebd70c0,0x27b6bf795b94,0x27c336f1f1b5,0x1dda3ebd70b1,0x115944802f9ad,0x6339082cdb69,0x6339082cdb5a,0x28408721859f,0x1df9a0bb8141,0x1dfa3713ea43,0xf7d31bc7f0ee,0xf7d32f9e1e8d,0x27b6b3b67965,0x27e28d05212a,0x1df994d0a026,0x1dda42bd1842,0x63390c2c82eb,0x1dfa3713ebdc,0xf7d32f9e2026,0x1dc13442000c,0x631ffdb16ab5,0x1df9d0172f64,0xf7d32f941d40,0xf7d31bc7e5ec,0x1dda4101f58b,0x1ddbda742e63,0x191b3d4a89,0x1dc1346348de,0x27c3374466d2,0x1922451168,0x1dda3eabe878,0x319324cb6f01,0x1dda7e0392fc,0x1ec857e1b326,0x63390868e65e,0x633947731a0d,0x642721513a37,0xf7df932ee596,0x6339081bbeb5,0x27c336e10e04,0x1dda3eac8d00,0x27c336f29313,0x1dda3ebe120f,0x8ad6ad4cae2e,0x8ad6b537f783,0x8ad0719a71d3,0x27b6bf8d67ce,0x8ad6a56161a5,0x8ad061c3dbf5,0x27b6afb6d1f0,0x8ad6b5496999,0x8ad6b523eb77,0x8b6d0be873ff,0x27c336f1d54b,0x8adce8fedf6e,0x27c336f1d569,0x27b6c0621214,0x8ad6a9610936,0x8ad065c38386,0x27b6b3b67981,0x8ad6b5267284,0x8adcecfe86ff,0x27c33af17cfa,0x8ad6e0b1f3c8,0x8ad6a54fdca6,0x8ac3de836ec9,0x27aa2c7664c4,0x27b6b1b2d63d,0x27b81fdf909b,0x8ad6b5242dd9,0x8ad6b54969c3,0x8ad6b5a6044f,0x8ad6b7c01fae,0x8add244f7975,0x27c372426f70,0x8ad6b5ab05c1,0x3193249e7b4f,0x27c338ede19a,0x27c4a71a9bf8,0x27c336e0a280,0x319325208793,0x27b6bf795129,0x28408f02cddb,0x1dda3eacf240,0xf7df932f37da,0x4a5473743c6b6,0x319325370e14,0x1dda3eac0033,0x27b6bf79c0c7,0x1dda3ef96a4e,0x27c3372deb62,0x27c33792083a,0x31939f64d51d,0x27c337d81c76,0x27c336e0b56c,0x27c3372b6a99,0x31939b6f3070,0x27b6bf79bf32,0x1dda3f5b067d,0x1dda3f0ff0cf,0x1dda3ead4484,0x694cdf5228a73,0x27c3376c78c3,0x27c336f2278f,0x319340d8084e,0x27b6bf795c3c,0x28408f02d8ee,0x1dda3ebe774f,0xf7df9340bce9,0x2a93a6777569,0x27b6bf795c71,0x4a5473743d1c9,0x27b6bf7acf4e,0x27c336f1d5f0,0x27c3393e03cd,0x27c33782ff44,0x319340ee8ecf,0x27b6cf6dfa0e,0x1932397bab,0x27b6cf6dfa0f,0x12ee9bf5fb,0x27b78d68d193,0x27b6bf8d67b0,0x115944021b33e,0x1dda5e747c83,0x290902c79af6,0x27c356a8fd97,0x11594481705c9,0x27c356a8fd88,0x1f75d6f974,0x27b755f9d01d,0x27b6bf8d67bc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelNA s13_T 6 s13_d_6_7 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 247 [0x55d88aed895a11d8828f19db9b900d77,0xbbedfa5a65d1b0b4df15a881baed45a,0xdfa8932d0b4b4df1898985baed48900b,0x72c0b2b38ffa474d1b2b5df140984bbe,0x39d9df29d481b93ffa18df8df0989892,0x488b72ce9f762c81f409048f2088848f,0xa88bdf249d2ad88182c85f08f88bdf5,0x59395a18f28f2f9482c482c409395939,0xbddf0bcdf8782c8a398398cdf770c39,0x2c791f59cbe9d98a0baedb0db0d3dfc9,0x9ceda0da0d90d8959d38fa9c3de9d998,0x4da3fb1d1e0d5f07b975dc97b62eaf,0x9005b444fdffdf081b982c058f0b82c,0xda969d9df2285db9d6d6ea1b090f82c2,0xdd92b3a31dc3dc3d59a988888882be6,0x5b4929ba192c39b3fa0d9b83a91db3f9,0x3b3f9b]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := decSt W_tab 405 [0x28408721924b,0x1ec857f5ca44,0x1dda5e747e33,0xf7d31bdbfd0a,0x27b6eb076ef8,0x27b6afb6d1d2,0x115944017b058,0x1dc14ff9644d,0x28081eb69bbf,0x27aa482de561,0x1159438406feb,0x27aa482de552,0x6675be13e,0x27b6eefd13a5,0x27b6afb6d1de,0x284087178f65,0x1e256a1fa06c,0x1dc14ff965fd,0xf7d30c05672c,0x27b6bf7a2145,0x27b6bf9eda33,0x27b6bffb7473,0x1dda7a0df951,0x27b8672f2612,0x1f200a7f0dd6,0x8ad6b523eb67,0x1158e0465740c,0x27b6c00075e5,0x1dda3ebd6d87,0x27b6bf79bc05,0x27e298c8035b,0x191a638a43,0x27b6bf795b96,0x27c336f1d557,0x28408f02d8ba,0x31934055e46a,0xf7df93406aa5,0x7b43213152804,0x27c336f1eeaa,0x3193405613c5,0x11594482877df,0x27c372434016,0x192245a2e2,0x27c404c34756,0x31f116eb14dc,0x2a61898b47e1,0x234fe99d08b45,0x27c40cae90b0,0x2b68a16336eb,0x1159a7bddedc3,0x115944802f9bd,0x31934055fc0a,0x27c336f23a7b,0x1159448035a2e,0x1922453da2,0x1159a7bddedb4,0x1dda3ebd5437,0x27c376381f02,0x28b150163f2c,0x31934055e47c,0x31934082efbc,0x31934055e4a1,0x31f75a889a8d,0x1aa4106f17cff,0x27c336f1d53c,0x27b6bf79e395,0x27b6c0d031e0,0x27b6c04b8b93,0x1df9a0938257,0x6770cc8e781b4,0x1dda7e039e19,0x1dda3f94971c,0x1ec857e1be43,0x1ddc5d1e73c3,0x1ddb8b435bf2,0x22f13e7c85b2,0xf7d31bc7f109,0x1dda3ebec993,0x27b72e59e582,0x27b6b3b67963,0x11594401a3765,0x1dc7a36d7cb2,0x2872a02c2411,0x27b09ba1fdc6,0x115943c40177c,0x27b09ba1fdb7,0xcbacff9a3,0x27b72a6440d5,0x27b6b3b6796f,0x2840871a1672,0x1e83645a1d5c,0x1dc7a36d7e62,0xf7d310050ebd,0x27b6c02d8480,0x1ddabd606fdb,0x27b8672f27ab,0x1f200a8194e3,0x1dda42bd1518,0x28408f055fc7,0x319993c9fccf,0xf7df97401236,0x27c3b594f0ef,0x27c453f6abe7,0x325b98609d2e,0x2a61898dceee,0x234fe9dd032d6,0x27c4c2d4aed3,0x2b68a165bdf8,0x11594480580ca,0x319993ca146f,0x1159a7fdd9545,0x27c3b19f4c32,0x28b15018c639,0x319993c9fce1,0x319993f70821,0x325554c3177d,0x1aa410af12490,0x191a63cae7,0x1dda4350b17e,0x1ec857e44550,0x1ddc5d20fad0,0x1ddae10339f0,0x12df0dfb66,0x22f13e7f0cbf,0xf7d31bca7816,0x27b6b056f1ca,0x1dc1aeea55ed,0x27b77d8830e6,0x1e1f267095ac,0x27b6b09d0606,0x27b785737a40,0x1dc13441fce2,0x28407f2ec9e9,0x9f5ab0caf61,0xf7c688c4fa00,0x27aaa71ed701,0x27ab458091f9,0xab7b78997a8,0x28efe4696945,0x9e95ceec70d3,0x27abb45e94e5,0x28fc6ba474a7,0x11594382eeaec,0x9f5ab0cc701,0x1158171627d0f,0x27aaa3293244,0x280e62429c61,0x9f5ab0caf73,0x9f5ab39bab3,0xab173ec11f7,0xa87ec720f1d8,0x27b6b0095b63,0x191a59c801,0x27b7fc3cc686,0x1e256a5922d2,0x1dc134da9790,0x1e256a0e1b78,0x1dc2a46837d3,0x1dc1d28d2002,0x12cf376588,0x1fcf5fe59e61,0xf7d30bf3e238,0x770af8845855,0x27b6bf79c10c,0x1dda3ef9d777,0x27b6c2812ede,0x1dda3f5d7c23,0x28408f02feae,0xf7df937c75a9,0x27b6bf799e06,0x1dda3f267291,0x27b6bffb749d,0x1dda7a0e3bc3,0x1ddb0c8ebb3f,0x31f116d9917d,0x27bb7f17cd33,0x20789156bbca,0x27b6bf7a293e,0x1dda3fa3905f,0x1ddb147a0499,0x1dda3eabeba2,0x1dda4002b229,0x6339081b564b,0x27c3374466c0,0x1922451156,0xf7df932f020f,0x1dda3ead4943,0x848ded1f22647,0x1dda3ead4619,0x3193254391b1,0x31f75a771599,0x319494d131f4,0x1aa4106dff80b,0x34ed4feb4627,0x1dda3f0fec10,0xf7df932ee5b1,0x3193c2f61a23,0x1f56726901,0x33a1504e9882,0x83ef5d9bda542,0x27c3379203c3,0x31939f5dc4da,0x27c336e0515f,0x27c3372b6622,0x319324a047ae,0x31939b68202d,0x27c404c36d4a,0x31f117271fe0,0x27c40caeb6a4,0x31939f53695e,0x27c80253329d,0x27c336e17344,0x31943db50b16,0x31939f536c88,0x3196d6e91c9e,0x27c3375af3a5,0x1159448851295,0x1159ab72e87bb,0x27c404c389c8,0x31f117543336,0x27c3375af396,0x1f5688ef82,0x27c92b4a714c,0x27c336e1f03f,0x32d8dc9de262,0x31f116d9918f,0x341e989d0a56,0x311c2bc1d9f1,0x2f465c9baf16,0x27c336e2ac82,0x4560bed06be49,0xf0f207dd658b2,0x27c336e1c588,0x3194ac930e02,0x11594488a1407,0x27c336e1f1d4,0x32e563d8edc4,0x5f644a5a3e91b,0x27c33837333d,0x115944805546e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelNA s13_T 6 s13_d_6_8 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 196 [0x83af4b7b3fbbbae9d941d8868f630c49,0xa979ac3d68f3929a0e390ad0bbdda30c,0xc294592972f2962f8c3fa9c3da9c3fba,0xd1c0b692c892c2b82f792ccdd292b392,0x6d8892f41d7afd3f3b1b192c459d52c0,0xa888bb3f0b6aa0d90d1ed5b3a0b8b2ff,0x98e3fd92c2393e60a92c39200e395bfb,0x96b68f209b9c7f09ded41d2b09e92ce,0xc1be3ff3f209d7fb9b9f92cf92cb98b9,0x3d2005b41adb9a12c1dbf1a2c8888212,0xd3f244ed1a2c88f0a8e9d88f0e1b090c,0x46a0b8c22c40b6a0a8ebf6a0b67f0b1b,0xf6a53f41dbabac9443f41dbaba8813f4,0xc3d886cf4ea5edba80c]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := decSt W_tab 405 [0x1f57652f1a,0x1159abb242c67,0x1168895024c91,0x319664157505,0x33d9b0d84bbb,0xf22f26e3f5abc,0x319324cb6f2e,0x31f75a7731f7,0x1aa4106e01469,0x9f5de86e661,0x319326f48eb6,0x1f560fc634,0x31f75ac224d7,0x3193249fd8f0,0x319324a0c4a9,0x319324a0c63e,0x28408f02cde9,0x1dda3ead4ad8,0x848ded1f3a1f7,0x1f560fc7c9,0x1dda7e03932c,0xf7df932f4e00,0x3b77c69bf1663,0x1dda3f10547a,0x1de052c315b0,0x1dda3ead47ae,0x1dda7e03d22e,0x12decf567c,0x1de056b8ba5d,0x276b94170c26,0x2771d7b491d7,0x1dda3eac3468,0x1dde7f896d3a,0x27781b5256d0,0x1dda3f105150,0x12dea7b7f2,0x3b76ff258ec3b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelNA s13_T 6 s13_d_6_9 := levelStepA_fast (nl := 478) (nx := s13_x_5) (decHints s13_P 54 [0xba24ba3a2ceac2d6a88cf41dbaba24ba,0x7ed241dbaba85ba0a20b6af9d6a41dba,0xf9a0b1bf92c3964a2c66b7f15d668ed2,0xd3f1bd92c2596bbc]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ (s13_d_6_3 ++ s13_d_6_4))) ++ ((s13_d_6_5 ++ s13_d_6_6) ++ (s13_d_6_7 ++ (s13_d_6_8 ++ s13_d_6_9))))
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s13_l_6_0 s13_l_6_1) (LevelNA_append s13_l_6_2 (LevelNA_append s13_l_6_3 s13_l_6_4))) (LevelNA_append (LevelNA_append s13_l_6_5 s13_l_6_6) (LevelNA_append s13_l_6_7 (LevelNA_append s13_l_6_8 s13_l_6_9))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 2197 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := decSt W_tab 405 [0x27b9c39fc183,0x27b8a293cc2e,0x3ed43d69f43cda,0xdba5a1377b3722,0x3ed5dfff0de83a,0x29864b01f59b,0x3ed5dfff0de83b,0x1f9d52cd7497,0x139b8c0d58a5ead,0x4193ad5deb441f,0x4196bc461e0ad1,0x2ac5bb824fcf,0x2973783e1b33,0x297380296488,0x27b6bf795151,0x4193ad4a150b74,0x2dd6a9dd497d0,0x9ebfdc04018c5a8,0x27bcd792c3fe,0x645862b932de3,0x9ebfd42ffab9be3,0x64586337e7738,0x139b7815d8055b5,0x40920415218b87,0x778dea84588b211,0x3f9a50e96fe67d,0x3ed41d8555d28e,0x168b5da3787f765,0x139ad46fe37540d,0x3ed57581f9a20f,0x139b7112e8c21ae,0x139ad283657a0aa,0x3ed41d8555d267,0x43fa197aa28355,0x2af7d86e7d57,0x3f68b6fefa6cf1,0x3f68b712c6a452,0x2814ae2a770c,0xdb9be2fbd6a697,0xdba5cbf40b279c,0x3ed43cd7696e93,0x3ed41d8555d22b,0x3f197c4ec5593c,0x2f6beba3b53c54,0xdba5a0a4f068db,0xdba5ad2c2b7438,0xdb9bc433f6f334,0x3ed41d8555d247,0x3ed4f8297591e7,0x289e75699f48,0x3ed4f8297591e8,0x1eb57d351e44,0x27b6c1706019,0x3ed562b72110fc,0x3ed41d8555d229,0x1b72389759e1483,0x2f3b396ece6f20,0x27c652bc14f4,0x40eb41e0690927,0x3ee8ca19de8c18,0x1b72396870d08f6,0x3ee8ca19de8c09,0x32876d9e1865,0x3ed41eb242b576,0x27b6c09921f3,0x3ed50b0483c14e,0x3ed41d8555d235,0x3fae15c869f414,0x1ddc060241d2,0x30b2f3a279ddf9,0x2f3b396ece70d0,0x18810fb8da83137,0x3ed43c58ffed03,0xdba5a02686e74b,0x3ed4302c8b9917,0x27d6787fa678,0x3ed4302c8b9918,0x1ded804b2574,0x139b7684ef3b870,0xa0b58c887c2e8b6,0xdba604bb2ffb1c,0x404ca5b24d24ab,0x4f6127d468f3107,0x3f734f5c07f2bc,0x3ed4bfd8bfe2a3,0x12a0039deb19414,0x1a77806f1faf309,0x1a76c3c12433eb3,0x3ed5ae491e758f,0x1a776a82f66fc60,0x1a76cbf37327b5c,0x3ed4bfd8bfe2b5,0x139b70430d2de1b,0xc64656d8ac37,0xc64c7ebeb2cd,0x139b70483ae4c37,0xc64ced51a004,0xc646a9b41a54,0x421481f895d160,0x2ba0fa0b9702,0x29c4e747e816,0x29c4ef292e85,0x421481e4bf98b5,0x35e3f387f2511,0x27bcdb8868ab,0x659581c0632d3,0xa0b586455cbd5b5,0x6595823e77942,0x407449931f28bf,0x3f68b712b01dd1,0x4ade160f2438cf,0xdb9be36271c6de,0xdba5cc5aa647e3,0x3ed43cb3d0a764,0x3ed4bfd8bfe27e,0x3f1a1ea22f698f,0x2f6c8df71f4ca7,0xdba5a08157a1ac,0xdba64f7f95848b,0xdb9c6687610387,0x3ed4bfd8bfe29a,0x3ed4bfd8c2748c,0x286624b681ed,0x3ed4bfd8c2748d,0x1e7d2c8200e9,0x3ed4bfd8e56baa,0x3ed4bfd8bfe27c,0x1b72389dc3934ca,0x303c07659a426f,0x3fe9984c0c7e6d,0x2e6b1e1267e3,0x3fe99810aa5f67,0x1b72438da771949,0x3fe99810aa5f58,0x133556469ebb4,0x3ed4bfd8e7ec63,0x3ed86b770c3823,0x3ed4bfd8bfe288,0x3fae162f05145b,0x303c07a4f20632,0x2228cacbc47f,0x303c07659a441f,0x188119de112418a,0x852bb6695e03c,0x27b7a52aa0ee,0xd2aec366a019820,0x852c1965d2d41,0x27ef33d93c86,0x3f2dea47199e09,0x27ef20034f9a,0x27b6bf799c80,0x3f2d412d5e182e,0x76fe811da48a,0x28856ee64463,0x2814adc8dca2,0xdba5cbf3a98d32,0x2f6beb094bf2a2,0xdba5ac91c22a86,0xdb9bc3998da982,0x3ed41ceaec8895,0x27b6bf798178,0x3ed41ceaec8877,0x2f3a45263cd886,0x27c3372de03f,0x3ee7d5d14cf57e,0x3ee7d5d14cf56f,0x3193250c81cb,0x3ed41ceaecfd7a,0x27b6bf7950e7,0x3fae15c80859aa,0x1dda3eac89d6,0x2f3a45263cda36,0x18810faf33ee785,0x3f2d414134050e,0x27ef33d93c7b,0xdba5d87303507e,0x3f2dea47199dfe,0x3fb39aa873912e9,0x3f2d412d5e06c6,0x27ef20033e33,0x3f2d412d5e06e5,0x27b6bf798b19,0x3f2d412d5e06c7,0x76fe811d9323,0x197c8a0937c2c00,0x3f2d42130f1cba,0x27f005b45427,0x197c91138d811b7,0x102652db8387b,0x28856ee64433,0x197c8a07fa5f354,0x19817afe0c04844,0x3f9a7c304f44c9,0x139b73c756b7ffa,0x3f2d41a43119ce,0x3ed43122137c48,0x3f2d4289d86900,0x27b81bf3ed34,0x3f2d418c6f3dc0,0x300609fd6374434,0x3f2d6d12976366,0x3fdfa2acf9cde9,0x3fb39723a7b96ec,0x3f2d412d5dcc46,0x3f2d607f7168b2,0x3ed42fc598dfa4,0xbc40b51e19c6ce,0x3f2d413993d13d,0x40cdb23eaae464,0x3f2d413a24fb27,0x27b6cc407f5b,0x3f2d413984cce7,0x300609fd63ec65f,0x3f2d41413b8714,0x27ef33e0be81,0xdba5d8730ad284,0x3f2dea47212004,0x285fd93ca438,0x284401fbfce6f,0x3f2d41393eba4d,0x27ef1817ba59,0x3f2d41393eba44,0x27ef2be3f1b1,0x27b6cb5a3e97,0x3f2d41393eba45,0x76fe8cfe46a1,0x3f72d86b2d3f45,0x3f7349108924fc,0x404cdda3f8d4f8,0x3f72d84f6bbd44,0x12a58bb334f7de5,0x139b76872556fbb,0x3f72d8ba5e1cc9,0x284405f129714,0x3f738e1bf0adac,0x28a4e49caabd,0x281b15092c41,0x281af951aba0,0x27ef200303e1,0x3f72d85757069a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelNA s13_T 7 s13_d_7_0 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 1844 [0x591943d441070d4241379078b1595919,0x8a5d160d60d53d54113137960d78b159,0xb30a94d1a0e2945541512b53d414da18,0xd0e49f922cd263d0b12783d1a970c294,0x919598f2d18a4d183df92cd491b3f943,0x893d9999532a4d12fd1799999692b595,0xd50980358822d3a0b3b993d879198f88,0x39259359179390e5972d522d294b35c5,0xb8b494903d22e3d592f3d5a3d3959339,0x23241790069059591b10988b4d491b3c,0x485b9b9b3d3a0b3b909791b924409099,0x134b59361d10a0ab3d294b31b0929455,0x93249f90a291a61d4593daf949593509,0xd5d59804d395939932179393959c4d15,0xd11dfa11d109f2d461d895ac4d413109,0xbd5d490bd4d4759304d0978814d11d61,0x970c0931d22d09093a5932495299b3a1,0xb924d31d30dd92a7b3d31dd9d909970c,0x4a7b4d2be98b92cd2cdf4db9b991de4d,0x5d40933959267d3591793924d91d4be9,0x948ad409072dbaf5d4923195937ad13f,0xba16d29429a987d577d42906d2b40295,0xdba9bba4a2a83d0b0e6a06dba97d0a0a,0x35913497be4d33959359594179394924,0xb97bf4d0e495903d39fcb8b495936959,0x26d17636da11703003d494a9ad23fdcb,0xa2aa929292a8029a980d9a7d1a008017,0x8496c1d178c3d1ad9293b791a1ad9292,0xc949494a49849c949c1df965fdc1d68b,0x131036d31c3dbb9b490b79bb9b494a4a,0x3b1a4171da186fd1bbe917501731736d,0x5a5adada7dada5a5a99117792e9c1d0a,0x797fd3893b0d0e8938989da8aad5a7fd,0xad9a9cadd9b7d8b1ac1d7898bad89f0d,0xdc1d71ae7dd9badd9793bd93bd93b1a1,0xc7dbb79c9c1d8bf9c1df9c1dc979aac1,0x22e1796fd301c8b1595919da1aae7de9,0xd7beb739dad899b3939888fd1dad3b57,0x7ead5d908dd9758fd1a501a7518d3908,0x8f9eade918d4b7f96f9f92e92f7d0b12,0x3909b3939244102b2721179408b15959,0xad905dd970a01a45541539605d7beb7,0x1aaad17793907fd89da151d41417100a,0x8d07bb0d172e955b7bb0dbbe981a4b7d,0xdab90d297a305d48dbad2980298048d0,0xd494984949fad6a0d63bdc7d39600daf,0xd1b1711726d19afd3bda0d49aa318d3b,0xb14e01c4004d9a7da9ead41dbbe917c1,0x1de7d1ad9bb4d9cad8b1a51a28d40904,0xaa7a83d6ac3deaea28d41d38d0aea0a4,0x1d1759e9c1dc1d17794fd41deaafd41d,0xfade91f934ff96f9c1df96aa5fd1779c,0x40909922472008bbe93bf920b38de9e9,0x48522440909921921792069059591924,0xa0ad9296b19d909098029290ea945454,0x4819459441bd198bfd409042b4002e40,0x19bfd29ab3919554f5b556d509041904,0x9b497b1949c984b0bd6b5864f5d9296b,0xd045afa41404874f409041900440b56d,0x90b9b0bd58d2c90bdfd269f2b405a4df,0x40939195943939268d19591795969595,0x590425d42b4054d4a9456dc915d5815d,0xba78d79f0a0aba4bd4454d878d0904a9,0x493b219c941d0ebac94ba41dbbba9b0e,0xb497b1984f9b4949c92bd7b195b24179,0xf5b264d88b4962c95bd9b496b5c94bd9,0x9cfd88d1b5bd864d279f9b490ec94959,0xd5a9999298d5a6bd0e994199908a4f41,0xf19a929419419498d73998bd276d887b,0xa9a9b4f19896d3bd9296b190a29a9010,0xd59b8d3bd9296b19a8d29290eab39219,0x9b497b1949491e5b2bbd59abd286d29b,0xf8b39592990e399942b394192991b96d,0xf8b390e59ebd59393919dbd19cbd59c4,0x3959199919217939599b399943959820,0xcd3893724bcbd850b20f535d59fbd8b,0x796970d3f70c31b18881cd3138937783,0x70d79690e0b591970d2b3970d3931969,0x70d60f250f1b1080c0cd6970d697970d,0x88a6d1195950f7cd3c0d198870f6b70d,0x9ca3cd10b40f17969992b3b1cd997b18,0xa2a3bd9a0f100d89b0d591591a9f1796,0xff9aa4ac9e93b4b159179b0f580f1a7,0xd3970d33f70c13f4f893180c0330f99,0x96970d6970d70d3970d39370d35b70d7,0xc888b9f70d70d80bf4f605f310e70d7,0x301888e0f1893380cc0f3905fc0d3328,0x63b15fb6d3e990399480c0995cd09930,0xf9933680c39335f363580c8886cd9999,0xd105f0e9969996999393939999399901,0x9b0e396ca398889cd999935f304cd1e8,0x7393968acd393961271c39171c399b39,0xc3a3abcd17b0d45f1d51c893a780c391,0xcd3a0b34b5b6cd3a3a40d3a892e3a780,0x29fcd32941f29ecd0308003dcd3988c,0xd294b34b11f1ad0f29292a802929880c,0x93963933983955f39399b393909d29cc,0x1f29d9f39393f0f0e3929293929980c3,0xd68819d65b8cd49849a80c396865f396,0xf491b3f9d8d494a4982e49a80c494974,0xd73039975f019530339d029d00b3b31,0x9b396999985f3881f73494a4ac998f74,0xe990190030dd0356549d39394b569655,0x93a3a73a3a88895f99996999981f91f2,0x54b59b39588a1f3a0b31b49d740d73a8,0x9295819b5f5a1f3939359d3929539396,0xdd68495639c5f52dd294b35502980581,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decSt W_tab 405 [0xbc95ab1692f6,0x4193e5be74f758,0x41945663d0dd0f,0x43ab09fdd0adab,0x4193e5a2b37557,0x488a2cff3c5b3f4,0x1a7c5409fa69dd8,0x1a776313e8c48e9,0x10bdd8090d3c9,0x3f2d422ad0f8c8,0x1a7763228293cc8,0x27f01d763035,0x1a7c5e9a58c36c8,0x1a776a1e3e82ea0,0x10c4e25ecb980,0x3f30c72e17b7be,0x1a7797ecae64885,0x2b3cc0333bf2,0x1a7763122cac6e8,0x1a776312ab6103d,0x1a775f8ca2c5d23,0x1a7c5408bd0652d,0x3f2d412d5dcc86,0x139b78180c6850d,0x3f9a7c4bff4359,0x3f9aecf15b2910,0x40923c6d685c1b,0x3f9a7c3047c43e,0x1690efddf8ff189,0x139b9126827f14d,0x4214ba591f8499,0x42152afe7b6a50,0x4505e3ecfe515a,0x5547328a3972bc9,0x13a064bf235d379,0x139b73c911b7e8a,0xc67eb7214ca6,0x3f2d42072e2eb3,0x139b73d5715a854,0x27eff9d36620,0x13a06f4f81b6c69,0x139b7ad36776441,0xc6ef5c7d325d,0x3f303d5e8e3a88,0x139ba004dec00f0,0x2ab2f0a9bebc,0x139b73c7563ff6f,0x139b73c7d4545de,0x139b7041cbb92c4,0x13a064bde5f9ace,0x3f2d412d5dcc8b,0x40748184cad90c,0x3f68ef57413d85,0x3f68ef574dc122,0x2814d170a664,0xdba5d88ebad114,0x3fdfa2b4e51743,0x3f2d41413404f0,0x3f2d4141340689,0x3f2d41412a03a3,0x3f2d412d5dcc4f,0x3f2d6d06ac7414,0x3ed43c4cd3eb06,0xbc40c1a554d230,0x27ef33d93cc9,0x3f2e0ff88240ba,0x407481a08259c7,0x28bdf312c181,0x3f68ef72f8be40,0x2814d1822b73,0x3f2dea62d11e94,0x3fb39aaa2f0937f,0x27ef33d93c5d,0x27ef33d93df6,0x27ef33cf3b10,0x3f2d6d06ac7426,0x27ef200303bc,0x3f2d6d06ac7433,0x27e298c7f867,0x3f2d6d06ac7415,0x772a5a6c0071,0xdba6493416b6cb,0x8b798b422c3f,0xdba5d873035060,0xdba5d8730351f9,0xdba5d872f94f13,0xdbf4e7dbfeed58,0x44043ab7a936d8,0x407e6a7cff5a11,0x407e6ae7e2b6de,0x28c436ab45c0,0x3f2d41413404e9,0x27ef33d93c56,0x3fb3a1b484c7936,0x284e2fdb7e03e,0x3f2dea47199de0,0x3f2dea47199f79,0x3f2dea470f9c93,0x3f2dea4efae5e8,0x3f2d412d5dcc89,0x3fdfa2a10edeb6,0xbd4c27f98fc5e0,0x3f2dea47199dd9,0x401bc18c05b651,0x4404ab78bc9d4a,0x2afe1c0c0308,0x407edb3e12c083,0x28c47df0d9ea,0x19c4a1319c,0x42db5e62957eb4,0x285fd9352214,0x285fd93523ad,0x285fd92b20c7,0x3fdfa2a10ede97,0x285fe1166a1c,0x3fdfa2a10edee3,0x27b6bf7950bd,0x3fdfa2a10ede98,0x1295ff4ce6af4,0x3fb39aa872f117e,0x3fb88b9f034afc3,0x284401fb84c4b,0x284401fb84de4,0x284401fae4afe,0x2844027999453,0x27ef1821bbd3,0x27ef1821bbdc,0x3f2d412d5dd750,0x27ef20030ebd,0x27b6bf795ba3,0x3f2d412d5dd751,0x76fe811d63ad,0x27ef181a4c75,0x3f2d412d605e5d,0x27ef200595ca,0x27b6bf7be2b0,0x3f2d412d605e5e,0x76fe811feaba,0x3f2d411d89c87f,0x27ef102effec,0x3f2d411d89c89e,0x27b6afa54cd2,0x3f2d411d89c880,0x76fe714954dc,0x27ef1821bbba,0x3f2d412d83557b,0x3f2d41fb4d40ac,0x1b723c1cde4e517,0xbc40a2436d2a14,0x3f2d4da5125c0b,0x27ef200334b5,0x3f2d4de026eb0e,0x27ef20288ce8,0x3f2e937097ff93,0x27ef200303ba,0x1b723c1d5c62d26,0x27c336e0504b,0x3f2d4da4c4cbf9,0x770af8845855,0x3f2d45f8dd3706,0xc30136411a834ba,0xbc40a2436d5b1f,0x27b6bf79819b,0x27b6c0beacca,0x3edbb2db8032e7,0x27b6bf795126,0xc30132bb8ffc9af,0x3ed41ceaec73d7,0x1dda3eac0033,0x3f2d412d5dfbb4,0x27ef1821bbb9,0x3f2d412d85d634,0x3f2d41c3de3f36,0x3f2d412d5dcc59,0x3f2dcafce74974,0x27ef6f3de279,0x3f2d412d5dccf3,0x426db29e9821e2,0x29fd47d199af,0xbc40a243b8396e,0x76fe811d8810,0xbc40a282c4edd7,0xbc41905ca30e01,0xbc40a2436d2bc4,0xbd1a9b208940c7,0x778850a6d5d0,0xbc40a2436d2c5e,0x5e18d3ea7282ffa,0x3b76ff257ae3e,0x3f2d412d5dcc3e,0x27b6d40b3f50,0x8ad6adfe4e78,0x27b7e8708f20,0x1a4b3c10bd,0x27b7e8708f21,0x14079e8b0d,0x42dab55cafe5c4,0x2a424b4dd905,0x285fd935220d,0x2a423777a059,0x27b6bf795154,0x42dab548d9ad19,0x424729c993975,0x197c8681f1c7aa4,0x101c2579a2719,0x401b1886201d86,0x28856ee64458,0x3f68b7126509dd,0x2814adc8dc97,0xdb9be2fb750c22,0x3ed41ceaec7712,0x3f197bb45bfe23,0x2f6beb094be13b,0xdba5ac91c2191f,0x27b6bf7a7844,0x3ed41ceaec7710,0x2f3a4526215093,0x27c338b450fb,0x3ee7d5d1316d8b,0x1b72395eca3addd,0x3ee7d5d1316d7c,0x319324f0f9d8,0x27b6bf797fe3,0x3fae15c808599f,0x1dda3ef6de82,0x18810faf33ed61e,0x197c8e55f90ec0b,0x197c86895ef8dac,0x197c9a78f9c9a4f,0x197c8687e2db19e,0x3ed431714459cc,0x197c869cac7ba62,0x27b86b24cab8,0x3ed588585b87de,0x197c8681f1c4024,0x197c887712fdc90,0x197be9e78fb5b8c,0x3ed42fc598dfd8,0x197c8682b52451b,0x197c9a78fa41c7a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelNA s13_T 7 s13_d_7_1 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2163 [0xb1f491b34a4ac94984949c94975d6c1f,0x99009999083a5939999e5f9919591b88,0x19029999e1f41988885d9999a6dd6d99,0x39f5f59998883dd999929909f1f1e994,0xc99f9f198886dd9999523cd5dd692b59,0x919210af179999969999939591999fa1,0xb7dd5b5b95b4b4b85d788816f9999699,0x6d5985592bb79d5b2394b69d4b259855,0x9d09195709add10922f0988add76babe,0xf136f88836fe9aaaabb39300d3709998,0xa995ada22f09e9597999999d4b19592a,0x1988c9d5ab9d5a36fa9d7b1cd5a095a5,0xb299152f893af30f5a419017b15a89d4,0x9add7b40f597b1595a2af884af5abdd2,0xe7b15a46f99d1988cdd5a72f3b5262f7,0x9991b17b16af17926fdc1c6999f59190,0xa5b5394b3b4bb9d893880d1c5a76f5a7,0x929b56ff95b24b32f9b15927954bcdd1,0x97b10919303995cd01909b42f159155,0xf109eb52f5cdf2d8929da4f2b45a0447,0x6f459995ba2f2999976d8888886ffaa2,0xcbfda94b8af4544cd1c7590977b2f038,0xaf0089af409042b40044a6f0bd6b58d1,0xc0e996991e1c1e99019480c09999b6db,0xad6db6dbaf6bd2b45a05aa9d098882e1,0xc49919405a9998dd6f9988888b6fa9df,0x30e99088e6f5a99999a5ab6f0e99de1,0x2e1c5a0971e5a888e2f99996b9dcaf99,0xc419d2f458f1c5a4882be2f5a99b985d,0x1b2be6f990ac9dd1fc6d7bd0588889f1,0xcf0fa8d9afa9030c28202c48002c487b,0x86d8584b6b1b2bd9d9932f9e1c69d3e1,0xb0ed994bc2f8cdaafc9130c85888f2f2,0x5f02c58803f8547f535f5924b3b6b1b2,0xc2c95b23b7e02c739357f3591903f59,0x2cd6f8bd75a7b14b193999901f991968,0x12c01fd5f8985f8bd112c1bd5a230c01,0x1e99419089d41988888889bf16afd6f2,0x59593925aabf99288e9d5a999925addd,0xbf35999bbf0e59f12c567f390e59012c,0x2f12c2197595dbf5b81967f5a773999c,0x599999d191ba12cc9595592b812ca959,0x790e993959199999e8debf2b59022c2b,0x5a5a62f5a888322c99996999321222c1,0xc62f47f722cfdd5dde8debf89ebd022c,0x1139d89dbd7b1199d5a11d8988888822,0xf118877f89e22c7b118bffdd11f5f6b1,0x4b822c5a7999932b591959599722c833,0x9393996999998853f5a999903f19995a,0x5a8885ed999957f3072f4b922c8900d3,0x99e02c7096dd322c895a5a75a795a791,0x1f20ffbd5b54555413f5219882b5ed5a,0xb1b2b53f99cdd5ba22c1a097dd422c01,0x97cf1921797986cf695919b22c595a81,0x3b0b1b2b0cf99f02c82f12ff61c441c5,0xbb9622c621f35d259c2d588cf5933f59,0x49267f3a2b2b0b1b2b63f995b24bfbfc,0x9de0d3929a59759759359339390e599b,0x7f39263900d3900d669942c1e39599af,0xd2b9b940db98949dab791b91b939689,0x57a50952a50f8d0a555a7fb9b90b97fe,0x31e5938ed594735943359350a81bf9d8,0xa92919441919acf59b7f730e59de1c33,0x929819f9d53fd9d90e29b7f4a90bcf19,0x9d9d39391e599a591959d97393ccf3bd,0x9a63f0edacf599a73f199ed3b5b39591,0xcbe99b1e498edc9c98ed49c7f9a83fc9,0xede2f0e3a890e3a00d893a8ccf9b497b,0xd802980fcf38038033988d7f3a7397f5,0xb0e399b39e7f29d7f29536ed87f08d90,0x90df29dcf39593eaf29291e396393397,0x981e49f6d68e52c61cf07f49396d52c3,0x91ad0970970980becf49c9318da0d494,0x7f0b57fb2cf22d30dd9d909d9d9f7f7d,0xb9662c7d9562c89092df7917091dfd9d,0x928fb988762cd9dcfd95970bfa1f2ed9,0xdb1f0e8b9e9e9aedb98b62cb94cf17fe,0x94df5b1959195932b8becfe9c97b4d10,0xbed999919735dcd19bed594093919453,0x438f509045905df2a54055445b556dc9,0xf272c38041fa0f2929192919029ecda9,0xf830c8196df819d993f291ad32929a7,0x50b5295457dfa9ced56b7bbcf555fcd1,0xa8dfe9ddedd929a959529a95b529550a,0xa0b38fc948f0a9df2ed0a5cf96dced50,0xed6b7bccf6b5eadea72d6a09d930cc9b,0xf539b72c55939559c9bed9929919791d,0xfb0f395939695939c72c52df3959593b,0xe59adf29562c33939239198b17939555,0xda959bdf5662c3959593955917939690,0x2c8082c342c24bfb8d2bdf559f72c23e,0xb5f61f64fbaa30cc9bacbb9adf615dc7,0x9259245932f2f5b229beb9b7b9edc959,0x65f19abd59eb08f391925927f0e39195,0x2bbd258f599cf6bf1b9b98cf37f59656,0xb73f8599819198571f9bd819b30c24ed,0x9592b59179599b392ad219597bf55ab7,0x49782c28cdfc2d2482c5b2c2d59528f3,0xb23b5bcbbbcbacf59c1f19d2a3f28edf,0xc2d2c9cfd2a3fcbb9b9203d675d655d5,0x3f525b275d65dc82cc9b30c2b82c2ddf,0x3d674dd82c0b2b782cc97bab7bbb8b8,0x22ad4edc95985592bbbbb8bc7f59cbb9,0xc5a9999c1dfdf7b1fdd17999931e9919,0x68fe0dcacac1dfdf17ca30eca1988f82,0xd90e29a9a9c1d392c174b36b19c1dc1d,0x8c3fd9d92929a9a978fd929a90bb3fd9,0x792cd9d92929a96b193bd9d92e293ea9,0x92cc1d9b0e49c9c9d3fc1d171b37b198,0x2cc1de9c1d4949c9c9792c9b49c9c1d1,0x8fe99b4949c97b19c9e99b2e493ec9a9,0x988d92c5a999925ac92c1e991921b2b7,0x5a999981927b19bf1799999692b59591,0x95f3f509502955b819529192bf72cf3f,0x94b259195179296959191a2c5d9296b1,0x2c22adf92c598588f5d9296b19e92c52,0xa2c9b497bcb88b49849495b2c9c2d23a,0x96a2c40a0ad9296b1929a95a2c0a0b81,0xc92ca2f4887a2c5a9999191999499399,0xfa5aa4f115a09e3f411d896bd6a2cfdd,0x2c719591976d5fdf88aa2c11d5a5a11d,0xf92c2adc9192c1b5bf3f4b3f47bdcbf8,0x1941794694459194190a68fca2c86d8b,0x392cea2c68d19da2c409019a9400268d,0xfa2c4a9496d1a2cba78fc9da2cc910f5,0xc25d50b2c0904a940425d42b404a94a9,0xa792ca9a8fa9692c2b2cc3f1bfa2c1b2,0x2c41dbabbba9bba0b2cbaba0aba4b2c0,0x959594179593b2595941d0eba2a9ba89,0x922199bd59195d3f2a8fe93919592391,0x24b2c9b49c95b249c2d64d88b496abd4,0x424093015b2c3893c9bbdc2dc97ba92c,0x60d2b393931969796960d331b16b2c19,0x80c6960d697960d60d796960d60d5919,0x141796999887b2cc80c60d60d1b1546c,0xac9ab2c0a8b2c1a7a2a9b100d1b21594,0x930cb2c39003ab12179bb2c29b2c6aa4,0x1db2c8]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := decSt W_tab 405 [0x197c8682b4340c5,0x197c8682c157d79,0x27b6cc728dcf,0x197c86832f9faf2,0x197c86904d512c3,0x27b7a5322319,0x197c8682afd2e2b,0x101c24faea33f,0x197c8682afd2e22,0x101c2637ada97,0x101bc1fdd54e7,0x27b6cb5a3ecb,0x197c956209cd052,0x197cd532de8f005,0x2ca1ce46005b,0x197c8cc510951d6,0x197c8cc58f49b2b,0x197c8681f1c4052,0x1985d0eaa2fcf67,0x3f729ff6cd53b3,0x1a8507b5f1c9d37,0x10ba5f1e23861,0x10c35176ca176,0x1a84ffe1eaf7372,0x10c351f57eacb,0x197c981f9eb7829,0x197cc65248717bf,0x2bb3c4e42815,0x197c8e55f896b80,0x197c8e5676ab1ef,0x197c8681f1c4090,0x19884b28b01d37b,0x3f9a43d79f57c7,0x197c96f2f12e716,0x197c8c60d75cd6b,0x197c8c60d825108,0x101c28b184932,0x197c86832f278ce,0x197c86832f27a67,0x197c86832e87781,0x197c8681f1c402d,0x197c893f86ae7f2,0x197cd59718675b6,0x197d2253620d13a,0x197c86904cd909f,0x197c86904cd9238,0x197c86904c38f52,0x197c8681f1c40cb,0x197c9dff8079597,0x401b1957fb3532,0x2ca811e3860c,0x27b7a52aa0f5,0x27b7a52aa28e,0x27b7a5209fa8,0x27b6bf795121,0x292e9864a5ed,0x1f45a03024e9,0x101c24fb8a4c2,0x197c8681f1c4b2e,0x101c25799f7a3,0x101bc13fc71f3,0x27b6bf795bd7,0x101c24fb1355b,0x197c8681f1ed23b,0x101c2579c7eb0,0x101bc13fef900,0x27b6bf7be2e4,0x197c8680f483c5d,0x101c247c5e8d2,0x101bc04286322,0x27b6afa54d06,0x197c8681f41c959,0x197c868ed0bb48a,0x197c8681f1c402b,0x197c8681f1c4070,0x27b6bf7950c6,0x197be8b9e4ebed2,0x3ed41ceaec431e,0x197c87496d0cfe9,0x197c874d1e55eec,0x197c9ba62567371,0x197c87496833fe6,0x197c8749683402b,0x27c336e05081,0xb26305d55f7ae,0x197c8681f1c401b,0x101c88b63669b,0x27c336e0507f,0x101bc142470d6,0x27b6c0d7b404,0x2bba0881adc6,0x27b7364c9e15,0x27b71e8ac207,0x3ed43c58beda4c,0xdba5a02645d494,0x3ed42fc598fd94,0x27d6118d0af5,0x3ed42fc598fd95,0x1ded195889f1,0x27b6d34f8930,0x8ad6ad429858,0x27b6bf796e80,0x192244f01d,0x27b6bf796e81,0x12dea76a6d,0x283400318fe4,0x3f9a43eb7d124b,0xdba61d5acf911f,0x28d09a500aaa,0x2833ffedfc68,0x3f9a43e380457b,0x283413a8b04c,0x3f9a43e380457c,0xe401373fd1d8,0xc64c7eb9afbb,0x139b70430994d7c,0xc646569f1b98,0x27b799513512,0xc64c7e852095,0x139b704289c80ac,0xc64c923fd479,0xc6464ea24ec9,0x3ed6a87ea98dac,0x3ed43139d55856,0x6bcbbe04c50abe1,0x3ed4b3c858249b,0x3f198f05dbb439,0x3ed4303c6c2d1d,0x3ed42fc598dff2,0x3f0665c03c7e49,0x2f58d5152c6161,0x3ed6a8e991ebeb,0x27b85b4e3804,0x27b833b5c942,0x6bcbbe0b7390a20,0x27e30f9b45d9,0xdba5a0912e32c0,0x27b7364c9e09,0x27b6bf7950de,0x287f332a0691,0x3ed4d8e735f931,0x1e963af5858d,0x40cd79f9d12fbb,0x2a8d5af89c96,0x28f62ff9aaac,0x28f637daf2b4,0x40cd79e5faf710,0x2173739ba836c,0x3ed6b505e4990e,0x41a77f4668fccf,0xdb9bd6d34b7222,0x3ed43024aa510f,0x3ed42fc598dfbd,0x3f06402a8b5c23,0x2f58af7f7b3f3b,0x3ed6b5590b1b3f,0x27b86339815e,0x3ed4b4c5c14fdb,0x41a77f998f7f00,0x297fff8327db,0x3ed43cabe55c6a,0xdba5a0796c56b2,0x8ad0d097cc26,0x27b71e8ac1fb,0x3ed4b35184d742,0x27b6bf7950a9,0x3ed4b35184d70a,0x28599d78e46b,0x3ed4b35184d70b,0x1e70a5446367,0x1e5aa748a36fe,0x27b837ab6def,0x1a9a76ef8c,0x1e5b09c703bfb,0x30060677d8ed90a,0x1e5b0a4518403,0x401b187e34d407,0x3f68b712768d32,0x40ff06d2d7b4d4,0xdb9be3075ffb53,0xdba5cbff947c58,0x3ed43c58beda40,0x3ed43c4cd3eaf0,0x3ed42fc598df97,0x3f198e8f0866a8,0x2f6bfde3f849c0,0x3ed430caf7556a,0xdba5a11fb95b14,0x27b7c4d7c656,0xdba5a02645d488,0xdba5a01a5ae538,0xdba5bf6c6e81a4,0xdb9bd6743a00a0,0x3ed42fc598dfb3,0x27b6cb643fed,0x191a638a29,0x27b6bf795b8d,0x3ed42fc598ea98,0x27d6118cf7f9,0x3ed42fc598ea99,0x1ded195876f5,0x27b6bf798961,0x191a638a23,0x2979bbe5a22a,0x3ed41ceaec5108,0x27c336e05e69,0x3ed41ceaec5109,0x1dda3eabdd65,0x3ed42fc599108c,0x27b6cb64577e,0x3ed42fc598dfae,0x27b6bf79509a,0x3ed42fc598df95,0x1b723898127693f,0x2f581918e2aafc,0x3f05a9c44057f7,0x27d611b277bd,0x27d6df72600a,0x3f05a9c3f2c80d,0x27c336e05055,0x2bc054007b86,0x3f05a9c3f2c7f4,0x1b723a8c7501662,0x3f05a9c3f2c7e5,0x4f6717b25441,0x3ed42fc5990ef7,0x3ed42fc5c0eb16,0x27b6cb645913,0x3ed4305c0f5134,0x3ed42fc598dfbf,0x3ed6a22f2118aa,0x3ed42fc598dfa1,0x3fae15d3f348d0,0x2f5819192dba56,0x1ded19807772,0x1dedafcedd90,0x2f581918e2acca,0x205f82e0a506,0x2f581918e2acac,0x188110dcdeb3ea3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelNA s13_T 7 s13_d_7_2 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2856 [0x6960d3960d39360d360d3960d33c0d33,0x2c60d60d6cb2c31eb2c00e60d796960d,0x2e06909b39393990390363c2c03888fb,0xc2c893a3917395c2c004c2c09963001,0xd4c2c3a40d3a893e3a7c2c17b0d6c2c1,0xe808dc2cf8d00293988888c2c3a0b3ac,0xd2c666385b8c2c294b31a1c2c292a803,0x4b9c2c81b365c2c62c2c64a668496361,0x949393393d2c398392d2c39399b39396,0x92b39393634d2c64bac2c393930e3963,0xd2c005d2c09919866903b21790069005,0x77d2c523926d2c6585509bb95d2c49d6,0x78d2cb9893b7b92008d2c099269039eb,0x2aa9802929a90002b9b99d2c3a0b373b,0xd2c695b2c5919fafa0a0a9d2c294b32a,0xcd2c0e09bd2c4b1b1792fa179097d2ca,0x910930363c2c0122cd2c2150939bd2c,0xfa888dd2c109fa4fa89fa3c2cfa5afa7,0x390fd2c20a1e2c73b76ed2c9add2cfa,0x217940592b39059420a5b93959709093,0x7999932b5919593e2c002e2c0993863b,0x8903939306900884e2c5a9929a19995a,0x2e2c895a5a7791098e2c007e2c992630,0x946959199e2c09097e2c2b23b7098d2c,0x22459ae2c40904e2c20a00c4f1952417,0xb2228be2c40905e2c2a942b40040fbd4,0x338880b6e2c2cbb93e2c65c2ccbd35d5,0xc8fe2cf9d5e2c59ee2c599ade2c73259,0x81f2cd9296b19d9d91e29de2ca9a9de2,0x92199a6e2ce99b0e499a7b19c94919c9,0x939595919593f2c594b7393c91f2c9b4,0xc3a3a893a3a00d893ac92f2ce93922b3,0xe808f2c6ed0398884f2c3a7397f7e2,0xa0d6663663683b4f2c29a9305d90d298,0xf2c397b0e399b3962b5f2c492368e2c6,0xc7ed0909cf2c62b6f2c392360e39339b,0x2cd9a97b3d30d9d2cd9d909d9d909df2,0x927b99e2cb95b0e3b7b9003c3b788b4f,0x3b7b9203c09103c898ab791b97b5f2ce,0xa7f2303c0bc2cdbb97b6f2ce927b9b98,0xa2c819585179603c6959195518403c09,0x20abe2c2703c703c53b7bee2c85cc2c4,0xb48c03c2b4b03c0dc2ca94488803c544,0xc2c5a2c0a803c5b51a5e03c5a03c50a5,0x900f2c242b40005b4f03c3b7bfe2c55e,0x6afc2c0af03ca90a013c0a5b548541b0,0x9113c0a8f5b450a3b6b1f2c2a90aea0a,0x190a3b6b2f2c2a90a0d2c0abaa90a1a0,0x969592eb003c3849ce2c3661d2cab2c6,0x103c33939194b541792392d2cbb2c395,0x5b6b3f2c19221795693d2c25919592eb,0xd80c111313770d70d73170d70d1b1855,0xd73160d60d1b188513c170d70d88213c,0x13c160d60d84b213c11e80c313760d60,0x13c12b913c173da413c1213cda17388a,0x123c1ad9023c1a613c1ad9291f13c17e,0x178223c1ad9294b31ab13c1ad93e291a,0x9f9623cbbe9523cf9c13cbb9b491423c,0x991999223cbb9b491b3f9713cbb9b3e4,0x8a23c5a99998823c7b1723c17999931e,0xdcaca8823c17e0d7ca3ca30eca19ca8,0x9d90e290ea98033c174b36b1988d23ce,0x33cd9d92929a9a9233cd929a90bb23cd,0x3cd9d92929a96b193bd9d92e294ea983,0x23ce99b0e490ec98733c171b37b19853,0xc98933ce99b4949c9c9533c9b49c90bc,0x2b233ce99b4949c97b19c9e99b2e494e,0x6896daeb41089c33c1440b33cfa10794,0x904e10ed1d6909690939317b1798d33c,0x81d381d381d378a788043c1d1d8e33c7,0x8a81d798af33c8a81d381d3b33c8a81d,0xad979bb41a2b4400979109443c8a343c,0x91a043c1a1a2a092a3ad1a2a0901a291,0x243cfa633d616fa8543c7a1a3ad343c7,0x3cf9f94af9633df949bbe9f96fa743c6,0x9843cf9543cf933d443c79f94af94ac3,0xcddada5a01042d6b168b43c68943c167,0xf39310da8e43cda42dd43c6eab09091,0x53c0010053c67903e10eed0890690693,0x43c8a8af0d3f0d3f0df0d37253c8a771,0xc8a8353c8af0d798a1bd43cf0d3f0d3a,0x888853c1a0f43c01a0d3d1753c68553,0x2a1a2ac43c1a1a2a1a0d3d1a291a1ad9,0x849f9f96792e61ac53c1ad3d353c791a,0xc6c53cf96b8f796153c64a64af964a1e,0x13cdada697969213c370d3796970d590,0xda1413c8d53c82d41e182dd53c179693,0x91a1a513c56979798a8a373f53cda11,0xd439394f9f94aaa4a713c2a009613c11,0x790c3959163c2063c1b1379eb79b3970,0x463c409694697907969059198263c59,0x63c241212b414000163c1446563c4409,0x8a370d3770d7370d195946763c440906,0x591988863c890c70d1663c9a463cb33c,0xc4090863c14409002b63c14697947969,0x3c15b42a42b4040263c4d63c14144c63,0x8173c2763c2563c68f63c2e63c409096,0xc1c33cf94afed4ab9fedaa6fed363cc9,0xd1dd1d8b159192da1990bc63c8feda63,0x19773c8a5988473c1d1d373c5522e179,0x3c8a873c23d81d19a373c8a23d81d81d,0xc51a3ad873c15473c1a1a55b55b1e597,0x9f98bf98bf92c8d2673cf9ab1221da73,0xd3796960df9a73cf933d973c1c8d33df,0x3c11913c182de53c179b90c69813c360,0x7a2ab13cf9f9a13c26979798a8a373b7,0xb3960d398b4aaa4ac13c11c73c1a1a2a,0x8d73c59c90c39591b1594843c379eb79,0xc54b595d59fbb00cd2df73c95df73c01,0x83c55b90c95d183c21083c943c179b90,0x988483c8d2d383c411ed2d6083c14102,0xb183c463ca43c8a360d3760d7360d195,0xc50c7969591907d1688783c0a0c60d10,0x7d783c1483cb43cf907d07d1f9546979,0xe83c453b583c540d83c4588a83cc50c0,0xc1c43c1a2a0fd2a090fd7a00fdd73ca9,0x93c10b1644d66162bb83cf50c0fd883,0x983c1283c563c844d4a20b244de73cc9,0x42d193c220eda2a6dda1bc83c3a0c44d,0x3c1e23e1790408b1d4f4591928293cda,0x22e1220411122593c411eed1b2441049,0x93c9a59f0d22793c411eed89693cd7d2,0xbf0d19a693c9a1b193ccb8af0df0d198,0xa50a51f54393c1a9b152b99a9a993c1,0xa1ad3d993c10a0a1a0aa90a8b1a4a93c,0xdda04414089723c1b93c17969995a0a0,0xa738c93c923c24da823c22da10899951,0xd89da8f93c1bb193c663c8a463cd43c8,0x293c4e43ca23c12a3c179091a3cda100,0x3cdadafb393c1a4f43c1a009b23c0bdb,0x2d66697969d13c763cf9563cf9aa4ac2,0x33c6982d697982d796982d5919cb82dd,0x383c8a738886a3ccb82d7bc93c21516d,0xa7a2ad23cba3c100d1b212aa3c9a5a3c,0x179ca3c28a3c6aa4ae23c857a3c583c1,0x8ab73c8af53c8a78a73e37683cf23c12,0x74e30b3c59fa3c593337338da3c8a731,0x193a598881b3c7733159abd93c253c1e,0x8ab0d8abb5e3a3b8a5b3c8a33a7b0d19,0x43cd9291b3c8a9b3c8a7886b3c3a3a13,0x9a93bda3c1e2988bb3cd9ab3cdb963c3,0x8a786b6b3cd9292a3fb883c353cd90e2,0xa1c3ce90c3c9a983cb8f9b493b3c8a3b,0xba63c443c9b0e49c94bea3c1e492c3c9,0x93a13a15959b0d39595b7b3c9b494a3d,0x393591123c3c594697959796959593a5,0x111597c3c596c3c13a159b0d3984c3c8,0xc3c1152d39359abe93c2e152d3952d39,0xc3c50a3c14b579157954b55159198888,0x48c3c100dfc3c41ec3c55184d5b3c28c,0x1a3b4c3c1a8b1a90d0d3c451a90d30d5,0x1a90d30d1a1a90d1a90d30d0a1a01a09,0xac3c100d2d3c07d11d3c1a90d6b3c2a1,0xc3cf98bf9a0d3d3cc83c2f9a0d10d2f9,0xdf9f9a0df9a0d10dec3cf96cbb9f94b5,0x3c17969a91d3cf9a0d7b3c4a1f9a0d10,0x979790907909a0fe13c26d09309314d,0xfc3c0969bbba3c509553c090905d3c69,0x79569591951af13c7d3c6979796d3c09,0x9b3c13a3c653c1e5f1d285515694b50e,0x3cd83cd63c033c1517988d3c57a0cf1d,0x33cf98d3cf9aa6d3c1ad3c2179669313,0x92b4bd3c07a2aa909abe63c543c0b6a2,0xb0900909023ca7d09d9092909cd3c500,0xa50cb0d3c0909ab3c09853c09dd3c7a7,0xe3c1a00bb3c10fd3c02a2a2e01a0801,0xa7a552e3c5123c1a1acd3c1e3c2a7a7a,0x55953cf1d51a5f1d53e3c0a552a2a557,0xc1485e3c404a94a944e3c7a0cf1dcb3c,0x3c09e83c333c51a51a7a87e3c4090db3,0x1a0a1a7aae3c49e3c0a07aa53c2a2943,0x3c0ace3ceabe3c0af83cc53c0b6a533c,0x33c223cbac3d0b6a1b2b0e3ceaed3cde,0xc17969c91d3c0b6aeb3c4a2a6a6a83d6,0xab2c323c4fd1b32617d4a22fe3c61ee3,0x73c617d643c17d694a09797920f3c796,0x7d2fe3c4aae3c2d3c17d69fb3c4a3c2c,0x17981f3c44d6c9626423c69797920b22,0x3c093c13f3c073c17969833c26733c12,0x987f3c26f3c64f3cf95f3cf9aa4ac94f,0x743c17daf3c20b29f3c7b6523c5fd494,0x49e9bf3cf929bbe3c3d3c17d4a0c3c4a,0x27d1c3c1f9cf3cf924a227dcb7b6f9f9,0xc9df3c6623cf9f97f3c4a6aace3cf9aa,0x3cde3cf9f927d2c3c1f9ef3cf9f98bf9,0xf9aa4aa33c2933c0b1b8f3cf92f968ff,0xf9104c273c]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := decSt W_tab 405 [0x27b6cbaf5584,0x27b6cba0512e,0x27b6d3570b5b,0x8ad6ad4a1a83,0x191a59a6cc,0x27b6cb5a5c87,0x192e25de24,0x27b6cb5a5c88,0x12ea885874,0x27b9c3a743ae,0x27b8a29b4e59,0x3ed43d69fbbf05,0xdba5a13782b94d,0x3ed5e00aeed641,0x298656e2e3a2,0x3ed5e00aeed642,0x1f9d5eae629e,0x3ed6a87ef4a35a,0x27b85b55ba2f,0x27b6cc4f83b1,0x6bcbbe04c9bc18f,0x44233c0fa7c50,0x28f63044c053,0x3ed43024f566b6,0x27e2a4fdfd48,0xdba5a02690ea2f,0x27b6cbaf5578,0x27b6cb5a3ee5,0x27b736429cc0,0x27d68856392c,0x3ed4303c622bcc,0x1ded9021b828,0x40cd79f9d8b1e6,0xdba6df8ae2c18e,0x2a8d5b001ec1,0x28f630012cd7,0x40cd79f1dbe516,0x28f643bbe0bb,0x40cd79f1dbe517,0x21737459b7173,0x3ed6b50620aa66,0x27b863410389,0x3ed430259594f6,0x41a77f46a50e27,0x297fff8aaa06,0x1e5b09cac4d4c,0x3ed43c58faeb91,0xdba5a02681e5d9,0x8ad07dad5b4d,0x27b6cba05122,0x3ed43024a04ff5,0x27b6cb5a3eb0,0x27b71e80c0b2,0x3ed43024a04fbd,0x27d670945d1e,0x3ed43024a04fbe,0x1ded785fdc1a,0x3006067916c93e1,0x1e5aa7491b929,0x27b837b2f01a,0x1a9a7e71b7,0x1e5b09c77be26,0x3006067896fc711,0x1e5b0b032720a,0x1e5aa6c94ec5a,0x401b1886279f8c,0x28856eedc65e,0x40ff06d2df36ff,0x29158219cab7,0x19f81a8e65,0xdba5a02e38a006,0x8ad08564157a,0x8ad6c9019b2b,0x27b6d3570b4f,0x3ed43c58b4d8f7,0x27b6d34587db,0x27b6cb5a3e8a,0x27e2a4a8e64f,0x3ed43c58b4d8ef,0x1df9ac74654b,0xdba5a026eb0433,0x27b6cc096f75,0x8ad6ad4a1a77,0xdba5a0263bd33f,0x8ad6ad389703,0xdba5a0263bd336,0x8ad6c104ce5b,0x8ad07d6748ab,0x27b6cb5a3ea6,0x191a6b0c54,0x27b6cb5a4994,0x191a5993d0,0x27b6cb5a498b,0x192e25cb28,0x27b6cb5a498c,0x12ea884578,0x27b6cb5a7768,0x191a6b0c4e,0x2979bbed2455,0x3545c7c0e63d8,0x3ed42fb5c4e21b,0x27d601b8ef7c,0x3ed42fb5c4e21c,0x1ded09846e78,0x27b6afff5883,0x191a59c1b1,0x2979bbdba0e8,0x3545c7bfce06b,0x27b6afa55307,0x191270d4a4,0x27b6afa55308,0x12ced34ef4,0x27b6cb5a6f7f,0x27b6cb7fc94f,0x191a6b23e5,0x3ed42fb5c4d407,0x27b6cb5a3ea1,0x3ed42fb5c4d3ee,0x27b6cb5a3e88,0x11594402928b6,0x3ed42fb5c4d3df,0x1ded0984603b,0x27d602067152,0x192e4b4aec,0x27d601b8e168,0x2bc05fe1698d,0x27d601b8e14f,0x1159453e3dca1,0x27d601b8e140,0x3220e6dd2c,0x3ed42fb60fe339,0x27b6cb5a6dea,0x27b6cb824a09,0x191a6b257a,0x27b6cb5a3eb2,0x3ed6a23b0206b1,0x27b6cb5a3e94,0x3fae15d3e94786,0x2840872907c3,0x1ded09cf6f95,0x12eab045f5,0x1ded09846209,0x205f8ec1930d,0x1ded098461eb,0xf7d327a8d3e2,0x41949b4b959baa,0x43ab35d71f5582,0x4194117c021d2e,0x488e82ebd353b17,0x139b7819c7e05c8,0x3f9b31d91fe7ab,0x40926846b703f2,0x3f9aa809966a7c,0x169545ca8ff78ac,0x139b843cc913637,0x40ce67e77b8746,0x4352051d46cc55,0x40cdde17f20a17,0x34f58e15ff2f8e3,0x13a4baabba55a9c,0x13a4c98a94fb227,0x139b7f21e3c22dc,0xc7344441f0f8,0x139bb6b9f9c4b0a,0x2c1e425a08d6,0x139b7684eb2a5ad,0x139b7685693edb5,0x139b7041cbb92dc,0x13a4baaa7cf21f1,0x3f729ff6cd53ae,0x3f736ea63a4722,0x3f691b308fe55c,0x2814ed28271f,0xdba604680978eb,0x322c97b1a579e,0x3f72a00aa38c13,0x3f72a00a998ac6,0x129ffb652c59c8f,0xdba68e1bdb7566,0x8bbe7306eada,0xdba6044c51f837,0xdba6044c47f6ea,0xdc3a46a56e747b,0xdba604e2c869de,0x8b3539f3df52,0x8ad743b909f3,0x8ad6ec9ce31c,0x8ad6ec92e1cf,0x8ad6b523e08b,0x8b34ab5eb5b4,0x281af951abaf,0x447b52336deaeb,0x41589baad11856,0x294e21ec43b1,0x4f6136ae1130661,0x323b768c4af29,0x3f738df84de39e,0x3f738df843e251,0x12b781f51421b76,0x447bdc02f76821,0x2b49476e4754,0x4159257a5a958c,0x294e79086a8f,0x1a1bbd587a,0x28a4c0f9e0af,0x28a4c0efdf62,0x28a4c8db28b7,0x27b6bf7950fd,0x404ca54b5069cf,0x196629f0ff62b,0x4f612e111898932,0x4f612e1117f87e5,0x4f6a7236aa60576,0x322cfa3005c9b,0x322cfa2f65b4e,0x322cfaae1a4a3,0x281af1666d3f,0x3f729ff6cd5e73,0x281af951b694,0x3f729ff6cd5eaa,0x27b6bf795bbb,0x3f729ff6cd5e74,0xbc5d4a8cead0,0x3f729fe6f94fa2,0x281ae97da7c3,0x3f729fe6f94fd9,0x27b6afa54cea,0x3f729fe6f94fa3,0xbc5d3ab8dbff,0x281af1707b2d,0x129ff96f0ddf473,0x281af951dc88,0x281af9773658,0x115947f7bf15b,0x3f72ac6e34531c,0xbc69c1f3df78,0x129ff96f0de4b76,0x27b6bf7ac10a,0x27b6bf9edb7f,0x27b6bf79513c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelNA s13_T 7 s13_d_7_3 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 3656 [0x4c1118204c0e70d7370d370d70d370d,0x60d360d60d360d8704c1604c70d70d84,0x4c60d60da04c11404c5b204c0e60d73,0x1e04c1204c1e9939930e993998c04c1b,0xca31eca3ca888114c99998f04cda504c,0x3a11888814ccaca8f04c1889ba04cca3,0x315b114c3a3a893a3a893e3a6b1e1711,0xc18124c29024c34b3888c14c3a893a0b,0x297bc14c29294b314c1a704c5e298324,0xa1e4b3291ac04c5e298824c1a8624c1e,0xe498f24c18d24c49c24c31b38bbd14c1,0x8134c1e49abe14c49494b414cf9d04c5,0x4bf14cf91e1b349f9804c5e498334cf9,0xc001070d86013100076909b39393104b,0x1131310e60d76960d9b39393160d534,0x2b734c3010da1388834c160d60d8634c,0x4b31a934c1a1e808e34c1a02918c34c1,0x9f968344c6a34cf9491688044c1a1a29,0xc393903900044cf9f9491b3f9534c1e4,0x9544c31370d0eeb79b396970d070d590,0x9069204c39308844c39744c3939644c3,0x4c610086c44c0b44c00a44c0da000796,0x44c616160182d8d44c66966966639330,0x4c354c10003bd44c2e0108668054c6f,0x601012e0504c644c04be44c82d00c0d4,0x854c33970d086754c0654c00554cda01,0x54c70d11b254c8a3ba44c0e70d7370d3,0x604c00d54c10f1d0797909b3938889,0x4c1064c10911f54c0e54c0954c1001a0,0x4c0eaa0c00d40daa0c89744c3aaa0c06,0x1010364c0081be54caa0ca54c14b3bb4,0xb54c1154c0002a00704c844c00464c,0xc6964c754c6c44cfed68764c082b164c,0x9fedfedaa4afed6804c944c49fed8a64,0xcadada189991b1bf54cfedc54c1354cf,0xed1d69d1d69d1d3931d1d195d8c64c89,0x8a398a81d88f64c1d1d8d64c95d04e10,0xc8a81d18ae64c8a254c8a81d81d3274c,0x1af1d01a674c03ad29f1d18474c8a374,0x3ad374c11af64c1a3ad1a291a291a3ad,0xf968a74c6174cf933d491688774c1a1a,0xf933d474c1354cf933df949f949f933d,0xeeb79b396960d60d39c0d3960df9774c,0xc0d8e74c39d74c393938390c74c360d0,0x393b00c904c95dd2d084cc0d95d084c0,0x8184c182d454c95d21d6995d6995d95d,0x4c1184c2e61c74c6888484c95d384c61,0xcd2dc0dd2d61284c10c0d0168984c688,0x4c33960d888c84cd2db84c102ed2da04,0xd11b884c8a384ca44c0e60d7360d309,0x94c7979c50c9b39307d167cd888194c6,0xc11b984cf90e07db04c07d1f9694c865,0xd74c3aba0c61617cd11888794c07d194,0x94c17b484cb44c0eba0c00d40dba0c89,0x8b7b584c00fd0f94c08882b794cba0c2,0xfd7a2a0fd0c04ce74c290fd2a4c086b,0x44d66186b0b994c0fd394c1a84c1a0fd,0x4cf74c4944d7a4c161f96a4c44d5a4c6,0xa94c44d494c1784cc44c44daa844d6d0,0xa42d42ddae0fdada42d0142d89995b0b,0x9069c9f039310da89a4cda42d8a4c3ed,0xd89ca4c0010ba4c68604e100eed08906,0x2e16eed890eed896d7dda4c0111eedee,0xf0df0d0b4c6fa4c011eed89ea4cd7d60,0xa4c884c8a8af0df0d32b4c8a391b4c8a,0x4c685b4c8a83b4c8af0d18aea4c8a1b8,0xd0cb4c1a8888b4c1a0aa4c1ad3d2917b,0xad3d3b4c1a84c1ad3d1a291a291a1ad3,0xb4c6ca4cf96849849f9f94e61adb4c1,0xa0c393999eb4c039086db4cf964b4c16,0x3939399301fb4c0e399b399b3999099c,0xeb4c00da0da008999e04c2c4c3980c4c,0xc4c0005c4cda4c4c3e061d0893c4cb6d,0x89061d893c2c11d1115cd061d61d8986,0xc4c061d899c4c11d118c4c011161d61d,0xc0dc4cda3e0f04c08c4c08668bc4c11a,0x6682d4c68ab4c4c2e6014c6fc4c00ec4,0xc2b5c4c8aa44c1e993993993394d4c99,0x8ad4c10988885d4c9902bdc4c8a4c554,0x4c1091fd8cd4cda654c1b44c89114cda,0x1e12d40d12d896cd0c4c3a12dda888ed,0x5e4c009b393882e4c12d5d4c02bec4c,0x3d4c09a4c1e0c6d214c020d000186e4c,0xc0314c2e09e4c008e4c04bcd4c06d4c0,0x3e4c07d4c0aa4cac4c01a1e02a001c4,0xddade4cd0dce4c6bc4cd0d6080d8ae4c,0xd4ad0d68cd2c4c49414cd0dc8f6c8f80,0xe4cd0d8d4c0754c3b7c4cf9c44cd0dd0,0x90b514c13d39382d66b82d6614c0b2b4,0xfe4c0d4c6c64c6195d10e82d796982d6,0x84cca3ca30eca3394f4cca8880f4c82d,0x14c616b988885f4cca62bdc4c8afe4cb,0xdcf4c1bf4cb9fa0caf4c11f4cd84c898,0x4c62bec4c92d40d92d890e92dacd3a92,0x8205ca1d105c007b20d0888df4c92d5f,0xa1d0ba1d0a1df8d29914ca1d305c20d0,0x686686685bdf4ca1d6f4c61a2f4ce84c,0x9364bef4c67f4c663f4c64a2e849a14c,0xc4cf84c666b14c68680d616605c669b3,0x5c39805c39705c3364bff4c68f4c66f,0x38394f4c4d4c1b4c8a094c8a854c3e39,0x15c8af05c8a77db333a398888a05c8a3,0x5c3a18a294c8aa54c0e3aa05c8a3a3a0,0x4c5d4cae3a415c8a315c8a7bb1e3a811,0x15c29915c3339888515c3a3a10b33a5f,0xc7d4c374cb54c4e29b05c298c15c8a8a,0x9c05c1e298888f15c1e297b515c806f4,0x98cb3b115c29292a4b3293b4c394c3e2,0xc4e49d05c498925c8a8725c49625c333,0xb25c1e49bb715c4967f4c8d4c4b4c494,0x94a1b349474cc54c3e49e05c1e498888,0x393a13a8393952d39395b4b4b215c494,0x3933980e39035c39033979699b39393a,0xd3939435c39335c33a83952d398135c8,0x52d393399f4c9d4c2e152d52d3952d52,0xd796984d6984d84d393184d888535c11,0x184df05c688935cbd4c1064c11064c84,0x611617969669666393116d35cf1dc35c,0x5c009535c18f35c0166e35c16015c686,0x35c1a291a8145c01a1a164c30dc14cc3,0x30d1ad14cfb31d30de35c1a7a7a1a3b1,0x735c18445c07d1345c30d115c11ab94c,0x49f98645ca94c6f9c94c10de14c6cbb9,0xf14c7b91d10dd35cf9aa3bf94b235cf9,0x845c3a111345c10d215c1f9264c10df9,0x5c00d40d893a6c2c3a45f3a3a52d893a,0x52d118b45c0e3a13a3a7c2ca45cbcd94,0x8952d52d89888e45c52d52d89d45c1e1,0x55c52d89a05c255c11af4cdd4c52d52d,0xd8984d84dbcd3a84d755c1184d118883,0x4d315c1cf4c88855c1e4c84d00d40d84,0xb0c11755cb913b845c1c55c045cb55c8,0x55cbf4c00d40d1b0c890e1b0c7c2c3a1,0x5c3ae54c1545c8e55c1b0c415c1cf4cd,0xb55c1a0990d355c88265c30d165c8906,0x5c30d515c0df4c3e4c2e30dccd31d30d,0x45c1a88865c30d30d765c31d665c1a56,0x30d8c2c31d0e30de55c1a6b90d90d7bb,0xc3a794c18b65c30d30d615c31d2a811e,0x55ccbb9a0d555c88f65c10de65c89d65,0x10d715c6ef4c4e4c2e10d9c2c91d10df,0xcf988475c10d10d375c91d275cf9b65c,0xd31f91d0e10dc55cf9aaa0da0d8bc45,0x929395b565c10d10d815c91d4a0b11e1,0xc3933901e39875c3391775c39699b0e3,0x24cc75c080b75c0a75c029975c0065,0x165c0915c105c0674c0d75c2a007aecd,0x2c290bdcd0c34c124c803f75c329e75c,0x94c574c364c008185c692a0079085cbc,0x2a0265cf35c690a15c290b005c05b4cd,0x9685c9b3930f1d0a75c585c1a7a8385c,0xef1d224cf1d885c6785ce94c11a797,0x1d8985cf1d045cf1db15c19e4c6b4c1a,0xc1e94cc85c20db85c9b393020d0b75ca,0x5c0f94c464c20d20dfcd324c20d6305,0x39303424c0d85c20d365c20dc15c80d3,0x86860465c0d15c1e01e85c60690691e0,0xe4c6405cae4c6afb68b385c095c0f85c,0x4c6af93b485c6ae75c6975c4988195c8,0x80565c6ae15c0774c564c1e6a09dba52,0xc00293900795c0695c02a00808495c00,0xc2929c95c0b95c083b495c029895c765,0x80a5c07af95cdc2c29e34c624c808d95,0xa5c865c145c2a0f15c292a08b4c0a4c0,0xd995c886a5c1a4c7a7a5a5c04a5c2982,0xdc35c9b4cf1d724cf1d9a5c1a0a95cf1,0xc00080291a01a00aa5c245cf1d025cf1,0x20dfa5c0ea5c29da5c01a0125c108ba5,0xd824c20d1b5c0cb4b595c1a1a4c0b5c,0x95c002b5c965c20d225c20d095c2a4c2,0xc003b5cab4c02a2e08029924c01b5c0c,0xb5c6a6b5c05b5c80d8f04b5ca65c0325,0x3a4c1e6afc2cbaa24c6a0beb2a5c1a87,0x5c6a6abb5cba89b5cb65c6a425c6db4c,0xb24cba0e6a1b5b3a5c6a6a895cba88cb,0xc6c65c345c6a6a525cba4a6a2a6a044c,0x939010c5c39699b1e394939494966fb5,0x5c60f3c6fb5c8495b5cd65c3931e3933,0x65c6625c6ce4c65a4c4a2e849c24c61c,0xd2c84965f49144cd24c492c5c366b5ce,0xb4a4c874c664c694a683c5c60f3c7961,0x5cf85cf65c445c696725c4960bbe4c60,0x6244ce24c6165c5c0797969b3934a67b,0xd4960f3c68b5c545c6825c1666974c66,0xf24c860107c5c00696c5c390344d627,0xdd0d680d661c5c60075c0925c00861e,0xc864c80d80d6980d6980d39371f034c8,0xd095c175c80da25c0c8f6c8f7a4c18c5,0xc494a84919d4949ac5c499c5c4968b20,0xc5c6bb5c375c0e49394974dcc5cf9bc5,0x4c134c490d5c4968ec5c69f3cdc5c689,0xc494a6fb964c81d5c69f3caa655d4934,0xaa6663d5c6cb5c195c475c645c4a6b25,0xb74c6444c234c65d5cf96dc5c664d5c6,0x9f927d6d5cf969f3cdb5c745c6c25c66,0xeb5cf9f927dd25c1f97d5c27df949f94,0xc6bd5c66bec5c66f96ad5c66688d5c66,0xdbd5c64bfc5c295c575c6e25c8666334,0x5cb64c80d4a80d680d74d4965d434c80,0xc3dd5cd85c395c675c80df25c80df9cd,0x550505105fd5c100fd5c183a53053ed5,0x550550e5c199000e5cf94aaa4a81d373,0x81f36d6b150e5c2dac8d4923d1e5c550,0xc37d42d3e5c542d22e5c79fd5c42d42d,0x68b110179000b8905919e9f37d1884e5,0x5c1a69a2b3e5c8a8e5c0037d07e5c798,0x1030306e5c15128e5cf92615279504e,0xbe5c000ae5cfa0109e5c0489f2d029d1,0x5c21d1bae5c850ee5c0de5c20009e5c8,0xc35051f5c00f5c5850550521bce5c5ee,0x5002f5c24a4a20b940d1f5c3bca30f5,0xa396687f5c685f5c1e65504f5c03f5c5,0x949d3b0c8889f5cca53ca31b3f5cca3c,0x8df5c92d9f5c540d92d40d1b4f5c92d8,0x866051bdf5ca1daf5c550a1d2e5a1d58,0x560554b59b3960bf8f6bf5c54a64a1e6,0x89dd5c00dd1010303865ff5c6cf5c56,0xc585005106c8306c0008106c0102f5c0,0x5c40d21d506c3f5c3206c505606c0506,0x599b3999399939706c04a406c5606c4f,0x92e5c0a06c598806c395919993217939,0x6c2e5c5f5c061d3e089706c091f37d8,0x110894d2c11d1175f061d898c06c000b,0xf06c061d89e06c11d11fe5c01161d6b1,0xe5c1bb06c8a799993991959998016c11,0x37d79137d888216c9904b0f5c3993993,0x40d12d40d0912d04f89806c795f37d79,0x906c005045088616c12d216c04b1f5c,0x5919916c0616c0316c04e5cf06c01a2e,0x6c08f5c05e5c00a5f503b20179790469,0x6b16cd0d66016c50a16c0716c370c041,0x22bd06ccbb9d0d2d0da06cc91dd580d5,0x1959208506c88816cd0d516c04ad0d4a,0xe5c3b7791b99a9a8c16cca2de5c9a7ca,0x9f8509a1d55b555b9b9e16c92dc16c2e,0x6c9f5c3a3a73a3a723d3a50ae16ca1d0,0x6c329326c3394b3888f16c3a21d38b21,0x6c29f16c29538b316c873cd929a92942,0x1e299a726c3298a729626c1959319f52,0x16cbf5ca26c9a8826c29026c2953af5c,0x4a3973c9b0e49c94949c26c9ab26c9a5,0x26ccb30d0989d26c0989091b2b126c49,0xd30df16c521d6b616c22dd9091a5b0ce,0xb9236ccb30d098036c77918909f26c30,0xc30d30d026c521ddf5c30d30d2dd6b0c,0xc8d736cb9636cb9816cf8f536cb98336,0x6c10d126c4a21d10d10db4de9b1fb9f9,0x36c836c54096919f5569694694542bf2,0x44936c0d26c39339039393399b1bfb68,0x5866900390a36c52b4326c452a54445,0x6cb36c0a60a916c6505860e26c0426c0,0x6a526c4a5a73c0b6a72d4b66aa36c693,0xc36c5b1b17959695929596836c6af26c,0xc0626c455050550d36c0036c39359392,0x726c55520d55517920d55919e36c5136,0xf36c5236c20d]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := decSt W_tab 405 [0x3ed41ceaec99cf,0x1dda3eac262b,0x3f729ff6cd82d2,0x3f72a08d4dc659,0x281af951ab9d,0x421e6adcf419ba,0x29cb2ae56c27,0x129ff96f12903cd,0x12a00850a13d860,0x129ff96f0ddf623,0xbc69c1f3e128,0x12ad98fcdfa0b26,0x129ff96f0ddf72f,0x56466181816cfd5,0x3682830b3a616,0x1a8324349e8290f,0x1a8335d10e12871,0x1a77712a4fb9512,0x10cbee7001ff2,0x1a77b096eaa2f14,0x2cc763f72281,0x1a776760a9986d0,0x1a77676127aced8,0x1a775f8ca2c5d79,0x1a832433611f064,0x3f9a43d79f57bd,0x1a776c7799950c6,0x1a77656b885ea54,0x1a77656b8926df1,0x10bab834cca37,0x1a775f8de0295b7,0x1a775f8ddf8946a,0x1a775f8ca2c5d16,0x1a77624a37b04db,0x1a8b317e492b650,0x10c73bb9ddba6,0x1a800b670e1a3f6,0x10c02fa96f8d1,0x10ba520072097,0x10ba51ffd1f4a,0x10ba50c30e7f6,0x10bd0e57f8fbb,0x1df9a093778c,0x1a7799195bed998,0x1a777ede384dc45,0x1a777ede4250a85,0x10bac84ab9a24,0x1a775f9c79f8996,0x1a775f9c7958849,0x1a775f8ca2c5db6,0x1a7779638c8d4a6,0x4484d7f71e857a,0x2b4f8b0bcd05,0x29abd971fdf2,0x1a5721fe9d,0x27b7bcec7d03,0x27b7bce27bb6,0x27b6bf795123,0x29542e15c813,0x1f6b35e1470f,0x10bab47e32f53,0x1a775f8ca2c6817,0x10bab4fce78a8,0x10ba50c30f2f8,0x27b6bf795bcd,0x1a775f8ba585946,0x10bab3ffa69d7,0x10ba4fc5ce427,0x27b6afa54cfc,0x1a775f8ca2c8e0b,0x1a775f9981bd173,0x1a775f8ca2c5d14,0x1a775f8ca2c5d77,0x27b6bf7950e4,0x1a76c1c495edbbb,0x3ed41ceaec4314,0x1a7760541e0ecd2,0x1a7774b0d66905a,0x1a7760541935ccf,0x10c41a692f62d,0x1a7760541935d32,0x27c336e0509f,0xbbad6e86986f9,0x10bb18397e7a0,0x27c336e05075,0x10ba50c311756,0x27b6bf7ac434,0x2d6a41f6b67b,0x139b7815d354007,0xc6c3833b0e23,0x2834007021f5,0xc64d30a68f5a,0x1955c32eb0,0xc64ccda97a7c,0xc64ccda97c15,0x139b7815d1ebb1f,0xc64ccda47a9c,0xc6c38324893c,0x3f9b12870c4b36,0x3f9b4ae795fe6f,0xdba61d767f8faf,0x4b9193b83016b,0x3f9a43eb759027,0x3f9a43eb7591c0,0x168b5f8ff061033,0xdba6b9f52a1d3d,0x8bea4c5592b1,0xdba61d5ac80efb,0xdba61d5ac81094,0xdc61ea8640788f,0x448f3d324d03b9,0x43bf20d5fe6e50,0x3f9b5db26e8f89,0x3f9b5db26e9122,0x16a73c0c6f2163d,0x448fd9ccaf1202,0x2b55cea952b6,0x43bfbd70607c99,0x2ad242bd5b31,0x28155ffbceb8,0x28d09a488886,0x28d09a488a1f,0x28d0a229d08e,0x27b6bf7950ff,0x40920414bff0f2,0x1dbc1687f7d4e,0x4b91f63690668,0x4b91f63690801,0x4b91f6b4a4e70,0x2833ffe686e9,0x3f9a43d79f6287,0x283407c7cd58,0x27b6bf795bf9,0x3f9a43d79f6288,0xe4012b5eeee4,0x3f9a43d7a1e994,0x283407ca5465,0x27b6bf7be306,0x3f9a43d7a1e995,0xe4012b6175f1,0x168b5d99d1e6817,0x2834d5ad3569,0x3f9a504f065730,0xe40da2c5e38c,0x27b6bf7b315d,0x27b6c1ca7a1d,0x3ed41ceaecfbe5,0x1dda3eac8841,0x3f9a43d79f86e6,0x3f9a43d7c7616b,0x4498a8ea145afa,0x168b5d99d697771,0x168b5d9dc762bda,0x168b5d99d1e69c7,0x1698fd27a3a7eca,0x168b5d99d1e6b37,0x5e2663dd3e756,0x139b7d2cc288667,0x139b80b2cb239a0,0x139b7620b21a392,0x139b7043091cb58,0x139b7043091ccf1,0x139b7041cbb92b7,0x139b72ff60a3a7c,0x13af4233721ebf1,0x13b4d53f0fa751e,0xc6a4312771ae,0xc64656979974,0xc64656979b0d,0xc64642c160d3,0xc6721c100898,0x1df9a0937791,0x139bb13ecfefb5c,0x139bb7826d7566c,0x139b704f68bf522,0x139b704f68bf6bb,0x139b7041cbb9359,0x139b8692ace570e,0x4541223f614ec4,0x2bc68fbcb928,0x2c2ac9951438,0x2814ae5c8580,0x27b79949b2ee,0x27b79949b487,0x27b6bf795125,0x291bcd8c14da,0x1f32d55793d6,0xc64c7e7dab16,0x139b7041cbb9db8,0xc64c865ef185,0xc64642c16bd5,0x27b6bf795bd2,0x139b7041cbe24c5,0xc64c86617892,0xc64642c3f2e2,0x27b6bf7be2df,0x139b7041cbbc3ac,0x139b7041ce11be3,0x139b7041cbb92b5,0x139b7041cbb92f9,0x27b6bf7950c5,0x139ad279bee115c,0x3ed41ceaec4319,0x139b71094702273,0x139b710cf84b176,0x139b71094229270,0xc6e2dd236f0a,0x139b710942292b4,0x27c336e05080,0xbe27ac93b8b0d,0xc652ba28607d,0x27c336e0507a,0x27b6bf7b361c,0x27b6c186e69a,0x2d7d0ccf478e,0x27b6d59bb2f0,0x28856ee644a6,0x2814adc8dce5,0xdba5cbf3a98d75,0x2f6beb094c5ca1,0x407517db8f61a4,0x3f6985ae05c61d,0x3f6985ae1249ba,0x28153078169c,0xdce2bf34c13e7b,0xdba66ee57f59ac,0x401b1886201d68,0x401b1886201f01,0x401b1886161c1b,0x401b187249e4c7,0x401b444b988c8c,0x3ed43c4cd3eb62,0x2348651aed78808,0x401b1886201d61,0xdba66ec9c7d8f1,0x28856ee6443a,0x28856ee645d3,0x28856edc42ed,0x401b187249e4b5,0x288576c78c42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelNA s13_T 7 s13_d_7_4 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2478 [0xb96a8d36cc9046ca16c2006c2f36c002,0x9b1b6a336c6a826c4a50e6ac5f66acb,0x926c0086005069146c390b16c100590,0xda26c055517980d59195d0d6660436c,0x546c2446c03d8246c4ac1f80d55536c8,0x6c866b46c6446c668946c688646ccbb9,0x46c68b46cc46c680d24a25b8b636c6b2,0x2b2b736c80dc26c5cbb980d03dc975d8,0x1de46c52fa1d46c69d1d391fafa112da,0x909d1d69d1d591947dfafa88f46c47dd,0x6c8a356c0e09d1d256c8b1792fa10917,0xc12792356cfa21218509f46c1a9a2be4,0xfa896bfa5afa10947d10939939999156,0x9456cfafa8556c61d456c109d46cfa40,0xc39399929b3999039990b556c220db9b,0xb56cda0089d6d756c2daa56c398856,0xe56c992de5c193cb56c39999398c56c0,0x12de56c2ee5c8985d856cda47d47d888,0xf56c20293c0d1f20d02009b3988266c,0x6c0066c2393c000956c5200566c0266c,0x6c6d0de6da56c5766c2dad0d2666c036,0x10947d210930e9988466cd0d166c2d5,0x966c109866cfa40fafa896bfa11dfafa,0x569b9b947db99a99966cfafa8a66c61d,0x179599b39399943999c66c40a66c220a,0x4f1fc66c4f66c598d66c3959399192,0xd11e1f461d89176c2b440076cfa4fa40,0x1d89276c11d11fa4111fa6b11104fa11,0x6c8a79999399991959476cfa11376c46,0x790979109888576c9929a3998b0c0b07,0x12d576c2b9b90912d04f893ddd66c709,0x4004dd4b5241797944695919976c0909,0xb4040e66c42242b44a76c4090676c25b,0xdf66c5b222b76c4090776c22a4376c42,0xd0d876c2b91b176ccbb9d0dd0d6d0d79,0x16c576ce56c3a3a73a3a746d3a88976c,0xc09f776c066c9af76c9a88c76c3abb3c,0x5bc76c292a3993cd90e29a9292988086,0xc49239a876c9a9b49c91b3499a9a3398,0xc1e1b349586c3b8a7499a1959494bd76,0x16c09366c09686c8b494be76c4923166,0xb930d30db3dd99d2c091a51f098786ce,0x6cb980eb9890eb98988986c30dc76c2a,0x5bb9c86c7791b9986c10dd76c2b9b997,0x10de76c2b9466cb95bb9b989b9d86c09,0xd69591958b1f86c402e86c269b9a86c,0xc20df76c8559b0c520d5694b55851792,0x6c666c854420ab76c2096c00096c5686,0x22a2a00a2e00a505b4396c4296c02a19,0x551a520d5496c50a0a2a0a0786c0086c,0xb886c20d186c5520d0a5520d196c2a2a,0xa0a0696c041b090286c240904a94a9b,0xa986c6a386c22a0a0b6a0aba0a596c0,0x22a0a6a6a0a0a00a1a096a0a796ca945,0x86c393393933909b39390aa86c6a486c,0x39359395b19594179593b259b95929bb,0x6c3b8585179b954b580d5919529bc86c,0xe098896c09090eda22f4855d86c80d58,0x91fad96cfa8b96c1440a96cfa7910ab0,0x1104fa7b1189d461d6b1fa888e96cfa7,0xfa113a6c461d892a6c7b11fa411fa6b1,0x92a6c8a8ae96c8a8a0b896c8a8a74a6c,0x9f96c89890996c0e898a7a6c8a85a6c7,0xb440910979899a6c891b5a6c7961d898,0x6a6c793a6c1a090a6c090e1a41a0979b,0xfab96cfaf9f979aafa09091aaa6c7a0b,0x91010709093bf980b7a6c794a6cfaf9,0x996c89ba6c896c8a8509098ba6c092ab,0x5095098da6c21095e33c2fafaf95ca6c,0x709092aa0b28900dea6c00de0d7da6c7,0x9599b395afa6c090b10e890e8a109109,0xc091b6c590b6c8b39591b172c96c1793,0x6c13b6c179d1d09d1d5919d1d47d12b6,0xc89fa6c09885b6c04fd1d4b6c8b152d9,0x959ab6c1090988b6c11092b4d46c12b6,0x9e96c5a2a6c8b6c5a7e46c4b6c3f33c1,0x93d1d69d1dd1d88cb6c5abb6c1da6c79,0xbb6c1ea6c00d0f96c8961d9b6c8900d3,0x9f46c5b6c0043c0b6c0954588fb6c1fd,0x59192c6c09091bcb6c10a6c093a6c0e0,0x1091a6c09056c143c109792179090969,0x1f951fa4c6cfafa1093c6c09091bdb6c,0x6c10b24a6cab6cf927b6c6243c1b6cab,0xd5c6c1ba6c9a38a195982c6c62d1beb,0xc6c895c6c1ca6c3930b89899a9a6c6ce,0x381d81d50a1a86c6c1501a55b5558967,0x8a888c6cb0d8978bbb6c5a6cb0ddb339,0xb6c6a6c873c29343c3bd97d9bc6c7d97,0xd9d98adc6c31959cc6cd9d98c6c578bc,0x8a9a7ec6cd9d99c6c178ad9d98a3b8a7,0x973c49443cc9e9fc6c9ae99aeb6c7a6c,0x90d000d000d890bcc6ce9ac6caa7e9e9,0xd8c6c5896bfb6c8a6c08d803ad3ad00d,0xd898968900d0e7b3930b890d6c90d90,0xc6c9a6c89600d1d6c90d899c6c189899,0xaa89a0da0d18d49633d33d2d6c6a0d61,0xbc6c142a5454548bb9f980d6ca0dac6c,0xb94d6c0aea0a2c6caa6c509093d6c540,0x2bcc6c1b5a73c6a543ceadbab9ea3d6c,0x8eb7591125d6c791b17959695988eaea,0xdc6c109289798b114b511159196d6c09,0x6ccbea3c6c2f92f9090917d6c0918989,0xeaf91bec6c5b1eaf9cbb90ef97d6c66d,0x8d6caa62dfafa4c6c1679643c1090979,0x93bf920b2bd6caaad6cf96aa743c2f98,0x9f94d6cf91bfc6c1f96f9f9c9bd6cfaf,0xda5ada1a2b1d79898a1037d107997b19,0xcd43c5a5aab0e098cd6c09090edaa9d2,0x42d88fd6c5aed6c2ba6c896ccd6c7193,0x1fded6c2ca6c996cdd6c00db9d7fd42d,0x3ce43cc9daadb1d09209797909882e6c,0x3cb7d520e095e6c09091bfd6c2090929,0x6c2da286e6c09091b0e6c20909393cf4,0x5a85e6cda1b1e6c2dadab9da42fda58e,0x98942d89899a5a8a8a1037d11075a7b1,0x9599b395a4395a9e6c4098120a1a5797,0x59193af0be6c59ae6c8b39597991b117,0xe6c0004f0ce6c2868b10110179004890,0xe6c1440ee6cfa1151d4140452f9e6c4d,0x5a2a6cee6c5a7d7dce6c3053c4b1959f,0xd393896900881f6c5a0f6c19a799a96c,0x9194f6c001fd0f6c166008961d0890bd,0x40901f6c15b42b404af7951417944695,0x1bb43a6c42b4040ae6c4214148945f6c,0xe6c6153c56fbe6c5b2226f6c40902f6c,0xf6c62d83f6c1b96cf94a6cfe6ccb7b6d,0xf6ced6cb0db0d5a6c339f0d3f0df0d85,0x6c6a6c9aaf6c9a7887f6cb0d8975c6c0,0x3c29353c3bd9d988bf6cd96c6c2f6c0e,0xe94b7e99a9a78ef6cd97f6c7a7d9d999,0x9ef6ce98f6c279a3f6c7a6c9a49b8fc9,0x9e98a8a4b7e9107c9ae99a007c31959e,0xa6c89207c600de9ff6ce99f6c171e6ce,0xd29bad0d3dd3d08307c90d7c6c03e6c8,0x49c7d5e68507c90d7f6c7a8990d90d05,0x3930b896507ca0d8f6c28964f6c9a6c8,0x7c899f6c1894e6c61e89689707c0e7b,0x951a0e791907c79553c74091807c7966,0x155524f753c579795515179a07c69591,0xf6caa6c2b07cb90909b07c5b1d6baf6c,0xcd92b4d07c7ac07c6e6c1a2b954410a6,0xa53c09cadf07c0a50909bb4e07c7a853,0x50a0a7a4b1b09096bbf6c27a7b0e090a,0xf07c0a51a5c07c7a7a551a5117c5017c,0x6c14004a94a94217cb1d6bcf6c55b53c,0xabae7d0a217cea090a1b092b41b090df,0xc0317ca9450aea5bef6c24b0a6ac53c0,0x1a5bff6c14b0a0e1a0aea090a1a0a417,0x17c8eb75917919594179593b2598390a,0x89007c7e6c21794b54113b21e1591923,0x7c798585179150b6b1591952417c189,0x9099517c4091417003099991985514b1,0x917c045a048717c4090419044617c440,0x17caaf0b617c84f2b517ca17c2b405a4,0xc2b40ddd4109109093959099eb4c000a,0xb17cfaa2f10989d4756ceb4cc4d896a2,0x5a595a095a99c17c099b17c459288888,0xc44ed6b817c5b717c219d17c424e9d19,0x99192b59739593392e59299529999127,0xd990399b0e39327c59227c8b395919,0xa095a7915a627c398427c39593993039,0x1959881b427c5a5975a709856c04d895,0x9f3f1a09956cd4d01c4c7a2c04545442,0x81b0b1b227c59a]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := decSt W_tab 405 [0x27b6bf7950ec,0x401b187249e4b6,0x164d5c6097112,0x3f69be0e8f7956,0x2815541ae0b1,0xdba6a746090ce5,0x4074493ff8a695,0x4074493feea548,0x2c1a067b2688c39,0x43fb2076c2f1a4,0x41000dcef82323,0x291628554a0a,0xdba6a72a518c2a,0x8ad7538f9ca7,0x28bdcf6ff773,0x28bdcf65f626,0x28bdd7513f7b,0x27b6bf795110,0x4074492c226de3,0x1be067fe1fa3f,0xdba5fe246bf33a,0x3f68b7126f0b0e,0x3f68b7126f0ca7,0x11a5225a7b57fa6,0xdba5fe08b4727f,0x2814add2ddc8,0x2814add2df61,0x2814b5b425d0,0x3f68b6fe98d25c,0xb27452585eb8,0x4ade73e9b41110,0x40ff64ad678d15,0xdba5fe08c0f61c,0x8b2e5fec6b90,0x8ad6e8b3c205,0x3f68b7126509bf,0x2814addf6165,0x2814addf62fe,0x2814adc8dc88,0x2814c9805d31,0x27b6d345880e,0x3f68b7126509bd,0xb27466249619,0x2814adc8dda6,0x2814addf615e,0x8ad6e8a23cf6,0x2814adc8dc79,0x1955c32eb7,0x1955c33050,0x2814adc8dc76,0x1955be2ed7,0x191a5988f0,0x2814adc8dc77,0x70ccf6d863,0xdba5a02e311de2,0xdba5a02e311f7b,0xdba5a02e271c95,0xdba5a01a5ae541,0xdba5cbf3a98d06,0xdb9be2fb750cf2,0xdb9be2fb750c04,0x8ad0855c9356,0x8ad0855c94ef,0x8ad085529209,0x8ad071865ab5,0x8afc4ad5027a,0x1df9a0937771,0xdba5cbf3a98d09,0x8ad6c8fa1907,0x8ad6c8fa1aa0,0x8ad6c8f017ba,0xdba5cbf3a98d18,0x8ad6b523e066,0x27b6bf795104,0x27e298c7f87c,0x3ed43c4cd3eb24,0x3ed41ceaec479c,0x3f197bb45bcead,0x2f6beb094bb1c5,0x3ed43c4cd3f68d,0x27b6bf795c17,0x3ed43c4cd3f62e,0x27e298c8038f,0x3ed43c4cd3f637,0x27b6d34f95d0,0x27b6d34592ea,0x3ed43c4cd3f60c,0x27b6bf795b96,0x3ed43c4cd3f5fa,0x27e298c8035b,0x3ed43c4cd3f5fb,0x1df9a0938257,0x27b6d34819f7,0x27b6bf7be2a3,0x27e298ca8a68,0x3ed43c4cd67d08,0x1df9a0960964,0x27b6afa54cc5,0x27e288f3f48a,0x3ed43c3cffe72a,0x1df990bf7386,0x3ed43c4cd3eaf7,0x1df9a0937753,0x2f6beb094bc980,0x3ed41ceaec60d2,0x27b6bf7aca88,0x27b6c07d9a00,0x27b6afa561cf,0x27c336e06cc2,0x3ed41ceaec5f55,0x1dda3eabebb1,0x27b6bf795081,0x27c336e06ca6,0x3ed41ceaec5f46,0x1dda3eabeba2,0x2f6beb094bad06,0x3f197bb45bca36,0x27e298c8294f,0x115944802ee9a,0x3f197bb45bc9fe,0x6339081b565a,0x3f197bb45bc9ef,0x6339081b564b,0x3ed43c4cd41a59,0x3ed43c4cfbf4de,0x3ed43ce3545de0,0x3fae15dbde922a,0x284087218598,0x2f6beb0996bc60,0x2f6beb48a370c9,0x1df9a0bb813a,0x2f6cd9228190f3,0x1dfa3713ea3c,0x188111a55264a05,0xf7d31bc7e5db,0xf7d32f9e1e86,0xdba5ac91c3622f,0xdba5a01a5ae563,0xdba5a01a5ae56c,0xdba5a01a5ae5a7,0x27b6bf7950e9,0xdba5ac91c1e9a9,0xdb9bc3998d68a5,0x3ed41ceaec47b8,0xdba5a01a5af076,0xdba5a01a5af07f,0xdba5a01a5af0ba,0x27b6bf795bfc,0x8ad6ad42a4f8,0x8ad6ad38a212,0xdba5a01a5af042,0x8ad6b523eb67,0x8ad0718665b7,0x27b6bf795bb2,0x8ad6ad3b291f,0xdba5a01a5d774f,0x8ad6b5267274,0x8ad07188ecc4,0x27b6bf7be2bf,0xdba5a00a86e171,0x8ad6a54fdc96,0x8ad061b256e6,0x27b6afa54ce1,0xdba5a01a5b1636,0xdba5a01a806e6d,0xdba5a0e84a599e,0xdb9bc3998d63e6,0xdba5ac920f74fd,0xdba5accd240400,0x8ad6b5496992,0xdba6f25d951885,0x8ad6b523e064,0x8b6d0be868ec,0x27c336e0503c,0x8adce8ed5a5f,0x27c336e0505a,0x27b6bf7a9ca7,0x27b6c062120d,0xa6969c8582c835f,0x27c336e0a270,0x3ed41ceaec9510,0x1dda3eac216c,0x435b89e3843a96,0x2a939e962247,0x3ed41ceaeca34c,0x27c336e0b0ad,0x3ed41ceaeca34d,0x1dda3eac2fa9,0x27b6bf795090,0x3ed41ceb39ddf1,0x27b6bf79817f,0x3ed41ceaec479a,0x1b72389753c79f0,0x2f3a4525d63ae5,0x27c3372deb52,0x3ee7d5d0e657dd,0x1b72395eca37e67,0x3ee7d5d0e657ce,0x319324a5e42a,0x3ed41ceb375d39,0x27b6bf797fea,0x3ed41ceaec47a6,0x3fae15c8085981,0x1dda3ef6e995,0x2f3a4525d63c95,0x18810faf33ea6a8,0xa6969c8582c8e72,0x694cded413758,0x3ed41ceafe1a1e,0x27c336f2277f,0x3ed41ceafe1a1f,0x1dda3ebda67b,0x435b89e38445a9,0x2a939e96224e,0x3ed41ceafe285b,0x27c336f235bc,0x3ed41ceafe285c,0x1dda3ebdb4b8,0x191a6d9fe8,0x27b6bf8d67a0,0x192258e93d,0x27b6bf8d67a1,0x12debb638d,0x27b6afb6d1c2,0x191282535f,0x27b6afb6d1c3,0x12cee4cdaf,0x3ed41ceafdc7f9,0x3ed41d264e6cf4,0x27b6bf9ed9b6,0x3ed562b6bf8179,0x27b78d68c4e7,0x3ed41ceafdc7ea,0x27b6bf795b94,0x1b72389753c8500,0x115944021a692,0x3ed41ceafdc7db,0x1dda3ebd5437,0x27c336f1d55a,0x27c372427a55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelNA s13_T 7 s13_d_7_5 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2867 [0x939398a2c74f39195919217939695959,0x8d27c22ad9a2c5919590b0b827c39595,0x327c595b2cbb9d5d62c4c58d460cc2d2,0xf27c040004c4d0baf01010080b1b1b,0xc037c994c4cf27c8137c000037cfa011,0x7c4c237cd0d5337c47d090904f995c4,0xc61d0637c2e08437c01e1c00099437c0,0x7c66637c2e6205528c4c08837c000737,0xc4c737c8a70e9919599999668b37c6a3,0x7904f79104f888d37c990399a37c3999,0xc0b937db37c21d0912d0904d72e1c12d,0xac4c01a000d4d000454088147c12dd37,0xb2179790405919447c0147c0e37c02a0,0x8547c0247c0f37c0c37c0004e1c04b53,0xc9c2f0b80d26747c2d0d6bc4cd0d5690,0xd0d047c04a2cc4c937ccbb9d0dd0dd5d,0x210962d5da42ddd6c05acd6c5a88347c,0x5a75a8a5a8a5a8a38a4b19595a7b1095,0x393891fd0b0e89a47c8a947c5a847c17,0x47c89b47c89847c189d1d890891fd890,0x47c17b091a091a01a01a091a2b45409c,0x92f9fa262dfa62d179109d47c09090b9,0xba47c10b2f962df96f962df98bf962df,0xf47c0900daeb4089e47cdaf9d47cf90,0xafa888157c4c4cf27cfa917c057c2b44,0xc037c11d657c5a557cb6fb17c5a45a4f,0x8908888757c4cd6c0bf47cb56c5c4,0x945a8c57c00757c4dd6c257c0cafc17c,0x40857c409357c400d2fe57c4792b1e48,0x67c2b40957c4090004d17c3e4f57c2b,0x7c09c56c137c89ae1cf17c0909790e09,0x67cfa88367cfa48167c09090ba57c445,0xb0bb57c47c4c237c32dc6f4ba17cda5,0x10b11d5a09111098951d092b411d8988,0x7c2b440767c09fa40004ddd127c4667c,0xc10909fa4fafa898c4c9e5cfa5adfd86,0x5a11d5a5ad67c1095a4889fafa888967,0x7c5a11d88e67c11d11ddd2c5a8a5a86f,0x9c4c8a11dae5c11d5a377c5a277c5a17,0xc11d15a8a8b6c0b767c8aee6c456c11d,0x961d8961d898908961d88777c8a88477,0x9899b6ca67c0890ed2c11d8911db2f08,0xc12b48945a88b77c89a77c0477c11d18,0x4048e77c0908bb67c42b40048af44e57,0xac4c1a0fd2caa2c1a0914d04087c42b,0x1e188187c09a77c06be67c141a09556c,0x9be5c890e2cba2c96f096ad6b1e1487c,0xb187c09b77c896bf67c11c67c09656c8,0xbc4cfaca2c109267c4887c89787c5a82,0x87cfa1b4b2b877cfaab6cfa867cdb32d,0x67ca6f69fe5d32df9fa467cfaa87cfa9,0x77c1faf9fe6ccc4cf932dce5c32df96,0x5b87cb9b98967c687cf93b8d77c32d7b,0x8888c87c2ba6cf47cde5cdc4cb67c8,0xbd87c2ee5c0e09297c003bc87c2ca6c0,0xc4090e87c209008497c4244397c09092,0x897c2da797c54090f87c854505424697,0xb97c9aa97c51b80b097c2057cfc4c528,0xc2257c6669a9a88c97c2157ca37c1d4c,0x7c50eb90b0bd97c2b37c0e7b6681bc97,0x7c23d4c0a7a7c0a6a7c5883a7c357c2a,0x9591159798a7c39596959590a0a80be9,0x41924192199949a7c409395959393,0xd67cde1c59ba7c1959aa7c40909942b4,0x67c227ca9a94ca7c3ede6f4759191959,0xc998da7c077c0ed327cc9aa7cc99a7ce,0x959593939990b7c5a597fa7c39593557,0x4b7c199919177c193b7c195981b7c8b3,0x195985b7c5a994ca7c5a657c1e99199a,0xcdb847cb0d993399939999377c197b7c,0xa75a75a5a8888b7c099ebc87ced6c477,0x2b8b7c0999ebd87ce56cd37c3a5a75a5,0x2c7c8a7780c7c31959857cfb7c9a5a88,0x499ebe87cfd6cf56c6d4c5b7c83c7c9a,0x9a7c7cd9df87c577cfb7c9a87b1b9b7c,0x947cd9066ce37c297d4ca91b7c9a8c7c,0x9a877c9a82b6b1bab7c4990e6c677ceb,0x47c498d4c6b7cc92b7cec7c9a888bc7c,0xd8912d1b6b1bbb7c299977cfba47ce90,0xcb197ce2f427c3a12d8981fd00d1fd00,0xd0008900d00d039369088fc7c8b7c090,0x2d7c0fc7c9b7c400a7c02e6cf6f0020,0xc00d7cab7c403e6ca77c0b47c0527c7e,0xd5d7c65d7c80d4d7cd0d6c77c080d3d7,0x7c20d77cfbc47ca0d07f627c496d0dd0,0xaf0909b1d1e0989097791109881d7cbb,0x6e096d7c09fc7ccb7c4091a7c09266cf,0x90d7cdb7c409366c147c09727c09097b,0xd7cb99d7c02d8d7cdab9b90902d7d7c0,0x209347c10d17f927ce9aa62db9f962d9,0x7c5405853b850905e57c283b1d7ceb7c,0x6969595974e9df57c262dad7c44090fb,0x7c409395959393968d59459179795959,0x20d4441797945e4c0909f1c5919419bd,0x1e404709dd7c009cd7c42b400c7c3a7c,0x8fd7c4ed7c401c7c4094a7c40af1cb1d,0x7c0ab1d0a1b0902c7c2409005b4445b4,0x91940903c7c4ad7c01bf1e45a7c0905a,0x1e7c5db20d4c7c85420d58517920d695,0xe7c0905c7c4409005447b2b4404a9444,0xcd7c6bd7cc9ad7c0a83e7c0a1e7cb942,0x52ab2bab6c7c248e4c2ed20af9aab90b,0x904ca7c2b4000242444f77c47dfe77c8,0x907c7c24092b40004a94a95b445e7c40,0x908c7c45404442a45090087c45b41b0,0x4cb27cba20a5e7c5886e7c52287c8524,0x2b8b9c7c24387c067cd47cea447c6aae,0x87c453b2647cbe4c787c4591927f599b,0x7c858517956980d591952267c4179218,0x2987c9e7cc2dc9f2fd27c85502d80dac,0xc4a3cd0d37fe27ca87c680d6747cce4c,0x9b8d7c0d0dbc7c367c5656da337c6de4,0xcc7c5b95b9dab9dada6bfb9cbb9f921b,0xd680dc2dc97bf22467c21b4e7c09da6b,0x7c5c8f51e7c8e7c02d80ddc7c2cbb980,0x1981b179393b20e5954582b5bec7c556,0xb5ae7c8ae7ce0d39592a97c393959592,0x9e0d7393ca1959191929a5b2be7cf9d5,0xa8ce7ce0d395959b97c39390eca19ca1,0xe0d888ee7c6caebc87c5c6cdb33930ec,0xee7cb9caebd87cc16c3a9f5c7e0d7e0d,0xca9ce7c6f7c8885f7cf87c4c7c9a882b,0x7c1e9a85b1bfe7c5ca6c6cd909f296f4,0xa4b1b0f7c2ca9ae99a49bf5c7f4cc9de,0xccf5c8f4c9a9aac7c3b8a7bf7c319599,0x92d92d00d8992d9a4b1b1f7c2ca9a097,0xa1d020d088cbee7c7b6cb197c97f3a89,0x567c6c90d6ed80a1da1dff7c20d0ff7c,0xbbb0f7c266a0d8491e6866082bbbfe7c,0xbb1f7c266297c668680d689639369661,0x9091a29f308cb1d098208c09b1d0961b,0x909b9b90986b8b2f7c5b9e16c30d7edd,0xc7791b95b8b3f7c2b9b910df8fb980eb,0xb9b9397cff5cb909b902db9708c89608,0x1e7c44db20d5005ccaefdb95b8b4f7c2,0xcba3ca1da7f908c20d105c808c41b54d,0x1d88b208c6a1d5f7cb08c20da08c0205,0xa54550454450a2b7b6f7c2305c5e08cb,0x20d5b454d1a520d5a03c5540907f7c22,0xaba0a1bc08c45b40af08cdb20d8f7c55,0xc5018c50a2b5b9f7c850aea0a6a405c0,0x2590a2b5baf7c85d8f55d08c451a5118,0x28b608c39595923939219591b179593b,0xf7c797c24b58b17985605cca3c659196,0xb40454218c41941941945928b708c66b,0xaa7c29a7c8418c2318c090a941905b42,0x915d1949498edc988b496c98ed8618c2,0x19ba7c179554b5ca2191e59318c9b49c,0xde2ca945b7f5419459818c55e0dcaca2,0x18cd929a9a8f192929de2c3bd90980a9,0x8c9a7c88b49629a49197b19c99a19199,0x917939695959918c9b495b21949acf81,0xa18c55b3959193ed5395b55939259195,0x7c393959b18c195959759350e595b559,0x9bcf218c59191959c18c3b5b391959ca,0xb5ccfbaba318cc18cc9c9a18c5919195,0x9459290f2ce18cd9d929295a9d18c295,0xf2ca942bd18c5028ca95b5f18cd929a,0x328cbaba0a1f2cba0a918c228ca9a90a,0xdba8a9ba41d1ebabbba6af18cbabaded,0x39195959428c5975932595b2595b2241,0x3f1959518c5919192c9228ce93919239,0x49c7f528ce99b49495b2c9495b259197,0x3fc9eb718c628cc95b2328c9b495b259,0xce0d7ca3caca195959194b7c59c7fc98,0x959199a9a828ce0dca2ca19ca199a3b7,0x28c1b7cd9d92929a28c2919928c19a9a,0xb7c9a2b7c8c28c59b28cd92946b19298,0xc9c18c194949c9c9e99b49498e28c9a6,0xe0d7e0dca3caca1959591959b28c9b49,0x1b7c59338c5988038ce0dca5ca197b7c,0x8c192929a93bd9d9292988438ca9038c,0x9b0e49199a19c9c95919738cd929a922,0x2e3a738c9b49c97b1949c9238c2b7ce9,0x8838c00d3a70b33aee7c8b7c7e3a1ebb,0xcab7c8c6c48d2e2988c38cdb33932988,0x48d8e2988048c48d1e295b838c0a9fe7,0xb33934988b938c48d2a29a94b3297f6c,0x38c6c90f7cbb7c8f6c3bd2e4988548cd,0x1b349ac6c3bd8e4988848c3bd1e497ba,0x988b48c3a7d97d93b2bb38c3bd4a49c9,0xd9e48c838c09a92f7cdb7cf16c31d2ed,0xad93bd97d9c76c31d8ed988f48c31d1e,0xb2ee988458c3a74b7e98258c938c31d7,0xc2b1ee9258ca38cb9c93f7ceb7cd76c2,0x38c91daae9c94b7e9126c2b8ee988758,0x929326c915ca58c29928ca9a93be48cb,0x98a719f29a15c8b3c292919980cb58c5,0xbc6cd9d58c29b48c32945f7c9ac58c32,0x7d9c38c19ae58c7d98ad98a38a1959d9,0x8cca6f7c8a7268c319598c7c88f58cd9,0x68c8f7cdbd38c5ac7c6f7cfb7cc15ca2,0x26cd15c19668c9a59568c7f7c1b168c3,0xe9a7c7cdbe38c29a990e9a79a9a39a4,0xd8a68c6c7c9a9f7c9c7c9a368c88768c,0x526cbae15cbab28cf58ce9d58c49c99e,0x68c438cd9d92929dbf38c6aa9cc6c41d,0xe68cd929559a929638c29d68c29a9a9c,0xb3cd9f15cab3c29a98078c29f68c0e29,0x378cf48c2929429286c278cd]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := decSt W_tab 405 [0x290902b38eda,0x27c336f1d54b,0x115944802f9ad,0x27b6bf795b84,0x27c336f1d53c,0x1f561fd128,0x3ed41d2a4411a2,0x27b6bfa15a6f,0x3ed50b042231cc,0x27b755f9c371,0x27b6bf795ba0,0x3fae15c8086492,0x28408721859f,0x1dda3ebd561e,0x1dda7e039dfe,0x1ec857e1be28,0x1dda3ebd55e7,0xf7d31bc7f0ee,0x27b6bf795b85,0x27b6b3b67953,0x191681faf0,0x27b6b3b67954,0x12d2e47540,0x27b6bfc96798,0x27b78d68c680,0x3ed41ceefd6f7b,0x27b6bf7be2a1,0x115944021a82b,0x3ed41ceefd6f6c,0x1dda42bcfbc8,0x27c3b594f0df,0x290902b615e7,0x27c33af17cdc,0x11594480580ba,0x27c33af17ccd,0x1f5a1f78b9,0x3ed41d65ab3ed2,0x27b6bfc6e6df,0x3ed50b0424b8d9,0x27b755f9c50a,0x27b6bf7be2ad,0x3fae15c80aeb9f,0x284087218738,0x1ddab96acb2e,0x1ec857e44535,0x1dda42bcfd78,0xf7d31bca77fb,0x27b6aff2d4e2,0x27b6eb0763e5,0x3ed403e0825745,0x27b6afa54cc3,0x115944017a545,0x3ed403e0825736,0x1dc13441e392,0x27aaa71ed6f1,0x28081ea516b0,0x27aa2c7664a6,0x11594382eeadc,0x27aa2c766497,0x64ba46083,0x3ed404573524e4,0x27b6aff05429,0x3ed468164e8f01,0x27b6eefd0892,0x27b6afa54ccf,0x3fae15b83455c1,0x284087178452,0x1dc1aaf4b140,0x1e256a0e1b5d,0x1dc13441e542,0xf7d30bf3e21d,0x27ef200303aa,0x135a6649e75d000d,0x27b6bf7981c4,0x1b72389753c7a35,0x2f3a4525cf2aa2,0x3ed41ceb39d2ee,0x3ed41ceb9defc6,0x2f3a45a083a6c9,0x3ed41ceb3a432d,0x27b6bf79c0c0,0x3ed41ceb39d2df,0x1dda3ef95f3b,0x3ed41d264e61f1,0x27b6bf799df6,0x3ed41db8cf2ee2,0x2f3aa31809e688,0x27b6bf9ed9e0,0x3ed41d26d085dc,0x27b6bffb746c,0x3ed41d264e61e2,0x1dda7a0dee3e,0x3ed562b6bf7676,0x3ed6bb3d972f6d,0x313db09aef5cf1,0x27b8672f260b,0x3ed562b6bf7667,0x1f200a7f02c3,0x3ed41cebe40402,0x3ed41dc0ba783c,0x3ed7c2556f1e77,0x8ad6b523e054,0x1b72389753c79fd,0x1158e046568f9,0x2f3a4525ced20a,0x3ed41cebe40412,0x27b6bf79ed0c,0x3ed41dc0ba784c,0x27b6c00075de,0x3ed7c2556f1e87,0x3ed41ceaec5c1c,0x1dda3eabe878,0x27b6bf7a292e,0x27e298c7f848,0x1b719acf46ef8a4,0x27b6bf795083,0x3ed41ceb375225,0x3ed41d2a44068e,0x3ed50b042226b8,0x27c336e05048,0x3fae223f6f593a,0x28408f02cda7,0x2f3a4525ceba7c,0x2f3a4525fbc5bc,0x2f3a4525cebb40,0x2f3a459c8e021c,0x2f3aa95ba76c39,0x30b2f308104eab,0x2f3a4525ceba6a,0x3193249e63af,0x18810faf33ea1e9,0xf7df932ee596,0x3ed41ceaec42cc,0xc3bab8314143a,0x27c3372de6db,0x1b72395eca379f0,0x3ee7d5d0df478b,0x3193249ed3e7,0x27c37242a049,0x3ee7d64b93c3c1,0x27c3372de04f,0x3ee7d64c4570ac,0x27c33791fd27,0x3ee7d64b93c3b2,0x31939f53500e,0x3ee833c31a0380,0x11594482877d8,0x27c37242bcc7,0x1922451f93,0x3ee83490fcef87,0x27c404c33c43,0x3ee833c31a0371,0x31f116d98fcd,0x40eb4145ff79e9,0x40eddf98aa667b,0x2a61898b3cce,0x40eb4145ff79da,0x234fe99bf0636,0x3ee7d758d381b5,0x27c337d81163,0x3ee92810196177,0x27c40cae859d,0x44ac8751e45cce,0x2b68a1632bd8,0x1b72395eca379b8,0x1159a7bcc68b4,0x115944802eeaa,0x3ee7d5d0deeef3,0x3193249e7b4f,0x1b72395eca44c11,0x115944803c757,0x192245aacb,0x1159a7bcc68a5,0x1dda3eabcf28,0x3ee7d5d10be2a5,0x3ee7d6479e1f05,0x27c3372b5f86,0x3ee83a06b78922,0x27c3763813ef,0x406083b3206b94,0x28b150163419,0x3193249e63c1,0x319324cb6f01,0x3193249e6485,0x31939b5dab61,0x31f75a77157e,0x1aa4106dff7f0,0x27c336e0502d,0x3ed41d2a443600,0x3ed50b0422562a,0x3fae15c80888f0,0x3ed41ceaecab36,0x3ed41ceb375267,0x27b6bf7950b3,0x3ed50b044a30af,0x3fae15c8306375,0x3ed41eb26abf6c,0x3ed6a22f4922a0,0x27b6bf79e38e,0x421e6add1c23b0,0x3fae165e88cc77,0x27b6c0d031d9,0x27b6bf798fb5,0x191a638a27,0x27b6c04b8b8c,0x1df9a0937744,0x3fae15c8085a43,0x848d25a8b268c,0x53c997c7d41,0x2f3aa95bf27b93,0x1dda7e03c25c,0x30b2f3085b5e05,0x18810faf389b143,0x2f3d1581dd2f06,0x360a88d4a8eab7,0x2f3a459c8e6a86,0x1dda3eac3792,0x5e1341a6501b5e2,0x2f3a459c8e629d,0x30b2f34768126e,0x1dda7e039306,0x18810fb329665ac,0x2f3d15c0e9e36f,0x33371a4cbcd4b3,0x1dda3f948c09,0x563c7954b8d8303,0x1ec857e1b330,0x18811e90c7485d6,0x1ddc5d1e68b0,0x1dda3f0fe5bc,0x12dea78ba6,0x1ddb8b4350df,0x22f13e7c7a9f,0xf7d31bc7e5f6,0x18810faf33fd992,0x5e20e1341d2bd3b,0x564a18de951d5f3,0x95005b8ad591033,0x18810faf33ebb39]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelNA s13_T 7 s13_d_7_6 := levelStepA_fast (nl := 2197) (nx := s13_x_6) (decHints s13_P 2969 [0x9048c4d9df6c478cdb3c29bb3c3b0ed9,0x89bd68c778cd9678c29a9438c578cd9d,0xb87bf68ca78cdb148c54c7c968c225c,0xc49adf6cd9bf6c286c29086c325ca988,0x9a99a4c7cd974b31959868ce78cdb248,0x7caf7cf78cd9294068c568cd9d90e29a,0xba738c2ba78c188cd9088c29a92f2c5c,0x8288cdb348c0ac9ef6c41d386cba425c,0xc41d378cbabae68c688c41d588cbaba8,0xf78ca9788c525ceb3cbaba41dbaba578,0x959499a625c49358c41d448cba9bbac9,0xc349a26c888c8a79a49725cfb3c49491,0x8a38a1959e99a9b49088c458c3492bc7,0x9e9188c7e9548c1cc7c7e98a988c9ae9,0x22e9a926c925cca3b8a7a88c319199a5,0xc3a25c1959d28cb88c0e9a868cdb648c,0xc7c968cdb748c299ec7c9aec7c8a7a26,0x49259c94949c9c9c88c9ae99b49497b4,0x3ce9b25c0c3c49c949d88c0e49488c9b,0x88ce9e9588c758c4949249c26ce88c2c,0xe9848c2e9fc6c098c2c3c491c3cc9e9f,0xbd88c298ce9198c49c9c99a9a688ce9,0xc9aa68cdb948c29a9ab26ce25c398c9a,0xc7cfc6ce9c26c49f25cc9498cf28c398,0xac7c9a4b71b31959368cb68cdba48c2a,0xd89788c9b4929ab88ce99b0e49c9c9,0xf31d30d30d90d90d30d88598c3acb30d,0xd30d90d90d898c838c090cf7c0d7cd7,0xf2c31d1e30d2e90d30d90d88998c31d3,0xd898c98c938c31d6b90d2a0b00d90d4,0x91d10d10da0da0d10d88e98c3abb10d0,0x10da0da0dc98ca38c7b6df7c1d7c5f2c,0xf91d1e10d2ea0d10da0d881a8c91d10d,0x93b898cb38c91daaa0d4aa0d00da0dec,0x598c339590394a8c3393900d1e399b3,0x989c38c1896a8c00e7b3930b89895a8c,0x20d6ff7c8900d3936920d00a1d7a8c08,0x691e08a8c20d698cd38c580dff7c0fcf,0xa8c086860798ce38c21e08900d639303,0xa8c4966a8aa8c2d7c6008c3d7c68a8c9,0xcf38ceb00d6c5bfe7fba0e6a7a8ca0d5,0x998c0294390da8c090d000ca8c800898,0xb8c090d048c4890fa8c0800090d0ea8c,0xa8c20d3b8c0ca8c2b8c90d1b8c8020d0,0x7c08081e03b8c004b8ca98c148c520d9,0x8c80eb0108c05b8cb98c248c40090d30,0x6507c5bf9f2cba0e6a84b8c7b8c90d6b,0xbb8c5bfab8cba6a6a88b8cc98c348c0a,0x6a2a6aafdba2e6a0b8c5bfea8cba6a6a,0xd2e399b394966d98c5bf448cba6a6a4a,0x989a0d68496b8ce98c33923393903900,0xc8989548c14d7c00d89890897b3930b8,0x8c2008600860890cb8c3903690a0d7b8,0x900d393d52c6980d80dd0d6660f98c64,0x498498b20d7b0a8c748c205d7c65d7c8,0xa8c4949239f6ddb8cfada0de52c49849,0xd6cfb8cfad49627da0deb8ca0d6ab8c1,0x62c8c680c8c1e6bb8ca0da0d848c2892,0x80d3c8c66b2a8c948c286663c8c6eb8c,0xb3a8ca48c280d2d6ca0df6d490ad680d,0x909d26c094c8c70909890e097918a8c6,0x91ad09709779109095c8c09598c7d95,0x9f7c8c090930db48c4208c096c8c890e,0x9f7fb1db9308c9c8c898c8c779109092,0x77910909ac8cb1d698cc48c502d308c0,0x9b909798cd48c22e0989b9e26c09709,0x8c6d7cb9408c7d7cb9ac8cbc8c0909b9,0x1ed1df41d0eea7c8c10d5c8c8b9f98cc,0xd0e09ec8c09d909898ce48c6a09f26c,0x930d09090d8c998c09d940909fc8c093,0xd8c0930df48c409091d8c09d909d92e0,0xcb1d5d8c09ec8c4d8c30d3d8cd9091a2,0x91e095d8c09096d8ca98c058c5b1dbc8,0x97d8cb98c158c4090930d786c09d909d,0xeea86d8c9d8c30d8d8cd9091a09508c0,0x8ad8cc98c258c0ab9986c1edef2c41d0,0x1ed0d8c41deaeadd8c1edcd8c41deaea,0x58c41d6aea7bea7aea24d41d2eea2d8c,0x9e4d89b9e908fbb7918b9b9d98c1ed3,0xe5bb9b9e98d8ce98c7e92b86c7e928f,0x28d7cbb10d536c09b910d003ce4d7791,0x8c898ed8c09779110d9d8c40d10d458c,0x909f98c558c20e09b9436c0909b9090e,0xd7cb99d7c536c8928f718f791862d0eb,0x9e91e8c8b902db1dbc8c0a8c658c2099,0x8c1a8ce9e92e9aed2e8cf4d10db62c8b,0x6c4e8cf4d8b95b10d10d3e8c5bb93bcd,0xcb985e8c1eb9dd8c10d10d758c210d73,0x8c858c209b9636cb98e8cb93e8cb97e8,0x6c10daede93dfb9f902d8e8cb9cc8c2a,0x819529419ac8cdc8c3a8c958c202d73,0x4548559e8c5d9296b195f3f5095029a9,0xb9e8c19be8c40901950ae8c19435955,0x194594ba38fbe8c4545df445ae8c45ba,0x418cb18c4875c21b179ce8c69594df59,0x25e7c2de8cee8c592de8c25d4c8c4a8c,0x36c975cc9bacbb9f5d6bedbafe8cbd7c,0x9b75c0f8ca1d78d5c8c5a8cc9c18c599,0x9808c42b404c75c090a9440f8c474341,0xa36ce75c1f8c6a454d75c4451f8c090a,0x93029908c42f8c344744f75c090296a,0xd20d69272c59194a1d185c2f8c3f8c4,0x58ca08c4092a08c8b17920d285c5d3c2,0xc24f8c385cc94424f8c20d6c8c8b20dc,0x6d3c6a93ff5dc93f8cc95f8ccd7c2c08,0x6a7c8c4a6ad58c466acbb9836c6a485c,0x9896f8c8b1403c593bea3d6cea454445,0x7f8c127f8cb1d02d16a8ce58c4279117,0xea3bf97a8cf58c1b91ef96f9f98bf922,0xa1d09545091550545a85c04555455955,0xf8c50a29fa1d068c850950a1d55b5545,0x95555b1e4090168c2444504485090548,0x8c8c395959391968d21b1795969ea2c5,0x3c20d6df59197adb85ce08c59f8ca03c,0xd268ce08c06920d28b17920d5c85c9d,0x8cc945b4bf8c0a5b45af8c20d9c8c8b2,0xc8a8c368c85d85cced20acbb9af8c69f,0x95b42b4040a9428f8c4743419f08cac8,0x2093a6c42b40040fbd424244cf8c090a,0x17979446959198cf8c52df8c4090568c,0x595c9bf8c4090768c25b40900e9d5424,0x8c1e47e7c542156e7c54f85c245548df,0xc221b090868c2409005b44542b4048ef,0x8c968c24550950095c54b8585ee8cdf8,0xaea009c697c0a697c8e7c8e7c5bc8c9a,0x48f409c9dfbd7c309cc9209c0a109c20,0x9c4e7cb36c609c195ccd7c6509c3e7c,0xa2e7c0aa09c2cbbf8c4d6c809ccbb97,0xf8c0b509c0a0ae09c0ad09c0a8b09c0a,0xc22a09cad7ccc8caa8ca68c240a295c5,0x54d6ceab36c6a395c48fba20afe8c009,0xadf8c21e7c5442f08cdc8cba8cb68c8,0xa0ad9296b19d909d98029293ea9455,0xaba0aba8119c55b5019c0904450f09c,0xdbabac9ba50eba019c41dbbba6a8319c,0x9c2b40429519c495c09042a44044a941,0x8cca8c218cd18cee8c595c0a719ca961,0x919c0903ca03ca9445f09c454d819cec,0x4b19cfc8cda8ca19ce18c68d795c1a09,0xa619cba019cd19c0ac19c0a1b819c45b,0xd8cea8c318cf18c15d4895c28dea06d6,0x2a44f19c4400c95c090444b95ce19c40,0x29c409d95c09040444029c2b40f68c09,0x9a904e19c42b40a94a9229c2b4029441,0x980a96b194d90980e95cd929800ea90,0x9c49b20d45519c40a5c129c448329cd9,0x91a0920d1a5cdd3c20d20d0529ca9f1,0x29c40ad08c729c1d8c629c20d278c20d,0xa6a6a619c929c0a829c0a729c2a5c1b0,0x78c6a47e3cea3a5ced3c6a06d0b229cb,0xb29c0fd3cc03ca29ca944542d8c6a6a3,0xad29c40a8c29cb1dfa8c478c11a1a090,0x78cf947e3c6a0e3c28dbaeaeae29c0a0,0x925d1a0987d01b2c45554d5eaea0b8c5,0xfa5c5039c3d8c1b8cf29c028c59ea5ca,0xd0b5c8e3c20d87da977d139c0455719c,0x39c4d8c239c20d678c20d9b20d1a0920,0xc778c17ab1db1d1a01a1a8b1a2b45553,0x9c4090878c45045450908439c1a1a2b8,0xa5d8c3b8c978c2090a1b5c0a0a2b2c13,0x39cea339c6a039cba45b42e7c0a540a0,0x446d8c4b8ca78c1e7c8e7c52b5c819c4,0xc42b404a941b090639c24092b40005b4,0x80a96b194d9098029800ea909a904539,0x39c0aba029c50a8839c0a5739c0ad909,0x20a7d8c5b8ce78c240aea0a6a4b5c0a7,0xe6a9e8cbacbb9fb615dc98e7c0abf8c,0x19cba0a0af08cea0a0a0b6af78c4ea0b,0x228c2696c5b5ca9ba1a0916d00aba452,0xa9839c456a0a6b5c0a4b2c8d8c6b8ca9,0x88c206a1a090a6a7b5cae3c6a013c16d,0x1a01a1aa9939c45ea0a0a6a9d8c2a6a0,0xc0aa39c0aea7a1a7b8c188c1091a0a1a,0xc288c850a9b5c829cd39c0ac39c0ab39,0xc929c6ad19cbac19c88d39c0aad8c8b8,0x8c9b8c388c0bbf8c4ab5ce29ceaea049,0xaba2a90ababa0a80aba0a8149c0a0abd,0xdea97d6ad19c449c419c349cba0a41db,0x3be39ccd8cab8c918c328c2a8fbb5c38,0xe3ceacb5cbe3c6a97dba929c549c6a0a,0xe29c649cea0af39cdd8c6a6a588c26ad,0x45eaeabb8c688c21ade3c6ace3c38dba,0xaea0a6a6a0aba0af08c1a09eb0a8fa9,0x9cc958f10eb92fb5c5966260b6a788c2,0xb22419595929e7c25b2749c5b259c974,0xe3c64d4090428c440900045921b17903,0x4d60f3c49492c5c6d0d56661c5c1666f,0x40904888c403c5c09028b17926959194,0x1279179010695919da10eb9d0d64c5c6,0x4179593b225945909599bb94140988c4,0x959392ef8ced8c39595922393921919,0x2e22b4222146c046c5c1f3c392259459,0x3c0591922ff8c4fd8c09cb8c39668c59,0xd0d200e8c00a88c269694179247c5c2f,0xa6c867ccbb9d0d6d0d4ed35d6b5852da,0x98491e5b2e85520bbf8c62dd0db88c24,0xc966e2849c209c9b497bcb8b988b4984,0x9c88b496c97b19288b498494960ec9b9,0x49b49c4a6c9849cdf6c99c5c49666894,0xc9ddf80eb9349c1e8c390e49ac5c4f3c,0xcc98b49c5b2d49cedf29b49c2dc9c49c,0x8d6c246ccc5c3b482ccbb9f49c622e49,0x6f3c2c9d49c409c2e8cdb8c528c059c4,0x2846c6df3c6ec5c8f3c628159c2f9666,0x490d5c680d666fc5c2509c3e8c86d88c,0x88c461d5caf3c6f9626359c666269f3c,0xd6c446c0bbf3c2262d5c6609c4e8c66e,0x59c0eb92cb0eb9709c09b9eb8cf88c2b,0xb9b9fb8c098c1b92b9546ccf3c559c64,0x99ad6a3f00f44fb93fd62159c1e2809c,0xe8c0c8c659c628c2946c8d5cc964dcbb,0x3fe49c859cb9759c62e2259c1e2b09c5,0xc68959c22ad6cb92b646c69d5cff3c6a,0x6ad5c004c69ad62221b909c6e8cb91c8,0x96f9cbb9222d09c7e8c66198c24a6f96,0xbd5c88d2e09cb9b92c8c298c1aab9b9f,0x2c24a09c8e8c3c8c398c2bd6cb98746c,0x2ad7c02d80db59cb59cc8]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2)) ++ ((s13_d_7_3 ++ s13_d_7_4) ++ (s13_d_7_5 ++ s13_d_7_6)))
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := (LevelNA_append (LevelNA_append s13_l_7_0 (LevelNA_append s13_l_7_1 s13_l_7_2)) (LevelNA_append (LevelNA_append s13_l_7_3 s13_l_7_4) (LevelNA_append s13_l_7_5 s13_l_7_6)))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1679 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := decSt W_tab 405 [0x27b7dc99a264,0x297378481c79,0x645862b9d2f29,0x3f9a43d800f20a,0x139b7041d1d2d3b,0x3ed43c4d35857d,0xdba5a01abc7fc5,0x27b74a0ed41d,0x3ed41d8555d219,0x27c3d149df7a,0x3ed41d8555d21a,0x1ddad9155e76,0x27b6cba5528d,0x3f72a05dca0e3d,0x1a775f9312917e1,0xc64c7ebeb12d,0x29c4e747e676,0x659581c063133,0x3ed43cb3d0a5c4,0xdba5a08157a00c,0x27b726760cee,0x3ed4bfd8bfe26c,0x286624b3efcd,0x3ed4bfd8bfe26d,0x1e7d2c7f6ec9,0x852c18e7be532,0x27ef1821bbcb,0x3ed43c4cd3eb13,0xdba5a01a5ae55b,0x3ed41ceaec8867,0x27c336e095c8,0x3ed41ceaec8868,0x1dda3eac14c4,0x27ef1821bbc0,0x197c8a077c4ab45,0x3f2d413948bb8f,0x27ef18293dc6,0x3f72d84f75be8a,0x281b15132d87,0x4193e5a2bd769d,0x1a7763122d4c82e,0x3f9a7c3047c29e,0x4214ba3d6803de,0x139b73c7563fdcf,0x3f2d41413404e9,0x27ef33d93c56,0xdba5d873035059,0x3f2dea47199dd9,0x285fd935220d,0x3fb39aa873912c4,0x284401fb84c44,0x27ef1821bba2,0x27ef1821bd3b,0x27ef1817ba55,0x3f2d412d5dcc3d,0x27ef200303aa,0x3f2d412d5dcc5c,0x27b6bf795090,0x3f2d412d5dcc3e,0x76fe811d589a,0x191b1f4032,0x2a422f96584a,0x101c24fb8a4a6,0x3ed43c4cd3eb08,0xdba5a01a5ae550,0x3ed41ceaec7700,0x27c336e08461,0x3ed41ceaec7701,0x1dda3eac035d,0x197c8682b072f6d,0x101c24fc026ac,0x197c8cc5113531c,0x10c351776a2bc,0x197c8e55f8969e0,0x197c86832f278c7,0x197c86904cd9098,0x27b7a52aa0ee,0x101c24fb8a488,0x101c24fb8a621,0x101c24faea33b,0x197c8681f1c401b,0x101c25799ec90,0x101bc13fc66e0,0x27b6bf7950c4,0x27b6cb643fd6,0x191a638a12,0x2833ffedfc61,0xc64c7e85208e,0x3ed4303c6c2d16,0x27b7364c9e02,0x28f62ff9aaa5,0x3ed43024aa5108,0x27b71e8ac1f4,0x1e5b09c703bf4,0x3ed43c58beda39,0xdba5a02645d481,0x27b6cb643fca,0x27b6bf79507a,0x3ed42fc598df85,0x27d6118cece6,0x3ed42fc598df86,0x1ded19586be2,0x191a6b0c3d,0x27b7dca1248f,0x27b6cbaf5571,0x28f630012cd0,0x27b6cba0511b,0x1e5b09c77be1f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelNA s13_T 8 s13_d_8_0 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 4092 [0x3d11771e38a5d1153d11143d111e7ee3,0x9814f58b5d98f1597998f598fde38886,0x22a3dbbce3885ad59c5d593d98f1e325,0xd719771e28872dbb1e322b4d22212792,0xb3d77a3d81d1159309350977971d6971,0xd79e1d69e1d71977788d4d781d71d788,0x86ad77b3d11593f0d32f0db5df0d17f0,0xd6950d2b5919050d8824d7f0de1d704d,0x887ad7299f2d4867d59343a5d0950d50,0x1d01d5919601d88816d9950d9988b6ad,0x8cb04d722593ca32ca5ca94db901d690,0x3d0e3a1e40d8e7795e78889adca01dca,0x84fd3a3a40d40d776972b16d72d0e3a9,0x29a902a887fd749f5943352a69591988,0xd4d970cf3d29c5d5292942963d090e2a,0xcc7d0e292a2a29a96b4fd292a291bfb,0x73d297a292e2a29a929a90e2a88cad97,0x70c29292a2a298692a24d970c03d0e29,0x8808d7f7d599fd3324a6959198ab5fd9,0x4d2cd221e49e3d4983db90e4a49c964a,0x5d492494a4a49c99b36d494a491babe,0x4d49aa492e4a49c949c90e4a88afd2cd,0xcd49494a4a490b694a14d2cd22d0e49a,0x33695b196e3693694e3191e34b3b6fd2,0x1933388834f11771e3828d3e17771777,0xd3388856d23d151707501bd183336933,0x1c1d179c1d3336933193338859f23d21,0x6d4ad332bd8dfd121746d7246d58d46d,0x7177111c1d891bd6b11e7194e78884f4,0x1d825d7754d897711c1d815d7197192e,0x154bd11e758d39118b153917e711ffdc,0x6d3917e7800f1164d5775bdeb771179f,0x86bd7776deb7711a4f1221e7118b1225,0x179dfd7bd3a5d028d5a59190951d1122,0x5a88bd25a4bd4186d1747815d51d1a8d,0x54f94d638d59dbb9e2d8889f5a51d96d,0xd88bd1217e0d72e0d5e0d179c1d2bd3,0x900d8900d8e3695e388abde0de2d9bde,0x832b6b76d7bb0db0d5bd7bb0db0d54d8,0x75179441c35919888cbdb0d3900d8933,0x7a7a59f2963d034fd9a9097a8fbd1147,0xd97acbdd91b7b6bdd964d5d9d94d925d,0xe7a29a98830f0ed97a7a1cd29d9a90cd,0x8d7a7a84f2973dd92a2944f7a7ad9a90,0x50fd9d97a7adbd29d9a9797a98d0ed97,0xb9aa890f1180f77217979aa70f359198,0x900fe9ffdc1daaaa94f4983d6bfde9c9,0xad4f49e9c950fe9aaebde91bb8d221ee,0xbdaaaae93b0eaa49c9883cde92e90ea,0x9c979aa88d0ee9aaaa74f49a4de94a49,0xe733696e3ae194b0cde9e9aaaa20f49e,0x91e28f4f7733191922b0f22a0f277793,0xc5b9f477331919515f5c0f43e76e35e1,0xf49919a0f244b0f44194192b40488d51,0x40909944cd409c9f40970030c0f499e0,0xd7e0dca30eca195ca2cae0db9ca625f4,0x743419194c6d44885cde0d0eca4cd4e0,0x945cd42b4040b9f4a9f4f42b4044f0f4,0x802a4401f42b40a940ea935f48cd090a,0x98029800ea909a9005fa9a94d909bb4,0x1cc911f191928e8dd909800ea94194d9,0xf5b221ec988b49621f44b71b37b19f6,0x2c9e8d9b49c9c90b25fe99b0e49c9c9d,0x949c94ac98271ce99b4949c9c9171c5b,0x491e7b19c9e99b2e49d8d3ec9e93baac,0x91928888f8d3e77e37e192b8cde99b49,0x65f59855f1e74e32e198888831f77331,0x74d5965d7319225955d59592871f5959,0x77977929d733693695e3193193373359,0x8a5f733888849d15918881f5839d78eb,0x75d839888b1f2e369369ce33c0c33388,0x193338802f39888e1f1e3e6d39888888,0x695b1955dd57521d523d3693692e3193,0x696e3193e306f55512f3357dd56dd333,0xaf5fa1c3695b193f9f23d523d523d1e3,0x75998f6e38822f51af59dd23d1e35880,0x3192e399d5959546f33592af59889d59,0x852f588888a9d0dd758dbb3336933319,0x9d7719719777888872f332259885af28,0xd1c77779791986af779779775352b52,0x77759359395eb1e7ddd555792f757af5,0x97192e78d1c595957eb7598af5988a2f,0x96f771a2f7796af0dd3b5d89f9f39d71,0x88b6f7c2f71159882e1c288aaf588888,0x5dd99ae1c3e5ff8dc0f42b591941908,0xd28e6f596f4bd0976f5a88c6f7a9df2d,0xb45f99817f19995a99998b998888880e,0xbf1c5a8b9d9989d9989f1c99cb91f998,0xbf5a002c992ed99281bf8a6f5a86f5a8,0x5356585d5919819bcd5ca580c8888883,0xf55888bf225919819286bf5e6f5575b9,0x3ebd1f59ccd5919ccd1915f99680c557,0x1bf212c7bb2f5a88f02c78b36f99e02c,0xed995a0e9988888888abf5951bf199bf,0x9996dd99eb95f99871f9955d67f19994,0xa8222c1ebf795a0d1c5a8bdd998f12c6,0xc99522c9986bfd9d19422c50dcb8baf5,0x935939539d9f55939888888722c5a622,0x5e22c39598abf592bf59759759b95935,0x539eb59d39222dbca59b959395977f59,0xf5922212792792285b9223b23b2220af,0xe1953f1e193191e243f533fb923f3913,0x3f59dbab9bdb0ed5e79e3190cf1953f1,0x2fdb7e3699e38887f59863f773319191,0x3f39dbab9bdbabc2fb0d5bd3900db0d9,0xf3a8e7797e788e32c39882cfdb331932,0xbdbab9bdbf6f72f3a93d46f40d3a5b12,0x9d3742c59419888884b2cf3a771972b5,0x5293dd31fb9f4a9097f819195942c7f,0xed1956ed53b4b63f5822c507f50950b5,0x9a929880ca98bcf8195b5acf588ed587,0xad9cdd29c5d52a294dd1dd299bdcd3bd,0xcf295ed6b19543f5eb912cb6fd964d57,0x91959c7f7393742c5959889ed57cfd94,0x9e9d4bf59d95939539ecd55939d7f591,0x59fcf396959c6decf59dcf5342c39595,0xa959a959980c39280df59195b51e7f79,0xf391af53902fa1f395941fa959d51ca9,0xd9e32c3987f5919595ebcbcaf0b5d982,0xc5881df7f7f31ad59f6d1989b9ed58cf,0x8fcdc9d0fc9a80c18f5908f2762c2662,0xb8ebcbd2fe900fb966f49e3d6db79d6b,0xdf49828fc98bdb4b4b932c220b8ebdb4,0xc9c9e9c949a80cc98272c28888aede93,0xdde922d99d4a498b06f49f5f2dd49d8d,0xc2de96cf491cf7b196df88d8d1caae9d,0xed773319198ced1e74e35e195b1b8b3b,0x2c58b72c1e7797771e3694e3ae19888d,0xe34e1988f72c5bdf57733191985adf42,0xd5a99099901e2858f773319192e23e76,0x8482c99198b72c994adfd9d9919419ce,0xe992edf5a8ddf5a799993992998f8d99,0x1922bcd5ca7dfe0dcab9ca688982c5a0,0x919522c82ce0d0eca2edf2723caca222,0xa909802fdfd974b36b1919a9d82ca941,0xe2958fa9831fa9a9bdf5a9a94a9dedd9,0xea9b3f0ea9f82cd929a9a90ba3fd9d90,0xd9a9a97aa929a92aa98192cd9d929290,0xd929291e6b193bd9d92e292ad3ea98df,0x6692c24b71b37b19192c3f5b28392cd9,0xc2e924949222fcd082cc99dfe9c98b49,0x92c95b22c9792cc9392c9b49c95b2b82,0xc948fe9c93baac949c94ac9892c2e924,0x49491e7b192e99b2e4909d3ec9182c0e,0x7d3f73693695e3193193333bf82ce99b,0x59df3f12188d92c288a92c8eb7797796,0xa2c6885a2c336936901fe38881a2c733,0xc6888da2c1e3e6d398ba2c6aa2c83988,0x958656d21de3f73694e31932b2c391b2,0x194e388886b2c3328584b2c02a8f0af3,0xe3695b193222cb2c2e2bb2cbb33695e3,0x3d89bb2ce3f3d3f777191e288db2cbb2,0x73c2c712181c2c0920c2c509779fa77a,0x2c72028c2c3aa2c29955f59198884c2c,0x2b595919228888cc2c2224222092889c,0x83d2c1e21922092d2c72021d2c3ba2c2,0xf0299861f455d8d2c1945a0999022888,0x2092b4109794cb2c20049d2c0694abf3,0xdd2c4cd2c09bd2c0ad2c9922419250d4,0x5e79e30e2c1e190e2c4e19fd2c2ed2c4,0x9a81e2c7733191913f595b3d2c9acc2c,0xd9b6b0d3c2cdb4e369ae34e2c593e2c,0xe2cdb3319323f395b4d2c6dc2c76d390,0x9b3a6b2c3a4e7799e79e2c398e2c6885,0x733fb95b5d2cb9ec2c72db940d3adb2c,0x2c35919de2cb9ce2cb983b5e2c3a7719,0xfa2c58fa965d4b22481f2c528fe2c7ee,0x2c40a0d2c6bd094c2cd9f3d05b7b2c29,0xf2c295f2ca987b2b3b1e2c43f0a55b7d,0x93bd9a929a9bf2c0a89f2c0a87f2cd96,0xad903d0a2a29fb2c0a29cb88f292ada,0xe2cd97e2c292e2c6b19cf2c98d0a7ad9,0xb496193e2ff2c1e2192ef2c0adf2c0ab,0xb26c2cb9224a29b2c6cb3a2c674dc988,0x5bce2cb98e2c63e2c7b19222fd2c2220,0x1922103c22212792003c23b2c3f1e28b,0x2ab2c39cb4a2c39225b259c959b95939,0xbde2cb99e2c394e2c59192e27c2cb922,0x11303c111203c11777177702fe3228b5,0x3c1e74e36e19888603c11771e38403c,0x13729d711771d77888c03c773319198a,0xc1171d71d6b118b18b171d71d89d3f71,0x89413c711313c18113c2e18b18b11013,0x6739d71117e1d778713c118513c1171d,0x1913c4e18b18b16e1d89e1de1d6b1137,0x1e1d89d13c711c13c168a13c118b18b1,0x1203c170d123c318a2d11023c68e13c1,0x11108b16979079a2da2d097969098b10,0x1723c1a2d8523c1423c1118223c15c0c,0xa92c70d75f48a23c194109a2d08823c,0x1469a2d8b1794a2d0a2d04790694a2d1,0xa2d0033c70d8e23c428c23c4109013c1,0x11b1581d1171d8988233c4133c45c0c1,0xc1e121d171d2b571d6b111e3f81d111b,0x11833c51171d89733c81d11633c15533,0x8b1c0d1303c160db33c317cdc0d8933c,0x1c0d17cd8b16979c0d790ec0d7969c0d,0xc1f33c1c0d8d33c1e1423cc33c223c11,0xd49d60d8243c1960d17cdc0dc0d8043,0x8b1793ec0d79c0d69c0dc0d1c0dc92c6,0x88543cc23c443c913c11c0d17cd69c0d,0x1d8988888b43c7cd1c0dc0da43c60d88,0x1e1222e1d6b2e11b11b1220ddf0d111e,0x1e1d89b8ff0d11353c1253c12153c212,0xc3a5d4b403c9928d51d50d11228553c1,0x17907950d50d0950d69096909091f753,0x53c1c23c45b8a13c51d51d113c01853c,0xd50d887b153c2da743c5be23c4523c19,0x59d394d4b503cca38d0b01d888d53c51,0x2d796e2d213c0b01d6901d690e01d7b6,0xa53c12188163c289bd33c5f23c16179e,0x777ae31938963c6e3888563c0b01d7b8,0x6bb8f8aab5b733c8a8b7bd13c777413c,0x9118073c111b18888b63c8a77336936b,0x3a1100d140d40d1b2111273c1118b117,0x40d40d8940d40d6b11100d11a2c3aa5f,0xd89b63c3a8b16bd53c1100d11100d1,0x1079797a873c2a0969773c3888373c11,0x3d4b603ca934f7a2a8b73c1148973c51,0xc7a8513c7a7a07a0e2a092a0901dd296,0xa2a4b5b8b6bd43c833c51a233c48be13,0xa88083c0e7af73c2a2ae73c298b373c7,0x3d1a4b703ca92944f0e7a0e2a88383c1,0x2a653c1acb043cf13c0e7a3e2a88f297,0x883c38683c473c1a7a7a2a2ad63c2969,0x83c2c83c211b83c79796a83c4a983c69,0x3a2c4983d4b803cc9bfdaa4a8e83c11d,0xcb6b4b333c023c61eaa713caa2e4a7b6,0xa4a093c49fb573caa4a5b5b063c22f98,0xd0eaa0e4a88493cf928293c0eaa193c4,0x3c0eaa3e4a2dd49a4df94b903cc9490b,0xf9aaaa4a4af63c49694aa33cf99bfb81,0x3c11e38993c1893c1793cae38b5b673c,0xe382a3c111a3c1110a3c3e1de38888b9,0x793c70d88a3c30a2da2d08884a3c1e11,0xa2d0a2d079069a2d6905a2c70db1f01,0x3c70d8fa3c018da3c1188aa3c0a2da2d,0x171d71d89884b3c03b3c12b3c0a2d01b,0xd8971d71d896a2c81d113131b5f81d11,0xb3c81d119b3c187b3c111da3c1171d71,0xb3c360d0ec0d8db3c118bb3c1171d89a,0x9c0d69c0d7a2c60d75d60d1893c60d8f,0xc111ea3c82c3caa3c1c3c4ec0d79c0d6,0x888bc3c189c3cc0dc0d8c3c60d8884c3,0x1d6b1131316f0dd5ff0d1e1e1de1d898,0x13d3c12d3c168ab4c3c2e16e1d89e1de,0x117d3c685d3c11e1d894d3cf0d1]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := decSt W_tab 405 [0x27b6d3570b48,0x8ad6ad4a1a70,0x191a6b0c31,0x27b6cb5a3e81,0x191a5988bd,0x27b6cb5a3e78,0x192e25c015,0x27b6cb5a3e79,0x12ea883a65,0x4194117c0c1e74,0x3f9aa809966a75,0x40cdde17f20a10,0x139b7684eb2a5a6,0x3f72a00aa38c0c,0xdba6044c51f830,0x8ad6ec9ce315,0x3f738df84de397,0x28a4c0f9e0a8,0x4f612e11189892b,0x322cfa3005c94,0x281af1706379,0x281af166622c,0x3f729ff6cd5360,0x281af951ab81,0x3f729ff6cd5397,0x27b6bf7950a8,0x3f729ff6cd5361,0xbc5d4a8cdfbd,0x1a776760a9986c9,0x1a775f8de0295b0,0x10ba520072090,0x1a775f9c79f898f,0x27b7bcec7cfc,0x10bab47ed258d,0x10bab47e32440,0x1a775f8ca2c5d04,0x10bab4fce6d95,0x10ba50c30e7e5,0x27b6bf7950ba,0xc64ccda97a75,0x3f9a43eb759020,0xdba61d5ac80ef4,0x3f9b5db26e8f82,0x28d09a48887f,0x4b91f63690661,0x2833ffe67a3d,0x2833ffe67bd6,0x3f9a43d79f5774,0x283407c7c245,0x27b6bf7950e6,0x3f9a43d79f5775,0xe4012b5ee3d1,0x139b7043091cb51,0xc6465697996d,0x139b704f68bf51b,0x27b79949b2e7,0xc64c7e7d9e6a,0xc64c7e7da003,0x139b7041cbb92a5,0xc64c865ee672,0xc64642c160c2,0x27b6bf7950bf,0x3ed43c4cd3eb56,0x401b1886201d61,0x28856ee64433,0x4074493ff8a68e,0x28bdcf6ff76c,0x3f68b7126f0b07,0x2814add2ddc1,0x2814addf615e,0x1955c32eb0,0xdba5a02e311ddb,0x8ad0855c934f,0x8ad6c8fa1900,0x3ed43c4cd3eaea,0x27b6d34f8924,0x27b6d34f8abd,0x27b6d34587d7,0x3ed43c4cd3eaf9,0x27b6bf795083,0x3ed43c4cd3eae7,0x27e298c7f848,0x3ed43c4cd3eae8,0x1df9a0937744,0xdba5a01a5ae620,0xdba5a01a5ae532,0x8ad6ad42984c,0x8ad6ad4299e5,0x8ad6ad3896ff,0xdba5a01a5ae52f,0x8ad6b523e054,0x8ad071865aa4,0x27b6bf79509f,0x27b6bf7950a5,0x27b6bf7950ae,0x3ed41ceaec478a,0x27c336e054eb,0x3ed41ceaec478b,0x1dda3eabd3e7,0x27b6bf795bb8,0x27b6bf795bc1,0x191a6396b2,0x191a5993cc,0x27b6bf795b84,0x192244dd21,0x27b6bf795b85,0x12dea75771,0x191a5c1ad9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelNA s13_T 8 s13_d_8_1 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 4409 [0xa2c998e5f088d3c307b993c9950d50d0,0xd3caa3c00e50d0050d050d06950d690a,0xd00e3c9988ab89bcb6bfa3c08bd3c1a,0xba93cca01d01d6884e3c03e3c081e3c5,0x1d696601d60e01d6e6d63ca6ca85dca7,0xca88dd3c1687e3c68cb6b0b3c01d6690,0xf3c1e3fe3c6ee3c6888ae3c01d69e3c,0x1888881f3c336937bababcb7b1b3c8e3,0xd89af3c1119f3c11179791187f3c113,0xd40d89da2c3ae1f3a11b93c13a140d4,0xc3a7b1e3c11bc3c1113b3c140d40d894,0x4c17900d00d8ff3c1888bf3c40d891f3,0x2e3c3e40dea2c3af1f3a0e40d204c110,0x704c0329888304c40d40d2f3c3a8b17b,0xa2a0e04c08c04c1088904c2a804c0690,0x2a02a00e2a0fa2c2983dd806bc93c292,0xc2a03f3c2986b4e3c07beb85b4b3c02a,0x290e2a8888214c2a2a114c298ab6bbf3,0x4f3c29692a7bdc3c0e2a0b2c296bd93c,0x4ab14c66968914c368714c6bcf3c2a2a,0x96be93c494a4a688f14c618d14c6c14c,0x6b5b3c4a60e4a64a4a61b2c8494979d4,0xb6bdf3c4a65f3c49ee3c68cb7d3c68fb,0xbf93c490e4a8888324c4a4a224c496b8,0x3c4a4a6f3c49694a6b6b3c0e4af5f496,0x335924c5824c5521d598f5e36b8b6bef,0x521d54b54b58971d53575b24c555a24c,0x4c5e24c5d24c11569794b5c24c179579,0xd558971d5353581d5034c55521d71df2,0x521d71d434c5334c5234c5134c21d521,0x1d69e1d89e1d56d3b5d7f9f1bd534c55,0x88734c586634c21d21d1134c179c24ce,0x144c3888d34c21de1dc34c1158a34c02,0x34c533c0344c0244c00400690f2d05dd,0x5ca5ca844c000744c08544c850444c56,0xc5444c5521d5b953b0c54b54b5601d53,0x65d44c55c44c01db44c2854b53b28944,0x6966601d01d60af5ca6ca5ca54fca01d,0x1d4b5588e44c53b0c63b0c53b0c501d,0x5454c6354c5254c3b0c01d6154cca569,0x4c0754c00069000824c0654c316f554c,0x54c088954c58e44c56906903b234c085,0x98e54c1905b7dd064f9950d0d54c000c,0xd24c050d50d050d06900050d50d0a8f9,0x950d69050d08834c37d8164c1064c790,0x564c0464c37d50d0364c994b8944c06,0xb8954c1e521d5b95601d535ca588664c,0x192285ca2bdb901d65b64c55a64c01dd,0xcca2544c212792285b9285601d01d622,0x23d7e3197e31e2e64c5d64cb901d6c64,0xb8b4b3b8bc34c23d733c434c723df24c,0x21d15e21d888888f64c23d336931b4b6,0xa93da24c73a5b12f3a40d40d21d21d79,0xa6921d1b4b6b8b4b3b744c2e40d6b2c3,0x5c74c04690388888674c40d40df64c3,0x74c0074c505050502a400505005694b5,0x84c05692a505f74c04b5e74c05d74c56,0xa02a02a2a07b2c29c5d5a9059f292a00,0x74c294b5e64c5564c0d34c5b0c833c57,0xb505c74c05038184c2a5774c5b0c2a01,0x95384c5874c0274c5055050050505694,0xa020684c5692a5107952a584c0484c01,0x2a052a2a02a2a08b2c2922f50cfd292,0xc6b0c2a0374c294b5354c50e34c6b0c5,0xb84c86a84c5b4a69984c38784c2a5974,0x4a64a9b2c49e3dc9addd84c5c84c2085,0x21b88b7b454c63b7bf34cc8d933cb90e,0x8f84c6b4a4ae84c494b5ba74c4a474c2,0x24cc9498b06f4974f494a4a8494c2888,0x9694aa33c534caac8d034c6b3e4a22db,0xd7bb2c58d33b83b0bb74c6b4a4a574c4,0x694c1fa179fa4adb971d8971d6971da3,0x94c2b71dc94c1218a94c09288794c509,0x4cb92050d6950d299299b9d1a4c3888d,0xd022886a4c50d5a4c2422209247d882a,0x69050d50d02990ba9d089a4c0dfd9950,0xa4c99544c20153c247d694c08ba4c1e0,0x2b4c31b4c20b4c0fa4c0ea4c47d50d0d,0x9b9883b4cb92050d50d6950d299242f,0x950d022887b4c50d6b4c1e206950d202,0x69450d50d02990b32f48ab4c19469f0,0x4209096c0c48cb4c1097942050d0450d,0xc40c4c4fb4c0950d0eb4c992243b250d,0xa77b9a46dc94c46d5e3199e32c4c21c4,0x46d33693c64c9a6b6b4c9a6b5a4cb8f9,0xd4adb94adb94ad7c4c9a6c4c9a883c4c,0x3adb2c9b3a72f3a40d40d79b911eb94a,0x9d64cb96b7b4cb96b6a4c2e40d72d3b7,0xbc4cb9ac4cb988c4c40d40d3c4c3a69b,0xdd292248fc4c52208dc4cb92a69cc4c3,0xc0553c09d94c51f2a00e2af3da9eb2cc,0xb8c4c2a4c4ce64c0a56b9b4c40a6b8a4,0x4c0a886d4c0a84d4c51f2a2a3d4c2987,0x3e2a03d0aa929fb2c0a2984f292a2a9d,0x1f2a2a5c4c29692a653c0a7a51f0a51f,0x63b6e23b2cd4c22bd4c0aad4c0a9c4c5,0x2f94cb94a64a4a6225b266f4994fb94a,0xb5bac4cb94a66c4c493b2222c4c2220b,0x63b22ed4c222127924a22dd4c2192227,0xcb9224a24a64a4a6222dc1c4968db94a,0xb5bbc4cb94a67c4c493b221b4c2220a4,0xfa6b111c24c6b17fa71176af7b3d7227,0xc713e4c1e12e4c1e11e4c1fa8fd4c111,0xd0976f9e4c7118e4cfa11885e4c894e4,0x2b409109179694c533c0ae4c89113c4b,0xae0dfe4c1e0988ce4c8509be4c58fd4c,0xc5be4c5179579fa5b952b565213c575c,0xf4c754f4c55e2d82f4c12179579280f4,0x1579093e179091794c1096f4c6b11095,0x97af09109c4d5a9f4c10909187f4c11,0x4c6909e24c09313c1090c2c5a8af4c19,0x11093e4cef4c1179091098894cd1d8cf,0x5cd1dff4c5a80f4c09790950d092e4c,0x285e0d1104d8988205c09105c0951d10,0xc89d8fe0d2ce4c23e18b12856b2e11b1,0x24c81d413c1e7196e71122705c511605,0xb3b3b7b4e4c2e7c94c81d733c8a381df,0xd88b05c8a8905c77805c81d797d8f8a6,0xd8971d0b8971d898971d8971d898971,0x891e00d3c2c81d5bd89381d92f81d890,0xd89805c81d7989605c896b3b3b7b5e4c,0x5797951147909509788015c898e05c00,0x5095096e4cbb40950509513c50950909,0x97a5415c09795095095315c5093b905c,0xc7b094c2cd964d5a9097b09d4dd90957,0x5c097e4c7b09d94c3ad833c52a09613,0x15c7a57b09f05c3ada05cd9795705c51,0xd5d1b2111792e1815c18b1715c11b185,0x91e17a11e94c2b56b1115c2c0b50911,0x9b15c78915c7a511015c89b05cd97915,0xe900fab11d15c209850917979aac15c8,0x8e4cfa0eaab9f94c33d933c6713c6c2c,0x15ce92b515caa3bc05c22f988b3b3b5b,0xaa14de9325cf9288025c0eaaf15c33de,0xd034c33d813caaaa88df9c9e9ddde9aa,0xaaa215c33dd05cbb791eaaa33cf94a33,0x3c29925aa6f425c715da15cf91b315ca,0x422209fd4c1625c17920242d525c89a1,0xc09efd51d096ad2b228925c51d8725c2,0x4c09c25c09b13c51d0925a0b96f09b25,0xc2090e4c0909d25c097909153c242d63,0x35c09035c0951d09f25c42de25c5ace4,0x791089435c6b115add1c335c71235c21,0x128735c18535c1112097951d20924e1,0x94c13c1025a0bcd1c48935c194109e5d,0xe4c1143e4cc35c11794200eed4b35c06,0x5c451d1e35c0d35c2b22479250d41091,0xdc34cf0dd13c77199e7145c2045c4f3,0x535c9a5b725c7774e4c77b8f9a34b9af,0x9a545c9a8345c77245cf0d797d8f9a6b,0xb89e1d8989689e1d89e1d8989e1d645c,0x900d76d893f0d6f0dc2ff0d54d8900d0,0x989605c896b635c65b825c0e00d5e4c8,0x5c7a45c89945c68745c00d89245cf0d7,0x1148e45c52209d45c179797ac45c89b4,0xa7a553c0d34cd3de13c6bda9b6fd925d,0x5c0a56b835c40a5ba25c097b0986e4c7,0xe7a355cd3d255cd98055c7a2b345c70,0xd978d7a7a24dd9855c0a88555c0a455c,0xc0a2ad3d0ad3df13c7a7a98d0a3bd90a,0x955c0a7a7a845cd3d445cd9791e7a653,0xd2fe9ffdaab9e4d6794e2792e2a55c0a,0xc28e4caab9224a2f34c6023caa6225b2,0x1227b055caab9945c6545cbb79222145,0x1f4d897911d55c3e1c55c18b1b55c11b,0x2235c2122e122044c6b111229e1ce911,0xc2b4404227b155c11a45c89645cbb791,0xc409065c4097003017f499f55c499e55,0x482c8f1c4f55c4990265c44090994165,0xc86d0988465c5a9a4c67d0365c398d3c,0x8888965c2d9d8765c9bf8f1c212c4b25,0x3c3959cdf2b59e0f2b592b59ca0c3988,0xc5a7b1a4c39f5d599b39144c399d3c75,0x8075c1959b0f8d2c425c7b159795a9e4,0x5988475c5a375c39275c591959adf67f,0x5c000450d40067d09f1c365c0088775c,0xd200c75c004c25cbd3c0953c0b75c0a7,0xc07bd9950d50d0f75c000e75c0d75c50,0x50d050d50d08c2c99f5d085c190ebae1,0x4fcd3c285c1185c790ae4c050d50d00,0x585c996950d50d08385c069050d0525c,0x5c09a8d0988885c0785c0685c04f50d0,0x9ba4c953c0a75c89853c086d09bf1c46,0x1d20909b85c092b45b625c0e2b451d40,0xb1c6f091151d17ad89e85c1e098c85c5,0x2a4c6b118b1244c6b1151d19c2c7b111,0x79151d1f85c0979151d11151d11151d1,0x48ad08395c11295c0911195c89095c5a,0xc061d4ac2cddf595c09ebd6f483b065c,0x988795c2b47b3a4c0bd3c695c004b75,0xf95c09e95c4d95c4c95c08a95c5b625c,0xc61dbc2c782c12a5cde1cc9f06d61d88,0xef4c83a5c1c35c4a4c61dcd3c161d344,0xf4cd175cca88aa5c1887a5c61d85a5c1,0x85cb92020444c6385c6dd3c2992edfe6,0x977d0228888da5c209209be4cb9bb6bf,0xc205404ed3ca53c022b5c54765c48bd0,0xc095b5c083b5cce4c20954895c2b4544,0xb165c10fb987d69b5c28b5c47b5c46b5,0x2cbb85cb91e26bc75c6fd3cb53c62e25,0x5999099901e288db5cb9cb5c68ab5c1e,0x95a0e9922c5c991c5c4991999190c5c4,0x9399cc2c99db0ed99997b965c5919991,0x99883c5c5a995b3b5c5a9ba95c5a7999,0x3c9999ac5c9988c5c199986c5c995a99,0x75a6b5a4c99644c996bd75c3990e3cc5,0x5b5bda5c5b725c5ade4c5a9b9b2bc85c,0xd50d050d888888cc5c5abc5c9950d99,0x7ba65c3096d99050d50d0069050d005,0x1fdc8f09b9b2bd85c00d0dc2c99dbe2f,0x3d5c1fdbc5c9950d05b5bea5c5b825c,0xd790910951d0951d0951d885d5c04d5c,0x97bb65c70916d5a0951d51d09097951,0xc12d744c096be75c40d09ec2c5adbf6f,0x93d5c12dcc5c5a50d095b5bfa5c6b6a4,0xd5c4224451d2b440499889d5c098d5c0,0xdbeb5c409d95c42b40040202cc65c48c,0x792e5c091e5c46900e5c4198ed5c4090,0xcebeaf489f0997d0884e5c23e5c41479,0x5c092b46b7a4c0043e3ce53c0fc2c982,0x5c094d5c09b3c5c50d46b5b0b5c45b92,0x575c428cd5c422442b40499887e5c48d,0x5c5b1b5c4092b48a5c42b400404007f4,0x8ee5c2de5c442b40ce5c48ae5c4090fc,0xf53c00d2ca3f7bd65ca94b4f0939f024,0x9bab295c09bb46b8a4c0785c02a44e3c,0x5c49d5c095d5c0ab4c5c50d45ba25c09,0xf5c22285f5c24f5c23f5c22f5c287b7e,0x5cb92d0d985c65e3c2b82cf2f875cc95,0x5c27f5c26bcb2b3b1d5c1e262d9bbb39,0xb8d62d3fdd0d0bcf5c228888af5c288f,0xd6e3c063cd0dfb0bf25f8bf65cc9265c,0x9bbb4be85caa62d844cd0d9bf75c4ad0,0xbbd5c62d7d5cd0dbb5c5c50d2fe4c62d,0xc2723caca1e85285cae0db9ca65b89b1,0x6c5006ccab9ca622ff5ce0d0eca22b5,0x199aca8bfcae0d0eca192198206c5921,0xdca5b3b5ce0d7ca3caca13f9a5919ca,0x906cca806cca706ccae0dcaca88406ce,0x9a3ca9aca4bb44cca9e3c463cca19ca8,0xb5bda5cd8f9a7e0d9ae0d2f4ce0dc64c,0xd016c9af06c9a88c06ce0db06cca2ca5,0xca9bdca69601d1e601d01d601d01d601,0xdfa0c6fa0c3f4cfa0c23f63ca6ca47f,0x88116cfa0cb06cca265b5bea5c605c60,0x911eb9e2de2db9e2db9e2d516c6416c6,0x92d33f3b7e0db9e0d03fe0d9ade0d79b,0x95b5bfa5cd64cb940d92db992d4bc44c,0x5916cb9816cb983b116c92dc06ce0d2b,0xc55b55cd6e5c552245c16c5b16c5a16c,0xb2b3bd06c5b1b5c4509529f505a1dce3,0x26c5326c0a19f5126c58f16c5e16c555,0x43f5a9ff5c0ac82cabd29f26da1d19f4,0xf0a29fe64c50ba1d0aa1dde3c663ca1d,0xa716c29f316ca1d8b406c85705c57a29,0x25b257fb6dbbdb9a7d6ae2626c5526c0,0x20b24f4cb9224a25bd44c6ee3c763c62,0x26c2192226b3b816cb9416c68b506c1e,0xdc4fb9c3d6222e8f2212792826c23b27,0x9b5c2285b922554c56fe3c863c62856c,0x53f1922626c5916cb9516c68b606c1e2,0x1953f4e192926c0c5c59777973369319,0xc477331919c6d59006c1c5c41e75e319,0x26c0c5c597779733693190e2c1988a26,0x9106c2c5c1e75e30e2c0e190cf3e198d,0xb19194336c595888f26c77331919c3f5,0x909a908636cd974b3536c59436c19196,0xf1e3bd9a929a9a9f26c5b5a9a26c4a9a,0x36cd929406c4c5cd9d90e291e2ca9863,0x92aa98a36cd9d92929936c2ea99eda98,0xe2c0e3bd90ea9292ea9036c0ea97a0ea,0x5b25928c36cd9d92929193bd9d92e292,0x68046c4b71b3f36c59e36c19197b1919,0x9e9c9495b22c98136cc9c9b26cc9b9c9,0x9506c5c5ce99b0e493e2c9a1ec9932cc,0x98346ce99b4949246c2e5b2c9c36c9b4,0xec9e90ec9492ec9c26c0e3baa0ec94ac,0xe33b836ce99b494919c9e99b2e491cf0,0x6c88c5c1e75e36e198546c7c5c591e71,0xc591e71e3888746c77331919536c5970,0xf36c59806cac5c1e75e37e198b46c7c5,0xc245cb0d805cdbce3888d46c77331919,0x64c3ace78888156cb0d693193b06cbc5,0x88883b156c8797197c06ccc5c3c4c3af,0x9a92988888d56c7d98b56c32919a987f,0x29293f3cc63c29a9d46ca9a98746c3bd,0xc8fc5c345cd98905cd9d94c4c298074c,0x666c29a988bb656cd9256c292aa98d06,0x4f3cd63c29a9e46c3bd9a92988766cd9,0x6cd9356c292a6b19a66c445cd95c4c29,0xf66c7e98d66c34919c94e2c9a8b66c75,0xc9c98f46cc9946cc9e9c94988176c9a8,0xc05ce96c4c9a4949474c495f3ce63c49,0xe9456c492c9f06c9a81d5c545c9ae9e9,0xe9c94988676ce9576c49c97b6b9b856c,0x6cd05ce9574c496f3cf63c49c9a46cc9,0xd40d00d6b9b956ce9556c494a7b1997,0x6900d116c3d5c5e2c3a2cf3a3e40d4e0,0x888a76c156c87900d]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := decSt W_tab 405 [0x27b6bf7be291,0x192247642e,0x27b6bf7be292,0x12dea9de7e,0x27b6afa54cb3,0x191270ce50,0x27b6afa54cb4,0x12ced348a0,0x3ed41ceaec4313,0x3ed41ceb39d2de,0x27b6bf798178,0x3ed41d264e61e1,0x27b6bf9ed9af,0x3ed562b6bf7666,0x27b78d68c4e0,0x3ed41ceaec42db,0x27b6bf795081,0x1b72389753c79ed,0x115944021a68b,0x3ed41ceaec42cc,0x1dda3eabcf28,0x27c336e05074,0x27c3372de03f,0x27c372426f42,0x290902b383c7,0x27c336e0503c,0x115944802ee9a,0x27b6bf795071,0x27c336e0502d,0x1f560e4c19,0x3ed41ceb375226,0x27b6bf797fe3,0x3ed41d2a44068f,0x27b6bfa15a68,0x3ed50b042226b9,0x27b755f9c36a,0x27b6bf79508d,0x3fae15c808597f,0x284087218598,0x1dda3eabd1ae,0x1dda3ef6de82,0x1dda7e0392eb,0x1ec857e1b315,0x1dda3eabd0d8,0xf7d31bc7e5db,0x27b6bf795072]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelNA s13_T 8 s13_d_8_2 := levelStepA_fast (nl := 1679) (nx := s13_x_7) (decHints s13_P 2012 [0x286c088f76c000d90de76c03296902a0,0xe2c2983cf80cbd802a2a02a002a2a02a,0x292a08216c5d5c0745c90d8e05c90d06,0x8686c90d586c292a2a87ba76c90d256c,0x92a2a692a845c90d7e2c29dbd294e2a8,0xd68b86c366964a68cbb76c90d356c2,0xd494a64a664a64a4a64a88f86c68d86c,0x5c6a0da0d115ca0d8e2c849495cf49eb,0xa4b5bc76ca0d456c4926416c686d5c94,0x6cf4920f494e4a88396ca0d296c494a4,0x4b5bd76ca0d556c494a4a694a215ca0d,0x988796c0940d30d696c097d97909109,0x94fdd9097a7b097b097b097b097aa96c,0x98c4c30d8674c30d09ae2cd98142cd90,0x8b96ca76c30d656cd92a098616c9d5c0,0x2cd95fdd94e7a88e96c30dd96cd97a7a,0x6cb76c30d756cd92a7a797a9c4c30dbe,0x6cb985a6c40db983a6c7ab79b91b981a,0x936de9aab9aab9b9aaaab9aab9aa887a,0xc4cb910d10da74c10dce2cb9e9e99cfe,0xb96cc76c10d856ce92b9816cb98ad5ca,0xe96fde94eaa88ba6c10daa6ce9aaaa4b,0xcd76c10d956ce94aaa79aab74c10dc2d,0x4b30b6ca94fa6c5ea6c550b52954bc96,0xb55be5c50b529295b5a94a901b6c5d97,0x47ed443b6c42b4390b6ca942b6cd9295,0x436ce16c42b404044b6ca94442b40a7f,0xb3959a9742c59a94590959395b6c0904,0x773c3925986b6c19a94159790949f599,0x6cce5c4b45c092b4cc4c39e74c04704c,0x8b6c35f4696c09e76c391959536c59a1,0xc0908ed44bb6c4a94ab6c4092a044298,0x6cf16c42b44cb6c2a44409f74c404804,0x41c0949f419eb6c19292a0db6c2b40b5,0x4c02a4904c873c2a2a0ee2c295bf9d44,0xc45c092b4248fb6c692a41479092a0c7,0x1c6c2a4796c096942a0c56c293bb16c4,0x2b404400acf44a943c6c7b2b44894d98,0x95c6c4090d56c126c444c6cbb44415c4,0x904118b1e1fe2cd9942c4111b1117fd8,0x6c89e56cd9c16c4116c6c1795e1dc4c8,0x55bc6c5ac6c59c6c587c6cbb479111f7,0x4c501f8dc6c43c6c5ab6c53b6c5cc6c,0xc6c896c086cf56c558ee5c45b1d520dc,0xd219f514d6c79582d6c4b580d6c195f,0xcb73c20d0f2cfdfbcf5f0ffbdb1daad2,0xf58cd5cd45cb1d5b1dec4c20d520dd04,0x26c5996cb1d186c20d066c636ce8f519,0xd6c4a9ccf48dc6c442b4041b6c85d6c4,0x166c8d6c44326c5b4440e2b440004047,0x221921922297f435d09b7d049d6c090,0x212791e22b4223b1e2084c04e04cc73c,0xe2de5c4a96c09286c0266c736c250d2e,0x40add6c09cd6c0bd6ca9ad6c48e5c852,0x84b6b7c6cb91c6c68b6cc90e6c58ed6c,0x4c6a184c6af04c3f2cf82c73fe8d221b,0x6c526c0a09f84bae5c055cea515cea1d,0x6c6a83e6c9e5c2e6c21e6cb96c386c36,0xdb6c4a6a2b5b6cc92b6c88886e6cea5e,0x8b6ed2b8cd0cdeabad6a1b5c6c7bea3b,0x6c1b315ceaea3bd74c6a6a014cd73c6a,0x529a92a5c96cea486c6a466c836c2abe,0x6c50b5295a9de6ca9ce6ca95b5d9a97a,0xd9d92929a96b1955b5d9d92e295ea9ee,0x980482f6c4091f6c40a9de6ca98fe6c,0xf2c484f6c30f47b09c7d42a05f2c3bd9,0x4936ca9c6d4255c093d4c0114ce73c0b,0x2a2a01f6c42986f6cd96c09586c0a26c,0xcd09c7d48af6ca9292a09f6c48f6c409,0x383c47b092a0214cf73c2a2a06f2c291,0x92a42a0666c292a4355c099d4c48cf6c,0x9cad04007c7a7b2b404d98ef6ce96c0,0x383c42a0083c7a07f2cd930f43bd97b,0x9686c0766c4b14855c48107c7b094d4c,0x7c7a58707c2a58507c5b58307cbb47b0,0xb1de7d20d889b007c58f6c582f6c5890,0xb1d5d4c20d514c483c20d8f2c192c40f,0xb1d786c20d866ca36c6e5c50e6c5455c,0x1c088b07c4099f6c404ee6c8e07cf96c,0x83c0bf2c48117ca9017c0a68f99f0930,0x7b09555c1b099d4c42a06d4c0a0614c5,0x317c0a0a6c09886c0966cb36c24855c4,0xa0246e5c5147952a44b5c6d4195ed6c4,0xa02a52a42a2a0cf2ca9ea6c5a947b092,0x92a0a66ca9cc6c58d6c47b097a5bb42,0x617ca90a7e5c517c626c0a417cbe6c7b,0xaef6c6a5bfe6c8a17c4b0a8817c2a0a8,0xc0a8392c50feadad6a317c0a89b307ce,0x55c0aeaeaad4c0a6a6a714c683c6adf2,0x88c17c1a6cea986c6ab66cc36c2be6c9,0xa407ceaff6c6a5b0f6c127cea027c6a8,0xc4a417c2a227c814c783c6a60fea8fd6,0x2427c2327c1e22a6ceaa86c6ac66cd36,0xb2c908f627c80fb99fd6222c9f6d527c,0x3a6cb86c136ce36c27f5c2e9249914c5,0xd599b3922c9c91ad59c959c95939617c,0xc883c3919c9c918f598727c15979e9f7,0x5922f5c2e9b15ce9cd4c239984c39a14,0x92c2717cbd6c4a6ce9c86c391959f36c,0x4c983c62499fd6a27c2927c1e2327c27,0x66c28f5c217d4a26c84c6d83c62226b1,0xf4970f49f7db27c1964a6817c5a6c66d,0x96224a64a6c14ca83c4a4a6ff2c249f7,0x217dc15c17d694a6d84c8d27c61c27c7,0x7ccd6c6a6c17d6964a6e66c4924b3f5c,0x3c2e980fb9f27c1e2927c2427c24a291,0x2af5c0b2b9d15cb9222b9227dd83c6b8,0xdfe9111b11108d89a17cb9b9d86cf66c,0x791e1037c4e1289a84c6b118b1e12e91,0xb17cdd6c79111e86c89076ce925b4f5c,0x8d022212792337c23b28137c221920b2,0xb4222b84c04f14ce83c0222df490f091,0xc222ed6c47a6c09f86c0176c046c6e22,0x4c2892c08fc9562c222f27c2a27c2527,0xcf5c222cf5c202dd15cb9280dc84c602,0xdead80d5d6cfd6c8a6c096c276c437c2,0xc80d2692c18f819537c662c521fa6d02,0x2d502d280dd84c56980d580d124cf83,0x76c146c50d7b5f5c227b5f5c202d1579,0x22df5c26e5c50e6c59a6c02d196c80d3,0xec9b9c963e25b228637c1e2e9222492,0x7c3e6c88b496c97b1922288b49849496,0xc9e9c949c9b37c2a37c28837c25b22e1,0x88e37c3cdd37caae905dc37c4a49828f,0xcc9c3f2e15ce9e84c49224c093c4993f,0x2f17c4e6caa6ce9296c49236c147c246,0x5d547cc964a68347c2247c24a228837c,0x7caa64a6324c193c4a4a63df49d4f490,0x576c494a2f15c17d594c8747c6493c64,0x2247c2a37c2027c5e6cba6c17d4a64a6,0xaede93cdf9c9b9aab9afde98947c20b2,0xcb9aab9f84c27d493cf94ab9293caab9,0xaab9aab9396c27d676ce912325cf9b47,0xe2f47c222e47c2228c47c1e2127c6e6c,0xdf271ce4fb9fad6057c22947c22347c1,0x76c346c1e2025cb98094c6624c593c64,0xa47c2447c2b37c287e6cca6cb9496c67,0xc9157c8bedacda9f02de01c80d057c22,0x7c4a80d294c80d724c693c80d93f257c,0x6ce8f2325c457caa02d125c02d594c35,0xd6c557c89e6cda6c02d596c80d876c44,0xaab94a6e8f222127924a23b2c3f21926,0x220b2aab9224a24a64a4a6225b26df3b,0x227cbe6caab94a6976c5b22437c2]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := (s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2))
theorem s13_l_8 : LevelNA s13_T 8 s13_d_8 := (LevelNA_append s13_l_8_0 (LevelNA_append s13_l_8_1 s13_l_8_2))
def s13_x_8 := toC16 s13_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_8 : 262 = s13_d_8.length := by decide +kernel
def s13_d_9 : List (List Nat) := decSt W_tab 405 [0x27b6bfdaeb07,0x27b726760b4e,0x27b6bf79509d,0x27ef1821bb9b,0x27b6bf795092,0x101c24fb8a481,0x27b6cb643fc3,0x191a6b0c2a,0x281af1706372,0x10bab47ed2586,0x2833ffe67a36,0xc64c7e7d9e63,0x27b6d34f891d,0x8ad6ad429845,0x27b6bf795074,0x191a638a06,0x191a638b9f,0x191a5988b9,0x27b6bf795071,0x192244d20e,0x27b6bf795072,0x12dea74c5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelNA s13_T 9 s13_d_9 := levelStepA_fast (nl := 262) (nx := s13_x_8) (decHints s13_P 878 [0x33353d33343d3834e693193193190e69,0x198888a4d73369693198863d794d7a5d,0x5ad3c5d343d769393d79797197190e83,0x7979f3d371988a3d77722d777e3d1e79,0xe19d4d0e1971979193195b1988803d77,0x888e5d77331e19814d1e74e31919d5d3,0x6d387ad3867d19d5d191971933c0c19,0x83fd722d39f79797d716d353d87d6938,0x3195b198888887fd749f36fd19888888,0xd191967d3e19dad0e19301c719197919,0x71931988808d77331e1989fd1e74e38f,0xd269328d23e01c38afd38fd1919f5d19,0xbd1936d2844f234fa3d27972738d7a5,0x19393d0e790e6959f22bd28856d71bd3,0xd0e7958d0e796e69afd37ad343d18cfd,0xffd17979696978d388efd18894f188df,0x8888a4f3e69fad38ad3800f30e698888,0x93806d3c5d36969888888bd696986d38,0x4fbbd7921dabd21d5e69e01c353d9bd1,0x88881cd21d69690cd38888888c4f21d9,0xad5e69a5d219328d2316d35ad3696988,0xf335d28d4f2890fefd2794ad24ad80f4,0xd7797994d705f2f4f288a9f4ad6969e4,0x16971dabd71d58d797938d722d119797,0xf71de0f7d8d18888c0f2e7980f71d94f,0x73fd7e3d797963d7885cd184cd7979c9,0xd169e1d2e1dc4fe1ddfd7979a3d11972,0x1d01f7d8d188cd28c6d0e79c0f7979ef,0xb4d51dbb50d21f1f61c289cd7979e8de,0xdcb54d50d9b9fd8fb14d8271c19171c,0xd888bcd7951d890f50dcbd50d8f8d695,0x861f51d55f50d8888dcd8c6d51d15f51,0xd21929d2f7da7d7b72de2dbb01d88888,0x2d35d26901d201d8dbd01dcb25d01d36,0xd81f01d8ab88dcdd8d279e2d2e2db9fe,0x95f0e19790e195b1991f20dd288e9fe2,0x30bd0e196fd0e1970e1932e1959d0e19,0xf19b1f197193888a5f77339bfcd1e74e,0x99b09d01f7e0f7e4f30cd3cb78d319b5,0xd1bd349f3f3d36e698888c1f7c5f35b1,0x8885d00dc5f369699b55fe8d00dc9f00,0x1fa9f40d1cd40d56d77fd7a4d76e7988,0x92a8f5f1988883b85d40dc1f769799b6,0xad86b03d7ab5d2a8888812f797a86dd6,0xcd7a7aa0f2a830f2a2adb4bd2adb8b8a,0x88dbf1f7ad1f2a6b3b86b819d9cd7a84,0x9f2adb18db3d7af2d2a8826f7aadd2a8,0xdd7a69d2a6b1dd692af11f7ab0f2adb7,0x8852f2842f7928c9d3b28a9d192846f3,0xf4adb5bd4a2bd287bcad6bc4daa14f4a,0xdd2865df61c2aaaab6daaf4f24a4a60,0x872faa62f4a89b7bbb4ddaae6d4a6b4b,0xcdaa70f4adb64d4ae7d6b04daa2fd4a8,0x7bbb02faae1f4a6b2dd6966f6]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
def s13_x_9 := toC16 s13_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_9 : 22 = s13_d_9.length := by decide +kernel
def s13_d_10 : List (List Nat) := decSt W_tab 405 [0x191a6389ff]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_10 : LevelNA s13_T 10 s13_d_10 := levelStepA_fast (nl := 22) (nx := s13_x_9) (decHints s13_P 31 [0x79f2d69b5d69883d69888853d7943d69,0x8888a3d7922d6988882fd7914f]) s13_cfg s13_l_9 s13_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 11 := lowSearchA s13_B s13_l_10 (by decide +kernel)

def s14_T : Nat := 9871608933905005056
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,57,59),(2,8,12),(3,1,9),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (14757395258967641292,11,[4,0,2,3,5]) := mkSliceA (w := 2) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(14757395258967641292,11,[4,0,2,3,5])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[9,12,17,20,30,32,48,54,59,63],[1,4,8,16,26,36,41,47,57,61,62])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [512,4096,131072,1048576,1073741824,4294967296,281474976710656,18014398509481984,576460752303423488,9223372036854775808]
def s14_QM : List Nat := [2,16,256,65536,67108864,68719476736,2199023255552,140737488355328,144115188075855872,2305843009213693952,4611686018427387904]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 2047 10 11 2048 (ofL [36046397799139329,550024380480]) (ofL [1152921504606846975,1125899906842623]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_11 : List (List Nat) := decSt W_tab 405 [0xfa3c0cd3f25e3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_11 : LevelNA s14_T 11 s14_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1dfe0]) s14_cfg (LevelNA_nil s14_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 12 := lowSearchA s14_B s14_l_11 (by decide +kernel)

def T_raw : Nat := 9871608933905005056
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s14_B (by change LowNA s14_R s14_T 12; exact s14_L) h hlt

end PEqualNP.Outside.V_meta_130420__k12

theorem PEqualNP.Outside.V_meta_130420__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871608933905005056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871608933905005056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130420__k12.upper, PEqualNP.Outside.V_meta_130420__k12.lower⟩
