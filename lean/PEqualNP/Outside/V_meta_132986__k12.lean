import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132986__k12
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xffffffff00000000,0xc0c0c0c0c0c0c0c0,0xffff0000ffff,0xff00ff00ff00ff,0xffffffff,0xf0f0f0f0f0f0f0f,0x3f3f3f3f3f3f3f3f,0x5555555555555555,0xffffffffffff0000,0x3333333333333333,0xffffaaaaffffaaaa],[0xffffff00ffffff00,0xfffffffff0f0f0f0,0xffaaffaaffaaffaa,0xf000f000f000f000,0xffffc0c0ffffc0c0,0xfff0fff0fff0fff0,0xff000000ff000000,0xffffccccffffcccc,0xfafafafafafafafa,0xff00c000ff00c000,0xc000c000c000c000,0xff00ff00ff000000,0xf0f00000f0f0,0xffc0ffc0ffc0ffc0,0xffccffccffccffcc,0xcccc0000cccc0000],[0xf0f0f0f0,0xffff0000ffffffff,0xcccccc00cccccc00,0xff00aa00ff00aa00,0xffff0f0fffff0f0f,0xaaaa0000aaaa0000,0xc0c0c0c000000000,0xfffff0f0fffff0f0,0xf0f0f0f000000000,0xffff00000000,0xff00ff0000000000,0xf0f00000f0f00000,0xfff0fff0fff0fff,0x8888888888888888,0xffffffff0f0f0f0f,0xff00ff00ffffff],[0xfffff000fffff000,0xffff,0xff55ff00ff55ff,0xffffff00ffff0000,0xffffffffc0c0c0c0,0x3f003f003f003f00,0xcc00cc00cc00cc00,0xaa00aa00aa00aa,0xcc88cc88cc88cc88,0xc0c00000c0c00000,0xff55ff55ff55ff55,0xaaaa0000aaaa,0xccccccccc0c0c0c0,0xf000f000f000f0,0xaaaaaaaafafafafa,0x3f3f00003f3f],[0xcccc0000cccc,0xffffaa00ffffaa00,0xffff3f3fffff3f3f,0xccccc0c0ccccc0c0,0xffff0000fffff0f0,0xeeeeeeeeeeeeeeee,0xfffffffffffff0f0,0xff0fff0fff0fff0f,0xff000000ff,0xffffc0c0ffff0000,0xaa00aa00aa00aa00,0xf0f0f000f0f0f000,0xc0c0c0c0c0c00000,0xffccff00ffccff00,0xffff3333ffff3333,0xffff0000f0f0],[0xffc0ff00ffc0ff00,0xc8c8c8c8c8c8c8c8,0xffffc000ffffc000,0x33333f3f33333f3f,0xa0a0a0a0a0a0a0a0,0x3f003f003f003f,0xffffffffff00aa00,0x55005500550055,0xff88ff88ff88ff88,0xff0000ffff,0xff0fff0f0f0f0f0f,0x3fff3fff3fff3fff,0xc0c00000c0c0,0xff00ffffff00ffff,0x55ff000055ff,0xfff00000fff],[0xffffffff0000f0f0,0xff00f000ff00f000,0x555500005555,0xffff000000000000,0xc0ffc0ffc0ffc0ff,0xffccccccffcccccc,0xff000000ff0000,0xff3fff00ff3fff,0xfafa0000fafa,0xffc0c0c0ffc0c0c0,0xeaeaeaeaeaeaeaea,0xff00c000ff000000,0x333333333f3f3f3f,0x3377337733773377,0xffffcc00ffffcc00,0xffaaff00ffaaff00],[0xffaa0000ffaa0000,0xffffffffaaaaaaaa,0x333300003333,0xffcc0000ffcc0000,0xfff0ff00fff0ff00,0xccccffffccccffff,0x3f3f00003f3f0000,0xffff3f00ffff3f00,0xffffffff3f3f3f3f,0xffff00000f0f,0xf0f000000000,0xffc0ffc0c0c0c0c0,0xf0f0f000f0f00000,0xffffffffff000000,0xff000000ff00,0xffeaffeaffeaffea],[0xcc00cc00cc00cc,0x3f3f3f3f00000000,0xfffffffff0f00000,0xeeaaeeaaeeaaeeaa,0xfcfcccccfcfccccc,0xfcfcfcfcfcfcfcfc,0xccc0cc00ccc0cc00,0x333333ff333333ff,0xc0c0f0f0c0c0f0f0,0x33003300330033,0x3300330033003300,0xffaaaaaaffaaaaaa,0xccccccffccccccff,0xffff8888ffff8888,0xff33ff33ff33ff33,0xff55ff00000000],[0xff0f0f0fff0f0f0f,0xf000f000f0f0f0,0xf0fffff0f0f0f0f,0xff0fff00ff0fff,0xffffffff00ff00ff,0xff000f00ff000f00,0xffffffffff00ff00,0xfffffffff000f000,0xf0f0f0f0f0f00000,0xeeeecccceeeecccc,0xcc88cc00cc88cc00,0x3322332233223322,0xff00ffccff00ffcc,0x3333ffff3333ffff,0xffffffccffffffcc,0x3333000033330000],[0xff55ff00ff0000,0xff00aa00ffffffff,0xffffffffffffaa00,0xffffc0c000000000,0xfa00fa00fa00fa00,0xc0c0c000c0c0c000,0xf0f0fff0f0f0fff,0x333f333f333f333f,0xccc0ccc0ccc0ccc0,0xff00ff00f000f000,0xff00ff00,0xbbbbbbbbbbbbbbbb,0x2222222222222222,0xeecceecceecceecc,0xfaaafaaafaaafaaa,0x3333330033333300],[0xa0a0f0f0a0a0f0f0,0xaaaafafaaaaafafa,0xeeee0000eeee0000,0xffffcc88ffffcc88,0xffaa0000ffaa,0xaaaaffffaaaaffff,0xaaaa0000fafa,0xfff0f0f0fff0f0f0,0xffff0f0f0f0f0f0f,0xff000000fff0f0f0,0xff00ff00c000c000,0xffc0ffc0ffc0c0c0,0x3f3f3f3f3f3f0000,0xcc00cc00c000c000,0xff00ff00ff00aa00,0xff00ff00ff00f000],[0xc0ccc0ccc0ccc0cc,0xffffaaaa00000000,0xaa88aa88aa88aa88,0x5555ffff5555ffff,0xaaaa8888aaaa8888,0x33333300333333,0xff333333ff333333,0xffff3300ffff3300,0xaaaaffaaaaaaffaa,0x8888cccc8888cccc,0xfcccfcccfcccfccc,0xaaaaaa00aaaaaa00,0xffffffaaffffffaa,0x3030303030303030,0xffffff0fffff0f0f,0xff00ff003f003f00],[0xf0f0fffff0f0f0f0,0x3f333f333f333f33,0xfffff00000000000,0xffffffffffffc0c0,0xff3fff3fff3fff3f,0xfffffff0fffff0f0,0xffffc0c0c0c0c0c0,0xffff0f0f00000000,0xccccc0c000000000,0xffffff00fffff000,0xccccccccccccc0c0,0xf000f000f0000000,0xfffff0f0ffff0000,0xffffffffffffaaaa,0xfaaaf000faaaf000,0x303030303030303],[0x77007700770077,0xea00ea00ea00ea,0x2a002a002a002a,0xc0eac0eac0eac0ea,0x3300ff003300ff,0xbbaabbaabbaabbaa,0xaa00ff00aa00ff00,0xeeee0000eeee,0xffaacc88ffaacc88,0xcc880000cc880000,0xcccc8888cccc8888,0xffffffc0ffffffc0,0xffcc0000ffcc,0xffff2222ffff2222,0xffff00aaffff00aa,0xffff00003f3f],[0xfafa3a3afafa3a3a,0x3a3a3a3a3a3a3a3a,0x3fff00003fff,0x3f3f0000ffff,0xffc0c0c0ff000000,0xffff3f3ff0f03030,0xf00000f0f0,0x3f3f3f3f3f3fffff,0xff00ff00ff55ff,0xff00ff00ff0fff,0xfffffa00fffffa00,0xff00aa0000000000,0xc000c000c0000000,0xffffffffc0c00000,0xffff0000c0c0,0x3f3f3f003f3f3f00],[0x3f3f3f3f3f003f00,0xffffffff3f3f0000,0xc0c0ffffc0c0c0c0,0xfffffffffffff000,0xfff0fff0fff0000,0xcc00c000cc00c000,0x33003f0033003f00,0xff00f000ff000000,0xffffff00f0f0f000,0xf0f0f00000000000,0xfffffffff0f0f000,0xffffff000f0f0f00,0xff00ff000f000f00,0xfafaaaaafafaaaaa,0xf0fff0fff0fff0ff,0xffff0000ffffff00],[0x7777777777777777,0xecececececececec,0x1111111111111111,0x1111333311113333,0x5555777755557777,0xfaf0faf0faf0faf0,0xffc0ccc0ffc0ccc0,0xffd5ffd5ffd5ffd5,0xccffccffccffccff,0xcccc3333cccc3333,0xccc0fff0ccc0fff0,0xff0000ffff0000ff,0xdddd0000dddd,0x2222ffff2222ffff,0xccff0000ccff,0x3300ffff3300ffff],[0x2222333322223333,0xaa00ff00aa00ff,0x7777333377773333,0xffc0fff0ffc0fff0,0xffffff88ffffff88,0xf888f888f888f888,0xffeeff00ffeeff00,0xeeeeee00eeeeee00,0xeac0eac0eac0eac0,0x55ffff0055ffff,0x5500ff005500ff,0xeeaacc00eeaacc00,0xffccff88ffccff88,0xff00aa00ff00aa,0xaa80aa80aa80aa80,0x33ff000033ff],[0xfcf0cc00fcf0cc00,0xffff0033ffff0033,0xcc000000cc0000,0xf00ff000f00ff,0xcccccc88cccccc88,0xeeeeeeaaeeeeeeaa,0xbbbb0000bbbb0000,0xcccceeeecccceeee,0xff00ffaaff00ffaa,0xccccfcfcccccfcfc,0xff00fff0ff00fff0,0xccccffccccccffcc,0xcc00cccccc00cccc,0xffffffff3a3a3a3a,0xff00ffffff00aa00,0x3f3f0000f0f0],[0x3f3f3f3f3f3ff0f0,0x3afa3afa3afa3afa,0x55ff00000000,0xffff55ffffff0000,0x3fff30f03fff30f0,0x3fff3fff30f030f0,0xc0c03f3fc0c03f3f,0xff0fcf0fff0fcf0f,0x3f3f30303f3f3030,0xff3fff3ff030f030,0x3f3f3f3f3f3f3030,0xff00ffc0ffc0ff,0x3f3f33333f3f3f3f,0x5ff000005ff,0xcf0fcf0fcf0fcf0f,0xffffffffff00c000],[0xffffffc0ffffc0c0,0xff00ff00ff00c000,0xff00ff3fff00ff3f,0xffffff00c0c0c000,0xffffff00ffffc000,0x3f3f3f003f3f3f,0x3f003f3f3f3f3f,0x3f3f3f3f3f3f,0xff003f00ff003f00,0xffff3f3fffff0000,0xffff00003f3f0000,0xc0c0c0c000c000c0,0x333f333f00000000,0xffccffc0ccccc0c0,0x33333f3f00000000,0xffffcc00ffffc000],[0xcccc0000c0c0,0xff0f0f0fff,0xff00000fff,0xf0f0fff0f0fffff,0xccccccc0ccccc0c0,0xffffff00ffffaa00,0xfffff000ffff0000,0xffffff00ffff0f00,0xc0ccc0cc00000000,0xc0c0ccccc0c0c0c0,0xffffffffc000c000,0xc0c0c0c0c000c000,0xccc0ccc000000000,0xf0fffff,0xcccc0000c0c00000,0xffffff],[0xff00ff00ff00ffff,0xf0f0f0f000f000f0,0xaaaaaaaaffffaaaa,0xf0f0f0f0f000f000,0xffffaaaaaaaaaaaa,0xffff0000]]

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 375 [0x67747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3399988123389603631
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,4,8,32]
def s1_QM : List Nat := [16,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 375 [0x67747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 795741901218843403
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8]
def s2_QM : List Nat := [4,16,32,64,128]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 375 [0x67747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 778853144914234063
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SlicePropA s3_R s3_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceDA := [(12297829382473034410,4,[1,3,2]),(6148914691236517205,4,[1,2,3]),(3689348814741910323,4,[0,3,2]),(14757395258967641292,4,[0,2,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[0,2]],[0,1,2,3,6,7,9,11],[4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [1,2,4,8,64,128,512,2048]
def s3_QM : List Nat := [16,32,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[4,1,2,0,3,5]]
def s3_d_3 : List (List Nat) := decSt W_tab 375 [0xfb985ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 375 [0x978b90a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 1) (nx := s3_x_3) (decHints s3_P 1 [0]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 1) (nx := s3_x_4) (decHints s3_P 8 [0x5818883]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 6 := lowSearchA s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := decSt W_tab 375 [0x67747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 4 := lowSearchA s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 628261734531467448
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (71777214294589695,4,[0,2,1]) := mkSliceA (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SlicePropA s5_R s5_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SlicePropA s5_R s5_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceDA := [(71777214294589695,4,[0,2,1]),(17361641481138401520,4,[0,1,3]),(12297829382473034410,4,[1,2,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,128,2048]
def s5_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 3 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,0,1,3,4,5,7,8,9,12,13,6,10,11,14,15],[16,18,19,20,17,21]]
def s5_d_4 : List (List Nat) := decSt W_tab 375 [0x64fcdb0,0x6174da6e,0x998eeca,0x64fcba5,0x65006b2,0x6545150,0x978faf5,0x65154a0,0x64fcb57,0x998eea9,0x998e8cf,0x64fd65b,0x65420f9,0x978ca9e,0x650bf44,0x64b8ea3,0x9703848,0xfb985ba,0x978b93f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 19 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := decSt W_tab 375 [0x93ee1c071,0x64fcac2,0x93ee1c098,0x93ee1c90e,0x8ec22bbb14,0x998ee9d,0x64fcaa1,0x93ee1c052,0x64fc4c7,0x6540f65,0x978b90a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 19) (nx := s5_x_4) (decHints s5_P 45 [0xb6088ab08b88189b81155b8388888883,0x81bcb00980b1bbb07282bab0298]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 11 = s5_d_5.length := by decide +kernel
def s5_d_6 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelNA s5_T 6 s5_d_6 := levelStepA_fast (nl := 11) (nx := s5_x_5) (decHints s5_P 22 [0xbb19b2885b82716122b0105083]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 7 := lowSearchA s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 48977393283367086
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[1,2,3,5,7],[0,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,128]
def s6_QM : List Nat := [1,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 3386195639074172670
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceDA := [(17361641481138401520,4,[0,1,3]),(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2])]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s7_QM : List Nat := [1,256,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 3 31 11 5 32 1162219258676257 36028797018963967 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,3,4,5,6,8,9,12,13,7,10,11,15,16],[17,19,20,21,14,18]]
def s7_d_4 : List (List Nat) := decSt W_tab 375 [0x65029d2,0x6502a02,0x9994dd8,0x65029da,0x64fcba7,0x6df8ed2,0xa043877,0x6506003,0x65084a2,0x998eea9,0x998e8cf,0x978b92e,0x64fd65b,0x65420f9,0x978ca9e,0x64fd9e7,0x64b8ea3,0x9703848,0xfb985ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 19 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 375 [0x93f6d3fb1,0x65029d0,0x93ee1c90e,0x93ee20f5e,0x93f01f5df,0x998ee9d,0x64fcaa1,0x93ee1c052,0x64fc4c7,0x6540f65,0x978b90a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 19) (nx := s7_x_4) (decHints s7_P 44 [0xab6088cb09b8188ab11846b388888883,0x81beb05b20b1bdb07182bcb029]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 11 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 22 [0x9b2ab1886b8183b26158810830]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 777445748555516618
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (71777214294589695,4,[1,0,2]) := mkSliceA (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceDA := [(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3]),(71777214294589695,4,[1,0,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,64,128,512,2048]
def s8_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 3 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2,3,4]]
def s8_d_4 : List (List Nat) := decSt W_tab 375 [0x64fcd83,0x6540f65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 2 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 2) (nx := s8_x_4) (decHints s8_P 9 [0x248180031]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 6 := lowSearchA s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 3098242344080583423
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[0,1,2,3,4,5,6,7,9,11,13],[8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,8,16,32,64,128,512,2048,8192]
def s9_QM : List Nat := [256,1024,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 1 31 11 5 32 1162219258676257 36028797018963967 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12320910682756000508
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s10_QM : List Nat := [1,2,256,1024,4096,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 768652069302881532
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (2459565876494606882,4,[4,2,3]) := mkSliceA (w := 1) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SlicePropA s11_R s11_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SlicePropA s11_R s11_T (3689348814741910323,7,[0,4,2,3]) := mkSliceA (w := 0) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SlicePropA s11_R s11_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SlicePropA s11_R s11_T (6148914691236517205,5,[1,2,3,4]) := mkSliceA (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SlicePropA s11_R s11_T (12297829382473034410,7,[1,4,2,3]) := mkSliceA (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SlicePropA s11_R s11_T (18374966859414961920,6,[1,0,4,2]) := mkSliceA (w := 8) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SlicePropA s11_R s11_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SlicePropA s11_R s11_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SlicePropA s11_R s11_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SlicePropA s11_R s11_T (71777214294589695,5,[0,1,2,4]) := mkSliceA (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SlicePropA s11_R s11_T (14355442858917939,4,[0,2,4]) := mkSliceA (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SlicePropA s11_R s11_T (4222189076152335,4,[0,1,4]) := mkSliceA (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SlicePropA s11_R s11_T (11574427654092267680,4,[1,4,3]) := mkSliceA (w := 5) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SlicePropA s11_R s11_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SlicePropA s11_R s11_T (12249977906276641280,4,[1,4,2]) := mkSliceA (w := 9) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_16 : SlicePropA s11_R s11_T (1080880403494997760,4,[0,1,4]) := mkSliceA (w := 8) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceDA := [(2459565876494606882,4,[4,2,3]),(17361641481138401520,6,[0,1,3,4]),(3689348814741910323,7,[0,4,2,3]),(5787213827046133840,4,[1,3,4]),(6148914691236517205,5,[1,2,3,4]),(12297829382473034410,7,[1,4,2,3]),(18374966859414961920,6,[1,0,4,2]),(13889313184910721216,4,[0,3,4]),(14699973487531969536,4,[0,2,4]),(14757395258967641292,5,[0,2,3,4]),(71777214294589695,5,[0,1,2,4]),(14355442858917939,4,[0,2,4]),(4222189076152335,4,[0,1,4]),(11574427654092267680,4,[1,4,3]),(3472328296227680304,4,[0,4,3]),(12249977906276641280,4,[1,4,2]),(1080880403494997760,4,[0,1,4])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_16
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,2,0),(2,3,0)]),(2,[(0,0,1)]),(3,[]),(4,[]),(2,[(0,0,1),(0,2,3)]),(5,[]),(2,[(0,0,1),(2,4,0)]),(5,[(2,1,0)]),(2,[(0,0,1),(2,2,0)]),(6,[(0,1,2)]),(2,[(0,0,1),(2,3,0)]),(2,[(0,0,1),(2,1,0)]),(7,[]),(8,[]),(9,[]),(5,[(1,0,1)]),(5,[(1,0,1),(0,2,3)]),(2,[]),(5,[(1,0,1),(2,2,0)]),(5,[(1,0,1),(2,3,0)]),(5,[(1,0,1),(2,1,0)]),(2,[(2,1,0)]),(5,[(1,0,1),(2,4,0)]),(1,[]),(10,[]),(6,[]),(11,[]),(1,[(2,2,0)]),(5,[(0,2,3),(2,4,0)]),(12,[]),(13,[]),(14,[]),(1,[(2,3,0)]),(5,[(0,2,3),(2,1,0)]),(2,[(0,2,3),(2,1,0)]),(5,[(0,2,1),(1,0,4)]),(5,[(0,3,1),(1,0,4)]),(5,[(2,2,0),(2,3,0)]),(2,[(2,2,0),(2,3,0)]),(5,[(2,2,0),(2,1,0)]),(2,[(2,2,0),(2,1,0)]),(15,[]),(5,[(2,3,0),(2,1,0)]),(2,[(2,3,0),(2,1,0)]),(6,[(2,2,0)]),(5,[(0,2,3)]),(2,[(0,2,3)]),(5,[(0,2,1)]),(2,[(0,2,1)]),(5,[(0,3,1)]),(16,[]),(5,[(2,2,0)]),(2,[(2,2,0)]),(5,[(2,3,0)]),(2,[(2,3,0)])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[[]],[2,4,5,6,10,14,15,17,21,23,27],[0,1,8,12,13,16,18,20,22,26,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32,64,1024,16384,32768,131072,2097152,8388608,134217728]
def s11_QM : List Nat := [1,2,256,4096,8192,65536,262144,1048576,4194304,67108864,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 56 4095 11 12 4096 (ofL [281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[24,3,6,26,8,13,18,25,22,15,30,4,14,2,16,27],[33,57,31,32,56,59,61,63,58,60,62,64,68,72,73,74],[78,81,87,42,65,69,70,71,10,79,80,82,84,86,45,66],[67,75,76,77,83,34,85,46,0,12,17,21,28,35,40,41],[43,44,88,89,54,90,91,1,5,7,9,11,19,20,23,29],[36,37,38,39,47,48,49,50,51,52,53,55,92,93]]
def s11_d_4 : List (List Nat) := decSt W_tab 375 [0xde026a71f,0x6e8a5cbb51]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 2 = s11_d_4.length := by decide +kernel
def s11_d_5 : List (List Nat) := decSt W_tab 375 [0x1271220a83,0x12758ab5e6,0x94021aea3,0x6e8d858b19,0x6e8d834d7f,0x6e8d83800b,0x6e8d85a55a,0x6e873c520b,0x12712209e2,0x1272f9e7cb,0x1527c86441,0x12744afde5,0xe0f05be36,0x127238c972,0x13ab71f63b,0x12744be533,0x127adaf8f3,0x94571f1b0,0xde0267263,0x6e8d834dd0,0x6e873d3af4,0x6e8d856f4b,0x6e8a853fe0,0x6e8d81332b,0x6e8737dfdc,0x6e8a5c8695,0x1b08598a85c6,0xddfd7426a,0x5c25d3c9fd,0xad77b9c77,0x1d5aa3c36e6,0x1708c2e37e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 2) (nx := s11_x_4) (decHints s11_P 9 [0xf1d8c9998c9c901d01d]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 32 = s11_d_5.length := by decide +kernel
def s11_d_6 : List (List Nat) := decSt W_tab 375 [0x127122b381,0x6e8d834ce1,0x1b03b8b53960,0x12746afd46,0x1b03b8e8b8f8,0x1b03f76e000b,0x127121d9dc,0x127126541c,0x12744afdc1,0x1b03b89539da,0x93ee1f67e,0x6e8d834d80,0xa1f14b55833a,0x6e8d858af4,0xa1f14b55a662,0xa1f14b8054a7,0x6e8d8349d8,0x6e8d856f27,0xa1f14b55676c,0x6e873c1bd8,0x127121d3af,0x14a8ec3f5d240,0xd8b4bdf29b1,0x14a8ec73ef648,0x12744ac7b2,0x1b0888b8cb5f,0xe0f058803,0x127238c94d,0xd8b974f1159,0x13ab71f616,0xde72c8a2e2e,0x127a8b943e,0x1b03bed5d057,0x945228cfb,0x1b08598a510a,0xddfd70dae,0xd8b1cb0adfa,0xd8b1cb0ae5c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 32) (nx := s11_x_5) (decHints s11_P 212 [0x80d0b11d91170d188888888991c98859,0xd85a4b12e9114fa18211a23939884a1,0x2b428b0a4b24f95920b5a32dfa23b990,0x58a5b0d2b555d98819a0d8590d55986a,0xdf960b490b10d0b6492a85810d865e95,0xb853b653a6191909820d1b60ba0d6831,0x830d1b793b041db0d7980d8780140396,0xd88b089d0d40d8d0d30d898b4a298a9,0x197592d67eae0de0d490b582d65da89c,0x89861d5b6a8a9aa8ab305b5a2950d50d,0xd4aa881d438881d5b7a79baaa861d40,0x8944]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 38 = s11_d_6.length := by decide +kernel
def s11_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d93e,0x6e8d834cbc,0x1b03b8b5393b,0x12746afd21,0x1b03b8e8b8d3,0x1b03f76dffe6,0x1271261de9,0x12744ac78e,0x1b03b89503a7,0x93ee1c04b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelNA s11_T 7 s11_d_7 := levelStepA_fast (nl := 38) (nx := s11_x_6) (decHints s11_P 265 [0xde911a188991e598594b8139c95939,0x969990b491b569883a00df9859592a39,0xa495a569884949fa0b55ea584a1980d6,0xb0d74a8801960a8727239a0d19886,0x57a9d9100db4b7a918a30779f0d88,0x23989a0020d7dbb9f0d100010d7da56b,0x3940d4b0298d2d1e087ea0c0ddb1961a,0xe050d871b79f2d38807fa3e0d7196e92,0xb913d12003d295a5b958a9f91a91a916,0x9bb4979ba8babab29db86e388aa2923d,0xb2243981baa2933d79abba2341d296a4,0xd50d891b4b87a09cb48ca4880db1966e,0xb3e460d53d8943d0ecb4440ba1dcb460,0xe1d60db1d9b09cb4424892b8a1ec]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 10 = s11_d_7.length := by decide +kernel
def s11_d_8 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelNA s11_T 8 s11_d_8 := levelStepA_fast (nl := 10) (nx := s11_x_7) (decHints s11_P 24 [0x88f932a066223e901a088993e62c94e2]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 9 := lowSearchA s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 1953184666628070171
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,16]
def s12_QM : List Nat := [4,32,64,128]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_3 : List (List Nat) := decSt W_tab 375 [0x6d67e,0xabc61,0x67753,0x67179,0xabc17]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 5 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 375 [0x67747]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 5) (nx := s12_x_3) (decHints s12_P 5 [0x88880]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 5 := lowSearchA s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 202383596383568591
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(12297829382473034410,5,[1,2,3]),(3689348814741910323,4,[0,3,2]),(1085102592571150095,4,[0,1,3])]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(1,[]),(2,[]),(1,[(2,0,0)]),(3,[]),(1,[(2,1,0)]),(1,[(2,2,0)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[0,1,2,3,6,7,9],[4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,64,128,512]
def s13_QM : List Nat := [16,32,256,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,3,8,9,5,7,10,0,11,12,13,1,14,16,15,4],[17,18,6,19]]
def s13_d_3 : List (List Nat) := decSt W_tab 375 [0x50f9a,0xfbabdbd]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 2 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := decSt W_tab 375 [0x650c228,0x89dddae,0x768e352,0x650312d,0x6547bcb,0x9792570,0x61759a26,0x654103a,0x1a53b897f,0x64b8ea3,0x9703848,0xfb985ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 2) (nx := s13_x_3) (decHints s13_P 4 [0x3822]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 12 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := decSt W_tab 375 [0x64fcadf,0xadaa04bf3,0x768e308,0x8ec22bbb14,0x6551d31a6b,0x64fc4c7,0x6540f65,0x93ee1c04c,0x978b90a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 12) (nx := s13_x_4) (decHints s13_P 47 [0xb81117cb78ab1392b6398839889b7882,0x89b507b5559b00b9b2b04b8448bb0b05]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 9 = s13_d_5.length := by decide +kernel
def s13_d_6 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := levelStepA_fast (nl := 9) (nx := s13_x_5) (decHints s13_P 19 [0x887b48b8005b46b1838024e0]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 7 := lowSearchA s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 3093691392437714926
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,27,31),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceDA := [(17361641481138401520,7,[0,1,3,4])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[1,2,8,15,23,25,27,29],[0,24,26,28,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,256,32768,8388608,33554432,134217728,536870912]
def s14_QM : List Nat := [1,16777216,67108864,268435456,2147483648]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 31 8 5 32 35468117025 1099511627775 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x11fe0]) s14_cfg (LevelNA_nil s14_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 8 := lowSearchA s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 553669727519442863
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (14757395258967641292,5,[0,2,3]) := mkSliceA (w := 2) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceDA := [(14757395258967641292,5,[0,2,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[0,1,2,3,5,7,8,9,10],[4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,4,8,32,128,256,512,1024]
def s15_QM : List Nat := [16,64,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x5e0]) s15_cfg (LevelNA_nil s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 6 := lowSearchA s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 3093457196460944110
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SlicePropA s16_R s16_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceDA := [(14757395258967641292,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s16_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 2 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,3,4,1,5]]
def s16_d_4 : List (List Nat) := decSt W_tab 375 [0x6540faf,0x67444f6,0x64fcaa1,0x978b90a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 4 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 8 [0x58082001]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 48414434739880108
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SlicePropA s17_R s17_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceDA := [(71777214294589695,4,[0,1,2]),(14757395258967641292,4,[0,2,3])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,128]
def s17_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 2 4095 4 12 4096 68736258049 281474976710655 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,4]]
def s17_d_4 : List (List Nat) := decSt W_tab 375 [0x64fcae9,0x64fcaa1,0x6540f65]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 3 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := levelStepA_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 9 [0x41301802]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 6 := lowSearchA s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 215613122155512574
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512]
def s18_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelNA s18_T 4 s18_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 1 [0]) s18_cfg (LevelNA_nil s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 5 := lowSearchA s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 12047323138542842
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SlicePropA s19_R s19_T (16557098929935,4,[1,0,3]) := mkSliceA (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SlicePropA s19_R s19_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SlicePropA s19_R s19_T (11574427654092267680,5,[1,3,4]) := mkSliceA (w := 5) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SlicePropA s19_R s19_T (3472328296227680304,4,[0,4,3]) := mkSliceA (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SlicePropA s19_R s19_T (71777214294589695,6,[0,2,1,4]) := mkSliceA (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SlicePropA s19_R s19_T (5787213827046133840,4,[1,3,4]) := mkSliceA (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SlicePropA s19_R s19_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SlicePropA s19_R s19_T (57421771435671756,4,[0,2,4]) := mkSliceA (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SlicePropA s19_R s19_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SlicePropA s19_R s19_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SlicePropA s19_R s19_T (3689348814741910323,5,[0,2,4,3]) := mkSliceA (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SlicePropA s19_R s19_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SlicePropA s19_R s19_T (93823560602965,4,[1,2,3]) := mkSliceA (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SlicePropA s19_R s19_T (723401728380766730,4,[1,4,3]) := mkSliceA (w := 1) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SlicePropA s19_R s19_T (67555025218437360,4,[0,1,4]) := mkSliceA (w := 4) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SlicePropA s19_R s19_T (281470681808895,5,[1,0,2,3]) := mkSliceA (w := 0) s19_B s10_B s10_L (by decide +kernel)
def s19_Z : List SliceDA := [(17361641481138401520,7,[0,1,3,4]),(16557098929935,4,[1,0,3]),(12297829382473034410,6,[1,2,3,4]),(11574427654092267680,5,[1,3,4]),(3472328296227680304,4,[0,4,3]),(71777214294589695,6,[0,2,1,4]),(5787213827046133840,4,[1,3,4]),(1085102592571150095,6,[0,1,3,4]),(57421771435671756,4,[0,2,4]),(6148914691236517205,6,[1,2,3,4]),(14757395258967641292,5,[0,2,3,4]),(3689348814741910323,5,[0,2,4,3]),(868082074056920076,4,[0,3,4]),(93823560602965,4,[1,2,3]),(723401728380766730,4,[1,4,3]),(67555025218437360,4,[0,1,4]),(281470681808895,5,[1,0,2,3])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(2,4,0),(2,3,0)]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[]),(5,[(0,0,2)]),(5,[]),(3,[]),(6,[]),(7,[]),(8,[]),(9,[]),(2,[(2,3,0)]),(10,[]),(11,[]),(0,[]),(12,[]),(0,[(2,1,0),(2,3,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(3,[(2,1,0)]),(3,[(2,2,0)]),(9,[(2,0,0)]),(13,[]),(0,[(2,3,0)]),(14,[]),(3,[(2,0,0)]),(9,[(0,0,2)]),(5,[(0,2,3)]),(5,[(2,3,0)]),(15,[]),(5,[(2,0,0)]),(0,[(1,0,1),(2,2,0)]),(7,[(2,2,0)]),(0,[(1,1,2),(1,1,3)]),(0,[(1,1,2),(2,4,0)]),(0,[(1,1,2),(2,3,0)]),(9,[(2,2,0)]),(16,[]),(0,[(2,1,0),(2,2,0)]),(0,[(2,2,0),(2,3,0)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(2,[(0,0,3)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(2,1,0)]),(0,[(0,0,3),(2,2,0)]),(3,[(0,0,2)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(0,0,3)])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[[]],[1,3,4,5,6,7,10,11,14,15,17,19,21],[0,2,8,9,12,13,18,20,22,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,1024,2048,16384,32768,131072,524288,2097152]
def s19_QM : List Nat := [1,4,256,512,4096,8192,262144,1048576,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 52 65535 13 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,268435455]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[6,10,7,2,11,14,23,13,4,16,15,38,9,1,30,29],[12,24,37,21,25,18,31,22,26,8,3,19,20,33,28,41],[42,48,5,17,50,52,36,40,55,70,49,53,64,68,75,77],[78,80,85,35,116,148,174,185,188,190,194,200,54,57,58,60],[63,69,71,72,73,74,76,81,83,84,111,120,121,123,124,126],[128,129,137,138,139,146,147,39,175,181,189,192,193,197,198,202],[209,213,214,215,217,223,225,56,59,61,62,66,67,79,82,86],[89,92,34,96,97,101,102,109,113,119,130,132,133,135,141,144],[145,149,151,153,154,155,167,171,176,177,179,180,182,186,187,195],[196,199,201,211,216,220,221,222,224,65,27,87,88,91,100,104],[105,107,108,110,114,117,122,125,127,131,134,140,142,143,152,156],[159,161,162,163,165,170,172,173,178,183,191,203,210,218,219,226],[229,231,236,43,93,94,95,98,99,103,106,112,115,118,150,157],[158,160,164,166,168,169,184,204,205,206,207,208,212,227,228,230],[232,233,235,237,248,250,251,252,253,255,258,260,261,262,269,270],[274,308,309,90,234,238,247,254,256,257,259,47,263,265,266,267],[268,275,276,277,284,286,287,289,292,294,295,300,301,303,304,305],[306,310,311,312,315,321,357,358,0,32,136,239,241,242,243,244],[246,249,264,271,272,278,279,280,282,283,285,288,290,293,298,299],[302,307,313,314,316,317,318,319,320,322,327,328,329,330,332,333],[334,335,336,339,340,341,342,344,345,347,348,350,351,354,360,361],[362,364,366,367,368,369,387,388,389,391,392,393,394,396,397,398],[400,401,402,404,405,406,408,409,410,412,415,416,417,420,421,422],[423,425,426,427,428,430,437,438,439,442,443,444,447,448,449,450],[451,452,454,455,456,457,458,473,475,476,477,478,480,490,492,493],[495,496,523,524,525,526,532,533,534,537,538,541,542,544,549,550],[552,556,560,561,562,569,570,571,572,573,575,576,577,578,581,586],[587,594,595,596,597,619,620,621,622,626,632,633,643,646,651,652],[660,240,245,273,281,291,296,297,323,324,325,337,338,343,346,349],[352,353,355,356,359,363,365,371,372,374,376,377,378,379,380,381],[382,383,384,386,390,395,399,403,407,411,413,414,418,419,424,429],[431,432,433,434,435,436,440,441,445,446,453,459,460,461,462,463],[464,465,468,469,470,472,474,479]]
def s19_d_4 : List (List Nat) := decSt W_tab 375 [0x5784defa7f,0x24d63bb060c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelNA s19_T 4 s19_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelNA_nil s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 2 = s19_d_4.length := by decide +kernel
def s19_d_5 : List (List Nat) := decSt W_tab 375 [0x6e8daeb50a,0x12b0035fcb,0x66634d06f9,0x12a68ef58b,0x127442d1f5,0x93ed9cab2,0xe8349839a,0x93eda0e14,0x6e8dbf790a,0x12c946b98d,0x12a6911d85,0x8a5ce67b91,0x65ad1ca76d,0x1271227383,0x12a691b707,0x5781b6295e,0x57854e1e28,0x12b0a01d66,0x65874047de,0x12a68ef577,0x12a68ef578,0x12a68f23db,0x1271220562,0x5781b5bb81,0x5781b66cc0,0x12a72527ae,0x12a6aae5ce,0x5781cf5825,0x12746048bf,0x5784f3fede,0x93ef7b4e6,0x585db9cde8,0x578b34bce8,0xddfe8abef,0x12a7db8d00,0x5968e847ac,0x5781ba9b8d,0x12758ca504,0x940239dc1,0x127525ba56,0x93fbcb313,0x127121d9fa,0x12744ad41f,0xf207b3b7c,0x12c99c8e2b,0x12c9246794,0xd8b1cb12027,0x6e8e91d229,0x13fd6745f6,0x13fd2d59a0,0x24db8942960,0x12cb749fc3,0x6e8dbf61a4,0x6e8d856f74,0x15db2c0114,0x12c9247323,0x12744ad96f,0x8a2aa0377b,0x1274424719,0x8a2a97a525,0x12c924683f,0xca647097f7ab,0x12744b44eb,0x12769b032f,0xddfd77e79,0x127121d9fc,0x12744c1413,0x93ff257fc,0x1271220517,0x93f221fc9,0x9e36f73fb,0x6e8dae6020,0x6ec65571c0,0x12b03b7e1f,0x12b03b3ac7,0x12b0037108,0x65acfea8b7,0x65acf61661,0x655b3d8f98,0x65acf60c59,0x6e8daea4ed,0x12b0a008ec,0x12b0035fcf,0x6640b9bccc,0x1271236edc,0xb5b7f865f,0x12affd20d2,0x655217beb6,0x4e52beefb5,0x12b0773f86,0x6604fabb50,0x12b0149e7f,0x12b0149dfd,0x6551e89e42,0x655b56926d,0x654ec8f4e1,0x654ec83673,0x67390a1755,0x9477f998f,0x1271229793,0x127561bab0,0x93ff8b36d,0x284a107d54e,0x13ab7204c6,0x127121e596,0x93eda4b9a,0x15e784bb0f,0x14dc563e69,0x39448a216e7,0x4e530e0280,0x4e529607bd,0x132449772b,0x127121e558,0x1271668efb,0x12748b38a0,0x93f22315d,0x127442f80b,0x93ed9f0c8,0x134d264364,0x12d8d775d0,0x9a36e6e8d,0xe3e22ef40,0x4e530e026c,0x4e530e0556,0x13244b9f90,0x127121e580,0x127122a05d,0x93eda2b60,0x4e5295ea71,0x4e529a2f37,0x12744b185f,0x940059353,0x13244988a7,0x13244badf6,0x10fadea2f5d,0x1324dfa9bc,0x13244ff2bc,0x10fadee7423,0x10fb1131adc,0x398e356ac23,0x134d262338,0x1293ceebe4,0x95e65e4a1,0x1271375d26,0x1293cee92b,0xdf91a6554,0x134d2c9325,0x14b8919263e,0x172e7ad752,0x9453c977c,0x172e76da53,0xae40a0cf3,0x93ed9409e,0x93ed9409f,0x940c4a0fe,0x93ed940a0,0x93ed940a1,0x134d2400cf,0x14b891093e8,0x12713ba1e6,0x129a0fa72f,0x4c9f21c1c,0x93ef78606,0x938ae3b82,0xdff571d95,0x4c9ee1f1d,0x93edad0e7,0x93a0993eb,0xdd531f6a2,0x940550c8a,0x9408666d1,0x14b927e8813,0x945384410,0x17282d7e3b,0xde04d10df,0xf8b512e66,0xddfd8a94d,0xdd4f3b3ab,0x170a271604,0x18b4278f0c,0xde152daaf,0x94523805e,0x93edad3d5,0x946465196,0x93ee2c3cb,0x5407c3a3306]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelNA s19_T 5 s19_d_5 := levelStepA_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 8 [0x80fd0fd0e30d0fd0eda]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 186 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := decSt W_tab 375 [0x1b530cdc526a,0x1c9448c51d16,0xa1f25cc8ecc3,0x1b60dcf9e037,0x12b0b7a35b,0x7b83dc3acdf2c,0x1c9448c4cb1c,0x1c9448c915ba,0x1c944bedbf5f,0x1b03b8950480,0x2584e52b65b0a,0x3bdce86eacc37,0x3bdce9058cc16,0x3bdce517daa8d,0x3bdce5181f52b,0x3bdce54a69ed0,0xd8be9088e3a,0xa1f180c28946,0x1b51fb690f01,0x1b51fe920344,0x802f00f5822b,0x2ecb9225060a3,0xd8bb9da082d,0xa1f18a30834d,0xa1f14b515eb8,0xa1f14e76085d,0x1b03b88cb0b9,0x1b074b3d97af,0x1b5fd4f04c31,0x946ae27cb2ba,0x1b084d584276,0xd8b107ea0c7,0x1c4602cc582c,0x1b1182c143dc,0xd9445e7a22d,0x1b03bed603d2,0x1b1182c14123,0x1452e4547016,0x2048c606bc78,0x72b1c5910175,0x1b03ba0a60bc,0x1b0a7c7e2a19,0x1b03b920aeff,0x1b03bb05748f,0xd8be8ffcb8d,0x157e385bf356,0x1b03b8950487,0xd8b1cb0aec5,0x1b03b8d56372,0x1b084dabf1cd,0xd8b10d2501e,0x1452e4a81f6d,0xd8d2fed3827,0x1bd37492faab9,0x1bd374933f557,0x1b03bb0799e0,0x1b84a4536986,0x72baf9c50595,0x72baf97c7cfd,0x72baffc5d047,0x1b08598ab1f9,0x1b03b2e1f904,0xd8b10bcdaf4,0xd944625dc5a,0x1b535527906b,0x1b51fb690349,0x1b51fe91f78c,0x802f00f57673,0x1b893bdf4a9c,0x4be19d5a4b045,0xa1f14b55b96d,0x1b085a026f0b,0xd8b1d28cd5c,0x4be19d5a4fc71,0x72baf65c038c,0x127121d3aa,0x1274ba5c02,0x1b03b904981b,0x93f5154bf,0x1f2b4e4edb7a,0x1b51fb68fed6,0x74b0d537c2ed,0x1d02c9b12234,0x1d02ccda1677,0x127121d3d8,0x1b51fe894097,0x802f00ecbf7e,0x8033a1ea8da3,0x1b03b8950454,0x802f00f54ab5,0xd8b1cb0ae92,0x1b84d69796ab,0x12c946b983,0x8db5a57c1698,0xa1f180c2891f,0x1b51fb68d5e0,0x1b51fe91ca23,0x802f00f5490a,0x1b89714c1a80,0x12b03b4387,0x1d10cf3bcec1,0x1b89714c1d40,0x1b893bdefec7,0xd16cb0e2d998,0x1b51fb68d3cd,0x4be1a0b11cc21,0x1b51fb68faa9,0xa1f180c28951,0x1b51fb68d351,0x1b51fb691f1e,0x1b51fe921361,0x802f00f59248,0x1b530cdc529e,0x1b51fb691ff9,0x4be1a0b11cc55,0x72bb2bc8d370,0x1b51fb691f7d,0x12a68ef55e,0x12a6916964,0x1b51fb691f17,0x5781b5dbbb,0x1c61d87044db,0xa1f180c28938,0x1b6000f37cac,0x802f0148f58b,0x730006ef6dee,0x1b51fb68d381,0x1b51fb68fa7f,0x1b51fb6d451d,0x1b51fe91eec2,0x1b03b8953160,0x802f00f56da9,0x1b54d17bc05a,0xa1f180c28c11,0xa1f14b556d98,0xa2365be923b7,0x12b0216ade,0x1b6000f37c94,0x6587403938,0x1d1569f05262,0x1b51fb690c13,0x1b51fee5768c,0x802f0148f573,0x1b51fb68d306,0x72bb2bc8d35a,0x12a68ef513,0x730163d2d4fd,0x72bb2bc8d346,0x72bb2bc8d630,0x72baf65bb7b7,0x730006ef6dd6,0x1b51fb68d32c,0x1b53584c3a1c,0x1b53584e6255,0x1b51fb68d40d,0x822e121164a2,0x214e58a23674e,0x1b51fb6d2c36,0x1b03b8951879,0x802f00f554c2,0x12a68ef58c,0x214e58a236758,0x12a68f068f,0x12a6912bde,0x127121e816,0x1b51fb68e191,0x5781b59e35,0x12a72527a4,0x12a69570a4,0x1b51fb6d2657,0x5781b9e2fb,0x12744ad395,0x1b51fe91cd10,0x5784de89b4,0x1b03b8958318,0x93ee23fbc,0x1b51fb68d324,0x1b531c93a2ad,0x1b51fb68d398,0x802f00f54aba,0x802f01e7bedd,0x802f00f54a96,0x81d696ab9faf,0x802f00f54b2e,0x1b51fb68d2eb,0xd8cf10ff71b,0x6bfdb1ada410,0x1cfe2efd801b,0x127122b4d3,0x1b6125451e38,0x1cfe2efc9e93,0x1cfe2f00e931,0x1cfe322592d6,0x1b03b89504ca,0x2f36e8e7d1e5b,0x6bfc57ef16ee,0x6bfc5b180b31,0x1b03bb0e09d3,0x1b6026b1da9d,0x1b5fcb82438a,0x1b5fd4f04079,0x946ae27ca702,0x1b03b8d56343,0x1b03b292944f,0x1b084d4717ee,0xd8b106d763f,0x1b1182b01954,0x1b1182b0169b,0x1452e443458e,0x6bf325e90c59,0x6bf325e8bd4d,0x6bf7c6e69436,0x20646641d23e,0x1b085b80615d,0x6bfc57ef127b,0x6d55aad176b4,0x6d55aad170e6,0x6bfc5b0f543c,0x6bf325a64cf9,0x6bfc5b17e0e5,0x6bfc61589ef5,0x1b08598a5230,0x6bf7c6a41b1e,0x6bf325aecdf4,0x72baf65c4cce,0x1271226e91,0x1b03b96fe7ca,0x127525abb0,0x93fbca46d,0x1d483245447a,0xa1f1a355d346,0x72bb4e5e45a4,0x637cc7d725f4d,0x1b84a12a7adb,0x1b84a12a7501,0x1b84a4536944,0x1b03b89503f5,0xca5fcfa2397d,0x1b84a4536a6a,0x13fd6745ec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelNA s19_T 6 s19_d_6_0 := levelStepA_fast (nl := 186) (nx := s19_x_5) (decHints s19_P 408 [0xd091a1a49da0b082a09802aaada0b383,0xda89741d898930daa0422091341d1a30,0x2b554b0300d598ab0949bb35541daa03,0x7b898961d4af3dfb30eaa8f3d09eb309,0x4d119eb3111b7770153361db951d8b3,0x71d2adb1302a2ab894bbb361d604d1f9,0x81dbb0d9871d824dc9c914dcb42a2ac9,0xd2a13340d2a040d2a12a10e2a10e2a89,0xa34d327daaaa44dd934d0a3eb117d100,0x1113291d91deb8950db944d3b950d3a4,0x1db9b97910d0b9b940db910d0aeb10eb,0x111018d1d6c1d18d1d6a8b1d6a00d80a,0x1ab1154d0a80d210a70d1e1d6b10a36b,0x110de1d0b90d0a312b2bd9d980b80d01,0x80d02ab1a696902d806970d280b54d0b,0xd4a90d30ab3ab93b54d3b2b902d12d4a,0x64d8b3b96898981bf1d4b050d67979a0,0x4d09527d0900d500d7b89837d28a0db9,0x50740b30b53bcd89784d040921709088,0xb3a57d35ad9dbb8b498857d19eb3092b,0x969a4d71d22a2e9d598994d37b89e9db,0xb4919c4d0909d914d7b22a24b4d4b3b0,0x2a09f9d99abab8981df9db0d24d409b8,0xe4dc9d4dc967d2ac92a0adc92a]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := decSt W_tab 375 [0x6e8dbf6198,0x637ccd574ed91,0x12c9246769,0x12c924618f,0x1b84a4536991,0x12744ac7db,0x8a2aa025e7,0x8db5700efac8,0x8db5700ef4ee,0x8db57337e931,0x2ecb922506940,0x1b03b9005648,0xd8bb9e6a628,0xa1f14b55703b,0xa1f14e82a658,0x1c0a279d6412,0x1b03b8995fe4,0x1b08599736cd,0xd8b1cbd951e,0x1b085fd3ad23,0xd8b22fa0b74,0x1b03b8950ca1,0x1b0859973120,0x1452f6cfdac3,0x1271229330,0x1b03b9a58cb2,0x93ff24956,0x2ecb922508ddf,0x2ecb922509244,0x127122050b,0x2ecb92250665e,0x2ecb922506084,0x2ecb92254ab22,0x2ecaff0104d84,0x1b03b89504cf,0x1b893f083c03,0xd1230f782b15,0x1b03b8cf4251,0xd8b72026757,0x1b076dd0e1dc,0x1b03b9005f14,0x1b03bf49b25e,0xd8b1d24944e,0xd8bb9d9dac4,0xd94ef42dc2a,0xd8c80536571,0x1b6026b1db3a,0x6e8dae6014,0xa1f1a67a7cf9,0xa26d9c5f4967,0x72bb35750d48,0x1b6131d7c4d4,0x1b6026ab706d,0x94f05f89f25b,0x1b6027a00e73,0x12b03b2f0d,0x12b03b2933,0x12b0035f74,0x1b6026b1da7f,0x65acfe9723,0x1b893bdf2a62,0x74bea5554dd0,0x1c61a30328ff,0x1d1099cead17,0x1d109cf7a15a,0x43076d6b78eae,0x4306da47775d4,0x1b89ef069c64,0x1b893bdf0a36,0x1b893be354d4,0x1b893f07fe79,0x1b03b89515bd,0xd11e6e0f1be8,0x214e5afdb5b1e,0xd11e6e068992,0x1b894548b995,0xd11e744fd704,0xd1230f0457b7,0x80febcf337a17,0xd8b1cb16c53,0x1b893bdef8d4,0x1b03b895048c,0xd11e6e067f8a,0xd8b1cb0aeca,0x72b1c41bcbf4,0x1c61a30354f1,0xa1f23a35a296,0x1b60ba66960a,0x12b0a008e0,0x1c61a303290b,0x1c61a3032331,0x1c61a3076dcf,0x1c61a62c1774,0x1b03b8950484,0x20e1d840961cd,0xa1e8191581e1,0xa1f18a30b089,0xa1f14eb84b41,0x1b03b8cef39d,0x730dd7116ae1,0x1b5fcb8ad002,0x1b5fd5328f15,0x946ae2bef59e,0x31527a69d5ff0,0x150682490e14,0x72b1c45c2b72,0x72b1c41bcc00,0x72b1c41b9f28,0x72b1c4558e24,0x72b1ca9ee16e,0x72b66553650d,0xd8b1cf328b4,0x1b03b8cf04cd,0x1b03bf185817,0x1b0859ccdbb6,0x1b08598b2b4e,0x1b08ae683e72,0xd8b718e9cc3,0x1b11e3d13fd8,0x1b0859ccd609,0x1b08598a5235,0x1b11e3d13d1f,0x145345646c71,0x145345646c12,0xa1f18a308908,0xa2442c0af360,0xa1f14b559933,0xa1f1fe7d0b35,0xa1f14b557907,0xa1f14b59c3a5,0xa1f14e7e6d4a,0xa1e819156607,0x1b03b89515a6,0xa1e8190cd3b1,0xa1f154bf2866,0xa1e81f562123,0xa1ecba0aa1d6,0xd8b1cb0ae1e,0xd8b1cb0ae50,0x127292e8a5,0xb5b7f77b9,0x1b062d35495e,0x1123f376bb62,0x14a8ec3f5d24c,0x14a8ec3f5cc72,0x1b03b8b54501,0xd8b4bdf3b45,0xd8b4bd6a8ef,0x72bb3536ff0d,0x12affd20c6,0x72bb3536d327,0x72bb3536cd4d,0x730dd7113d7f,0x1b5fcb8aa2d5,0x12b0773f7c,0x1b5fcb8ab42f,0x12affd009a,0x12b0037087,0x1b5fcb8ab428,0x6551d770cc,0x946ae27c8551,0x12affadeb3,0x12affade31,0x1b5fcb8221d2,0x6551cede76,0x1b5fd4f015fd,0x655b3cd2a1,0x1b60ecb1307a,0x946ae27c7b44,0x946ae27c7b49,0x946c45b3e8ca,0x961271f656fa,0x1b05512ee5b4,0xfe1a61abd5c,0x1d153483f4f4,0x1271229787,0x1d1534833692,0x1d15348330b8,0x1d1537ac24fb,0x1b03b89504d3,0x31527a69d328e,0xde72cdddd8c,0x1b03b8e8e4c5,0x1b03b8e8c499,0x1b08d428c49c,0x1b08d4203246,0xd8b97469097,0x1b08d428beef,0x1506820694fc,0x1422e324ee,0x284a107c6a8,0x1cd023ef8023,0x2affc5e3cf5f5,0x13ab71f622,0x13ab71f332,0x127121d402,0x1d5aa3c36e6,0x72bb385dce05,0x72bb385d9c45,0x1b646963d01d,0x1b03f76e0bac,0x1b03f772564a,0x14dc563e5d,0x1b03f769c3f4,0xde72c81ad6c,0x566b74e45160f,0x1b03b8d563e9,0x566b74e454136,0x72baf65d74b0,0x43076d6b7ba94,0x1b03b895357a,0x1b0859d33a15,0xd8b1cf99866,0x1b03b92d8ee5,0x72baf65be35e,0x72baf65bb20b,0x72baf6a05bae,0x72baf9c50553,0x72b1c45bfe10,0x1b03b8d56366,0x1b03bb23aaef,0x72baf65be352,0x1b03b8d5632a,0x1271220517,0x127121d3c4,0x1271667d67,0x12748b270c,0x1b03b8d56325,0x93f221fc9,0x72bba9835554,0x4e530e0262,0x72baf65bc326,0x72baf6600dc4,0x72baf984b769,0x72b1c41bb026,0x1b03b895157c,0x7414493e478b,0x7414493e41bd,0x72baf65bb233,0x127121d3ec]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelNA s19_T 6 s19_d_6_1 := levelStepA_fast (nl := 186) (nx := s19_x_5) (decHints s19_P 536 [0x9095db5987d1981ad59db59a4d0ada4d,0x950b58a7dc997d4b2a2a77d2a2a2adc,0xb0db0dd4d491988b7d1997d3b090967d,0x59c0d5a0ba7d49b0d87db0d0b5a8805d,0x6fb227d1b05d590bf4d490eeae4dea59,0x4d4b22d857d1f4d64be997d9b4b4d77d,0x5d3fb898915d109eb30911e9d7905adc,0x2a42d0932d42d6a09532d096a6b7b891,0x7db959ba15db961ac92b5b2985832dea,0x2d652d1962da4d1952da4da4d019a4de,0xa872d02a2a52d2a8b040df7d09009396,0xb0d1b01992d091972d00e098b01982d2,0x82d00eea5b62d0925db0d1908d0b0d19,0x918d0925d0992d6a09888f7d0095ea88,0x8d0945d094935d0900e0991d6a6a35d0,0x2b35dcb42d28d3b60909bb32d655d092,0x9a2d10bcb311852d007676155d6a045d,0x6a09b2d0e096aa2d8f9fb9b59a2d3897,0x48d80e965d238d2f7d1c2d1b2d8c2d09,0x9e99b4a85d0a75d0920a65d0afb72de9,0x885dfb2b982d48db9d2d4a75d024a4ac,0xd14b1119e2d0958d0ab092e1992d6bb9,0xb85d990910dbae2dbad0df2d75d009f2,0xd18d95d99fa0bd2d990fa590e79faba1,0x5d6868d095a5d090955a1d095090926a,0x11690090999b5d769068d4960909722a,0xde9d5d06b667959c5d38979c5d6b10a3,0x9797ad11978d011591969d5d0cb19678,0x88d109091d5d1ac92bf9887ad7959607,0x8d7a8d798d5bac5d9ad0a09199ad0109,0xd5c1d88cad09aad509b1d888aad5b2db,0xe5d5c2d60d0b1b0bbad56a6a8f5d09c8,0xd8e0d806d608e0d3698d638db8d81b0b,0x26d11916d711777006d9be5d68c8]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := decSt W_tab 375 [0x72baf6577b6e,0x72baf97c2513,0x72b1c4131dd0,0x1b03b88c8326,0x72bbd25ff5b9,0x72baffc57285,0x72b1ca5c6b42,0x1b03bed5d098,0x4e5295dbcb,0x72b66510ebf5,0x1b08598a514b,0x72b1c41b9ecb,0xd8b1cb0ae26,0x72baf65c7e98,0x1b03b9b8d6f0,0x127122a051,0x1cab517451c4,0x1b084d117305,0xd8b1037d156,0x1b11827a71b2,0x1452e40da0a5,0x1c0a279d641a,0x1324497717,0x1324497a01,0x13244b9f50,0x10fadea20b7,0x1d8cead894ec,0x214e554b64b7e,0x1b03beef9602,0x1b0859a419a1,0xd8b1cca77f2,0x1b03b8a64377,0x1b03b8a64334,0x1d8cead8a0a6,0x1b03b8a64349,0x214e554b65738,0x1b03b8951542,0x1271375cf3,0x1b03b8a642b2,0x12745c0698,0x1b03b8a642b1,0x93ef2ff55,0x134d26177e,0x1b03beef9024,0x127aa5540a,0x1b03beef9023,0x9453c4cc7,0x1b03b89515b4,0x1271262fb0,0xd8b1cca6f28,0x1b0859a4114f,0x1b0859a4110c,0x127aa55151,0x1b0859a41135,0x1b0859a410d6,0xddff0cd7a,0x1b03b8951574,0xd8b1cca6dea,0xd8b1cca6dc6,0xd8b1cca6e28,0x3c483bdaa6864,0x214e557df39e7,0x214dc227632a4,0x1b11827ebf0d,0xd9445a51d5e,0x1452e411eb47,0xd8b103c11f0,0xd8c7fdf9add,0x64549ba4bfb2d,0x447da222475,0x214e554b64642,0xd8b103d036a,0x1b03bb259e80,0x1b0a667505c6,0xd8d299b6417,0xd8b103d33c1,0x12712322be,0x544fe3624fb43,0x398e3569a8f,0xd8b103cd19c,0x3c483bda1e7a2,0x214e554b64635,0xd8b103cf05f,0x214e557d6b925,0x214dc226db1e2,0xd8b1cb0b826,0x134d2611a4,0x1b03b261342a,0x126e16f810,0x1b03b2613429,0x938adf0cd,0x127121e7f6,0x12711d9d5a,0x1b03b88c8344,0xd8b103c132e,0x1b084d15b50c,0x127460489f,0x1b084d15b512,0x126e16f557,0x1b084d15b53b,0x1b084d15b4dc,0xdd3627180,0x1cab4e4b5d41,0xd8b103c1222,0xd8b116ef437,0xd8b103c11eb,0xd8d490a049d,0xd8b103c11cc,0xd8b103c122e,0x27a076acdee7b,0x1b03b88c82e5,0x134d2c8191,0x14b891914aa,0x1271262cbc,0xd94459c852c,0x1b118276270a,0x127aa106a9,0x1b1182762753,0x1b1182762739,0x1b11827626da,0x1708c2e37e,0xd94459c83e9,0xd94459c83ee,0xd94459c842c,0x93ee210dc,0xd8b1cb15f24,0x94522d7b0,0x1b03b89503e8,0x1cab51745184,0x27a0c0bcbbca0,0x64c085be1c047,0x1452e405503a,0x64c085be1cc2e,0x1b08599bc06b,0xddfe87d0f,0x1452e405bb29,0x1452e4055904,0x1b11827229db,0x1708bee67f,0x1452e4059513,0x1b08598a5143,0x1452e4050a2b,0x1452e4050a1e,0x14551cdfd3ec,0x1452e4050a23,0x165b3a34a186,0x1452e40509ff,0x1b08598a510a,0xa1e819155473,0x1dcd60b7c7ae,0x1b03b896289f,0x72b1c41b9e92,0xd8ee1b0ac2d,0x83f18f1ed172a,0xd8b1e350622,0xd8b1cb1ca13,0x93eda5176,0x945238025,0xddfd852e0,0x422f0679dd426,0xd8c7fe81bd8,0xd8b1cb0cce1,0x27a076ad66f76,0x94646515d,0x93ee2c392,0xd8ee7f9ff7b,0x84c962ec6b8d8,0xd8b1cb15c4b,0x93ee2e543,0xd8eee4352c9,0xd8b1f56b3a0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelNA s19_T 6 s19_d_6_2 := levelStepA_fast (nl := 186) (nx := s19_x_5) (decHints s19_P 411 [0x836d6a8d666198f5d9bd8d526d136d19,0xd65d19d11b709d17715846d1f8d646d6,0x933ae923d1a2bead403d856d18ead4e0,0x8d29d2bf9681b56d448d611d01bf0d4e,0x90d75df0d76dd9843d7b2f9ead33d0a5,0x66d1b21dba8f985d56d2b43d1dbf986d,0x43d69a924a4a01d63d2296dc94b33d29,0x6de976d0b2e92c94b21d596223d96d5b,0x973da0d4b86d0c963de9d2d11da6d89a,0x7ba8fad1199b81139d6b9661b53d4b6a,0x1bd82bd11929d011711e71bd119eb311,0xd83db6d0949d19fb33d2970dbae2dba,0x21d5981954d49d93d43d691194bdf2d8,0x76d494b10919a3d1b6d4f936d11f993d,0x1983d12b4bd01f0d11d0df1d8a3db3d1,0xba888859dbaeb53dab5b18c6dc3d86d0,0xb59bb9b96d2902dd3d09b63d292969bb,0x696912dd3d07d9907d69b6d4213d6925,0x95959bb31d795969e3dfabb4bd01a01d,0x9cba6d59493b9959798ba3d64fb8966b,0x59d3d0797bc6d611d07979d7946d0077,0xdab8942d0974d88886bdfa79d8bdb73d,0xb69d659389b9592b89d596ccd37b899b,0x3959a9d99abd95d37d59d6d6793fb899,0x9b5963b99d39d59649e7dbbd47d59abd,0xb0e8999ab8999cb998bd59e6d8b3b959,0x6bb9f6d8b3f]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (s19_d_6_0 ++ (s19_d_6_1 ++ s19_d_6_2))
theorem s19_l_6 : LevelNA s19_T 6 s19_d_6 := (LevelNA_append s19_l_6_0 (LevelNA_append s19_l_6_1 s19_l_6_2))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 651 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := decSt W_tab 375 [0x1c9448c4d0ea,0x3bdce517db05b,0x1b03b920833a,0x1b51fb68d311,0x1b03b9004d9f,0x285606b3a6b63e,0xed38755a230a65,0xa1f14b556792,0x2792739176d59b,0x1b5fcb8aa2ba,0xa80fdee0599dce,0x1b03b88cb055,0x1b03bed6039f,0x27927362489154,0x1b08598a873e,0xd8b1cb0e58f,0x2792742ea02575,0x1b03ba0a668a,0xa80fdee0e51d0e,0x1b03b9207d3f,0x1b0925e1edfe,0x2792742e9ff813,0xd8be9084c4f,0x27927362bc2ecb,0xa80fdee0599df5,0x1b03b88ce976,0x2792736248ca75,0x1b08598ac05f,0xd8b1cb11eb0,0x1b03b9ffabf5,0x1bd37492fb087,0x27927362552f91,0x72baf984a617,0x1b03b88cdad0,0x1b03bed62e1a,0xd8b1cb1100a,0x1b51fb68d309,0x285654f67a8555,0x1b03b89555a8,0x1271222545,0x280517468d1966,0xed38c39cf6d97c,0xa8102d232d6ce5,0x1d02c9b12802,0x280517468cec0b,0x1b51fb68cd16,0x1b51fe91c159,0x280517468cec04,0x802f00f54040,0x1b51fb68d2ea,0x1b89714c1a4c,0x1b51fb68d31c,0x12a68ef529,0x1b51fb68d303,0xa1f180c2891d,0x12b0216ad4,0x1b51fb690c09,0x72bb2bc8d33c,0x1b53584c3a12,0x1b51fb68d2f2,0x12a68ef4ff,0x12a68ef7e9,0x12a6911d38,0x127121d970,0x1b51fb68d2eb,0x5781b58f8f,0x1b03b9d4c1a1,0x1cfe2efca461,0x6bfc57eee6ae,0x27927362bc2e9c,0x285606b3a6b636,0xed38755a230a5d,0x1b5fcb8aa2b2,0xa80fdee0599dc6,0x279273624885a2,0x1b03b88ca49d,0x1b03bed5f7e7,0x2792736248859c,0x1b08598a7b86,0xd8b1cb0d9d7,0x9e2ea4cef401ca,0x9e2f2a523dad80,0x6bf325aefb1d,0xed896df97ced21,0x1b03b8965a66,0xa860d77fb3808a,0x9e2ea4cef3b2be,0x6bfc57eee0bb,0x9e2ea4cef3b2b8,0x6bfc5b17d4fe,0x6bf325aecdbb,0x1271226e87,0x1b84a12a7acf,0x12c924675d,0x8db5700efabc,0x1b03b900563c,0xa1f14b55702f,0xa80fdee059a66b,0x1b03b8950c76,0x1b03b8994e50,0x27927362552f4f,0x1b0859972539,0xd8b1cbd838a,0x1271229326,0x2ecb922506652,0x1b893f083bf7,0x1b03b8cf4245,0x279273dce70c30,0x27927362bc2e83,0x1b03b89552c6,0x1b03b9004d80,0x1b03bf49a0ca,0x27927362bc2e7e,0xd8b1d2482ba,0x285606b3a6b6d3,0x285606b3a6e37a,0xa1f1a67a7ced,0x1b6026ab7061,0x12b03b2f01,0xa8106463a39871,0x28581394e06556,0x1d1099ceb2e5,0x43076d6b78ea2,0x285606b3a6b61d,0x1b893bdefe7c,0x1b893bdef8a2,0x1b893be34340,0x1b893f07ece5,0x1b03b8950429,0x285606b3a6b618,0xd11e6e0f0a54,0x299305c9a13af3,0x1c61a30328ff,0xed38755a2337a1,0xa1e8191581d5,0xa1f14b5594ce,0x1b5fcb8acff6,0xd8b974f3ebb,0xa80fdee059cb0a,0x72b1c41bcbf4,0x1b03b8953115,0x1b03b895043d,0x1b03b8cef339,0x1b03bf184683,0x279273628ad438,0x1b0859ccca22,0xd8b1cf32873,0xed38755a230afc,0xa1f18a3088fc,0xa896cc731a0742,0xed38755a230a44,0xa1f14b556d4d,0xa1f14b556773,0xa1f14b59b211,0xa1f14e7e5bb6,0xed38755a230a3f,0xa1e819155473,0x1b03b8950412,0x127292e89b,0x1b062d354952,0x14a8ec3f5d240,0x1b03b8b53947,0x1b03b8b5336d,0xd8b4bdf29b1,0x72bb3536d31b,0x12affcf4e0,0x1b5fcb8aa29b,0x12affcef06,0x12b0035ef3,0x1b5fcb8aa294,0x6551d75f38,0x1b05512ee5a8,0x1d1534833686,0xde72cdde35a,0xa80fdee0ad52d4,0x1b03b8e8b8df,0x1b03b8e8b305,0x279273dce6bd1e,0x1b08d428b308,0xd8b974f1159,0x1422e324e4,0x1cd023ef8017,0x13ab71f616,0x72bb385da213,0x1b03f76dfff2,0x1b03f76dfa18,0x1b03f77244b6,0xde72c8a2e2e,0xa80fdee0599e6c,0x7e9ce3ae4f8da5d,0xa80fdee059cf6f,0x1b03b895356e,0x72baf65be352,0x127122050b,0x62355cbc4a8a30f,0xa80fdee0f1fcf4,0xa80fdee0599dad,0x72baf65bb76c,0xa80fdee0599daf,0x72baf65bb192,0x72baf65ffc30,0x72baf984a5d5,0xa80fdee0599da8,0x72b1c41b9e92,0xa80fdee0599de9,0x1b03b89503e8,0x27927362486103,0x1b03b88c7ffe,0x279273624860fd,0x1b08598a56e7,0xd8b1cb0b538,0x132449770d,0x1b03b8951542,0x127121e4df,0x1271262f7d,0x1b03b895153c,0x12744ad922,0x1b03b895153b,0x93ee1d1df,0x1d8cead894e0,0x1b03b895043f,0x214e554b64b72,0x1b03bed5d636,0x1b08598a59d5,0x279273624863ea,0xd8b1cb0b826,0x1b03b88c838a,0x1b03b9fb5b85,0x1b03b88c83ab,0x1b03b88c8368,0x1d8cead88f12,0x1b03b88c837d,0x214e554b645a4,0x1b03b89503ae,0x12711d9d27,0x1b03b88c82e6,0x12744246cc,0x1b03b88c82e5,0x93ed93f89,0x134d261772]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelNA s19_T 7 s19_d_7_0 := levelStepA_fast (nl := 651) (nx := s19_x_6) (decHints s19_P 4140 [0x64b49800d1a41d0330d3aa53da44da81,0x451d04b4940d7354448888861d451ddb,0x33aa81d4da42450d123542312668817d,0xc1d5aa535aa55353b1d3a1d210d4291d,0x66aa60d391d3941d60b3d1d8095bb509,0x922240d1a6b2800d0b0354d480d68e1d,0x551b3535551d4f1d290d0928260d2090,0xa12d4929864d096b54093b17d561d509,0xaa4048a0d0921a4e1d0922234d1a04d1,0x4d5b69a947daaa90a990daa9b71d037d,0xd624d6866db62b1b64da9a9470d1a94,0xcd04b497451e3471b1b02d6645b0b2b5,0x475432b57d0d9d39c9d23994d357d22b,0xfd1a91011b4d11b75b81794d7174b13b,0x50d6390ad893938c4d8b116b81c9d181,0xbb3524c4d7b89b4d847b893b99598989,0x4b8297adb8b19db8b198b0b872967d24,0x4aa912b5aa90a98a4acb0494048d4d19,0x96b96b966db61ad8ad4da9a929ab698a,0x739034b497004441ad59e4d66291bb95,0x60887d40304b1b0756444077d01b7740,0xb873ad68b7d60f4d6300a7d32997d46,0xa4929c7d105dab14b7d11f987d17a091,0xb64ad6905d21a422d222ad1a6b1a6981,0xd42814798c7d664794b69986677d66d,0x5b4e34342a32d3415d35ad2d7d43323c,0x227e3852d25532e7d532d52242d5404b,0x48882daa2208d53372daa2e2f7d530d5,0x33484b72d3437be7d3491db9d535b9d3,0x34393955d228d345d4024b0b2752e343,0x6bd9d7d12bd9ab52fd3b76b175110d37,0xa1d4000440b2dd9a2d6b5b4d928d0919,0xd6b43a55d695a182d3a52d3a5ad8b8b1,0x8965d893992d8915d338d34c2d3a4aa2,0x9597b8925d8962d4b6897b89b1d3948d,0x92285dc93322858dc9089c2db9b2d849,0x5d02a16ad0095d2d0d2e2dc9222d2d26,0x78dda022d5d1c5d0b5d1168d3da02c9a,0xdaa22b8d3a8d289ad288ad336adaa228,0xd33d8daa228cad33e5daa223322288aa,0x9db9d888e0d18ad6a378df8d02c98f5,0xd1f0d13ead102db1e0d188d1d2d88888,0x3d1e80001d14e800103d3e2a5d001856,0xd243d2c933d2691e23229d006d21c982,0xd0896d3c0d63d002c9018876d8be5d21,0x380bd2fad3363dc0d0232223178d88a6,0x83d1126d198d111e2d3bd131102c92bd,0x3dd90a01deb193d1d94bd111eb1849d1,0x1e288c6dd9b3d1a3d0a31d93b96d10a3,0xb83d322231d693b36d222b5d691e269d,0x113d16ba8d1d0d0044e08e6d22d6d693,0x88d3d3ad6d69b3d1303a0bd6943d8b8b,0xb49d33a6de92e22b46dc5de9223344e3,0xb0b2babf5d3889d02db1881bd3de9224,0xccd6bb9883b0b1b2bc3d893b73d6bb93,0x9d89b911db9fb897b6bd5d6bb995d898,0x974b13b4445bd89e3d79f6db95bb6d3a,0xc0d44c0d4c20cbbd11b778173704b493,0xdcd88885fd403394b494fd783fd5dcd3,0x11a39dbd7472359fd4339cbd2ecd4332,0x54fcd300cd28ebd2822dbd1e26b24fd0,0xdf99b42becdf9d7dd20c5fd1090b8775,0x1b1cd21a42226fd1a6b5b5924929881c,0x69a91a92dda90a9fbd5ad7fd05940459,0x39bbd393393390b0b0dda9a94cbda9eb,0xd30233cd591dd63940cd15d598fd3959,0xd3dd5cd66b9d63dd74cdb9d43662a54c,0x65dd255326545afd04b5b3334346464d,0x90aecd2b2b878dd755cd377dd3406dd4,0x8bfdbb08fb36cb4d986cd6b5b46b1091,0x3943a8cd4a6cd6b4695a10bdbcbda908,0x95b3368cdb97cd64896867b8968469dd,0x5b33bdd5add59490b2495b4e30b50b54,0xeb513c9f34858dc9a7d9affd598dfd49,0x599a299a4b499a9a494900f0299a2919,0xfc940f9a49499b588edd4988cdd3910f,0x9499a49490ed0b5199a59a4949c959d9,0x5d60f598e9f49492ed51edc950f599a4,0x559594ed498dbcdd04b494920d785348,0x6909555ed090980f855eb58529690955,0xedfb7cb599b398b00f19d2d20d1966ed,0xf24cb4385cdd495badddb598ed19197,0x29cd8b6b220b5ed2270fc97b20fc9c99,0xed57bddd55e2d09bdd52b55885858acd,0xd0ddfd498b04988aed0b59cd9b09093,0xa8aefdcb3a2b1b6905a05ab0fab69edd,0x93959ced8aaed5aacd298a8ed6914ed5,0x6ed59997bfdd595995d99ffd59896595,0x4e3150022333ced59bed599ed2999,0xf0f5080f340c1d8d0f002233c0f50028,0x1f9a8b0082af08811f0004b1b07801f5,0x9cb55f0f55ded554cdcb5531f70b502,0x430953929b41c0b251f6a095541f6a09,0x21f5ed11f6224bc92beb4e943227d381,0xf52b51550955181fe9861fe90e941fe9,0x9492991f109561f0090af57a09551c0,0x971f009cb191af09690920921a69093b,0x63af7b793b2afcb99d0f1390a1f69090,0xf0797931f6ed9999795979d1de0ffb89,0x3977019b1f119617094af779891f7981,0x1f019a0021aa5d02a07d1f7119c1f070,0xa194afab0902f9a101f1f9a15af299ae,0xa196af199a9ab1fab09199a82adbd099,0xe1f8832f9a097af1922f1912f2a099a9,0xb495af397039053b63468d76af70789b,0x4b49173813939baf59aaf69af52f0394,0xf2ac1fe921f43caf834437fed11b7eed,0x1b7ab1eaf0750888862f0eed62c91bf1,0x5d49291919a2f711962f07aaf71922f1,0xe050c2f19b2f1972f0db5919cb7b21ab,0xb1b0734d2f1b2f182f01baf15a11a951,0x788faf11b7daf07af11b7171271c7874,0xb02f5b7931f896d5d398ebfed397bd1f,0xb534f8d62bf095550b80b0b92f099594,0x887bf039394b4985bf094bf0ded3bf5c,0xa8b4bf39e0d39710b55e2f7ab0971888,0x985bf0903dd03d21acbf3903f59db66,0x6d6643f0933f090923f091bf2f1e099b,0x193919db609dbf093973929392929390,0x38888873f1913f763f6a0b9d16d6553f,0x688b3f6573f623f6e2f41f7bf620b664,0x9565ebf39093955609d75504b495534,0xfab098bf50955cd26d2b555cb55390cf,0x93dd36d21adb5949298e3f095b3f583,0x596a0565904f0909c3f593f59ab099bf,0xdd3aa982cf6a087b7b33f6aabf013d39,0x91b739739393b0b88d3f55b03f1695a4,0xf59f3fdb6543f51fbbf39593919d6393,0xd20d10f2f0920db1f17b21a160d7624,0x35cf63464377004cf144f20d1134f292,0x77888854f7eede92c934f6e2fc1f7ed4,0x29191b794f11954f77174b17ab177871,0x98a4f1964f7196959197b21af0de1d49,0x10ba4f174f715a03f18ed1a970d01e11,0x3b995944fd1f5989666d657cf3953987,0x4b180d87104b4977340b80b0b84f7fed,0xb33db5900334949d4f11b76cf71cbf77,0x49cf59003349498cf8b002e3491b0495,0x40bcf07497acf73907b0494b49701b03,0x4cb4859590498ccf07b04b491b075593,0xb0b87f4fe92c9e4f6b22ccfc9acfc9e9,0x395905f11919e4f3b119dcf4b18cf190,0x7959598f4f299959bcf59799cf59896,0x815f29caca0018ecf0913fcae1f20b0,0x934f23f2221bf1fe91e21df1e2835fca,0x9007b21a875f2265fe9845f6b1e215fe,0x9145f0910e0922f1ab0911090919b090,0x97a01deb1091097a09092df109195f0,0x7a09a5f155f9b9b09097a7a25f10aebd,0x33f18a8a4afbd698a190d001b5e08b5f,0x921a8d5fab69a5f165f3b7b0698a8a1,0x5f7944f43f9932fb90cd23d29993df01,0xe997df7985dfb94df990b3b75f99993,0xf4b291e994b02f3b999911db96bb9f1d,0x77014b4939774913469999e5f792b885,0x82d1c5cb3429d6ca9df174978df7290b,0xadf02929ab6b69ca29ca4b49ca49dbf7,0x939296939293929396b69db688cdf498,0xdf0b68df0b624329edf696b6939f5f66,0x1933d7a0b190b87616f2c906f296222a,0x91b0496826f191906f29f5f7a197abdf,0xf15a8a3a5b695a05afdf698acdf043d6,0xbdb293929390946f7b5a816f29ab6953,0x246f593936f62999ddf399df3921d666,0x300221e1c13300333223300013933002,0x1c739004b1b0739007cb340762e1c393,0x693978b000639760005b64e1c701b73e,0x8e1c397e1c7006e1c195e1c67391e0,0x1c63e1c664643be1c3905956f609e1c0,0x6b1ee1c18766b6866f066b6e9262c95e,0x96f111b66f056f1f5f17a1094b11e1c1,0x696e1ccbab096926921a696949694929,0xc7b792e1cdb62e39595969690b76f059,0xc079395996f603b993959398e1c394e1,0x4976dd9d5345f1c63f2bf80b1f1c81f1,0xf1c09556f1c094cf58af50950552f04b,0xb9e1c6a099f1cecf63f82f1c86df4d87,0x95abfcd53d35d6a0967d002c588888f,0x2c588102c6a09edffcf096a01f53bf5,0x2c346436ca2b5f1c88602c6a502c094,0x6e92c915feed7b2b6f1c73f438902c62,0x6db7d58212c7112c7583f8788888a6f0,0x2d492988887ba6f056f1091925fd9f99,0x3b6bb6f059cb197bcf1c0993f21a31d2,0xa17b4b7f1ca3f3aa93900390c12c6088,0x79390f12c39702c03982b2b6bc6f0695,0x6bd6f0995935ffed8b4b8f1c89673d60,0x2c4b49322c7222c534ff1c03981b1b2b,0x6bf02c0be1c790dffbf39d3ad0793942,0xbd9ab10919d96b87d97b7534430b1b2b,0x9a90c93443867fdb46bd92bd92bd9f92,0xa93aa9a93a695a13a722c3aa903a83aa,0x89668965968966db687f4a67f43aa93a,0x5cf644cafe9290f87fb977f47b896896,0x7fe9b22c28922c448902c626441df2e9,0x922c2bd9f22c6e22ce92cb43d22c6449,0x32c2bd988a7f545febb3f62f61f0a9cd,0xf0ae4f2bd9a22c2bd92bd9888432c0a3,0x28888d7f0a7a9b4832ca6f66f0a06f55,0xb6f76febc3f72f71f22b22c3e2e32c3e,0x2cc9e9e9342c433e98884b7ba7f6b242,0xfe965f9b4ae982fe997fe9a93a6b6244,0x2c4a8742ce9642ca9d3d3a4b3be7f0c6,0xb4a16febd3f4aacda93aa93aa93ae994,0xe6e920b6c42c4388b38f4a8bb7f0a949,0x2c6d42c667b3b08f39d6f6b9675f84f2,0x92f81fb99edd22c6896896896f42c6e4,0x553814b1b58fb99bc7f864685fb9f4f,0xb7497734052c01095e22c5394b3b0915,0x5eaf5347dd3bd53911b7671751110290,0x49858152c095f22c50012c4b49ab091e,0xf5ab09ab0983dab0909ab097b21a0e5b,0xe3f1aed164d152c16917b2e1018a8fa7,0x652c393bebf3f98f3975870ba8fb7f51,0x2f91fbabedb6dbb02d052c3b99598968,0xc76b58852c77177a1b778b8fc7f595fa,0xc52c51519d96b5b52c1199b471119a52,0x910970b50970970978d52c095eb3095,0x2c777a1b77062c3b77f52c119332c497,0x1515362c119432c072df14b171877816,0x77a1b773b7462c5109532c5515ab0951,0x2c5509a52c662c119632c7711562c871,0xc09732c551112c519ab095f98dd93d56,0x19832c0978787517587504b5b3458762,0x9ab0919ab09a62cab09ab091919962c1,0x29197a19e6f86f0a1cda3d0a05d09ab0,0x2c09072c4b11f62cab187888d8fd7f9b,0xbd8fe7f0f6f1a5f1f2d1b3d1a2d1e117,0x2c1f2d1d52c11772c18572c18372c115,0x2df7f67f017a1f2d26fbb0ddf2dd4d76,0xdc3d0b662ca72c10919d96b878abe8ff,0x881b9bf8f08f3907f96fba36fb5fbb1d,0xdc7dbae4d8362cba81bb52c8082cba88,0xa18f77f99962c7a282cc5fba05f59db2,0x9491969259494969d269212d5b2b09fb,0x949f69a62c19e32c24949812ccbdb594,0x482c59494]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := decSt W_tab 375 [0x1b03bed5d058,0x127a8b943e,0x1b03bed5d057,0x945228cfb,0x127121d950,0x1b03b8950420,0x1271261e1c,0x1b03b8950406,0x27927362485b20,0xd8b1cb0af5c,0x1b08598a513a,0x12744ad375,0x1b08598a5183,0x1b08598a5140,0x127a8b9185,0x1b08598a5169,0x1b08598a510a,0xddfd70dae,0x279273624859e2,0x1b03b89503e0,0x1b03b987823d,0x27927362485a20,0x1cab4e4b630f,0xd8b1cb0ae19,0xd8b1e3505e9,0xd8b1cb0ae1e,0xd8c7fe81b9f,0xd8b1cb0adfa,0xd8b1cb0ae5c,0x27a076ad66f3d,0x1b03b89503a7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelNA s19_T 7 s19_d_7_1 := levelStepA_fast (nl := 651) (nx := s19_x_6) (decHints s19_P 654 [0x6949f1e6959ab092582c1a6949292969,0x9ab6959fd8f28f017f69b2f69d6d8b4a,0xab69ab69ab6969a82c69982c698782c6,0x8fa8f38fcb0db2969eb04f4a2cd4aa0d,0xf59b959e6d1e59cbab0921a4929869fe,0xe82c59d82c595969ff8f48f3927f59b4,0x4adb974d482c59995999599959f82c59,0x9f09fb8f58fb99959cb59c2fa1ff6db9,0x44c12c001a600016001aa0f4433e44b5,0x150015054b5b34092c600582c1af62c1,0xc937d49494b3e49192c0095342c50,0x5900072c19442c8b4b1b00db5900c959,0x59172c63939003900394b497534292c,0x91b37f79d5f07d793959689f00392c39,0x99292c597979192c89092c679592c793,0xf19f68f0e5f799b79d2f79e3d79c2d3b,0xa9bfd5b69a91a91e0692c5b69a91a959,0xb0f5e0892c5b69a91a9eb782c372ca94,0x98fb882c69472c14097f5b69fdf11cf1,0x69a9b92c982c1642c0111e0114f15a1a,0x72c742c4969695a11b695a000695a11b,0xcfbb2dd147d4e0695a11b695ac92c695,0x3aa98d92c672c1842c722c1b049f6912,0x2ca82c772c942c089f3cf1e0695a114f,0x3cd790b2b992c695a10a2c3aa9047ff9,0xa2c791a2c69f29f78f39fa46fbb24fcb,0x84d790bc92c79b92c791b792cfa88882,0xa39f8b88f87f997907a2cfacedfa4b6b,0x9dd6bd8759a2c04b5b3439398a2c79ff,0x1347cf0a2c095c42c5f12c0909550bf5,0xa2c99aa2c3911b776187704b49497771,0x9a72c600e394b493df39753489d3939b,0x64df65d639da2c699866ca2c639089f5,0x398fa2c399b59ea2c6392a2cebd72c64,0x59e72cdb63b9392b2c7939391b2c5939,0x9d6884b2c39ea2c3b2c3b99598963a2c,0xb2c394a2ce82c7bd42c598f5df1bf599,0x52c676df7b79397b2c59393af8bddb64,0x2cab2c599b2c598b2c9b5965a2c59397,0x59f72ce42c6b5999599bd6bb2c59395b,0x9bb2c99997959db2c79cb2c894b66a2c,0xccd79396b2c79db082cf42c00e4b6793,0x439592c59182c63939597df39eb2cdb6,0x2c3959cb998a2cdb639a9d3904b49753,0x7a2c59282c6ba]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelNA s19_T 7 s19_d_7 := (LevelNA_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 271 = s19_d_7.length := by decide +kernel
def s19_d_8 : List (List Nat) := decSt W_tab 375 [0x1b03b89503cd,0x1b03b920830d,0x1b03b89503f4,0x1b03b89503ea,0x1b51fb68d2e4,0x12a68ef4f5,0x1b03b89503c5,0x6bfc57eee689,0x1b03b8950c6a,0x1b03b89552ba,0x1b893bdefe70,0x1b03b8953109,0xa1f14b556d41,0x1b03b8b5393b,0x12affcf4d4,0x1b03b8e8b8d3,0x1b03f76dffe6,0x72baf65bb760,0x1b03b89503ac,0x127121d925,0x1b03b89503ae,0x127121d34b,0x1271261de9,0x1b03b89503a8,0x12744ac78e,0x1b03b89503a7,0x93ee1c04b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelNA s19_T 8 s19_d_8 := levelStepA_fast (nl := 271) (nx := s19_x_7) (decHints s19_P 1184 [0x5254400d1e441d4430d444da4442b444,0x840d281d51e424d62614d28861d58f3d,0xbb35b3750d71223433433441d4444d68,0x8b1d12233a1d73410d12e23391d33303,0x960d292b442440e2b442444244424448,0x90d6880d292970d3b1e4e1d63e291961,0x600202d4403e464d444292b1e4f1d444,0xd437d60074d2a0d11e412d00260001,0xd3357d3bcd384d0223347d4044332433,0x228b4d3433e9d3d9d022bb35b3280894,0x7d3297d80887d388e4d02880ad33f9d0,0x5ad444884ad3c7d005d2822d38f4d02a,0xd25932d4447d44330c1e415d4442b444,0x2d2872d1e4f7d3923962d25952d39842,0x3828d6835d2232d44334343418d39888,0x8d228b2d343303a2d6bb35b32e2332fd,0xd4d202d0e6b2558d5b34945b3348d683,0xd0b519e2d50e29d2d0e49875d1e0b259,0x9868d2929a5d549496ad295d593e29d0,0xb09b42d0000960d1f3d5d5d03040c5d5,0x18ad507ad009e2d578d000297b001,0x751d8aad00b8d09a8d50089ad000988d,0xe5d07ad07199be7d374badbb84d09a1b,0xd788f5d09a80b749198dad9a9a0cad7,0x9650d536458836d726d009d1916d788e,0xad5095819d059b0949528d639bb94d60,0x33d6811d390923d3901d1b5988f0d7b8,0xd120d1b7861d63d398876d0921d543d5,0xd1988fbcad717d0dcb37496dabfbbbc9,0x7873de0d701a6d10b7491920d1931d20,0x9d5b34940b271d83d7881bd10bd19fad,0xe49db59002929b6d0e0b25900029294,0x3d5900294b4949a3d1993d8002e294bd,0xab01d0e298dad0262d292997d80214db,0x940b268e6d2929d6d088c3d20e29c6d0,0x391988d2929d3d0e0b239a7d260ebb34,0x96bd195bd28e3d393e2907d0e491923d,0x8bd030405b61699d39889d294b494,0x7b07b01b013900ccd09bd000159639,0xd391e0dcd69bbd1a9d6abd0069e3d390,0xd34fd499fabebdb8b12d0ca4b6b24d3f,0x8bc6dca0e0d88885fd8b811df5d0ca95,0x880cd0fbdca888bbabd0029ca49ecdca,0x4443444344432e43444342b434443488,0x5cd683cd2288bcbd62e273d6db9ad223,0x8bc3d28b9bebdb98d26ad434dd434343,0x785497354788886dd28afd2b4bba9d2,0xdbdbb4d10919a1d781d5b9f5cfd7bfd5,0x59d0919fad721d516d7a8d57a7a5d5ab,0x8c9f7a888889dd18cd194b6bdbd10919,0xbd7a7b69d7aa3dabdbdbaba0d7a70d88,0x929d9f3e298888ddd7a4b2dd2920fcbb,0x929cbdcd8bfbdbb8d2db05d274d240d2,0xf1b1e0f9f030e9f4008884bab6b6dd22,0xdbc7d0f9d0006980d117d0070f07b060,0xcd000697bd6d08a0001fb26d0001ab9b,0x90f087ed06ed08886b0ed69edd15b5b0,0x7b08a7bd7b53d8aab9b25d8a5b4b34d0,0x9bed3989ed339468db50f8abb5b5b4cd,0x8d39fb0ad686c1d6b0f390a0f29396b5,0xd39e6d995987b63d39fbaad995948d61,0xb6b4b1ed59bb5b6cd68db3fdcb995999,0x99c5dfbbb37d994b5b44d801f9988885,0x2ed99bb5b6b5cd2911ff6d99b3dfbc8d,0x6b4b]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_x_8 := toC16 s19_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_8 : 27 = s19_d_8.length := by decide +kernel
def s19_d_9 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9 : LevelNA s19_T 9 s19_d_9 := levelStepA_fast (nl := 27) (nx := s19_x_8) (decHints s19_P 32 [0xd29834d29888814d298888800d2988da,0x8888d1d298888850]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 10 := lowSearchA s19_B s19_l_9 (by decide +kernel)

def s20_T : Nat := 215891298597404670
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (3689348814741910323,7,[0,2,3,4]) := mkSliceA (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceDA := [(3689348814741910323,7,[0,2,3,4])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[1,2,4,8,11,13,19,21,25],[0,24,27,29])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,16,256,2048,8192,524288,2097152,33554432]
def s20_QM : List Nat := [1,16777216,134217728,536870912]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 15 9 4 16 4581298449 68719476735 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelNA s20_T 7 s20_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x12fe0]) s20_cfg (LevelNA_nil s20_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 8 := lowSearchA s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 12047344613379327
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SlicePropA s21_R s21_T (17361641481138401520,7,[0,1,3,4]) := mkSliceA (w := 4) s21_B s13_B s13_L (by decide +kernel)
def s21_Z : List SliceDA := [(17361641481138401520,7,[0,1,3,4])]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[],[0,7,10,19,21],[8,16,18,20,23,26,27,29])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [1,128,1024,524288,2097152]
def s21_QM : List Nat := [256,65536,262144,1048576,8388608,67108864,134217728,536870912]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 1 255 5 8 256 4311810305 1099511627775 s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelNA s21_T 7 s21_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x12fe0]) s21_cfg (LevelNA_nil s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 8 := lowSearchA s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 12948046500200494
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOKA s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceDA := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SlicePropA s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : TabsA := (s22_C.map (mkCutA s22_Z),[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsPA s22_R s22_T s22_t := mkTabsPA (cutsGoodA s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32]
def s22_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfgA s22_R s22_T s22_E s22_t 0 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 := mkDagCfgA s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelNA s22_T 4 s22_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelNA_nil s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowNA s22_R s22_T 5 := lowSearchA s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12609708415564820222
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOKA s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceDA := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SlicePropA s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : TabsA := (s23_C.map (mkCutA s23_Z),[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsPA s23_R s23_T s23_t := mkTabsPA (cutsGoodA s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,256,4096,16384]
def s23_C16 := toC16 s23_t.cuts
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfgA s23_R s23_T s23_E s23_t 0 15 12 4 16 18764998447377 281474976710655 s23_PM s23_QM s23_C16 := mkDagCfgA s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelNA s23_T 4 s23_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelNA_nil s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowNA s23_R s23_T 5 := lowSearchA s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 53762540903006399
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOKA s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SlicePropA s24_R s24_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SlicePropA s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : TabsA := (s24_C.map (mkCutA s24_Z),[],[0,1,2,3,4,5,7],[6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsPA s24_R s24_T s24_t := mkTabsPA (cutsGoodA s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [1,2,4,8,16,32,128]
def s24_QM : List Nat := [64,256,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfgA s24_R s24_T s24_E s24_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 := mkDagCfgA s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelNA s24_T 4 s24_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelNA_nil s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowNA s24_R s24_T 5 := lowSearchA s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 192405944971006
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOKA s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SlicePropA s25_R s25_T (6148914691236517205,5,[1,2,3,4]) := mkSliceA (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SlicePropA s25_R s25_T (281470681808895,5,[0,1,2,3]) := mkSliceA (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SlicePropA s25_R s25_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SlicePropA s25_R s25_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SlicePropA s25_R s25_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SlicePropA s25_R s25_T (3689348814741910323,5,[0,2,3,4]) := mkSliceA (w := 0) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceDA := [(6148914691236517205,5,[1,2,3,4]),(281470681808895,5,[0,1,2,3]),(14757395258967641292,5,[0,2,3,4]),(3472328296227680304,4,[0,3,4]),(18374966859414961920,5,[0,1,2,4]),(3689348814741910323,5,[0,2,3,4])]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SlicePropA s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s25_t : TabsA := (s25_C.map (mkCutA s25_Z),[],[1,2,4,6,10,13,15],[0,8,12,14,17,18,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsPA s25_R s25_T s25_t := mkTabsPA (cutsGoodA s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,64,1024,8192,32768]
def s25_QM : List Nat := [1,256,4096,16384,131072,262144,536870912]
def s25_C16 := toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfgA s25_R s25_T s25_E s25_t 6 127 7 7 128 4432676798593 562949953421311 s25_PM s25_QM s25_C16 := mkDagCfgA s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,5]]
def s25_d_6 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelNA s25_T 6 s25_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s25_P 14 [0x18350418288000]) s25_cfg (LevelNA_nil s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowNA s25_R s25_T 7 := lowSearchA s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 202608996267315151
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,0,4),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOKA s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SlicePropA s26_R s26_T (18374966859414961920,7,[0,1,2,4]) := mkSliceA (w := 8) s26_B s13_B s13_L (by decide +kernel)
def s26_Z : List SliceDA := [(18374966859414961920,7,[0,1,2,4])]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SlicePropA s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : TabsA := (s26_C.map (mkCutA s26_Z),[],[0,6,8,11,14,16,19,22,25],[4,24,27,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsPA s26_R s26_T s26_t := mkTabsPA (cutsGoodA s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [1,64,256,2048,16384,65536,524288,4194304,33554432]
def s26_QM : List Nat := [16,16777216,134217728,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfgA s26_R s26_T s26_E s26_t 1 31 9 5 32 1134979744801 35184372088831 s26_PM s26_QM s26_C16 := mkDagCfgA s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelNA s26_T 7 s26_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x14fe0]) s26_cfg (LevelNA_nil s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowNA s26_R s26_T 8 := lowSearchA s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 12297923193148735484
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOKA s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SlicePropA s27_R s27_T (3689348814741910323,5,[0,2,3,4]) := mkSliceA (w := 0) s27_B s10_B s10_L (by decide +kernel)
def s27_Z : List SliceDA := [(3689348814741910323,5,[0,2,3,4])]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SlicePropA s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : TabsA := (s27_C.map (mkCutA s27_Z),[],[2,4,8,17,19],[0,1,16,18])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsPA s27_R s27_T s27_t := mkTabsPA (cutsGoodA s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,16,256,131072,524288]
def s27_QM : List Nat := [1,2,65536,262144]
def s27_C16 := toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfgA s27_R s27_T s27_E s27_t 1 15 5 4 16 69905 1048575 s27_PM s27_QM s27_C16 := mkDagCfgA s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelNA s27_T 5 s27_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s27_P 3 [0]) s27_cfg (LevelNA_nil s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowNA s27_R s27_T 6 := lowSearchA s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 48606849274785708
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOKA s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SlicePropA s28_R s28_T (3689348814741910323,7,[0,2,3,4]) := mkSliceA (w := 0) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceDA := [(3689348814741910323,7,[0,2,3,4])]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SlicePropA s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : TabsA := (s28_C.map (mkCutA s28_Z),[],[2,7,8,13,15,19,21,23],[0,6,12,17,20,24,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsPA s28_R s28_T s28_t := mkTabsPA (cutsGoodA s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,128,256,8192,32768,524288,2097152,8388608]
def s28_QM : List Nat := [1,64,4096,131072,1048576,16777216,2147483648]
def s28_C16 := toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfgA s28_R s28_T s28_E s28_t 1 127 8 7 128 567382630219905 72057594037927935 s28_PM s28_QM s28_C16 := mkDagCfgA s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_7 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelNA s28_T 7 s28_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x10fe0]) s28_cfg (LevelNA_nil s28_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowNA s28_R s28_T 8 := lowSearchA s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 1998221350107028411
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOKA s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SlicePropA s29_R s29_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s29_B s12_B s12_L (by decide +kernel)
def s29_Z : List SliceDA := [(17361641481138401520,5,[0,1,3])]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SlicePropA s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : TabsA := (s29_C.map (mkCutA s29_Z),[],[0,1,3,4,5,7,8,9,11,12],[2,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsPA s29_R s29_T s29_t := mkTabsPA (cutsGoodA s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [1,2,8,16,32,128,256,512,2048,4096]
def s29_QM : List Nat := [4,64,1024,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfgA s29_R s29_T s29_E s29_t 1 63 10 6 64 18300341342965825 1152921504606846975 s29_PM s29_QM s29_C16 := mkDagCfgA s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := decSt W_tab 375 [0x64fca95]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelNA s29_T 5 s29_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s29_P 2 [0x7e0]) s29_cfg (LevelNA_nil s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowNA s29_R s29_T 6 := lowSearchA s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 553854445472952239
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,0,4),(3,19,27),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOKA s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SlicePropA s30_R s30_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceDA := [(14757395258967641292,6,[0,2,3,4])]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SlicePropA s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : TabsA := (s30_C.map (mkCutA s30_Z),[],[0,5,11,13,19,21,25,26],[4,27,29,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsPA s30_R s30_T s30_t := mkTabsPA (cutsGoodA s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [1,32,2048,8192,524288,2097152,33554432,67108864]
def s30_QM : List Nat := [16,134217728,536870912,1073741824]
def s30_C16 := toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfgA s30_R s30_T s30_E s30_t 1 15 8 4 16 286331153 4294967295 s30_PM s30_QM s30_C16 := mkDagCfgA s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := decSt W_tab 375 [0x127121d919]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelNA s30_T 6 s30_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s30_P 2 [0xbe0]) s30_cfg (LevelNA_nil s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowNA s30_R s30_T 7 := lowSearchA s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 4539769158639827514
def s31_R : List Nat := [0,1,2,3,4,5]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,16,24),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOKA s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SlicePropA s31_R s31_T (6148914691236517205,9,[3,5,2,1,4]) := mkSliceA (w := 0) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SlicePropA s31_R s31_T (9838263505978427528,7,[5,3,4,2]) := mkSliceA (w := 3) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SlicePropA s31_R s31_T (9838263503687778304,5,[3,4,2]) := mkSliceA (w := 35) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SlicePropA s31_R s31_T (11574427654092267680,7,[5,3,4,1]) := mkSliceA (w := 5) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SlicePropA s31_R s31_T (11574427651397386240,5,[3,4,1]) := mkSliceA (w := 37) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SlicePropA s31_R s31_T (281470681808895,8,[5,0,3,2,1]) := mkSliceA (w := 0) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SlicePropA s31_R s31_T (280375465148160,7,[5,0,2,1]) := mkSliceA (w := 8) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SlicePropA s31_R s31_T (6124988953138320640,7,[5,4,2,1]) := mkSliceA (w := 8) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SlicePropA s31_R s31_T (1431655765,7,[3,4,2,1]) := mkSliceA (w := 0) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SlicePropA s31_R s31_T (14757395258967641292,10,[5,3,0,4,2]) := mkSliceA (w := 2) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SlicePropA s31_R s31_T (18374966859414961920,8,[5,0,4,2,1]) := mkSliceA (w := 8) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SlicePropA s31_R s31_T (17361641481138401520,8,[5,3,0,4,1]) := mkSliceA (w := 4) s31_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SlicePropA s31_R s31_T (71777214294589695,7,[5,0,2,1,4]) := mkSliceA (w := 0) s31_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SlicePropA s31_R s31_T (12297829382473034410,8,[5,3,4,1,2]) := mkSliceA (w := 1) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SlicePropA s31_R s31_T (3689348814741910323,6,[3,0,2,5,4]) := mkSliceA (w := 0) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SlicePropA s31_R s31_T (4294967295,8,[3,0,4,2,1]) := mkSliceA (w := 0) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_16 : SlicePropA s31_R s31_T (18446744069414584320,7,[3,0,4,1,2]) := mkSliceA (w := 32) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceDA := [(6148914691236517205,9,[3,5,2,1,4]),(9838263505978427528,7,[5,3,4,2]),(9838263503687778304,5,[3,4,2]),(11574427654092267680,7,[5,3,4,1]),(11574427651397386240,5,[3,4,1]),(281470681808895,8,[5,0,3,2,1]),(280375465148160,7,[5,0,2,1]),(6124988953138320640,7,[5,4,2,1]),(1431655765,7,[3,4,2,1]),(14757395258967641292,10,[5,3,0,4,2]),(18374966859414961920,8,[5,0,4,2,1]),(17361641481138401520,8,[5,3,0,4,1]),(71777214294589695,7,[5,0,2,1,4]),(12297829382473034410,8,[5,3,4,1,2]),(3689348814741910323,6,[3,0,2,5,4]),(4294967295,8,[3,0,4,2,1]),(18446744069414584320,7,[3,0,4,1,2])]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SlicePropA s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_16
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,3,2),(2,5,0),(0,6,0),(0,6,2),(1,8,1)]),(1,[]),(2,[]),(0,[(0,3,2),(2,5,0),(0,6,0),(0,6,2)]),(3,[(2,3,0)]),(2,[(2,2,0)]),(3,[(2,3,0),(2,2,0)]),(2,[(2,1,0)]),(2,[(2,0,0)]),(4,[(2,0,0)]),(5,[(0,2,1),(2,5,0),(0,6,0)]),(6,[]),(7,[(1,1,0)]),(6,[(2,1,0)]),(7,[(2,0,0)]),(8,[(2,0,0),(0,4,1)]),(3,[(2,1,0),(0,4,2),(0,4,0)]),(9,[(1,2,3),(0,1,5),(2,6,0),(0,7,3),(0,7,0)]),(10,[(1,1,2),(2,0,0),(1,6,5)]),(8,[(0,3,2)]),(3,[(0,3,2),(1,4,1)]),(3,[(1,3,2),(0,1,4)]),(8,[(0,3,2),(1,4,1)]),(6,[(0,3,2),(1,2,0)]),(9,[(2,4,0),(2,1,0)]),(9,[(2,4,0),(2,3,0)]),(3,[(1,1,2)]),(4,[(1,0,1)]),(3,[(2,3,0),(2,1,0)]),(8,[(0,3,2),(2,4,0)]),(3,[(2,1,0),(2,2,0)]),(8,[(0,3,2),(2,0,0)]),(8,[(0,3,2),(2,1,0)]),(3,[(0,3,1),(1,4,2)]),(0,[(0,3,2)]),(11,[]),(0,[(0,3,2),(1,5,4),(0,0,6)]),(7,[(0,3,2)]),(9,[(0,1,4),(2,4,0),(0,6,2)]),(0,[(0,3,2),(2,5,0)]),(0,[(0,3,2),(2,4,0)]),(9,[(0,3,4),(2,4,0),(0,6,2)]),(7,[(0,3,2),(2,4,0)]),(7,[(0,3,2),(2,0,0)]),(11,[(2,1,0)]),(11,[(2,3,0)]),(9,[(1,3,4),(2,5,0),(0,6,2)]),(0,[(0,3,2),(0,0,4),(1,5,6)]),(0,[(0,3,2),(0,0,4),(2,5,0)]),(8,[(0,3,2),(0,0,1)]),(9,[(1,0,3),(2,4,0),(0,6,2)]),(0,[(0,3,2),(1,4,1),(2,5,0)]),(7,[(0,3,2),(1,1,0)]),(6,[(1,1,2),(0,3,2)]),(5,[(1,1,3),(0,4,3)]),(0,[(0,3,2),(1,4,1),(2,4,0)]),(0,[(0,3,2),(2,5,0),(0,6,0)]),(9,[(2,1,0),(2,4,0),(0,6,2)]),(9,[(2,3,0),(2,4,0),(0,6,2)]),(0,[(0,3,2),(2,5,0),(2,4,0)]),(9,[(2,0,0),(2,4,0),(0,6,2)]),(9,[(1,2,4),(2,3,0)]),(0,[(0,3,2),(2,0,0),(2,4,0)]),(11,[(2,1,0),(2,3,0)]),(0,[(0,3,2),(2,4,0),(0,6,2)]),(3,[(2,2,0)]),(11,[(2,3,0),(0,5,0)]),(6,[(0,3,2)]),(6,[(1,1,2),(0,3,4)]),(5,[(1,1,3),(0,4,5)]),(4,[(2,1,0)]),(1,[(2,1,0),(2,2,0)]),(1,[(2,2,0),(0,4,0)]),(3,[(1,1,2),(2,4,0)]),(8,[(0,2,0),(1,4,1)]),(8,[]),(8,[(2,1,0)]),(6,[(1,1,0)]),(12,[]),(12,[(2,4,0)]),(12,[(1,4,0)]),(8,[(0,0,1),(2,4,0)]),(12,[(2,0,0)]),(8,[(0,0,1),(2,1,0)]),(6,[(2,0,0)]),(9,[(1,2,3),(2,1,0),(0,6,4)]),(0,[(0,3,2),(0,0,4)]),(4,[]),(3,[]),(3,[(0,3,0),(1,4,2)]),(3,[(0,3,0),(1,1,2)]),(3,[(0,3,0),(2,3,0)]),(3,[(0,3,0),(2,1,0)]),(3,[(0,3,0),(2,2,0)]),(9,[(1,2,3),(1,1,3)]),(9,[(1,2,3),(1,1,3),(2,4,0)]),(13,[(0,3,4),(1,1,2),(2,5,0)]),(3,[(1,1,2),(2,3,0)]),(6,[(0,3,2),(2,4,0)]),(4,[(2,2,0)]),(1,[(0,2,3)]),(9,[(2,4,0),(1,2,3),(0,3,4)]),(9,[(1,2,3),(2,4,0),(2,1,0)]),(9,[(1,2,3),(2,4,0)]),(9,[(1,2,3),(2,4,0),(2,3,0)]),(9,[(1,2,3),(2,3,0)]),(6,[(0,3,2),(2,0,0)]),(5,[]),(7,[]),(6,[(2,2,0)]),(0,[]),(9,[(1,2,3),(0,4,1),(1,6,3),(2,7,0)]),(5,[(2,0,0)]),(9,[(1,2,3),(0,4,1),(1,6,3),(2,0,0)]),(12,[(1,1,4)]),(9,[(1,2,3),(1,1,3),(0,1,5),(1,7,0)]),(3,[(1,1,2),(2,1,0)]),(9,[(1,2,3),(1,1,3),(0,1,5),(2,7,0)]),(8,[(0,0,1)]),(9,[(1,2,3),(1,1,3),(0,1,5),(2,0,0)]),(8,[(2,2,0)]),(9,[(1,2,3),(1,1,3),(2,4,0),(2,0,0)]),(6,[(2,2,0),(2,0,0)]),(9,[(1,2,3),(1,1,3),(2,5,0),(2,0,0)]),(6,[(2,1,0),(2,0,0)]),(9,[(1,2,3),(0,1,5),(1,6,3),(1,6,0)]),(9,[(1,2,3),(0,1,5),(0,1,0),(1,7,3)]),(0,[(0,0,4),(1,4,1)]),(9,[(1,2,3),(0,1,5),(1,6,3),(1,3,0)]),(9,[(1,2,3),(0,1,5),(1,6,3),(1,7,0)]),(9,[(1,2,3),(0,1,5),(1,6,3),(2,6,0)]),(9,[(1,2,3),(0,1,5),(1,6,3),(2,7,0)]),(9,[(1,2,3),(0,1,5),(1,6,3),(2,0,0)]),(6,[(0,1,0)]),(3,[(2,1,0),(0,4,0)]),(9,[(1,2,3),(0,1,5),(2,6,0),(0,7,0)]),(9,[(1,2,3),(0,1,5),(2,6,0),(0,7,3)]),(3,[(2,1,0),(0,4,2)]),(3,[(2,1,0)]),(13,[(2,1,0)]),(9,[(1,2,3),(0,1,0),(1,6,3),(0,1,7)]),(0,[(2,2,0)]),(9,[(1,2,3),(0,1,0),(1,6,3),(2,4,0)]),(0,[(2,4,0)]),(9,[(1,2,3),(0,1,0),(1,6,3),(2,5,0)]),(9,[(1,2,3),(0,1,0),(1,6,3),(2,7,0)]),(0,[(1,4,1),(0,0,5)]),(9,[(1,2,3),(1,3,0),(0,1,6),(1,7,3)]),(9,[(1,2,3),(2,4,0),(2,1,0),(2,0,0)]),(5,[(2,3,0),(2,0,0)]),(9,[(1,2,3),(2,4,0),(2,3,0),(2,0,0)]),(9,[(1,2,3),(2,4,0),(2,0,0),(1,7,3)]),(5,[(2,3,0)]),(5,[(2,1,0),(2,0,0)]),(9,[(2,4,0),(1,3,4),(0,6,1)]),(9,[(2,4,0),(1,5,1),(1,6,3)]),(9,[(1,1,3),(2,5,0),(0,6,4)]),(9,[(1,4,3),(0,1,5),(2,0,0)]),(9,[(1,1,4),(2,4,0),(1,6,1)]),(2,[(0,2,0)]),(9,[(0,1,3),(2,4,0),(1,6,1)]),(9,[(1,0,3),(2,1,0),(0,6,4)]),(9,[(1,0,3),(2,4,0),(1,6,1)]),(9,[(2,2,0),(2,1,0),(0,6,4)]),(9,[(2,3,0),(2,1,0),(0,6,4)]),(9,[(2,0,0),(2,1,0),(0,6,4)]),(9,[(2,1,0),(2,4,0),(1,6,1)]),(9,[(2,3,0),(2,4,0),(1,6,1)]),(9,[(2,4,0),(1,5,1),(2,0,0)]),(3,[(0,3,1)]),(3,[(1,3,1)]),(5,[(0,4,3),(1,3,0)]),(11,[(0,4,3),(1,5,1)]),(14,[(1,2,3)]),(10,[(0,4,3),(1,3,0)]),(14,[]),(9,[(0,4,3),(1,5,1)]),(9,[(0,4,3),(1,5,1),(2,4,0)]),(5,[(0,4,3),(2,3,0)]),(10,[(0,4,3),(2,3,0)]),(9,[(1,3,0),(2,4,0)]),(9,[(1,3,4),(2,4,0),(1,6,3)]),(15,[(0,4,3),(2,3,0)]),(9,[(2,4,0),(1,5,3),(2,0,0)]),(3,[(0,3,2)]),(15,[(0,4,3),(1,3,2)]),(9,[(1,3,4),(2,5,0),(0,6,0)]),(9,[(2,4,0),(1,5,1)]),(9,[(1,4,3),(0,1,5)]),(9,[(1,4,3),(0,1,5),(2,6,0)]),(12,[(0,3,2)]),(11,[(0,4,0),(1,5,3)]),(9,[(2,4,0)]),(3,[(1,3,2)]),(9,[]),(9,[(2,1,0)]),(9,[(2,3,0)]),(9,[(1,4,3),(2,5,0),(1,6,1)]),(9,[(0,3,4),(1,3,4),(2,6,0)]),(9,[(1,4,3)]),(9,[(1,4,3),(2,0,0)]),(9,[(1,4,3),(2,0,0),(1,6,3)]),(11,[(0,4,0),(2,4,0)]),(11,[(0,4,0),(2,1,0)]),(11,[(0,4,0),(2,3,0)]),(9,[(1,0,3),(2,4,0),(0,6,3)]),(9,[(2,1,0),(2,4,0),(0,6,3)]),(9,[(2,3,0),(2,4,0),(0,6,3)]),(9,[(2,0,0),(2,4,0),(0,6,3)]),(9,[(1,0,3),(2,4,0),(0,6,0)]),(9,[(2,1,0),(2,4,0),(0,6,0)]),(9,[(2,3,0),(2,4,0),(0,6,0)]),(9,[(2,0,0),(2,4,0),(0,6,0)]),(9,[(2,4,0),(1,5,0)]),(3,[(0,1,2)]),(9,[(0,1,3),(2,4,0),(1,6,5)]),(6,[(0,3,2),(2,2,0)]),(8,[(0,3,2),(2,2,0)]),(9,[(0,1,0),(2,4,0),(1,6,5)]),(9,[(0,3,0),(2,4,0),(1,6,5)]),(9,[(1,0,3),(2,4,0),(0,5,6)]),(6,[(0,3,2),(2,1,0)]),(5,[(0,4,3),(2,1,0)]),(9,[(1,0,3),(0,3,4)]),(9,[(2,4,0),(1,0,3),(0,3,4)]),(9,[(1,3,0),(2,4,0),(2,1,0)]),(9,[(1,3,0),(2,4,0),(2,3,0)]),(9,[(1,3,0),(2,4,0),(1,6,3)]),(9,[(0,4,3),(2,2,0)]),(9,[(2,4,0),(2,2,0),(0,3,4)]),(9,[(2,2,0),(2,4,0),(2,1,0)]),(9,[(2,2,0),(2,4,0),(2,3,0)]),(9,[(2,4,0),(2,0,0)]),(9,[(2,2,0),(2,3,0)]),(3,[(2,2,0),(0,4,0)]),(9,[(2,1,0),(0,3,4)]),(9,[(2,3,0),(0,3,4)]),(9,[(0,4,3),(2,0,0)]),(9,[(2,1,0),(2,3,0)]),(9,[(2,3,0),(0,5,0)]),(9,[(2,3,0),(0,5,2)]),(9,[(0,4,1),(2,4,0),(2,0,0)]),(9,[(2,1,0),(2,4,0),(0,3,4)]),(9,[(2,3,0),(2,4,0),(0,3,4)]),(9,[(0,4,3),(2,4,0),(2,0,0)]),(9,[(0,4,0),(2,4,0),(2,1,0)]),(9,[(0,4,0),(2,4,0),(2,3,0)]),(9,[(2,1,0),(2,4,0),(0,5,4)]),(9,[(2,4,0),(2,1,0),(2,3,0)]),(9,[(2,4,0),(2,1,0),(2,0,0)]),(9,[(2,4,0),(2,3,0),(0,6,0)]),(9,[(2,4,0),(2,3,0),(0,6,2)]),(9,[(2,4,0),(1,5,3),(2,3,0)]),(9,[(2,4,0),(2,3,0),(2,0,0)]),(9,[(2,4,0),(2,0,0),(1,6,3)]),(9,[(2,4,0),(1,5,3),(2,1,0)]),(9,[(2,4,0),(1,5,0),(2,1,0)]),(9,[(2,4,0),(1,5,0),(2,3,0)]),(9,[(0,3,4),(2,5,0)]),(0,[(0,3,2),(2,2,0),(2,4,0)]),(9,[(2,3,0),(0,3,4),(2,6,0)]),(9,[(2,1,0),(2,0,0)]),(9,[(2,3,0),(2,0,0)]),(15,[(0,3,0),(1,5,2)]),(16,[]),(9,[(0,4,1),(1,5,3),(2,0,0),(1,7,3)]),(10,[]),(15,[(0,0,2)]),(13,[]),(15,[(2,0,0)]),(15,[(2,2,0)]),(6,[(2,3,0),(2,0,0)]),(15,[(1,3,2),(0,4,5)]),(9,[(1,4,3),(0,1,5),(1,3,0),(2,6,0)]),(9,[(1,4,3),(0,1,5),(2,6,0),(2,3,0)]),(9,[(1,4,3),(0,1,5),(2,6,0),(2,0,0)]),(9,[(1,4,3),(0,1,5),(2,3,0),(2,0,0)]),(15,[(1,2,3),(0,5,0)]),(9,[(1,4,3),(0,1,5),(2,0,0),(1,7,3)]),(6,[(0,2,0)]),(9,[(0,4,0),(1,5,3),(0,1,6),(2,3,0)]),(6,[(1,2,0),(0,3,4)]),(6,[(1,2,0)]),(0,[(0,0,4),(2,2,0)]),(15,[]),(7,[(2,2,0)]),(0,[(2,2,0),(2,4,0)]),(12,[(2,1,0)]),(0,[(1,4,1),(0,0,5),(2,6,0)]),(12,[(2,2,0)]),(9,[(1,3,0),(0,1,5),(2,4,0),(2,6,0)]),(9,[(1,3,0),(0,1,5),(2,4,0),(2,3,0)]),(9,[(1,3,0),(0,1,5),(2,6,0),(2,3,0)]),(7,[(1,1,0),(2,2,0)]),(9,[(1,3,0),(2,2,0),(2,4,0),(2,1,0)]),(6,[(2,1,0),(2,2,0)]),(9,[(1,3,0),(2,2,0),(2,4,0),(2,3,0)]),(8,[(2,0,0)]),(9,[(1,3,0),(2,4,0),(2,1,0),(2,5,0)]),(9,[(1,3,0),(2,4,0),(2,3,0),(2,5,0)]),(9,[(2,2,0),(2,4,0),(2,1,0),(2,3,0)]),(8,[(2,2,0),(2,0,0)]),(7,[(2,2,0),(2,0,0)]),(9,[(2,2,0),(2,4,0),(2,1,0),(2,0,0)]),(8,[(2,2,0),(2,1,0)]),(9,[(2,2,0),(2,4,0),(2,3,0),(0,7,0)]),(9,[(2,2,0),(2,4,0),(2,3,0),(2,0,0)]),(9,[(2,2,0),(2,1,0),(2,3,0),(2,0,0)]),(0,[(2,0,0),(2,4,0)]),(9,[(2,1,0),(2,3,0),(2,0,0)]),(9,[(2,1,0),(2,0,0),(1,6,3)]),(9,[(2,3,0),(2,0,0),(1,6,3)]),(9,[(2,3,0),(0,5,2),(2,0,0)]),(0,[(2,2,0),(2,0,0),(2,4,0)]),(9,[(2,4,0),(2,1,0),(2,3,0),(2,0,0)]),(9,[(2,4,0),(2,1,0),(2,0,0),(1,7,3)]),(9,[(2,4,0),(2,3,0),(2,0,0),(1,7,3)]),(9,[(2,4,0),(2,3,0),(0,6,2),(2,0,0)]),(13,[(2,2,0)]),(0,[(0,3,2),(0,5,4)]),(0,[(0,3,2),(1,5,4)]),(11,[(0,1,3)]),(0,[(0,3,2),(1,4,1)]),(9,[(2,4,0),(0,5,2)]),(13,[(0,1,2)]),(9,[(0,1,3)]),(1,[(0,1,2)]),(1,[(2,1,0)]),(1,[(2,2,0)]),(6,[(1,1,2)]),(9,[(1,2,4),(0,5,1),(1,6,3)]),(8,[(0,2,0)]),(9,[(1,2,4),(2,1,0),(2,3,0)]),(15,[(2,0,0),(2,2,0)]),(0,[(2,4,0),(0,5,2)]),(9,[(1,2,4),(2,3,0),(0,6,0)]),(4,[(0,2,0)]),(3,[(0,3,0)]),(9,[(1,2,3),(0,4,1),(1,6,3)]),(9,[(1,2,3),(0,4,1),(2,6,0)]),(9,[(1,2,3),(0,4,1),(2,0,0)]),(9,[(1,2,3),(0,4,0),(1,1,3)]),(9,[(1,2,3),(0,4,0),(2,1,0)]),(5,[(0,3,0)]),(9,[(1,2,3),(0,4,0),(2,3,0)]),(9,[(1,2,3),(1,1,3),(0,1,5)]),(0,[(0,0,4)]),(9,[(1,2,3),(1,1,3),(0,5,0)]),(9,[(1,2,3),(1,1,3),(2,5,0)]),(9,[(1,2,3),(1,1,3),(2,0,0)]),(9,[(1,2,3),(0,1,5),(1,6,3)]),(9,[(1,2,3),(0,1,0),(1,6,3)]),(9,[(1,2,3),(0,1,0),(2,4,0)]),(9,[(1,2,3),(1,3,0),(2,4,0)]),(5,[(2,1,0)]),(5,[(0,1,0)]),(9,[(1,2,3),(2,4,0),(2,0,0)]),(9,[(1,2,3),(2,1,0),(2,0,0)]),(9,[(1,2,3),(2,3,0),(2,0,0)]),(9,[(1,2,3),(2,0,0),(1,6,3)]),(9,[(1,2,0),(2,1,0),(2,3,0)]),(8,[(2,0,0),(2,1,0)]),(9,[(1,1,3)]),(9,[(0,4,1),(1,4,0)]),(9,[(0,4,1)]),(9,[(2,1,0),(0,5,4)]),(9,[(0,4,1),(2,4,0)]),(11,[(1,4,1)]),(15,[(0,4,3),(1,5,0)]),(9,[(0,4,0)]),(0,[(0,3,2),(1,5,0),(1,2,1)]),(9,[(1,4,1)]),(9,[(1,4,1),(2,4,0)]),(9,[(2,4,0),(0,5,1)]),(9,[(2,0,0)]),(9,[(0,4,3)]),(9,[(0,4,3),(2,4,0)]),(9,[(2,4,0),(1,5,3)]),(9,[(1,3,0)]),(9,[(1,4,3),(2,4,0)]),(9,[(1,4,3),(2,5,0)]),(9,[(1,3,0),(0,4,5)]),(11,[(0,4,0)]),(9,[(0,4,0),(2,4,0)]),(9,[(0,4,1),(2,0,0)]),(9,[(2,4,0),(0,5,3)]),(9,[(0,4,0),(2,1,0)]),(9,[(0,4,0),(2,3,0)]),(9,[(2,4,0),(0,5,0)]),(9,[(0,1,3),(2,4,0)]),(9,[(1,1,3),(2,4,0)]),(9,[(0,1,0),(2,4,0)]),(9,[(1,1,0),(2,4,0)]),(9,[(0,3,0),(2,4,0)]),(9,[(2,2,0),(2,4,0)]),(0,[(0,3,2),(2,2,0)]),(12,[(1,2,0)]),(9,[(0,4,1),(1,5,3),(0,1,6)]),(9,[(0,4,1),(1,5,3),(2,2,0)]),(9,[(0,4,1),(1,5,3),(2,4,0)]),(15,[(2,3,0)]),(9,[(0,4,1),(1,5,3),(2,6,0)]),(9,[(0,4,1),(1,5,3),(2,0,0)]),(9,[(0,4,1),(1,4,3),(2,5,0)]),(9,[(0,4,1),(1,4,3),(2,0,0)]),(9,[(0,4,1),(1,4,0),(0,1,3)]),(9,[(0,4,1),(1,4,0),(2,5,0)]),(10,[(1,3,0)]),(9,[(0,4,1),(1,4,0),(2,1,0)]),(9,[(0,4,1),(1,4,0),(2,3,0)]),(9,[(0,4,1),(0,1,3),(2,2,0)]),(9,[(0,4,1),(0,1,3),(2,4,0)]),(9,[(0,4,1),(0,1,3),(2,0,0)]),(9,[(0,4,1),(1,3,0),(0,5,6)]),(9,[(0,4,1),(1,3,0),(0,1,6)]),(9,[(0,4,1),(1,3,0),(2,2,0)]),(9,[(0,4,1),(1,3,0),(2,5,0)]),(9,[(0,4,1),(1,3,0),(2,4,0)]),(9,[(0,4,1),(1,3,0),(2,6,0)]),(9,[(0,4,1),(2,2,0),(2,5,0)]),(0,[(0,2,0),(2,5,0)]),(9,[(0,4,1),(2,2,0),(2,3,0)]),(9,[(0,4,1),(2,2,0),(2,0,0)]),(9,[(0,4,1),(2,5,0),(2,4,0)]),(9,[(0,4,1),(2,5,0),(2,3,0)]),(9,[(0,4,1),(2,5,0),(2,0,0)]),(9,[(0,4,1),(2,4,0),(1,6,3)]),(9,[(0,4,1),(2,4,0),(2,1,0)]),(9,[(0,4,1),(2,4,0),(2,3,0)]),(15,[(2,3,0),(2,2,0)]),(9,[(0,4,1),(2,1,0),(2,0,0)]),(9,[(0,4,1),(2,3,0),(2,0,0)]),(9,[(0,4,1),(2,0,0),(1,6,3)]),(6,[(0,3,0)]),(15,[(1,3,0),(0,4,5)]),(9,[(1,4,1),(2,5,0)]),(6,[(2,3,0)]),(9,[(0,4,3),(1,5,0),(2,4,0)]),(9,[(0,4,3),(2,2,0),(2,0,0)]),(9,[(1,4,3),(0,1,5),(1,3,0)]),(9,[(1,4,3),(0,1,5),(2,3,0)]),(9,[(1,4,3),(2,1,0),(2,0,0)]),(9,[(1,4,3),(2,3,0),(2,0,0)]),(15,[(1,3,2)]),(9,[(0,4,0),(1,5,3),(0,1,6)]),(9,[(0,4,0),(1,5,3),(2,1,0)]),(9,[(0,4,0),(1,5,3),(2,3,0)]),(9,[(0,4,0),(1,3,0),(2,1,0)]),(9,[(0,4,0),(1,3,0),(2,3,0)]),(9,[(0,4,0),(2,1,0),(2,3,0)]),(10,[(1,3,0),(0,4,5)]),(9,[(1,4,0),(1,1,3),(0,4,6)]),(9,[(1,4,0),(1,1,3),(0,6,5)]),(9,[(1,4,0),(0,1,5),(1,6,3)]),(9,[(1,4,0),(0,1,5),(2,3,0)]),(9,[(1,4,0),(2,1,0),(2,3,0)]),(9,[(1,4,0),(2,3,0),(0,6,5)]),(9,[(1,4,0),(2,3,0),(0,6,2)]),(9,[(1,4,0),(2,3,0),(0,6,0)]),(9,[(0,1,3),(1,5,0),(2,4,0)]),(9,[(0,1,3),(0,1,0)]),(9,[(0,1,3),(0,1,0),(2,4,0)]),(8,[(0,0,1),(2,2,0)]),(9,[(0,1,3),(2,2,0),(2,4,0)]),(5,[(2,1,0),(2,3,0)]),(9,[(0,1,3),(2,2,0),(2,0,0)]),(9,[(0,1,3),(2,0,0)]),(9,[(0,1,3),(2,4,0),(2,0,0)]),(9,[(1,1,3),(0,4,5),(2,6,0)]),(9,[(1,1,3),(0,4,5),(2,4,0)]),(9,[(1,1,3),(0,4,5),(2,0,0)]),(9,[(1,1,3),(2,0,0)]),(0,[(1,0,4),(2,2,0)]),(9,[(1,1,3),(2,4,0),(2,0,0)]),(15,[(0,3,2)]),(8,[(0,2,1)]),(9,[(0,1,0),(1,5,3),(0,4,6)]),(9,[(0,1,0),(1,5,3),(0,1,6)]),(9,[(0,1,0),(1,5,3)]),(9,[(0,1,0),(1,5,3),(2,4,0)]),(9,[(0,1,0),(1,5,3),(2,6,0)]),(9,[(0,1,0),(1,3,0),(2,4,0)]),(9,[(0,1,0),(2,1,0)]),(9,[(0,1,0),(2,3,0)]),(9,[(0,1,0),(2,4,0),(2,1,0)]),(15,[(2,3,0),(2,0,0)]),(9,[(0,1,0),(2,4,0),(2,3,0)]),(9,[(1,3,0),(0,4,5),(2,1,0)]),(9,[(1,3,0),(0,4,5),(2,3,0)]),(9,[(1,3,0),(0,1,5),(2,4,0)]),(9,[(1,3,0),(0,1,5),(2,6,0)]),(9,[(1,3,0),(0,1,5),(2,3,0)]),(5,[(1,1,0)]),(9,[(1,3,0),(0,1,5),(0,4,6)]),(9,[(1,3,0),(0,1,5),(1,6,3)]),(0,[(1,4,1),(0,0,5),(2,4,0)]),(0,[(1,4,1),(2,2,0)]),(9,[(1,3,0),(2,2,0),(2,4,0)]),(9,[(1,3,0),(2,2,0),(2,1,0)]),(9,[(1,3,0),(2,2,0),(2,3,0)]),(0,[(1,4,1),(2,5,0)]),(9,[(1,3,0),(2,1,0)]),(9,[(1,3,0),(2,3,0)]),(9,[(1,3,0),(2,4,0),(2,5,0)]),(9,[(1,3,0),(2,1,0),(2,5,0)]),(9,[(1,3,0),(2,3,0),(2,5,0)]),(9,[(2,2,0),(2,4,0),(2,0,0)]),(9,[(2,2,0),(2,1,0),(2,3,0)]),(9,[(2,2,0),(2,1,0),(2,0,0)]),(9,[(2,2,0),(2,3,0),(0,6,4)]),(9,[(2,2,0),(2,3,0),(2,0,0)]),(9,[(2,2,0),(2,3,0),(0,6,0)]),(9,[(2,4,0),(2,3,0),(0,6,4)]),(9,[(2,0,0),(1,5,3)]),(9,[(2,4,0),(1,5,3),(0,1,6)]),(9,[(2,4,0),(1,5,0),(0,1,6)]),(9,[(2,4,0),(2,1,0),(1,6,5)]),(9,[(2,4,0),(2,1,0),(1,6,0)]),(9,[(2,1,0),(1,5,4),(2,0,0)]),(9,[(2,1,0),(1,5,0),(0,4,6)]),(9,[(2,3,0),(0,5,4),(2,0,0)]),(9,[(2,3,0),(0,5,0),(1,6,4)]),(9,[(1,2,4),(0,1,3)]),(0,[(1,4,1)]),(9,[(1,2,4),(2,1,0)]),(9,[(1,2,3),(2,1,0)]),(9,[(1,2,3),(0,4,1)]),(9,[(1,2,3),(0,4,0)]),(9,[(1,2,3),(0,1,0)]),(9,[(1,2,3),(1,3,0)]),(9,[(1,2,3),(2,0,0)]),(9,[(1,2,0),(0,1,3)]),(9,[(1,2,0),(2,1,0)]),(9,[(1,2,0),(2,3,0)]),(9,[(0,4,1),(1,5,3)]),(0,[(0,2,0),(1,5,4)]),(9,[(0,4,1),(1,5,0)]),(9,[(0,4,1),(1,4,3)]),(12,[(1,2,4)]),(9,[(0,4,1),(0,4,0)]),(9,[(0,4,1),(0,1,3)]),(9,[(0,4,1),(1,3,0)]),(9,[(0,4,1),(2,2,0)]),(9,[(0,4,1),(2,5,0)]),(9,[(0,4,1),(2,1,0)]),(9,[(0,4,1),(2,3,0)]),(0,[(0,2,0),(2,4,0)]),(9,[(1,4,1),(2,0,0)]),(9,[(0,4,3),(1,5,0)]),(9,[(0,4,3),(0,4,0)]),(0,[(0,2,4)]),(9,[(1,4,3),(0,1,0)]),(9,[(1,4,3),(1,3,0)]),(9,[(1,4,3),(2,1,0)]),(9,[(1,4,3),(2,3,0)]),(9,[(0,4,0),(1,5,3)]),(9,[(0,4,0),(0,1,3)]),(9,[(0,4,0),(1,1,3)]),(15,[(1,0,2)]),(7,[(0,2,0)]),(9,[(0,4,0),(1,3,0)]),(9,[(1,4,0),(0,1,3)]),(9,[(1,4,0),(1,1,3)]),(9,[(1,4,0),(0,1,5)]),(9,[(1,4,0),(2,1,0)]),(9,[(1,4,0),(2,3,0)]),(9,[(1,0,3),(0,5,1)]),(9,[(0,1,3),(1,5,0)]),(9,[(0,1,3),(2,2,0)]),(9,[(1,1,3),(0,4,5)]),(9,[(0,1,0),(1,3,0)]),(9,[(0,1,0)]),(9,[(1,1,0),(0,4,5)]),(9,[(0,3,0)]),(0,[(1,4,1),(2,4,0)]),(9,[(1,3,0),(2,2,0)]),(9,[(1,3,0),(2,5,0)]),(9,[(2,2,0),(2,1,0)]),(9,[(2,2,0),(2,0,0)]),(9,[(2,1,0),(1,5,4)]),(9,[(2,1,0),(1,5,0)]),(9,[(2,3,0),(0,5,4)]),(9,[(1,2,3)]),(9,[(1,4,0)]),(9,[(1,1,0)]),(9,[(2,2,0)])]
def s31_t : TabsA := (s31_C.map (mkCutA s31_Z),[[]],[1,3,4,5,9,12,13,24,25,26,27,28,29,32,33,34,36,37,38,39,40,43,44,45,46,58,59,60,61],[0,2,6,7,8,10,14,16,17,19,20,21,30,31,47,48,50,52,54,55,62,63])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsPA s31_R s31_T s31_t := mkTabsPA (cutsGoodA s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,512,4096,8192,16777216,33554432,67108864,134217728,268435456,536870912,4294967296,8589934592,17179869184,68719476736,137438953472,274877906944,549755813888,1099511627776,8796093022208,17592186044416,35184372088832,70368744177664,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952]
def s31_QM : List Nat := [1,4,64,128,256,1024,16384,65536,131072,524288,1048576,2097152,1073741824,2147483648,140737488355328,281474976710656,1125899906842624,4503599627370496,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def s31_C16 := toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfgA s31_R s31_T s31_E s31_t 586 4194303 29 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304,65536]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,274877906943]) s31_PM s31_QM s31_C16 := mkDagCfgA s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[87,2,11,67,35,88,264,7,8,75,107,109,108,284,37,45],[84,70,9,65,266,19,44,78,4,138,268,152,175,26,1,76],[270,14,112,98,13,110,99,269,27,143,5,106,29,32,282,194],[139,318,118,279,190,354,321,42,329,39,196,114,192,400,122,195],[178,34,214,267,171,289,31,43,25,149,120,193,21,343,281,6],[66,30,169,180,216,232,24,28,54,80,77,82,23,40,199,331],[63,141,184,222,297,12,22,262,61,239,124,429,53,261,285,325],[79,179,188,153,174,308,364,377,286,250,304,362,374,336,407,159],[36,234,103,238,371,375,378,581,593,49,59,221,253,594,73,182],[249,566,600,608,173,225,226,328,389,390,436,587,589,590,591,599],[605,94,105,185,200,233,320,333,366,367,464,492,501,502,596,598],[69,610,611,629,134,248,363,466,534,10,588,592,595,604,607,68],[612,622,635,641,670,687,688,695,191,762,763,769,213,777,782,783],[785,786,792,254,287,295,361,383,384,471,490,541,565,597,33,601],[602,603,64,609,613,616,624,625,630,631,633,634,127,636,640,644],[649,157,664,674,675,679,680,681,682,684,685,686,696,700,701,751],[754,764,765,767,776,780,791,795,798,820,827,829,240,840,251,852],[868,309,327,334,350,369,391,450,525,586,606,615,617,618,620,621],[623,626,627,628,632,637,638,639,133,645,648,657,660,663,666,667],[669,672,673,676,683,697,699,712,721,724,727,734,738,747,748,749],[750,752,753,768,771,774,775,781,787,789,794,797,804,805,811,814],[821,824,825,826,828,237,835,843,845,855,861,862,867,869,368,382],[387,393,394,485,523,524,545,564,52,614,643,646,655,656,658,659],[154,665,668,170,671,677,678,187,689,691,692,693,694,698,702,703],[706,707,709,710,713,715,716,717,720,722,723,725,726,729,730,732],[733,736,737,739,201,740,743,744,757,758,760,761,766,770,772,773],[778,779,784,788,790,793,796,800,801,803,808,810,812,813,815,816],[818,819,822,823,231,836,837,847,848,853,858,859,860,863,866,870],[872,873,874,875,876,898,324,346,376,381,386,396,478,543,558,569],[15,619,116,647,650,653,654,661,662,183,690,704,705,711,714,718],[728,731,735,742,745,746,755,756,799,802,809,817,830,839,842,844],[252,850,854,856,857,864,871,883,884,886,896,897,302,900,902,903],[338,349,373,911,379,1018,385,1055]]
def s31_d_5 : List (List Nat) := decSt W_tab 375 [0x5b838d274e9,0x4a7ac26f05,0x4d95fe18ce,0x13697b1de5,0x12bc9aab04,0x154be8666d6,0x12712a69c0,0x407c2abd51,0x52e6fccc75,0x12712a69c1,0x1330f19ba2,0x9fb8892e9,0x210108b51b,0x12712b7324,0x94b7be176]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelNA s31_T 5 s31_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s31_P 1 [0xc]) s31_cfg (LevelNA_nil s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 15 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := decSt W_tab 375 [0x288a27b74ecc,0x5e7f66b46467,0x288a734dd4f0,0x288a70028bf3,0x28efbb85db69,0x1b727eac39bd,0x28d86db40ba4,0x5e7f635c4283,0x5e762df33b40,0x288a29ad725f,0x288a27aabc39,0x288a27ab1b70,0x288a29ad69a0,0x28ead56c366d,0x1b6d989294c1,0x288a27aa7e2a,0x2880ef3461e0,0xdf05bb8f1bc,0xdf05bb8f19c,0xa8bdb6c803a8,0x1b03c51fad59,0xd9d7affa91d,0x15b56c50a159,0x12744ac826,0x1452e45f2936,0x29f61195fb53,0x29f611627bc0,0x28c16824ed8f,0x230170edfbd51,0x28c16e9f9461,0x28c16e6e4052,0x6bfca35ed128,0x8ded151832ef,0x28c16f4f884e,0x28c62edab795,0x28c62edabee8,0x72f236d1ed36,0x296755868b41,0x28c16824ecf6,0x28c2db08f470,0x28c2db08f475,0x6bfc5b26e5ee,0x6bf325bddd35,0x6c867f5d7e81,0x6bf325af58e6,0x72f239fb1aa0,0x72f42e02b7d3,0x24b118892fe14,0x28c1d3037236,0x5eb724b5da59,0x5eb6c669f8f3,0x24b11f3718642,0x44ba95a0b677c,0x44ba8fbbf8616,0x28c16b4e21b8,0x6d19d2cfff3b,0x6c8fb1a8d40a,0x6c8fb1a8d2d1,0x24b118bbc3568,0x6bfcc2cd6f57,0x6bfc5b181ed4,0x49b7e15893,0x6c8fb1a91a96,0x6bfe4ed8ef1b,0x49b4c1c4f1,0x6bf7c70feea4,0x71bdbfdcc349,0x6bf7c7102ab1,0x6bf7c70f637b,0x6c867f5fa6e7,0x6ed43e36ac1c,0x28c1b9de24fe,0x28c168293d74,0x5f5c48ef3a5c,0x5eb6ad44abb6,0x29f653646c44,0x23069ef90fe9a,0x28d8dbaca892,0x8e3f913687d4,0x288a27b74ecf,0x288a27b74ed0,0x1b03c5573a0d,0x288a806e232d,0x1b84a1336512,0x7982d1223ba4,0x797a8d217231,0x1c6f76411d31,0x13d1ac375ecbe,0x1c6f82d3c256,0x288b2007a834,0x1c6f82d3c0f6,0x2880f574cd7a,0x1b03c599bedc,0x7979e04136f1,0x7c5a4c157d5a,0x5ebf976f282c,0x7982d0ac373d,0x7982d0837296,0x798315aa0690,0x7979e040ff50,0x79c7e10cdd5d,0x28d86db40b8b,0x28d8dbe00ade,0x28d8b923f300,0x8e1abebf83ca,0x8e3fdca65230,0x288c63f0af53,0x1e49fd3a20c2,0x1df1e72d79987,0x5e80684386ef,0x5e7f66852f7d,0x5e7f668526b2,0x5e7f668dbbf5,0x5e7f1e427e51,0x1b723985a58b,0x288a731eb18e,0x288a2adc092d,0x28ef765f58a3,0x1b723985b6f7,0x288a2acf27d0,0x28ef76527746,0x1b723978d59a,0x288e28902602,0x29221f6e6667,0x13d1ac2ffe857,0x288a3761ccf5,0x28ef82e51c6b,0x1b72460b7abf,0x28859cadd12f,0x1b085fd42f83,0xaf69fd2d955d,0x288a73273553,0x1b72460b795f,0xe563c705803d,0x28daacde9fd2,0x1df3ead9419e0,0x5ecdcf1311fe,0x28d86db41cec,0x28d86da73b8f,0x8dac3dc65ce9,0x8e3f913661c9,0x28d8dbb73d19,0x292218fc458b,0x8e4d615c81ee,0x8dac4a59020e,0x8e3f913ef70c,0x8e3f9463a0b1,0x288101f8dfe9,0x8dac4a591c4c,0xd8b22fa3339,0xe55a4959c7b3,0x28d94041c026,0x8db57017e4ff,0x8ee0b7ecf60e,0x292ff03be53c,0x7abbe94f2ab2,0x7abbe86bae69,0x7abbe87668fb,0x7abbe22d15ac,0x797994d11892,0x288b74dcf778,0x288b74e58cbb,0x2a69043170a1,0x29cce30bcb9b,0x29cc75134bad,0x797c90936f59,0x797a0910cd01,0x7970d3a7c5be,0x7987d92e537e,0x1b03c5709f4d,0xd9df26144df,0x28e4352f87d20,0x14b18e51d420c,0x29315bf5515e,0x29315bf5489f,0x29ac40624c2b,0x10ddb2f1126c8,0x10dd1f9a81e0f,0x10e6559910fbb,0x7979a51e9c10,0x79706fb594cd,0x5ebf97398a9e,0x5ebf90f0374f,0x407c378d1a,0x2ce46c9a5d40,0x7b944f8fd922,0x288e2ea5f0f9,0x2ce46c9a5481,0x7b944f8dc3c1,0x7b9449447072,0x7982c7203b8e,0x797991b7344e,0x288a27aa7e11,0x7982ca44e3f2,0x79705c4e2bb5,0x2880ef3461c7,0x79705c4e2b95,0x798761ce4dc7,0x1b03c51f88ba,0xd9d7aff847e,0x288b3f98a674,0x1d96204a2b93,0x288a29376df8,0x1b03f776ea29,0x1b05f7ce94ac,0x28c6d56fb1a2,0x72baf664a1a3,0x73e63e39b2b2,0x296797887bc5,0x2c30db1a4fb9,0x288a27b74e81,0x288b3f7648a2,0x2a1abb100949,0x288a2acf2798,0x28f8abbb7e88,0x28859cad7f27,0x1def061585519,0x1def061ee8853,0x1def071a5d893,0x1dee73c3cd150,0x5e7f1b1dd58d,0x1df1e72a1fbf9,0x1df1e6c58a8aa,0x5e7f1b1dd4d4,0x5e7f1e35ae50,0x5eed9f220540,0x5e7f6cd70fca,0x5e7f2ac88a0a,0x5e7a901405df,0x5e7f1e4f6df5,0x5e75e8e666b2,0x609534e0ecbd,0x609534e0e3fe,0x1b084d0f4513,0xd8b1035a1ee,0x2885afa0da6b,0x1b0872c738bf,0x288a27c43daa,0x288114ec5568,0xd8b35ed95ba]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelNA s31_T 6 s31_d_6_0 := levelStepA_fast (nl := 15) (nx := s31_x_5) (decHints s31_P 105 [0x94b18090980988880a8300c1fd86a6a,0x9880919d37d19d29d8ca37dd3d37d888,0x19d010c80e3b0e19d3b0b09884b10980,0x7d1d947d8d96a6a28b09010c010c0b3b,0xa743d06d7170b67d8857de3d157d42d4,0x6a00d85a11d96a706d02d56de2d80b86,0x4b1106d1149d]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := decSt W_tab 375 [0xd8b35ed959a,0x145c3f260502,0x1b03c538fdd1,0xd9da0b72d9d,0x1b03c5a42ebc,0xe55a494cf821,0x288a2acf28b4,0x2c3572a80bbc,0x2880f5662116,0x14409bc64595,0x288a249d6a51,0x1aff3a331971,0xe5637eb5fef5,0x1b03b25ade96,0xe55a494cf7b2,0x2880ef34807a,0xd8b1035d3ca,0xd8b32c0a2db,0x28e55adc1c178,0xd81fd576e30,0x113f8d778d74,0x2880ef346198,0xd81fd575272,0x29b575cb5230,0x1271a2a25f,0x1d1732471e2b4,0xf99f668f13b2,0xf99631260af9,0xfa297e4aa5f5,0x13d1acc384358,0x288a27b74e04,0x13d1abc8dd1b8,0x13d086166337f,0x288101f8c160,0x2f3b1254df4a,0xe5638b48a41a,0xe55a55df9cd7,0xd9d9a6e07b8,0x288101f98c8b,0xd9d7c295e21,0x1b03c5a42a57,0x2897f4b483ca,0x2f3b0c0969b0,0x29b575d60cc2,0x128159ee3d,0x1d17334292e92,0x28e4c78658a72,0x29b56f8cb973,0x1b03c5a428e0,0x1d169fec025d9,0x28e4352a6fdce,0x94bf0e584,0x1b03c51fc640,0x14b1a12dcddbe,0x14b18e52183ee,0xe55a49557d31,0x288b74dd5992,0x1b084da9c3b3,0xd8b10d0208e,0xe5637b95901e,0x1452e52f4ce7,0xe5637ebe84a7,0x28858ab90a48,0x2880f64dd8b2,0xd8b1105c597,0x1554bb81d524,0x2885967deba5,0x288ebf5001a9,0x5e7a89cbd900,0x5e7a89cbda77,0x5e7a89e4725d,0x5e83b2b68861,0x21f515f16928,0x1b084eb82191,0x1453a6e6205e,0x1b03b8960e43,0xd8b12e66c77,0xd8b1cc0b377]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelNA s31_T 6 s31_d_6_1 := levelStepA_fast (nl := 15) (nx := s31_x_5) (decHints s31_P 45 [0x68d1b10a20d40d80a5bd72d68df2d56d,0x90b68d4b10909e1d090978d92d720d8,0x8878d85bd717a6d771777d50d17]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelNA s31_T 6 s31_d_6 := (LevelNA_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 318 = s31_d_6.length := by decide +kernel
def s31_d_7_0 : List (List Nat) := decSt W_tab 375 [0x3d773c36fc4858,0x3bd511d8a1d192,0x3b62c116f2568d,0x8a6c30f152e1e0,0x3b62606623649d,0x3b6260664e4ea1,0x3b554cd71892a8,0x2792d8b44cbcc8,0x3bd508eb5d9608,0x3b62606690d370,0x2792d8b48f4197,0x3b6260696eb665,0x3bd51224119bee,0x288a734dddaf,0x8adee263d10bce,0x3bd511d8a1ab87,0x3bd51220c649d3,0x3bd508eb5d4290,0x3b626066236481,0xcf94c76b1c286a,0x3b643ef7544825,0x3b62606000b0b1,0x2792cfb74cb8f0,0x8a6c30f152bbd5,0x5e7f1b447400,0x5e7f6369124c,0x5e762e000b09,0x3b626066236477,0x3d0b52502f3ae8,0x3b62ca13ba7a3a,0x3b554cd6e0d88b,0x2792d8b41502ab,0x3b6260661694ae,0x3b6260661694ef,0x3d0b52502f3229,0x288a6ff5bbcb,0x3b626066169480,0x28813a8cb488,0x1b03fdb312dc,0x28eae83095dc,0x1b6dab56f430,0x3b62606623649e,0x288a27b74df3,0x2792d8b414fccf,0x3b554cd6e0d304,0x288101f8c14f,0xdf06e7d512b,0xdf06e7d510b,0x2792cf72c71351,0x5e7f1ee36cad,0x5e75e97a656a,0x2886886af9f3,0x1b094b915847,0x279274544f60e6,0xd8c0eb7b542,0xd8c0eb7b522,0x3b626020f88693,0x9afeef2c7825df4,0x181b5e1ec57cae,0xf712fe96f8fb75,0x2792736248e7c2,0x13d6c706cf4894,0x24b6da1d634be,0x5e7f1e3e337a,0x28859664303e,0x1b08598a8e92,0xf2dc27246a75,0x3d777377433f08,0x29f611627bbb,0x3bb358c0526b78,0x3bb358c0528874,0x9e2ea4cef82371,0x3bd5491f63529b,0x28c16e9f945c,0x3bd5491f2fd308,0x3bb358c0526b5c,0xcfe5bfc54b2f45,0x3d3abfebb70f86,0x3bba4e9f3567a6,0x3bb358c0529a08,0x3bb358c37fd8f0,0x3bb34f8e16d1ad,0x3bba4e9f35678b,0x28c62ed88c3e,0x72f236d1e5e3,0x3bb35a3fc9198c,0x296755868b3c,0x3bb358c0a839f4,0x8abd294b81c2b0,0x5eb661d29b81,0x3bb358c0526b52,0x3bb47ad905f7e3,0x3bb358c37fb163,0x3bb34f8e16aa20,0x9e2ea4cef80d78,0x3bb358c05272a5,0x3bb47ad905f7e8,0x3bb358c05272f1,0x28c16e6e4746,0x28c16824f3f7,0x6bfc57eef0d3,0x6bfc5b1c2b59,0x6bf325b322a0,0x6c867f5d7e7c,0x3bb34f8e328554,0x1e488107a50fb79,0x3c95a4704ee1fc,0x3c92226ccf7fd1,0x28c16824ea0e,0x14ac6046bfdd5,0x9e2ea4cef3f32d,0x24b164f8f9500,0x28c62edab4a4,0x72f2a1b06b23,0x72f236d63661,0x72b1c41c2e22,0x24b1251bb3f3b,0x64ad512e3d22b81,0x3bb34ff5c7e979,0x9fd0cf9503e08c,0x296755cf7ffc,0x9e2ea4cef3fbf7,0x9e2ea6c2fb992a,0x35bf7d5bfd9bf43,0x5eb724fca6ae,0x64ad512ea1b7ecf,0x3bb4763e539cad,0x3bb3592b30f0bb,0x9fd0d8ca6ce7ce,0x24b12520433fd,0x44ba95a5233d1,0x28c2314f53a1,0x3bb476a2e8d1b9,0x28c1d303723b,0x6d1a3a854fbe,0x3bb3ef28b0896c,0x24b118edc5136,0x24b11f37185eb,0x8abd29b6604817,0x5eb661d4c3e7,0x6bfcc2cd6f46,0x3bb3ec1a0c1401,0x9e2f415aed7759,0x28c16b4e21c0,0x3bb358c37ba069,0x6bfc5b181ec3,0x28c16b4e2161,0x6bfc5b181e3d,0x6c8fb1a85360,0x6bfe4f1fbb70,0x6c867fa6733c,0x3ca65e4816a1c3,0x296755be5574,0x296755868e2e,0x296729876cb5,0x3ca65e4815f250,0x28c16824ea08,0x28c16e6e3d2c,0x5f5c4924dc2c,0x8abd299d3afadc,0x5eb661d4c3e4,0x6bfc616e13eb,0x6bf32c050b32,0x6c867f5d816e,0x1b08599bff6a,0xd8b1cc0386b,0xe5637b959609,0xb2000b24d512af,0x3d773c823cfb0a,0x3d773c36cd136e,0x3d773c36cd0aa3,0x3d773c36d59fe6,0x3b626020fcd0da,0x33420d75ca47a6e,0xb1fe9fb8e486d7,0x3b62e11978c67e,0x284f4cbcb04476,0xb1feedad1d4efd,0x3bd51223e28444,0x3bd511d8729ca8,0x3bd511d87276e1,0x3bd511d8a5f628,0x3b62602127ba7b,0xcf94c726207e64,0x20bc99003ca6cf5,0x20bc98fc1c85c87,0x20bc98fc5208573,0x20bc9868fb77e30,0x3c55379a8e8c1a,0x3c55379ab9761e,0x18b4c167d4394e3,0xb1fe9fa2e3e346,0x8acaa6886416e3,0xb1fe9f60e1d2d8,0xb1fe9f610cbcdc,0xb1fe9f70c40d1c,0xb1fe963b5b05d9,0xb1f118fe81642d,0x3b643efa526f66,0x3b62c0d1cbc23f,0x3b62c0d1f6867c,0x3b62c0de892d17,0x28201667b68e95,0x8a6c30ac2d9894,0x2bdd599ee622330,0x8a6ca86281abe0,0x8a6c30ac2c4d92,0x8a6c30ac2c27cb,0x8a6c30ac5711cf,0x8a6c30b8e9b86a,0x27927368c96d1a,0x3b626020fce1d7,0x3b62602127cbdb,0x3b54e78b955466,0x27927368c97e86,0x3b62602d831bf5,0x3b54e78b5dfde5,0x27927368922805,0x3b626507146b70,0x3b54e7ca3ac9c1,0x279273a76ef3e1,0x3b62643488fa92,0x3c40fbbf483f50,0x1d08233596d95e0,0x3b627771e6787d,0x3b54fa350cd6ce,0x279286124100ee,0x279944b0adced7,0x13d6d08de1f77e,0x3b62602dba60f8,0x2792861240ff8e,0x15004ba0822a85a,0xb1f199da5dc6d3,0x3b62e34f0c9912,0x3b62e10cd71aac,0x3b62e10cbb35b0,0x284f4ce561f79d,0xb1fe9fb8d9a637,0xb1f199da5d8f32,0x3b62e18a6d2263]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_0 : LevelNA s31_T 7 s31_d_7_0 := levelStepA_fast (nl := 318) (nx := s31_x_6) (decHints s31_P 1197 [0xd0a920cd988620c1fd6ad985d88886bd,0xddb42d85ddb42d840b91df1d1cb20df0,0xa11d37d1d98847d42d29d85d37d0e42,0xd69e20c6a57d3b53de3d39d5b696929d,0x16d1cb80a030c0a8891df20c67d1d9e3,0x20d1b12e20d330c20d230c20d8230c11,0xd0944d0906d4b11e0904f091b20d806d,0x830c6a744d756d7177744d730cd90e03,0x8d0a40dc30c18a30c7f0d930c0949d6a,0xdf2d930cf2df0d78d0a5bd80a0a830c6,0xbd11d877df2d3b6911d06df2df2dcbf2,0x6d72da30c72d88bd26d56d72d72d40d7,0x20d0e40d3b77d72d26d04d11d72d26d2,0xd2ba6d20d40d111d20d20d40d20dc30c,0x90987d83d77d92d04d698e30c7b1e44,0xa03d91d87d09a6d4b1690909e1d09e1d,0xdb9403d39dabdb9b9744dabd147903d6,0xd703d7cb53d772fdd950d12fd7944d7b,0xd69d44d8bdb979799b44d8b03d03d703,0x44d82d9bdbbd950d44d50d0e03d50d50,0x4b1d987d759d7104d50d50d69d50d777,0x79d9977173d950d88d0979d8094b1309,0x809e1db6d83d740c92d04d69379d79d7,0x40cbbd950d350d7d950d1b6d8094b169,0xd100d866db6d9977104d9950d70b82d8,0x76b9977723dd3d23d69d7a2fd7191b87,0x92b80909280e09bbd0913dca4b77b997,0x998d92d740c0b2f90e92d84d0eca84d0,0x50c7798d8094b1f98090933d8150c090,0x9a8d6bd6bd36bd398d99771299779a83,0xd3330b89d3550c8cbd6bd36bd89d91d6,0xd0a4fd42d3dbd42d3fd3650ca8d42d42,0x6fd8888a50c6919af854fd05fd696a3f,0xdf50c6911d160c8060c7fd97df50cf0d,0xd99d69d900d00deb00d99df0d160cf0,0xfd391d38b00d6bd900d00d35eb00deb0,0xba20d20dba11b18fd0ad9ebd00d300d8,0xfd9fd1709460c6fdfbdea8babaea1ea8,0x693bbaf2df2dba092bbaf0d0a0a560c7,0xe72d74bba11dbaf0dbaafdf2dba660c,0x20dea120db8d20dbfd72dba860c0ba5d,0x6909a9a9f1d30d09ea8afdea12bea99d,0x1a7d997d950df1d30d799a930da9afd1,0x930d30d0b8d030d1d905fd9930d99bfd,0x6d3939f60c266d66d1b293966d28290d,0xdaa0cd00d8900d170c219aa0e00d0cd6,0x31dca4b4931ddbd3d00d31d00d831d00,0xd9b49a0d00d81cdcacaaaf7b4931d0b,0xd61d00d87baa5a22d00dbb9a00d1cd0,0x2e31d00d00d24d24d00d9baa5a00d7a0,0xcd829d3d00d00d2cd31d00dd70cd3d19,0xd31d00de70c24931da0da0dbb9a192,0x2e4cd00d00d14cdcfd191cdaa1a0d3cd,0xd5cd8b4909a9d494900d00d8a9d00d8,0xddfd31d00dd70c00d4cd00d00da0da,0xb49494b4931d00d00d8efd00d0b4cd1e,0x49b9daaf6cdaaf280c49aafefdaaf0b4,0x966ddfd66d66d282c49ca49caffd8b49,0xc4900d00d0ea0d24f66d6cd66d380c4,0xa92b31d0931d31d00f200d0bb9d00d48,0x71779923da0d23d2b09097cd84b10e09,0xa9baf0934f2ca3b09a9d10f22777cd99,0xdc8deba0d4cd10ea0d09092b80920909,0xd20f2ca66dc8d20f31dc8d780c1a0da0,0x8af4b4931d8880c0ecab9d9a9a8cd17c,0x8af81a09b82cca8880c49ca0e980ccaf,0xd0ec8d31dcaf19d31dc8dc82cc8d8c8d,0xddaf2cacafbca6cdc8ddafc8dfba0d8c,0xdb82c0944f09eafca92d740c280d0e92,0x9a0d895b754f709eaf84b180d0980924,0xa0d8cd011ea0d1a0da0d07eaf9971279,0xc2a0d2a0deb2128944f010ea0d10154f,0x3993d395a0e00da0d30f00d31d00dc80,0xca5a00d00d10dca22d64f00d39e80c19,0xa1b29898930f1927a7aca00d090c19ca,0x9a989496b7a7a8964f190c19898bebd7,0xf00d74f00d8290c00d00d09098980920,0x61d0909898092a9289098974f2200d40,0xe9912d12d99a961d490c0901aa9a961d,0xb12d61d790c19061d09961d690c70b90,0x4d7724d84b10980da924d4b090924d01,0xa7a24d011924d0191124d9971710d99b,0xdb90cfaf84f0a89d85d53a8d442d6bd7,0x8acd6950f89cd014f0bfcbdc90c42d6b,0x81a0c19cd42d4b84f85d75d75d60f42d,0x70f75d1d98885b75d1150fb90cfaf888,0x140d0b0bfd9d9]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_1 : List (List Nat) := decSt W_tab 375 [0x3b62e18a75b7a6,0x284f481531601c,0x1d08233b1654c43,0x284f4821c40541,0x3b62e109968bfd,0x284f4821c403e1,0x20bc990ba18bf7f,0x3b63cbdefa6c23,0x7982d1224463,0x288b1fff12db,0x288b2007a81e,0x3b63cbdeb16ea0,0x1c6f764decfa,0x6b133a119089a,0xb1feeda6dee3ad,0x3bd577272358c6,0x3bd508a63701ba,0x3bd508b336c3f8,0x3b54e78bd7c7d9,0xcf874e90d08bc2,0xb1fe9f614f41ab,0xb1f118fec3e8fc,0x3b6260216a50aa,0x279273690c0355,0x27927408df7f1a,0x1d08233596dc349,0x27928673b18c27,0x3b62602dfce5c7,0x27928673b18ac7,0xb263caa94246c0,0x3b62cea1e95eaa,0x20bc9900d384c9e,0x3bd577277272c6,0x3bd508a68612ef,0x3b54e7ffb6ddd9,0xcf874f04afa1c2,0x3b62cea232248c,0xb1fe9f610aa04a,0xb1feedad50b149,0x7982d0ac3ffc,0x8acaf4d49f5001,0xb266ab6052f539,0xb1feedad1d28f2,0xb1feedad27e384,0xb1feeda6de9035,0xb1fe9f60e1d2bc,0xb263caa9420f1f,0x3b6260693f817b,0x3b6260693f78b0,0x3b626069480df3,0x2792dd4243af79,0x3bd51414b47651,0x3bd6cc2793c358,0x8adee2af11be80,0x3f998ca2ab0f11,0x82eaca0db85384d,0x3bd51223e26704,0x3bd51223e25e39,0x3bd51223eaf37c,0x3bd511db9fb5d8,0x3bd5772723054e,0x3b62cea1e9273f,0xcf9535a6e1eb28,0x3b643f4294fad7,0x288c63f0b812,0xcf7c4c148e30509,0x8a79b766b181e7,0x5e7f66852f71,0x288a731ea8c5,0x3b62cea1e9270b,0x288a731e9ffa,0x288a7327353d,0x288a2adbf799,0x28ef765f470f,0x3b62cea1e92709,0x1b723985a563,0x44285d66c448b4,0x3bd6cbdc23d2f1,0x3bd6cbdc2c6834,0x3de9db89cb20c7,0x3bd511d872e5da,0x3bd5122a2bba46,0x8adee263a23d62,0x2bdd5e83a9d5c4e,0x8adee2b55b11ce,0x8c44593029135b,0x8adee263a1d6e4,0x8adee263a1ce19,0x8adee263aa635c,0x8a6c30ac2c27af,0xcf94c725f59438,0x832d646573e3557,0x3bd515f8912a80,0x3bd511d8728825,0x3bd511db9fc70d,0x3bd508a636bfca,0x3b626020fce1bb,0xcf94c725f5a5a4,0x3bd511d87276bb,0x3bd511db92e5b0,0x3bd508a629de6d,0x3b626020f0005e,0xcf94c725e8c447,0x3bd5a9cffea50e,0x28d8dbac8b46,0x1d08281a5a8cefe,0x3bd511e8258ad5,0x3bd508b2bc8392,0x3b62602d82a583,0xcf94c7327b696c,0x3b6264c8372636,0xcf94cbcd2fea1f,0x3bd508a636ae4b,0x28d86db40b58,0x8dac3dd32cb2,0x3b54e78b5d8311,0xcf874e905646fa,0x3b686fc89e1718,0x3d0b491dc43510,0x2792736891ff01,0x3bd511d87b0bea,0xcf94c7327b680c,0xd05f26e8f1de5a,0x8e3f91366a88,0x20d9431d6afde12,0x3d3a7f730d5831,0x3c5679ee292b48,0x7abbe86bb728,0x3d3a89f227faf9,0x288b74dd0037,0x3d3a88a4f9b314,0x3d3a88a5024857,0x3d3a88a826f1fc,0x3d3a7f72bdeab9,0x3b626020fcd0db,0x20bbc0dfa3ec68c,0x20bae90bd6524dd,0x3c55379ad335ea,0x3c5537aa8a862a,0x3c552e75217ee7,0xb1f11930a14bea,0xb248d02f8f0364,0x79799515c1ca,0xb1f118fe9b23f8,0x7979a4cd120a,0xb1f118fe9b23f7,0x79706f640ac7,0x3b66bef7288b9a,0x8a6c30ac70d19b,0x8a6c3553b7fbd5,0x8a5eb816de5a26,0x3b62652ccc5f44,0x3b54e7eff2bd95,0x3c40fbbf4850e4,0x3b6277979e6c51,0x3b54fa5ac4caa2,0x3b5bb8f931988b,0x3b62602dd420c0,0x3b54fa5ac4c652,0x20bc98fc1c94ddf,0x443c99420abb39,0x444357e0778c10,0x3b6262634e2ab7,0x3b5836b0964d9a,0x20bc98fc1c85c61,0x20bc98fc4e8cb56,0x20bc9868f7fc413,0x20bc98fc1c8eea8,0x20bc98fc5bf4edd,0x20bc98b36c6e9eb,0x20bc98fc1d0f18c,0x3b626020fcd0e6,0x20bc9868f8c9e51,0x20bc9869c1264e8,0x20bae90bd13a53a,0x3b54e78b5d83d0,0x3c91eb2c594e15,0x3b626020fcd047,0x1e437210d1b466c,0x3b643efa6e3737,0x3b62c0d1e78145,0x282016906841bc,0x8a6c30ac480c98,0x8a6c30ac2c279c,0x3b6264f113c80c,0x3b626020f0004b,0x3b6264f113c7df,0x3b54e7b43a2630,0x279273916e5050,0x3b54e78b5db90c,0x2792736891e32c,0x2799804cfb3cf8,0x13d70c2a2f659f,0x15004ba083e702b,0x50e5bba9fc087a0,0x3739d82d0b14d,0x279273dcde37f8,0x3c553919fcb38a,0x3c55379adbcb2e,0x8b5f0825bde352,0x5f24e2beefab,0x3c55379a8e8bf4,0x3c5659b33991e1,0x3c5537aa390c41,0x3c552e74d004fe,0x18b4c167d0bdac6,0x3c55379a81bc2b,0x3c5659b3398922,0x3c55379a81bc77,0x292fef5653bc,0x292fe90d006d,0x10ddb321e3a59,0x10ddb41d58637,0x10dd20c6c7d7e,0x10e655991187a,0x3b62653315b292,0x3b54e7f63c10e3,0x3b5c552095df0d,0x3b6260986dfece,0x3b559682290cd4,0xb1fea0a7bc0c8a,0xb1fe9f61042798,0xb1f11930a11449,0xb1fe9f60e2c430,0xb1fedb424b1a6e,0xb248d02f8ecbc3,0x797994d186f3,0x8acaa68863f0d8,0x5ebf973b9fd5,0x5ebf97465a67,0x5ebf90fd0718,0xb1fe9f60e1d2b2,0xb1ffc1798cd89f,0xb1fe9f708c52ff,0xb1fe963b234bbc,0xb1f118fe49aa10,0xb1fe9f60d502e9,0xb1fea1f80eec98,0xb1fe9f60d5032a,0xb1ffc1798ccfe0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_1 : LevelNA s31_T 7 s31_d_7_1 := levelStepA_fast (nl := 318) (nx := s31_x_6) (decHints s31_P 795 [0xdc9d410cc1dc1d88c1d8c1d80fb4fa4f,0xf0d4abac9dbabaf0d81bca0cc4fc1dc4,0x1d81da0f0b2bca0c410c90fbaf0d1b0c,0xdf1d30d3bc4f8bcd81d0b1b0c410c4a8,0xdbaba1b14a30df1d0b90ff1d4a30d30,0x20dc9d0ae3dd4f5b0c8babaeaea1b2d2,0xa0f590fea40df1dd9d9ea1b11dc4f1cb,0xbb0f1d9d9e4f1ccd1d9a3dbcd0876d11,0x2dfcd42ddcd0e42decd442d842ddcd11,0xd0ddb7decdfb1fcd3dd42d8880dd42d4,0xc1c4dbb50d1ddd9de3dbbe1dc4d0a40,0x84f42d42decd3330f4f0a512dd1e3dab,0x42d39cd15f69a4d3805fdb0c69a4de9d,0xd42dfcd42d35f342dc0d25f42d342d33,0xd0e42d85d85d5dd38888845f33337dc0,0x25f3fd29da4d84fa4d8865f42d6dd34d,0xc2ca4d42d42d884bf84f6dd3db0dd84f,0xcdbd47dc0d885bf84f42d355f42d884,0x75f31dd357d33381b4b1b65f3ebc0fdb,0x3bf39cd35f4fd67d87bf2dd80b0b4b1b,0xad45f01f01fc0d03dd06f1480b4b1b,0xe3d3155f116fd0fba4dd0f9d0ad0f9d,0x696a75fb9e3d26f1a696dd0a30b7d5dd,0xea46ff0d41d85fba811fbaf0d3bf0e3d,0xc32d4e9d81d50f70dbba5f81d32d95f,0x21d66f71d21f94d70d1b5f88bf321f5b,0xa9f1d76f3bc0dc5f156f1b8bf94d4f0f,0xe3d99e3de3d886f3826f32d05f379379,0x31f0b86f321dabf33b36fe3de3d2bf33,0x1f1f5f63da6f32df1d196f85c0ce5f99,0x3dacde3dfc2c0c6f5fd7bfd9e3dc7d84,0xd6f0add996f383b46fe3d015fc6fe3de,0xd888bbfd91e0ad5e2c1c6dd9950c0ad0,0x6df9dc0d16dd6fc0d9af16df9d8d6f0a,0x51f171fb2d2bbbf0a16d61fc0d8dbf1,0xc8e1dcbf69132bf6f79d981f3e6f5b69,0x40db50cac0cc6d120da50c17dd188ac0,0xe6fe1dc50cac0c891f40d40d1ac0cbbf,0xfd50cebfd9d9bc0c0b91fe1de1d1bc0c,0xc0c8a1f50d50d150dfbf50d50dcc0cf6,0xf118dd74b171f891f88ac0c1c0d7dd4c,0x4183d696972df2d790b1400d4307f381,0xd17f66d0a0a160c3bb50d7b999d9,0xabaeaea1b2d20dbaba1b11b117f4a00a,0x20deaea20dbaeadc0cdc0c0a4ea40d8b,0xa0a41d827f88ab70d7f2cea8babaab0,0xdf2dbaf2de90af2dbaf2dbaf2dec0cba,0x72dba72d790a1e72dfc0cba72dbaba1a,0xbea81adab00aea20deaea0d0c20d82ad,0x9930d30d799a930d1ada90e909a98095,0x9dd0b7d030dc6f109930d2ad99079997,0xa4d942d1b3991183d72df2d0330d30d,0xc6dc6d113ddfb1100d160cc1d11db0a8,0x20d8bdd1b16e20d1d0cc6d11d0c18add,0x1dc1d090943dbdd4b11e09add0e1b20d,0x57f117743db1f7177747f7d950d3ad7c,0xc1f20d4d0c20dd9a1f3d0c791f2d0c09,0x77f80a80a67f40d]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_2 : List (List Nat) := decSt W_tab 375 [0x7b944f8fd8f8,0xb1fe9f60d502bc,0x7982d076a26e,0xb1fe9f60d502bb,0x7982ca2d4f1f,0x797994c447df,0xb1fe9f61ab8f05,0xb1f118fe49a5ab,0xb1fea0980f6e1a,0x7982d9e49afd,0x7979a47b93bd,0xb1fe9f60e1d2d9,0x288a27b74dda,0xb1f118fe49a434,0x7982ca3a295d,0xb1fe963b234635,0x79706f128b24,0x288101f8c136,0x79706f128b04,0x3b643f78043eee,0x3b643ef725133b,0x3b643ef7250a70,0x3b643ef72d9fb3,0x3b626020fcd13d,0x2a4fdf1d8c2fb9,0x4dcf59848c2f0eb,0x351e46ab09d1a,0x3b631d26ba9084,0x3b631d26c325c7,0x3b62605fd18d4f,0x2792cf7226362a,0x2792cf721954cd,0x288be9276009,0x1d08233598fcda4,0x2792cf7eabf9f2,0x3b62605fda1114,0x2792cf7eabf892,0x3b62602ee4a3dd,0x27927369f3afed,0x3b62602190dec8,0x3b626020fcd08e,0x27927441803ca1,0x3bba1761ec724a,0x3b626020fcd0e7,0x3bba1761dfa281,0x3b626020f0011e,0xa80fdee0511883,0x1d0826f3ad6c07a,0xa80fdeece3bda8,0x3bba175ec7c88e,0xa80fdeece3bc48,0x8a6e626305ac09,0x3b6491d7d64bc2,0x3b6491d7dee105,0x3b6491db038aaa,0x3b626020fcd13e,0x3e8bba63feb4b7,0x3b626021fa0c08,0x40eba4509bcd94,0x3ca6275959044f,0x3ca627079fc09a,0x3ca62707a855dd,0x3b626020fcd041,0x8a6c3129de144f,0x3b631ce7d9151d,0x3b631ce7d914f0,0x3b559faaff7341,0x288b3f6b96cf,0x3c40fbbf956168,0x3b631cf46bba15,0x3b559fb7921866,0x3b626020fcd0e8,0x3b626020f0011f,0x40f185e6e8b97f,0x40f185e6f14ec2,0x3b626020fcd13f,0x2bcb8f96ffe3,0x3b6264c8da2e53,0x3b54e78c008ca4,0x3b65b884f73cc1,0x3b62606f88cbfe,0x3b65b8d6b077b7,0x3b62d7d7522e4d,0x288a7967f348,0x288a2adbf761,0x28f8abc84e51,0x3b626020fcd0a4,0x8a6c30ac1f5828,0x3b626020f000db,0x8a79b71e62009f,0x8a79ade8f8f95c,0x1def06158c376,0x8a6c30ac2c2867,0x8a6c30acc25ba1,0x8a6c35540985db,0x8a5eb8172fe42c,0x2bdd599ee61fd25,0x1df1e72a41130,0x1df1e72aecbc2,0x1df1e6c657873,0x8a6f8910269449,0x8a6c30fab82386,0x8a6c30ac2c279f,0x8a6ca86282f6ee,0x8a6f8961dfcf3f,0x8baff7e4885bd7,0x8a6ca8628185d5,0x5e7f6cce7a00,0x8a6ca8628185f9,0x5e7f1e427e19,0x5eed9f2ed509,0x8a6c30ac2c390f,0x5e7f1b15509e,0x5e7f1e428f86,0x5e75e8d98843,0x8a6c30ac2c27a5,0x8c1522db2f5d7a,0x8a6c30ac2c282c,0x8a6c35536681ec,0x8a5eb8168ce03d,0x2792736891b2fd,0x8a6c30ac1f57dc,0x8c1522db2f54bb,0x8a6c30ac1f5863,0x5e7f1e35ae29,0x5e75e8cca6e6,0x1b03b88c7eaa,0x5f1712a16d87,0x5e7f2ac8534e,0x5e75f55f4c0b,0x1b085fd3a482,0xd8b22fa015d,0x3b626020fce1b1,0x3d0b52500005fe,0x3b6264c850ea30,0x3b54e78b774881,0x27927368ab72a1,0x3b62602109c020,0x3b62602109c061,0x3d0b5250000ec7,0x288a2ae8e73d,0x3b62602109bff2,0x2880f57fdffa,0x1b03b8a63e4e,0x28859cc705d2,0x1b085fed6426,0x3b626020fce1d8,0x288a27b75f3b,0x27927368ab6cc5,0x3b54e78b7742fa,0x2881021280cf,0xd8b2313c121,0xd8b2313c101,0x3e70c91c874275,0x3b54e78b5dc63b,0x2792736891f05b,0x9f517894150152f,0x3d0b52532d3c1b,0x3d0b491dc434d8,0x2960d364645cb5e,0x3b626021c683b1,0x3b6265efad75b6,0x3b5bb881d8043c,0x2799445f0c2e5c,0x3b62602d82a6d7,0x2792736891b2f5,0x3b54e78b751d88,0x3b54e7789923bf,0x3b54f9e36b3203,0x13d6d03c405723,0x13d6d03c405703,0x3b62602d82a6db,0x279285c09f5f13,0x15004ba0822824f,0x3e70c91c8739b6,0x3d0b524ffffd5d,0x4ab9cfc60dac465,0x3b6264b573087b,0x3b54e7789966cc,0x27927355cd90ec,0x2d218b54faa9cd,0x6cc2e1acc4bf6,0x27927355cdf023,0x3b626453eedfc9,0x3d0b5253206c52,0x3d0b491db7650f,0x2960d364638fb95,0x446510f8979784,0x3b6264b57377cf,0x3b54e77899d620,0x3b6262a550156a,0x288caf2f3cb4,0x2eb56f8b1509,0x4ab9cfc63fb335a,0x4ab9cf32e922c17,0x27927355cd4f01,0x3b6264b61e7445,0x5c03f564b20e5b6,0x288589e8e697,0x3b6264b572c691,0x1b084d0f44eb,0x3b626020f0003b,0x288a27aa7dde,0x1b03b88c7ea2,0x27927355cd4d8a,0x3b54e7789923a2,0x2880f57db501,0x3b54e77899237f,0x2880ef346194,0x3b54e77899238c,0xd8b1035a1e6,0x3b54e77899236c,0xd8b1035a1c6,0x288a27aa7de2,0x1b03b25ac2d8,0xe5637b958fd6,0x3c40fbc07afa43,0x3c44cbe303bc11,0x29221f4598a2,0x292218fc4553,0x3c40fbbf481956,0xf99f56e4979d,0x1d08233596d6fd2,0x13d1ac2d71a92,0x1d08233596d6fd1,0x13d1abc8dc743,0x3b62615505c1e0,0x279285c09d3834,0x3b642801518c8f,0x2897f4b8cfca,0x1b1ab7df2e1e,0x3b62602d82a5a0,0x1b03c51f23c7,0x279285c09d36bd,0x2881020e364c,0x3b54f9e3690cf2,0x3b54f9e3690cbf,0xd9d7b058b19,0xd9d7b058af9,0xe5637b9e2519]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_2 : LevelNA s31_T 7 s31_d_7_2 := levelStepA_fast (nl := 318) (nx := s31_x_6) (decHints s31_P 1187 [0xd20d8d1f1b141d20d4ad5e20dc6dc1f,0x2d8cddf2de90af2dbdd0ef2d2d0cd1f2,0x72d3d0ce1f8897f72db1f72d87f40d8f,0xd4d0c20d0e40d72d4bcdd72d790a72d,0xe43dabcb20d3b5ad40d10a20d40d20d2,0xe92e09e1d0983d5bcdd92d8e98dd83d0,0xebfd9db91c1d479c1d6a9b094b5ad4b1,0x77a7fd950d1a7f7943d87fb943ad7c1d,0x1d0e50db97b43d97fd9b950dc1d50db9,0xd7c1dc1d782d43ddddbbd950d50dc1dc,0x8ad50d1e78ad43df1fb97979fbf70ec1,0x9cd070d42d70d84f0a85d5786ad71797,0xadea8babaeaea1b2dea20dbaba1b11b1,0xd1470da1d6aeaea40d0d9d9ea0a11d09,0x11b7fa1d002f76d11502f81d388a1d81,0xdedd5a85a886fdf1d81db90c1d9812f,0x1000d0000d17970de970d0a000d8aad0,0xf2d4aeaebde7f0000d822fb2dea0a8fd,0x932fad0c0047b9ad70da4f06a9d0c72d,0x40470d06f6a070d70d0a80b822f00edd,0x1b10ba0b1447f3add30d981dc2dbd0c0,0x9c0dc0dea80cfeaea1eaea20d0eea1b1,0xf99137997333a908fa90cf5b1809a980,0x2dbddf0dba0a0a20dea146a9908f99f7,0x1cf118881cf1101f0ad11f7f72db1f8f,0xd8723c1b12e20dcd0c20d18f623c1888,0x82dc1d090943d723c4b142f1e1b20d20,0x2cfea107743d28f717752f73ad7c1d7,0x348fea838feaea120d0eea1b11b1000d,0x333a972fa938f5b109a9809330d58fa9,0xdea330c1b11b19972f9962f99179971b,0x68f3109a904f09a9ea868feab2d1ea20,0x936d9978f319977d950db3d99a936da9,0x9d6dba20dea0e0c88f174b11fd0c3cf9,0xd0eba98fbad6d68f3b2d723cbaba06d0,0x20d1edbae6d78f3b2d1b28f56d7e6d40,0xf10898feaea1b2deaea1b120d40deaea,0x9c2d09809a90381dc2d3e0c010c2d116,0x99779972b82d81d99a9c2dd6da93080,0x998f5b13a9809e1d809a999c2de6d1b3,0x94e0c30d991ed9913730d30d99730da,0xd68ff2df2df0df0d0985e0cea0a11d17,0x2d78f72d26d40db8f0a882f2be2d6911,0xd3b82f72d02db911d72d26d7c8f892f7,0xd2ba8fead2d111dea40d40d120d40d40,0x1d092ed92d82f3b95b92d92d36d36d92,0xb3d15b96a6a2eda9a8f5b169a9e1d09e,0x950dc2f150d1c2fb936db8f795b3d26f,0x50d3ed36d92f79b9b9b3db3db97d7d79,0x73ed9979936d95da2f3d950d50d0eb3d,0x9888be0c13cf7f2cfbd2ed99b2f991b9,0xba86f02d21d4ed36f314d11f341d70d0,0xd1d2d4cf120dd941d0a70d714dbaabf,0xb120d1f0c40dc1f88f27f9fd46f30d14,0xf33c40d8babaeaea1b2dbaea20dbaba1,0x14a72d72df2df2db2d0a0a882f0ceaea,0xbaba1b14aea8043ceaea1ea20deaea1b,0x3cba5f0cd1ff0df0d8babaeaea1ba20d,0x7db5dd8d0eba7f0c143c6f0ce1f26d24,0xd0986d8e8f5ad8e2fd8d82f38e2dcdd7,0xa41d72de2f86da8fa9d2de2d1adafda6,0x2d40d40d5cfbabab8f790a0eba80a0b0,0xd8baba15d8bd940dbaba40dba14d15db,0xdbaba26d8943cba02d2adbfd5cf40d5e,0xcf72d02df2fba6edb911d26d97f4ed6e,0x3cddd72d03fba92f79ba8cfbaba943c7,0xa15da2f340d5ed9bd14d15dbaba6cfe4,0x9d2d02d59d746d0bf2f09f1ed6adf8fb,0x40d0a20d153c0a0a20d41de2f46db2f9,0x40d20dd2d40d9bd8f40d10a20d40d20d,0xd9be8f40d140d20d20d40d40d20d89cf,0xb643cbad40d040d9ddb8d40df33c1ba,0xed3c2dff0c1a409c2d71d21f091a540d,0x19f79c2d8cfb94721d781d47981d81d7,0x971d2e0930d87ed1bf04156f101acf4,0xccf777bcf76d9d0c090913f001c09409,0xd92dc2dc2d83d7713f101c7421d1e788,0xd0980923f0949fd8d92d38e913fb5d83,0x2d95d09976d201c49f86da9a90e9a97e,0x33f082dc2deb95dd9066f81d81d14d8,0xed0eb9ccf4edb981db9301c9919f9d0c,0xd95d81d81d82d5b29fdcf401c59fc2d6,0x799759f99799c2deb95d882d33f14d82,0x23fbad009bf00acf10149f46d9999079,0x82d8]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_3 : List (List Nat) := decSt W_tab 375 [0x2792749014cdf0,0x3b62602d82a276,0x279285c098ef20,0x279af54018e2e9,0x3b6264cb1faf12,0x3b5bb881d192d4,0x145c196e112e,0x288a3761c9c0,0x1b1ab7dae50a,0xe5637ec2cebe,0x2792736892297c,0x2792736891cbbc,0x3b62602d82c01c,0x3be7f8abf5552f8,0x3b62602d82bfab,0x1b03c51f3e05,0x3b62602d82a0ff,0x279285c096c9cf,0xe55a4959c77b,0xd8b23095298,0x13d6d03c383e42,0x13d6d03c37e082,0x3b54f9e362bbe0,0x3be7f819996c654,0x28e55adce9141,0x3c40f299898cb2,0x3b54f9e362bb6f,0xd9d7aff39c9,0x3b54eaa38158e2,0x13db5898b6490e,0x113fa03bece3,0x288101f8c107,0xd9d7aff1e0b,0x29b575cb5aef,0x12712ac35c,0x1d173247eb27d,0x3c92831dc2c608,0x1e501779df7aa8e,0x3b641a24a9e205,0x1e438db10c8582a,0xa0e4e28b0549712,0x3b626020f89739,0x1e437210d170d5e,0x1e437211357c87a,0x2792736248da93,0x14b18e51d3f1e,0x18b4c1676c2b7cf,0xb1f179d7fd98e7,0x8acaa6885fa657,0xb1fe9634da28c5,0xb1f118f8008719,0xb1f16bd8b193af,0xb1e3ee9bd7f08a,0x282016906408ae,0x1d082339b8b4576,0x282064a7323d64,0x3b62c1073695b2,0x282064a7323c04,0x3b626020f8864a,0x2bdd599ee5db2a4,0x8a6c30ac27ee8e,0x8a6c30ac27ddd2,0x27927362489006,0x3b54e7852e258a,0x27927362624faa,0x13d70c23ffd21d,0x1d0823359692554,0x27927c8b7d28a2,0x13d6c7071e1f32,0x3b6260273983e4,0x27927c8b7d2742,0x15004ba081e37ce,0x3c40fd909618bf,0x16da86871bf3c95,0x1d0823391fd12ee,0x1d0822a5c940bab,0x280be3aedae010,0x14496f8c0f08b7,0x15004ba3d8d7bc3,0x3b62b307ea907a,0x280be3aed696fc,0x3b5535cb10ed55,0x14496f8c089bc9,0x3d18cf8cfe1f13,0x2a9cfaa9e7c9ab5,0x27927565c5f307,0x3b626020f0e5ff,0x1b03b88d6306,0x2792742a7e1b18,0x3d3a88a4fa152e,0x3b626589c3036a,0x3b54e84ce961bb,0x3b68a26b32e1fe,0x3b62609eaebd0f,0x8a6c30acaf0c10,0x5e7f1b153f52,0x3b6260217fb53b,0x3b626587f400a7,0x3b54e84b1a5ef8,0x279274284e8918,0x3b626020f06a9d,0x3b626020f06af5,0x288a2acf90e9,0x2880f56689a6,0x1b03b88ce7fa,0x1b091f901125,0xd8be2b66e00,0xe5637b95f1f0,0x5e7f1e3e33db,0x28859664be55,0x1b08598b1ca9,0x29506857efe87,0xe564a9553447,0x2d374a2d5c1b,0x3c5bfad093d793,0x448d88af24d467,0x3b62c0d240900e,0x3b62657388704e,0x3b54e836aece9f,0x3b62605fd17c1c,0x2792cf729a03ac,0x3bba175ebf3396,0xa80fdee0d1c762,0x5e7f1eb65d08,0x5e75e94d55c5,0x3b626020f08e3e,0x288a2acfb588,0x3b626020f08e3d,0x2880f566ae45,0x279274124d77aa,0x288646690f40,0x1b09098f6d94,0x279274124d7633,0x2880f5e6d982,0x3b54e835194d6c,0xd8bccb5ca8f,0xd8bccb5ca6f,0xb1fe9f60dd8881,0xb1f119d733e93a,0x3b626020f886a7,0xa3a401fbb153722,0x3b626020f886a8,0x869e676895f14e3,0x183d1736e590e1,0x5e75e8d52c55,0xb1ea681d2f8ede,0x2792736248c323,0x13d6c706cf23f5,0x3b63fa28934485,0x3b63fa28978955,0x2792cf787c6670,0x2b56e9401bb5d8,0x2b56e9465c8288,0x3b6262602986e1,0x2792cf722234c6,0x2795bdf311a977,0xa4e0293e0111e6c,0x27927362494294,0x1d082335a01847b,0x2793c37fc1e6f9,0x3b6261066ce605,0x2793c37fc1e599,0x4256fcb36ffbd3,0x4256fcb37440a3,0x3bbb42a694a4e7,0xa80fdee059f87c,0xa9c64519faa441,0x40eac74981b713,0x3b62d7d84f6774,0x3b626020f886a9,0x3b6261a0715ee6,0x3ca62707a1ca0b,0x3ca627595d4631,0x3b62d7d74de3f9,0x3ca6bef8e4be2c,0x40bb90f3823898,0x3ca6bef8e902fc,0x40bb90f3867d68,0x3b62602739524f,0x3b626020f8863c,0x3b63f9e9ba4847,0x3dad27f7f37e5e,0x3b63f9effb14f7,0x3dad27fe344b0e,0x8a79b289f70507,0x288a2ad7be53,0x28f8abc41543,0x288a3118796f,0x28f8b204d05f,0x288596642bd9,0x1b08598a8a2d,0xbce733bde3bd,0x93bfd342f1ff3c,0x5e7f1e3e3440,0x61dc201a59ea,0x5e7f20096506,0x5e75eaa05dc3,0x900f94a294734f,0x5e7f1e3e3441,0x61e0bacedd8b,0x8a6c30ac27ee91,0x8a6c30b268a9ad,0x8a6c30ac27dd5f,0x93c68fe106cabe,0x8b0e16cb23c32d,0x8a6ca8637ebefc,0x8baff7e48858f5,0x8baff7e48c9db9,0x8baff795f80c8f,0x8a6ca8627d3b81,0x201db46f79e1b1f,0x8a6ca8627d4ceb,0x5e7f1e3e450b,0x5eed9f2a9bfb,0x8a6ca868be0807,0x5e7f247f0027,0x5eeda56b5717,0x8a6ca8627d3bb9,0x8b0e142750f781,0x2841cf7955ca41,0x8a6c354d1d63e3,0x5e7a89cab291,0x1b08598a8a55,0xbce733bde3e5,0x5e7f2498bfcc,0x5e75ef2fb889,0x1b0859a41100,0xd8b1cca6ddb,0x1b1182762704,0xd94459c83df,0xe55eea4aca66,0x288ee507bc5c,0x1b11a82e1ab0,0x27927cb0ec234f,0xd946b5477ab,0xd946b54778b,0x145309bcfdc0,0x2792736262383a,0x13d6c72c86cd14,0x16da86cdd4545e1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_3 : LevelNA s31_T 7 s31_d_7_3 := levelStepA_fast (nl := 318) (nx := s31_x_6) (decHints s31_P 927 [0x2ed99a9387d30d30d8ed30d7ad869f1a,0x8f4b1e91e09e90953f71d1a090949f6b,0x4b10e09e1de1d09ecf54d79f0e0943fd,0x23f643ce1d0e1d30d76f30de1d8ede8f,0x931f30d0991130d11189f89f991b330d,0xd18a9f177d9d999fb9130d30d9bc2f07,0x3f5ed50d050d50d19930d30d50d7d950,0xd59ff2fd950db930d50d50d30d330d3,0x797743d7cf71707f779c1dc1dc9fc9f3,0x30deb3ed30d19f7930d30df3d730d777,0x82de43cbbd950d50dc1dc1d0e50d3379,0x43ff8f71797750d50d79721db977743d,0x86a18ed09f717750d50d77f3dd63c1e7,0xe1bcf2b53f153c141e1edd163da6f86a,0x9cf4cf186a11b12f41f7b0b70f4e1fb6,0xd7fc7db6f1e1b7d1b7d1b7d11b2b2beb,0x73c0a40c00df63c66d1b2becf353c11,0xca40c6f63c701c701c17f0cd173c000d,0x3913d112970d88c900173c289073c901,0xeaab04aea1f01c0a0a08a21bc9073c1b,0xd0a0a8babaeaab08ba10273cf01cf01c,0x794a21dbabafcfbaf2df2de94ababa71,0x9a930d8fcfeaab04aea180dfba72d72d,0xd990df990799930d9930da9fcfa90e9a,0x92a939a9330d30d0573c0011cc6f0030,0xdf39211c92d2db83d3939a93939111ca,0x1c99029989891dfa9311ca90f9a9a981,0xd289773c0611c0f63c511c001df9941,0x1fb1e16bd997b99811c99f9b0d99b0db,0x3d950d62d0962d8090963090900d160c,0xd09873cf2d09e91090971d762d997767,0x2d62d7873c72d779121d8973c7740d40,0x9096e9809e1db73c83d873c92d8e936,0xd62db9973cd9b9b950d7d950d6b73c8,0x6799950d762d82da73cbbd950d3750d5,0x7760d3ad99729600d701c66db73c9977,0xb11c9ad498ad7a7fb73c7ad760d99776,0x5a59c9c7f15912f119b7f2a02f22d22d,0x30f2000d0000d026d7f00daad00d6edd,0xd10d32f49e7f2a64f093d46fddda422f,0x709c73c809f9109a98cad2150c864d0e,0xc221ca9f900ea9d1d7c73c997217994b,0xf0ecb99d73c321c992039993939a9d73,0x9096f9809890989d73c421cc73c2f908,0x96809213d600dcb9977629989278980,0x7e73c997767299a0d23d23d09e73c809,0x62d9977673782d62d0962d8090963098,0x76299760d60d09f73c809096809200d7,0x2b1d240f274f200d000d2cf17f73c997,0xa0d4b7092df8094b1a9021c0924dcaeb,0x3df221c8090a9a939bb3972df9972199,0x989248f1993df321c992099993939a9,0x893df421c2df20972f21b150c898958f,0x9cb99776299892789809096098098909,0x3a700e9995d99a98621c39090521ca9a,0x24d8094b109a924dc3d090999dad821c,0xc809039a9a961da9a924d9978a179977,0xfa80961db21c998a03a9912d9961da21,0xd9fc21c39cab91a92ddad92d89809096,0x5d25d025d0d9ff21c80901a4dfa9d21c,0xc9970b90e99dad131c3a7a22d25d95d9,0xc2fd9f331c89709ca2ed24d24dd9f231,0x7ed8]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_4 : List (List Nat) := decSt W_tab 375 [0x16d9aefa06ba2bc,0x16e72c7ff508a7c,0x1d0822ec81a14f7,0x3b626020f885bf,0x1d0822a2724d209,0x1d067344e66d046,0x3b54e785142ffd,0x1dc56c09acfe6f,0x15004bea91387fb,0x27927c8b344e3e,0x14ff7416c39e64c,0x13d6c7263da72f,0x13e431f8450cf0,0x3b54e78514fb28,0x13d6c707f8fd98,0x27951837eff383,0x16da87606311bb1,0x16d9af8c957788c,0x16e72c7ff54cf4c,0x44c37da28f4de7,0x3b59b044a4f93a,0x1d0823362cecd55,0x1d08237f105eac7,0x3b62602739526f,0x1d0822a2d7b053d,0x1d0673d7752a616,0x3b54f0ae0005cd,0x27a6a685f5bda7,0x3b691a3ddebf42,0x21bdd57b3d9c,0xe56384ff50cc,0xe55a4f964989,0xd9465050076,0x3b54f0af23dcc8,0x13e433a3c57ef8,0x27927362cd64c0,0x3b626713ded785,0x3b626710db8fc4,0x288a2ad0497b,0x1b0aa876e7b0,0x3b5baf4c688ba9,0x1dc56c036188d5,0x3d18cf90029327,0x1b085a0f5aaa,0x2a9cfaf0a02a401,0x3be72045033096b,0x3d18c65a998be4,0x27927362cd6349,0x2a9c231cd2900dc,0x3be648bb44eb3a9,0xd8f7ed143ea,0xd8b1d35b785,0x279273624900a9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_4 : LevelNA s31_T 7 s31_d_7_4 := levelStepA_fast (nl := 318) (nx := s31_x_6) (decHints s31_P 158 [0x10d29f7accf10d7bcf29da13fd4d819f,0x59f831c33f731c23f631c49f9ed39f29,0xd999b93d931c39000d163c7adcf2910d,0xcd9fcb99a939a31c61d61d3a05d25d05,0xc31c09912d3961dcbd21cfa061d8a31,0x31c7a22d25db9d31c12d3a61dab25d8a,0xaf2dbaba71dbc0c6969f25d3a05d61dd,0xca90f90ea930da9383cbaf2df0df94ab,0x9c3d0953f80d8ed5df43f92d30da9383,0xf90d8ecf09fa5df809091980d79f8090,0xd362d62d50d8b9f74b6a9f7583c7a699,0x71990dd63c9977df762d82d6dfbbd950,0xe63c195df997]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7 : List (List Nat) := ((s31_d_7_0 ++ s31_d_7_1) ++ (s31_d_7_2 ++ (s31_d_7_3 ++ s31_d_7_4)))
theorem s31_l_7 : LevelNA s31_T 7 s31_d_7 := (LevelNA_append (LevelNA_append s31_l_7_0 s31_l_7_1) (LevelNA_append s31_l_7_2 (LevelNA_append s31_l_7_3 s31_l_7_4)))
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 1013 = s31_d_7.length := by decide +kernel
def s31_d_8_0 : List (List Nat) := decSt W_tab 375 [0x3b626066238a58,0x3b62606623b7c1,0x3bd511d8a1b446,0x3b62606000b970,0x5e7f1b447cbf,0x3b62606623644d,0x288a27dded48,0x288a70028b94,0x3b626066236449,0x28813a998451,0x1b03fdbfe2a5,0x3b62605fd1f257,0x5e7f1b15b5a6,0x288a2b7ce5f5,0x3b6260219dbeaa,0x2880f613deb2,0x1b03b93a3d06,0x41e4542e361d8c,0x8a6c32a956f3b6,0x3b57d1650eb322,0x27955d4242dd42,0x39f80e4574d8c913,0x8a6c9a925fb04d,0x8a5f1d55860e9e,0x3bf007c0daf453,0x282d939e0f1e73,0x3b626020f885ae,0x39f81b5d6c6fe336,0x3b54e785142fec,0x146b1f7b43473a,0x146b1f7b43471a,0x24ada481cd22a,0x27930b4d4c8921,0x24adab2fb5a58,0x5e7f85f3cd09,0x288a2ad7acc2,0x291d816820b7,0x1ba0448e7f0b,0x9e2ea96fe9001c,0x9e212c330f5cf7,0x3bb358c0526b37,0x3bd5491f2fd303,0x3bb358c0526b43,0x28c62ed88c39,0x3bb358c0a839ef,0x5eb661d29b7c,0x3bb358c0526b28,0x28c16e6c14c9,0x28c16e6e3ff3,0x28c16824eca4,0x6bfc57eee980,0x3c92226ccf956f,0x295985690057,0x3bb358c052685b,0x9e2ea4cf13e854,0x3bba4e9f359952,0x3bb358c3c89be4,0x3bb34f8e5f94a1,0x28c62f2180f9,0x3bba50fab27997,0x28c62ed88f2b,0x28c602d96db2,0x3bba4e9f35649b,0x72f236d1e2f5,0x3bb476385115b4,0x35bf6b841d88af7,0x24b118eda28c9,0x3bb35941786075,0x3bb358c0526861,0x9e2ea536a94c7a,0x3bb4763e9a6902,0x28c231961ff6,0x3bb3592d47393c,0x24b118f231d8b,0x5eb6621b903c,0x3bb3592b30f08f,0x28c16e6e3d2f,0x28c1d30371e4,0x6bfcc2cd6ec0,0x296755868b3a,0x3bb358c0a83ce1,0x3b62609eaec2fa,0x28c16ea3defc,0x5eb6620a65b4,0x5eb661d29e6e,0x5e7f1b15453d,0x6bfc57eee6ba,0x3bb6c398956d03,0x3bb6c3924c19b4,0x28c16e729071,0x28c168293d22,0x6bfc57f339fe,0x288a2ad7b8aa,0x3bb358c37b625d,0x6bfc5b17e0b7,0x2880f56eaff1,0x3bb34f8e1259a4,0x6bf325aed7fe,0x1b03b8959337,0x6c867f5d7e7a,0x8d5221f452a07a,0x8d5218bee99937,0x466746155c6920a,0x5a09a93446678aa5,0x3d773c36cd1362,0x1485b21c555f8d4ceb,0x3b62e10cbb5b9a,0x57a51d240fb8a447,0x3bd511d8729c9c,0x2ff444194dc8c0a71,0x20bc98fc1c88242,0x3c55379a8eb1d5,0x56fd1ad0bd401b03,0xb1fe9f60e1f893,0x3b62c0d1cbc233,0xcad84b38ed191860,0x8a6c30ac2c4d86,0x3b626020fcf60a,0x3b626020fcd043,0x3b62602127ba47,0x3b62602dba60e2,0x3b6264c86ee481,0x3b54e78b9542d2,0x56fd1ad0528c571c,0x27927368c96cf2,0x56fdd7a4ff0151b0,0x2ff444215c51d13d6,0x3b62e10cd7236b,0x56fdd7a4ff4a1792,0xb1fe9fb8d9aef6,0x3b62e18a6d2b22,0x56fdd7a4ff011a11,0x3b62e1098df6a4,0x3b62e109968be7,0x56fdd7a4ff011a0f,0x284f48153e2fe5,0x288b1fff1b9a,0x6b133a1191159,0x3bd508a63701ae,0x2ff444194dc8c37da,0x56fd1ad0bd40486c,0xb1fe9f60e225fc,0x3b626020fd2373,0x3b6260216a3f16,0x3b62602dfce5b1,0x56fd1ad052cedbeb,0x279273690bf1c1,0x57a51d240fb8b5db,0x2ff44b446940193c3,0x57a51d240fd46c18,0x3bd508a6861bae,0x57a51d2410017bbd,0xb1feedad1d31b1,0x57a51d2457fb2fb8,0x3b6260693f816f,0x3bd51223e266f8,0x288a731ea8b9,0x57a51d248d6a73cf,0x3bd6cbdc23dbb0,0xcad8bdeaa48ea1b2,0x8adee263a1d6d8,0x57a9545045f6d5b2,0xbfc5f51e4c6aed11c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_0 : LevelNA s31_T 8 s31_d_8_0 := levelStepA_fast (nl := 1013) (nx := s31_x_7) (decHints s31_P 4113 [0xd69691d91fdfb69a2d69696a91d1b91d,0x91d839d69a2d857d69829da2d8b75d37,0x696903d03df31ca3df31cf31c6aa3d6a,0xd49d03da3d03da3da3d03d56d1103dd9,0xe7d6a91de7d91d32de7de7d68d844da3,0xde3d69885bd32d432d40e32d03d5b37d,0x6aa1d6a91d698888bd32d7bde7d1d9a6,0xe0d4e0d4e0d29d2fdfb69a1d650c6969,0xfb6903de0d69d693bab69691103dd90e,0x3d7e1a6d844d47d4e1241c11241c1b6d,0xa91d1189d03da8d44d118bbd2e144d0,0x2e11d1d914ffb69cbd341c0a341c6a6a,0x11dbbd0a0a20d40d4b49df0d67d11d0a,0x9aff0d5fd0a341c0a0a11d11d883fd0a,0x40df0d69d5e0a0e11d0a2e11d20d40d8,0x887fdf0d0a0a11d2b411d98d20d40dbb,0x7b3ee909e1d8bdeb0e691ade69ebd40d,0xd9fd09fbd7be9e94b3fd690b469a8d09,0xfb6944d4bfd7903d03dafd6a91d91d53,0x7b2e799bdcb53db9b97b953d53d1d9d9,0xcd753db9b8d6b7999db989d703d844d,0x3d2b04d53db97cfd50d86b791cd7903d,0xb97404d750d2e79750d44d39d753d775,0xe1fb11fb1fb9e12cd7fbd6b79795bdbd,0x115b4fd1141f1db6d2e17b68df1d06d1,0x1c6a4a8e9f692ae9f2a91d2b1b9fdf1d,0xd641c6988dab69691188dd9e0d4e0d64,0x104f88d111e04e109e13cd88d6988de0,0x71d0e6980dde69115cd88da9d04f004e,0xd0969692a69a9d09e1d1ee90e09aed69,0x6a4a2a91d91d53defd09dfd79de9e9ae,0x7979788d21d1e90d1d9d988d6979d479,0x90dffd79d798b90d5cd788d50d79d88d,0x7904d04d76cd50d879d797978b90d53d,0x4d750d1e79777f6d04d21d04d1e90deb,0xfb7e1b9d7dfd79d7979f6d790d90d2a0,0xb8efdf1d001e12a1f1d3cd1e02e107e1,0xf9f94c901d70d4a01d5a2ada5a01d5a0,0x2c01df95aa41c5a65901d01dc92af92a,0x13d011101d6101d29019211011119828,0x4d7901d01d201d01d2901d01d101d01d,0x7cd01d84d798b90d2a78a01d10d221d8,0xd0112a33d24faa01901101111973d596,0x1d201d33d1aa3cdb6da0d1197cd9a33,0x1d209a9d0909a8d8090901d2b090901d,0x1901d2901d01d0901d09809091909090,0x97719777201d75cd7789d997701d9977,0xc41c1ed4d01d201d01d201d01d701d79,0x4d10d4983df7db5ddfd83dc41cfbd83d,0xb0e094b09c3dfa090910f83d83dc41cd,0x9809091949098909efd09099fd809094,0xeb2a79c9f91b2970d4a2adada01d10f0,0x1d79bfd79f6deb90d9b90d01d79bed6,0xbb8d7134f197a134f01d01d798b90d2a,0x78a201d10d2921df6d01d292901d7aa8,0x8b90d01d791cd79f6d3b01d793b1e01d,0xd4b01d0e7a2901d01d7a8a7abaf01d79,0xdf41c8197a201d14d6cd82df41ccfd82,0x72cd9977a7a777baf7a8a77701d82d82,0x111f9f91e110f799771910d77cd7b9d7,0xe1192e6f9f96600f9f96611f9f910166,0x191a0d1159a0d59616623d23df9f9001,0x112a9a9aa0d1919a0db1d1e01e104e1,0xf9f91e1f9f9104e10ef92e1899a33d,0x101e13e24e120f23df9f9004e10ef911,0x11228cd13d005e14cd22112200112211,0xd093b090e1a0e093b091a1a8e80daef9,0xb82c09cafca1a1aaed0980d80d2af98c,0x77784d7b9b90e90d2222e90d222496e2,0xfcbb9b9f6d790d90d2a220f784d70eb9,0xea0d1e02e109e1a0d11a0d6e1c82c7ca,0xfa09890909c82c89b82c33d001e12a10,0x980909a94b09094b0e094b099a4b099a,0x197aaa719197a8a1e709898090919490,0xb997719297c82c789799779977a77a77,0xa2da2d355d36931d96aa2deaf3daf37c,0x2d3332d33330fa2d33a2d844f3a2d693,0xf1d96a91d3369864f332d332d5356a3,0xc1010106a050fd969d98faf32d3332d4,0x99b5a5a0e6900860f094fd9000acd151,0xd1e9b5a9b0e5a699b0e5a698b00dacd6,0x699b5a5a699b5a5a8a4f699b5a5a1b91,0x936a090f3d9fb11080803c4fd9c9d00d,0x33110113e010101e30033d90a0f01006,0x9b0f6a6aeb01011e3008bcd111001003,0xaea94f0a0a40fbaba54f1d96a0ad4f36,0xd6aa5da5decd0a8e4fa5dbcd0aa4f0e0,0xe0a80fbaba8e0aeac0f0a0a0ddbabafc,0x1ddbaa5da5d6aa5d0a0accd8babaa0f0,0x1a1a69369691a693693ddea0a0a2ddba,0xe4f6a691a1a3336e1aa960f1a1a33369,0xd3b96933b93b933d9da91a1a331a1a4b,0xdcd6aa7db9b9338eb99970fb9b92e391,0xf1105f010101101e9d3bb9b933b9b94b,0xa1100c9d30d30d113e0100bf30d30d30,0x1d5a8df31d01e9d30dd9d30d004becd6,0x5a31d8df494931d31ddb22200d31d5a3,0x25adb2200d0e8df5adb220e5a82bfdb2,0xf00d25f0e5adadb22292db22db25adb2,0xd6a351cf9d00d835f5adb225a5a8df8d,0x1d31d2e1a1192a1a5b292931d51a4931,0x1451c8901914dd1a391a1a351c5391a3,0x8904dd451c809a8900010f9d8915faa0,0x190e5a49b0d5a5a4931d5a97d551c089,0xd1ab0d4b4900db0d5ab0d5a00d551c5a,0x1ac3d651c51ab0d091a81ab0d21a09c3,0xd7a29bb977a8197a52d297ac3d1ab0d,0xc31d0e5a7a7ab0db97a851c5b9b97b99,0xa5a49490e5a31d00d951c49495a5a951,0x51c951c49495a5a49f9f49d0f00d31d5,0xdb51c5ae0f00d49495a5a55f31d5a5a9,0xf5ab51c5a5a194900f5a4931d0e5a97,0xf50c39395a5a39398e5a00d00f5a00d0,0xf50c295a39390e5a93d5a39390e5a00d,0xe5a10d6e5a5dd00d39395a5a39cbf50c,0xc51cc51c29bb1eca3e5a00dc51c1eca2,0xa00d499a5a00d97d00d6ddcb1eca5a5a,0x9a9a00d00d199a9a1e00d9df00d499a5,0xdbb9a9a00d00d9dfbb9abb9a00d9df,0xdbb1e9a00d9df9a9a00dc9d9df9a9a,0xa5dd00d9df9df299a9a199a9ae0f0e9a,0x31d5a4b4931dced31dab9a9a6ddbb9a9,0xaced5a75f498b2e4965f00d31d195a49,0xf23d31d31d11e01e104bf5a3bf4931d5,0x1011123d31d31d04e1d0f23d31d31d65,0xe10e23d31d00ae1d3dd3d31d1e11e06e,0x2a1185f2a0d211a0d22a12a11806a101,0x2931d2a80d51a6aaed1122b31d01122a,0x1d31d81a1a0931d1a119194b492b1b29,0xdca81aaed2a80d3b0931d0e80d55fca3,0x4bfaa11e01e1018911194c2c19195f80,0xed25a1898995f012a11e0f899a7b1919,0x5bfa0db5feb22a5f225a55adb26acedc,0xeced31d0e5a6bf5ac5f2f0f5aced5a11,0xd5f00da0d5aa0d3e5a31d00da0d5a5a0,0xf5f31d5a5acedced5a5aa0de5f00da0d,0xa0df9ff9fa0d21806a1006fa0d5a5a88,0x31d2e11e06e1011101f31da0d02e1a0d,0x12211102e126f23d16f31d005e14ba5f,0xaaed1e122811f006e1b5f222e122001e,0x931d1a146f2b4b49494b0e4931d51a6,0x80d0b16f0931d31d3bf0f31d31d81a1a,0xd31d56fca1a1a09aed8bf80d21f1aaed,0x90980d80d093b091a1a09866f49ca80,0x1aaed092a1e80d36f093b091a0e81a1a,0xb92224922493e286f0980d80d76fca1a,0xf701f7b90e90db9b97790d90d7f6d7b9,0x1f790d90d3b21fb9b9f6d72a20e90d26,0x4b6bf891111e04e101e196f11abf3e13,0xc2200d90ff51c1131f893b8bf00112a1,0x900da6f00deb221919f51cf51c00df51,0x51c22e19da192191929241f2285f2191,0x5d22d080191988d6feb22b6f00df51cf,0x93922d061c491e0393980b6f3922d3aa,0x111cacad6fca7a7a806a10491112a003,0x1f221e122001e1221110117aca7a0149,0x1e12211102e122e6f31d001e13e21114,0x9398e01e1228cbf004e1f6f221e12200,0x3a3939161c20d296e0393a3a1e03a3a3,0xe1cad0dd0d111e04e10111196e11e03a,0x1e04e10111198e1d0dd0dcaca0011291,0x4900f11aaaa89890011291e189aaaa11,0x92a80d80d0949280d091a09091a80d09,0xa77b98197a2910d361c0980d0900f1a0,0x391a1a790d700fb972a0e90d27a90d77,0xe39a9660c1a1a39396e1a39390e1a2e,0xb951fa91a1a395b660c660c491a50e1a,0x60cb9b939396eb90e9b93d3ab92e3ab9,0x393b860c860c29b950eb939390eb9998,0x20d461c20d461c8e071f5e061f3bb9b9,0xd51f61d461c20d19081e05dd61d12d00,0x1eca1a1a09ca80d80d496e80d0061f12,0xd4980d3b093b090e1a0e093b091a1a09,0x1a0e09894981f09caca1a1aaed092a80,0xe098909c3d09098094b099a80d09892,0x4b0909898909c3d0e098909098980919,0xe098909d9d561c09899a899a9a894b09,0x898951fa9561c09199a490909a989890,0x9b97d0d7a0ed0db9b97d0d6e90d81f09,0x9f6d72a10d2910d77a79bb9b97774b7b,0x8197aaa90d7277a7772977dd7cacab9b,0x7a7777aaa77cb997197777a777a77997,0x9777897e9d661c197a7a2eaa7aa777a7,0x98961f99661c7193b297731f89799898,0xdd24db4d1e02e101196e191f7e17dd78,0x9105f761c7ddb4d81f24d00111912a16,0x91989aaaa1019190aa0891119191aa18,0x2919aaaa898971f0761c11919196f7b1,0x3d0e0980949092b094909490920991f1,0x7a090923d8090959094924909092809c,0xb9977a77799710d7a7a7cb8a2919197a,0xd23d20e23d775b9977597292910d7724,0xd92d92db5d861c861c92d1ed4d23d223,0xd334adaf92dead92d861cd4d10d4983,0x3433363d4a4a36a91deaf36bd1fdc0dc,0x817f3388ebf1d93335da4d8dd333a1f4,0x937f4a4a693327f34a33694ba2de8d4a,0x5d33699dd32ad3e4d1e337dc0d31ad36,0xe8d55d55dd955d75da2d8b1f3388add5,0x2d55d55d867f55dc1f0e55d6957fe8d8,0xd1fa2da2d3a2d355d3330b7d33a2d35a,0xba2da2d5d9a2d55de4d004acdda2d338,0xa2da2d85ade8dc6d2adc4d27f1d9a1f0,0x7fc0d30ba4d3c0d3329d69a2d888897f,0xa1d9b7f3389adc0d8ad335ad3357f33a,0x33112f33347d1d9c0da2d87f55d55d14,0x3d691b91d6ae7f338888edd3c7f355d3,0x2f4a5b8ada2da2d55dadd69691d9ebfb,0xdb4ad61cd61c0e4a6a91d80cf69a2d83,0xad7fc0d3b1b3b47fdb4a44f57d1d94a3,0x67d0a2e4ae4d0e4a81cfc0d08f4a32f4,0xf08d4a0ed4a6b4b3be1fea4afbf4a54f,0xd5a2d828fe4da2df4f723ca2da2d8842,0x2d4a6b02f55dbdd94d37f076d07f7ba2,0xc0d3331e69c0d69c0d698838f08d08fa,0x3d4e358f34b42fc0d694a3f1f367f3a9,0x2f34b1b1b0cf4a7b77f339950d39db95,0xd1d9878f55dfb17ad55d1d968f4afb17,0xb1bf7f4aab5b3adf1d1b7f2c30d30f06,0xf3694a369691d9d998f18d88f4a884b1,0xd0863fa8f36918d81ed693318d30b463,0xd18d63fc4d88fc4d27f18db4f5d91b18,0xdc4db8fb4f18d43d418d1d9d9c4d1bc1,0x313363f363f63f4a3696918d92f43dc4,0xdc5d471c4adb4a1b63f36963f8a2f69,0xba0a41d1edba0a11df0df0dc0dadf4ac,0xd471cf0dc5dbabb40df0dbaa2ff0db8f,0xfc2fc2d41d418d2b18db4f2edbaf0df0,0xdc2d01b881db2f94d94d37fb4f5b4fb4,0x3f92f6916983edc2d94d94d471cb4fc5,0x1ad30d1d9f1df1d30dfb1f1df33c1d96,0xb2edf1dc5df1d30df1d30d045da8ff1d,0x3c4a34a694a696935e694a30df1df1d0,0x69693331e69243cca0c143c333696904,0x1010110108e8f336969d8fca0ce2f4a,0x3005cf4a010101033113e01034a34a11,0x187cf3f2f4a4a885ed30e4a56d4a011e,0x3da3d5a3d5d9a3d0143c04a5a3d1043c,0xbc1d0bc1d5ed11c1dd9243c1bc1dc1da,0xf31c91d6aa3df8fc1d43de43cc1da3db,0x3d6cf01b3dd96969b3db3df31ca3d91d,0xe4a153c836da3d09fb3d4ab3da3da3db,0xa4ae2ff0d4a4aba49d0a4a0a0e4ad5d0,0xd9cfbaba0af4a09f4abae43cba5cfea4,0x5a3d5a3d353c81dd5da3df4d81da3da3,0x4a81d81df2f0081d81dd8f881d81da3d,0x8f1d9e8f119ffb17ed81dc2d0af81d7b,0x1d0e30d68d030d1d930dacfd930dfb1f,0xd30d0b9cf30d153c4a30d30d5b643cf,0xd463de4d31d9d93ccf32d00813f04a3,0x49f332d339f32d29f32d341e34a32d3c,0xc1d5ed2ad32d5d932d033f32d40ded38,0x2d1d9d943f32d32d69fe3dc4d886b13f,0x91d5bd3339dd332d88888ed32d4432d3,0x374d59f33c0d434e4d3c0d34a33c0d6a,0x85d64f78dc9f33c0d8899f33c0d331d9,0x8888cbdcf2ea4d29fd63c3943c9dd42d,0x4f42d342dc0d77d42ddb42d85d888888,0xa73c42dc0d8bcfa4d3973cc0d42d85d7,0x73c3b73cc0d8dd3163c42d33fa4da4d3,0x2d88383c3d9fc0d3df42d88e73c85d8c,0xfe3d1e63ce3d3334a33e3dc0d6dfd903,0x1d9dbc73c32d69f0a83ce3d983c3387d,0x3c3d83c030e5d33c83c3331d93a6d1fb,0xb43fb7d38393c3388093c18e83c3cbf6,0x593c693c173c32d0593c3b]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_1 : List (List Nat) := decSt W_tab 375 [0x3bd511d8727f5c,0x57a51d240fb87e3c,0x3bd511d8727691,0x3bd511d87b0bd4,0x3bd511db9fb579,0x3bd508a636ae36,0x57a51d240fb87e70,0x3b626020fcd027,0x57a51d240fb87e3a,0xcf94c725f59410,0x3d3a88a4f9bbd3,0x20bbc0952b329d1,0x56fd1ad07b3e41e4,0x56fd1ad0c6ae298c,0x3c55379a8ec369,0x797994d14f49,0x56fd1b2c5be94661,0x577d983bca210a17,0x8a6c30ac2c5f1a,0x3b626021417a13,0x3b62602dd420ae,0x56fd1ad052a616e7,0x3b6264c888a44d,0x56fd1ad052a616e6,0x3b54e78baf029e,0x2ff4441951b6098ed,0x2ff44994c1a4e5067,0x3b6262634e3376,0x2ff444194dc8be466,0x20bc98fc1c85c37,0x2ff444194dc8be463,0x20bc98fc4f59b1f,0x2ff444194dc8be462,0x20bc9868f8c93dc,0x58b9bf7df6fa1e74,0x3c91eb2c5956d4,0x3b62c0d1e78a04,0x8a6c30ac481557,0x56fd1ad07b3e0a45,0x3b62602118b510,0x3b626020fcd014,0x3b6264f12097a8,0x3b54e7b446f5f9,0x279273917b2019,0x3739d82d0ba0c,0x56fd1ad0c6adf1ed,0x3b6260214c34a8,0x279273dceb07c1,0x3c55379adbd3ed,0x5f24e2bef86a,0x3c55379a8e8bca,0x292fef5868f3,0x292fef632385,0x292fe919d036,0x10ddb322b0a22,0x56fd1b2c5c320c43,0x577d983bca69cff9,0x56fd1ad0bd3ff4f8,0x3b62602145c4b5,0x56fd1ad0bd3ff4f5,0x3b62653322825b,0x56fd1ad0bd3ff4f4,0x3b54e7f648e0ac,0xb1fe9f61043057,0xb1fedb424b232d,0x5ebf973ba894,0xb1fe9f60e1d288,0x7982d078b7a5,0xb1fe9f60e1d285,0x7982d0837237,0xb1fe9f60e1d284,0x7982ca3a1ee8,0x797994d117a8,0x3b643ef725132f,0x351e46ab0a5d9,0x3b631d26ba9943,0x3b62605fd18486,0x56fd1b2c5be90ec2,0x3b62605fd17bbb,0x3b62605fda10fe,0x56fd1b2c5be90ec0,0x2792cf72262496,0x3b626020fdc19b,0x3b62602190e787,0x577d983bca20d278,0x3bba175ebf3335,0x3bba175ec7c878,0x577d983bca20d276,0xa80fdee05de84c,0x3b6491d7d65481,0x3ca627079fc959,0x8a6c3129de1d0e,0x56fd1b8872035756,0x3b62609eaebcc7,0x3b62609eb7520a,0x3b631ce7e5e4b9,0x3b559fab0c430a,0x3b626020fee3a5,0x8898e9f827150d514,0x5d401ca6acc4c79,0x40f185e6e8c23e,0x56ffafc450c234db,0x3b642356e9f4aa,0x3b642356f289ed,0x3b626020fd3f3c,0x3b62606f88d4bd,0x288a7967fc07,0xcad84b38ed18f255,0x8a79b71b419180,0x8a79b71e6ed068,0x8a79ade905c925,0x8a6c30ac2c96c4,0x1df1e72a419ef,0x8a6c30fab82c45,0x5e7f6cce82bf,0x5e7f1b1547d5,0x8a6c30ac2c277b,0x5e7f1b153f0a,0x5e7f1b1dd44d,0x5e7f1e427df2,0x5e75e8d976af,0x1b03b8994e73,0x3b626020fce187,0x288a27aec9e6,0x288a2adc08ce,0x3b626020fce183,0x2880f573018b,0x1b03b8995fdf,0x56fd1ad052549d2b,0x3b626020fcd01d,0x56fd1ad052549d6c,0x3d0b52500005f2,0x56fd1ad052549d77,0x56fd1ad052549cfe,0x3b6264c8372a64,0x56fd1ad052549cfd,0x3b54e78b5d88b5,0x56fd1ad052549cff,0x2792736891b2d5,0x3b626020f00054,0x3b662ba0980ebb,0x3b626020f00095,0x3d0b524ffffd33,0x3b626020f000a0,0x4ab9cfc60dac43b,0x3b626020f00027,0x288a2acf2771,0x3b626020f00026,0x2880f566202e,0x3b626020f00028,0x1b03b88c7e82,0x29221f3ae6cf,0x13d1ac2cc68bf,0x3b62602d82a54c,0x288a3761cc96,0x3b62602d82a54b,0x288101f8c553,0x1b03c51f23a7,0x3b626021c68c70,0x56fd1ad05254989a,0x2792736891ae70,0x3b6265efba457f,0x5c03f564b2db57f,0x28859cad4606,0x3b6264c8372600,0x1b085fd3a45a,0x3b626020fcd044,0x3b626020fcd004,0x288a27b74da7,0x1b03b8994e6b,0x56fd1ad052549723]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_1 : LevelNA s31_T 8 s31_d_8_1 := levelStepA_fast (nl := 1013) (nx := s31_x_7) (decHints s31_P 4276 [0x32d56a32d32db3d6cfadd91d6ae7de7d,0x2d793c63d1d9093ce3d69ab7b99f32d5,0xc93c63dcdff73c0a4a34a63d888893c3,0xacdf0a41dcdf39f0a11d40f7bd3ba4a3,0xdf793c63dea40d8b7dff0dbb7b4b8ed0,0xd5b41d481a3c32d4b32d32d888d93cc,0xc94dbb7bb9f81df2fbdd532d32d3a3c7,0x36936938884a3ccdf32d63d076d8b883,0x63da9e1d3353fe93e971d1e31a6938bd,0xce3d34a38aa3c334a388a3c35b3b893c,0xd3bb1df379f7937921d3b953d9bdca3,0xcc71c4a363d38da3c35b3b993c63d995,0x969fa3cc0d470d70dc71c3ba6a91d773,0xfc71c49fba7cfb1ffaf59d1d94a0b3c6,0xfb1e3d82b3b0b5b3ba93c63d8b983cec,0xf87dfb184b3ce3d3b3c1d9e3d5df89f0,0xbc9f0c7d045dc7d23f30d03f3ad1d90b,0xa91d50fd91b3b0b5b3bb93c63df1dbba,0xb3cd90ad48b3c41af886b3c63d04ad96,0x888cb3cd901bdfd9bdfd9698ab3cc0d9,0x694a081c3c04a4a00fb1006b3c001d98,0x3c33b7d0108073f07b3c1af4a073f069,0xfb1fb1fb1d900883c3cb7d073f12e08b,0x86c3c13fc6d88fc6d9b3c2efb11151c1,0x73f188888c3cc6d0efb173f173f173f,0x1107c3c694a69acd06c3c0c0ddc3c4a,0xa08fc3c0ec3cd90073f1000bdfd93d90,0xcb3c4af0d4a40d94f40d0a4a14a14a14,0x40d81d3cfad4a40d04b8c3c40dac0c5b,0x2e0db3c81d94d76d0080103d3c101101,0x69c0d699c3c69c0ddb4a084d3cfad76d,0xce1dbc0c4c3ca91beb3c3e1d60fe1d1a,0x7d3c34ad9e1d0b1b1d3ce1de1d03bac3,0x6b50d8d3c350d50d3b4b4bfb3c370fd9,0x50d50d0cc3c50dcc0c992c3c30e50db9,0xa9d3c00dc0d131e0d057f150d81b2d3c,0xd10bd3c310404098fd94a06a011ad3c5,0xc180a4afb110dd3cc0dc0d0cd3c001c0,0x41d20deaea0a11dea20dd940d4ad9ed3,0xceaea8fd3ceaea18baeaf0dcd3c0a80a,0x1a69809c0d692e3c69c0de967f1691e3,0x9fd3c5b1a93a9e909e971d090ea91c3c,0xb39979999915e3cd94e3c8ba9a93e3ca,0x7921d799992c3c77fb953d738886e3c1,0xc0d435a99993e3c990e3c9913dd3c797,0x4335a4346933363d4a336a6b5a35a5a4,0x3e0d698be3c335aae3c5a1d93335d45a,0xe3ca1d330ee0d4c0d3c0d4e0d4de3c33,0x31e010333e5d30010fe3c33e0dc0de,0x4a41d1edfb4ac0de4d4a70d033080f3c,0x1e0aea40dae3cba0e0a11d2f3ce4d08d,0xd70d4a6a91d884f3c0a3f3c0a40bee3c,0x1f3cc0d1ee982f1ae91d9c0d345b69c0,0x91a1e0b40b469c0d87f3ce9e93f3c1a4,0x9f3c3e9e94f3c0b43e9e9a9c0d3371d6,0xb5f3cb940e799950d321d379b9b93e3,0xe3c30da8f45d0bd0010bf3c001ddf379,0x10101101089f3c00b6f3c04fe3c000c,0x11e3008cf3c010101033113e0101e311,0xd0af4a41dcf3c39ffb4a0a3d5d4a70d0,0xba0e0adf3c8ba40df0dba2e0a11dbad5,0xf1e01030d0d930d01ef3cbaba0aba0a4,0x30d30d030def3c0400f1d30d23f45dd2,0x3b7d004c011e034400333ff3cb7d1080,0xa1e01e38104c0015e033001e30018e03,0xae1f1e0a0b7dedf0aedf404c33304c50,0x4c0a8504c0a0a104c0aea3c3ccdfbab,0xaeaa04c0aedf0a904cbaba804c0a0a7,0xa0a41e0a204c8baba004c0e0ababa7e,0xee91e31a1ad04cea0a0ac04cbab04cba,0xa41ee9333a94c3c331a1a0ee92e1a330,0x3791e3b93b9e04ca9e9e9334b504c1a1,0x9330e79995c3c33b9b90e791eb933379,0x14c5e0f04c997979334b604cb9b941e7,0xc0041e030d30dc7d30d30dcdd17e0100,0xe0d4c0d0d9800f04c30de04c30d4b704,0x1fad4a41d0aeafb4afb1170d5a0d95a0,0xa40d0a4ea1e0aea40dbb40d1e0a8b40d,0x1ae91a69c0d695b69c0d06b40d8114c0,0x4ce9a9114c1a4a91ee9a93a971d2af1a,0x50d50d9979791b3b9d9414c0d98ba931,0xe79350d9921d83fb979b9b950d514c3,0xda1da1d5a1d5d999314c7999214cb94,0x4d44e0de0d11c1dd96c3c5ad614cc1de,0xc1d43dc1d714ca1de0dc1de0d16dc1dc,0x4d7c3cc4d914cc4d5a5d90e5ae0d814c,0x4cc4d43dc4da14c5a45a1d91b43dc1dc,0x143dc1d1c14c169fc1d43d87f9e15ab1,0x4d124c5fb1e1024cc1dfdf43d8d14cce,0xddd1e0a481c0a481c11c6dd9224cc1dc,0xc0a0ad14c20d8c3c40dc6d8ede43cb8f,0x481c0aa24c20d40d888624c0e0a88324,0xae14c20d40d0a0a20d40d1b714c8e0a,0xcc4d5db0a0af24c40d888b24c0a0a41e,0xc3cc4df1fe91a091a4e91d943dc1d034,0x4c43db24c1ae943de9e909e1dc4d43d9,0x91ae9e9096b43dc4d234cc4d091ae913,0x1d09ac3ce1d53f43d0ee909091a091a0,0x4c09334c43d7b324c1a0941ee9fdf09e,0xd9c1dc1d43dc1d534c5d9d9c1de9e943,0xbc3c79fc1d79b9b97b94634c79c1d1d9,0x34c43dd24cb91e79024c7c1d7b43dc1d,0x97a34c50dc1d43dc1d934c7834cb9797,0x7cc3c7b43d6ad0e79777b97b979b34c7,0x79c34c7334c43d8b424cb9740e79750d,0x43e11b814c89ff8f92f7adae1fb6e179,0xf36a91df20c2fd113b1b1b0b8b524c11,0xc3c5da4d973c3614c343470dde3c33a7,0x1010244c3144c388e34c31d963d69d34,0x344c0101010033113e0101e311010101,0x6d3c0dc0d3c0dd34c369316d011e3008,0xd6a6916d3c0d38544c16d33c0d130031,0xa1d5a1d5a1d8ade34cb3d691b91d1b91,0x696ba1d744c74db3dab696901b3dd90e,0x344c0a9adf34c4a0a694a374d844cb3d,0xbaba030c0aba0a11d69dba4aba74d07d,0xcbaf0d444c8ba40d714cbaee3c0aba0a,0x42be0da1d944c0eba07d744c74dba544,0xda1d5a1d5a1db44c81de0da44c81de0d,0x1d644c81d94d0081d81d02f044c81da1,0xc0169fb18c44c81dc2d81d07da1d74d8,0xd9b6d30d16dd930dfb1e44c16d1d9814,0xe3c030d030db7f244c30d30d16d030d1,0x3696a4a0e30d1b8844c74d30df1d30df,0x6933914c39d3c3694a14a34a69694a4a,0xb46970d4a3696a91d054c369f44c4a4a,0x35d354c39b5a8154c69335a3691d9340,0xd4a8654c35d17df0d4af0da4f4a8454c,0xbaf0da14c0a154cba0a11d80fbaf0df0,0x5a5a854cf0dbaf0d17df0d35dbb40dba,0xd94d94df44c94d51e5a954c5a4c2d35d,0x18a54c94dc2d94d17d5a35d076dc2d81,0xd30df1df1dfb130dc54c1d9b14c00d69,0x35d30df1d0354c30df1d054cf1d1d9c9,0xd9c0dc4f6adbd9f1d30df1d0b854cf1d,0x4cd9d54c1696df3c5d0d9ff3c4d9470d,0x364c336df4a336a91d90f30ed98888e5,0x4cd9013693d9335d0564c033d94464c4,0x33fb12e03d54cd90101d9864c33866,0xeed0aa2fe54c4adb4afb1033d90964c0,0x4c0a40d0a40da0f0a8b40da64c4a40d1,0xed40d0964c40df0d544c664c40d40d00,0x76d08018d64c76d0410140d8b64c40de,0x8f64c76deed2e0644c764c81db2ff54c,0xc0de9c0d064cc0d30e6916969169c0d0,0xb50d3e3e1d3c0d2bb64c690333e1d3e9,0x4c50d03350dbb50dbb50d3264c50db96,0x1013691034a694a0086a050d350d2bc6,0xa274c1881cf0d4a1174c1036904a4a00,0xaba40df0d0aea20dba0a11df0dbaf0d4,0x9336a91d3d9f0d8baf0d881cf0d1f0db,0xc338374cfb1d9363d0693d94d9470d3d,0xa40d193f0a7df374c4a0a34afb1d9574,0x40dba0a40d0a40dba0a40d0a8b40dba4,0x410140dba40dba93f40d040dbabb40d,0x881d883c474c81d08080181d674c81d,0x100d94a694a0086a0081d81dc2d93f1e,0x6a0108774c04a4a00c14c10010a83c0,0x330100d974d100040403c0d974c4a01,0x4cc0d110101011010033c0d0a74c0010,0x8c74c01010010564c3114e010b83c3b7,0xaeaec3c1084c1fb101f74c3e74cc0d00,0x20d4a284cea184c1b2dc74c0ad14cea4,0xa964c0a80aeae14c20d0eea0a11d0eea,0xea8384cb2dea140dbaf0dd74ceaa74cb,0x9774ca9fc3c1a69a9a930936936933ea,0x93a9384c5b133e909e9a9fdf09a9a93a,0x4c990d3cb953d99997d933d9d9333a9a,0xc9913f74c1b3337977999024c70e9987,0x10010c83cbdf3312f00110991b399484,0x3cc1d43dc7f9e108884c08684c00584c,0xc1dc84c43d8a84c5e143dc1d1584c1d8,0x101e314e03edde84c12f010102e1d84c,0xc38194c110101011010033094c0f84c0,0x4c38694c008494c01394c3114e010e83,0x93cb3d04faad11241c0101011010189,0xb94c04f008994c0110004fb3d113e010,0x30c18e94c33d94c11b2d1d901c94cb3d,0x4c104cea784c193cbaba22fbcdbbdea3,0x3a4c1b2db2dea330c880a4cb2d3b8ba8,0xeaeaccd8baba330c98d0eea84a4cbaba,0xa4bf84cbabab84ceaea204c8baba0f3c,0xcea7a4cba6a4cbab2db2da94cab0b2db,0xc81dc2dfdd6e01009a4c1e01001008a4,0x4c81daa4cc2db2db2d4e0c2d81d00293,0xa9884c33a9a9333a8d0ea904f8e300ba,0x933aa4ca94b3bb94ca903c84ca9a9333,0x84c33991b3389d0edb730cd99e3ca4ca,0x94b3bc94c99033894c3d84c991b33999,0x11010d91e010110111da4c1b33ba4c9,0x4c010130d30d2e0493c30d30de7f0101,0x6a6aa3f91d6ada4c30dca4c30d004b2a,0x3c09ff0d0ed1e11d1d9fa4cb3d69ea4c,0xa11d11d880b4c0a4a994c0a0aea40d79,0x5e0a7e11dea40d84b4cf0d3b4c6aa3f0,0x41d11d6a11da94cea40dbb40df0d744c,0x93c36d02fe699b4c40d886b4cf0d0a0a,0xb4c71d696a69b94ca9e1d3e1aa9e1d8,0xcb4c91d6a6ab9bb4ca9ab4c36d1a1a4b,0x3d0eb91d9d9b3d6936d5db4cb9b3db3d,0x94c99b3d50d36db3d2eb9993cb3d53d5,0x4cb9b3dfb4c0eb9eb4c36db97b4c21dc,0x9950d36d0cf6eb9991c4c50d836db90c,0xc36db9b95b1b4c21db96ab99950d2eb9,0x9010101101d9010101101112c4c99ab4,0x4c086a1f1d844c2e0b93c153cf1df7fd,0x6a91d4a4aadff0d2b1bbb4cf1d005b2b,0xcdb4ab0fc0dcbd1d93c4c3470dc5dc0d,0xc69d94cc0d454c124c304cc0ded3cc93,0xaedf6c4c0acdf0a84c4cc0dadfadfea4,0x4cd5d4ad5d404c2e4a6a91dd4f14f4a4,0x4c4a87c4cf4d4afa4c1d9e94c4ac0d22,0xc0d71dac4c4a4a694a4a481c0aea0a9c,0x1d71de2d1a69bc4cf0dc0d69f0d42f69,0xd3cd93cbae4f3fdf2df0da9e1d7c4c37,0x71c8cc4ce2d0b4c4a0a4c324c504ccb1,0xe93cbadcd8c4c321d8ec4cba4a11d4ac,0x2db953d82d4cba80d4c3da3c1a4c604c,0xcba52fdbd72d26d9950d34c4c21d21d0,0x40d4a4a16bcc4c02d1b4c4a424ccb2d3,0xd986d4c40deafb1524cea40d1fb15d4c,0xcecd4fdea40d9c4c30df1d5c4c11d2d1,0x5bdc4cd2d2b4c4a704c0a3c9cf2ed623,0xf0d4aadfadfea40d8d4cba0a41d0a11d,0xc654c624c804c2f3cfcd830c5fd89d4c,0xaab4a88bd4cadf3b4cc0dac4c3a4ca64,0x24cba08d4a08dba4a11d4a11df0df0d4,0xd4cba4af0df4ff0d4aba4a40d4ababa7,0x4c8ba40df0dba0a0aba41d0a0aba11de,0x4b4c30eba824c0eba9afba4aedfedffd,0x1d0dd6fdba4a9d4cf4d4a0e4cbabaedf,0x40d4a4c4a1e4c924c0af4a0af904c4a1,0xa0a40d11d4e4c4a82e4cf4d5b4c4a4a,0x4a481c481c5e4c40dbb40d0a0a40d41d,0x1c8bd940d184c40d40da04cc0f40d40d,0x11deaea20d40d4aad4c14a40d86e4c48,0x4a8e4cfad4afada24c20deaea4a11d4a,0xaea8be4c4adea14aae4c4abaea4a9e4c,0x71de2deaf0dbaf0d0af0d0a11d4af0d4,0x64cf0dbab24cbaf0d4f3cba1ef0dbd4c,0xef0dee4cf0dde4cbae2df0d71dbaf0db,0xba71de2de2df2df0dfe4cf0dbacbf2d0,0xf2df0d1ddf2df0d7fdf2df0d3b2b2e4c,0xde2d6a4c384cbac24cf2d4bb04cf2dba,0x93c880f4cbae2de2d6b4cf0d71de2d41,0x40dbaf0dba0a83f4cba0a11d11dba4af,0xa2ddba72dba99d3e4cba21d02dba5f4c,0xb4c21d7a4c484c1ebad24cc04cba72db,0xc0eba89f4cba8f4c26dba86f4cba02d7,0xb7e4cbacd4c21d02d02d72d26dba8bf4,0xd214cba5f3c72d26dba26d8fd72d26d3,0xd8b4c26d21d02d41d02dbac64ce24c72,0xff4cea40d0a11d4aea8bb0f4cba02d02,0x40d40dea40dea40d1d2d40dbaf0dea0a,0xcd2d40d1ea40dea40df24c40dea40dea,0xc40dea40dea40d005cea0e40deaab1f4,0xebdea40d2b0b8dd4c1d2dd2dea40d105,0x44cd04ceaef3cea6f3c3ddea40dea40d,0x3bde4cd2dd2d9b4c40d0d2d41dd2ddb9,0xdf4d81d81a3c81dc2d28f556a6e56b2b,0xa4c081d0e64cc2d205cc2d81d03d3c70,0x38505c81d405cc2df4df4d5510305c9,0xc70d2e13a3c353cc2f2cf6a518e5705c,0x51a7b41e1888805c4ad4ad557e1cbb44,0xcc2de9e971de91a076dc2d81dc05c94d,0xa71dc2da9f64c94dc2d94d38f0e1a805,0xc2d94de05c94d1a1ae9e9d05cc2de2d1,0x5ce9e9405ce9e971de9e91ae9e9a994d,0xb4e9aa4ca9c2da94d3c4a3cc2d4e1a90,0xb4479015ca9f05cc2de2de2d1a1a71d7,0x15c2b81d81dc2d81d115c5b81cb981d8,0xa3c81d1eb93b505c81d797921d79b902,0x5cc2d02db921dba4c9981d81dc2d81d5,0x8615c81dc2d81d515cb9415cb90e7931,0x2d62f3eb9b05c1e7921d7979b9797999,0xd02d02db9b921d8b47999074c995d3cc,0x5c1e0100100915c6e010815c99f05cc2,0xdd2d1e040cbc44c7a3c7edfb48f4e070,0x1e3c369c0d369696a91d3b1b1bd05cd2,0x4c693c0d69034c3c0d1d9334ac0d470d,0xc1d969c0db15cfb1a15c369c05cc0dac,0x15cf1d1d930de1da9c15cfb1a9e1d134,0x9f3cf1d58f30da9e1df1d30df1d0f1da,0x1e6930dd05cde4cf1d71df1d30d30da9,0x693234c3c0de1d336971d2e3c331e693,0xde15c696930e69d15c3e05cc0dbc4c69,0xc03fe3c0da93a9fe4c691333e98093c0,0x314cbb6d3c92de30cfbd83d92d92de30,0x3d0f4ccc4cab4c92d21d371d3334c83d,0x3e9125c809e1da91a69c0d698ebf05c8,0x1a9e1d434c091ea9e1d0e809a9e1de1d,0xa9225ca9e1d0ea9e1da9f15ca91f4c5b,0x30df1da9f1dd15cf1da9e1d325ce1da9,0x4ca930d9a3c30dd9da9e1d9fd0ea9e1d,0xd015ca92f4cdc4cbb4ca9054d71da9e0,0xc30e4a3afd14a63d4a694a6a4a025c30,0x70d4a6a91d425c33115c4acb4c4a3534,0x9414c0e793793aa3cb979b91d946b693,0x93370d336a8abd525c793793f4cb9437,0xba3c1e38abd3b93b938abd18625c4797,0x25c1e34f4cfbdb4cb94605c4e3bb7d3c,0xf4cfc4c1ed94e3ca3c2e36ed908ed988,0x91d9825cd950d3a25cfb11e3215c82d5,0x9950d734c999]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_2 : List (List Nat) := decSt W_tab 375 [0x2792736891acf9,0x2880f572fa6c,0x3b54e78b5d832e,0x3b54e78b5d82ee,0x288101f8c103,0x3b54e78b5d82fb,0xd8b22fa0155,0x3b54e78b5d82db,0xd8b22fa0135,0x288a27b74dab,0x1b03c51f2247,0xe5637b959895,0x89808bb1cf8f8800e,0x104bd2b01e9c68cc5,0x58b9bf7df6fa1b92,0x58b9bf7e2c492a0c,0x56fd1ad07b39bff7,0x2c54cc16a5bd94dce,0x58b9bf7df7272b2b,0x3c91ec5a18f286,0x58bf33a94316dc99,0xeb30c51a568acf702,0x3c91eb2c5953f2,0x3c91eb2c5d98b6,0x58b9bf7df6d9e64a,0x3b626020f885a5,0x58b9bf7df6d9e5f4,0x1e437210d16fbca,0x898077e1980e1d77f,0x5dde3047f5b2bb0,0x5dde2fb49f2246d,0x3c55379a8a4149,0x18b4c16a5f0fd68,0x56fda873bc490189,0x56fd1ad0bd3baa77,0x56fd223e10721a5d,0x56e95fc9eda6447a,0xb1fe9fa2ffa829,0x8acaa6887fdbc6,0xb1fe9f60dd8807,0xb1fe9f997175a1,0xb1fe9664086e5e,0xb1f119272eccb2,0x3b62c0d1e78722,0x3b62c10736959c,0x56fda8737a26e144,0x2820169063f71a,0xcad84b38ed14a7d4,0x8a6c30adf539b1,0x2bdd599ee7de813,0x8a6ca8629d70c3,0x8a6c30ac481275,0x8a6c30ac27dcfa,0x8a6c30e19720ef,0x2792739176d59f,0x3b626020f89706,0x3b54e7b442bceb,0x2792739176e70b,0x3b6260273983ce,0x3b54e7851465be,0x56fd1ad04c0b7a08,0x27927362488fde,0x3c40fbbf640433,0x1d0823359895ac3,0x3b62b307ea9350,0x3b5535cb10f1a1,0x2792c1a8451bc1,0x56fd21dd3074d3d4,0x27998046b1e9aa,0x56e95f690da8fc7b,0x13d70c23e61251,0x3b62605667c97d,0x2792c1a8451a61,0x15004ba083e6d3d,0x3b6260225a825e,0x3b626022586dd1,0x288a27aeb8ee,0x1b03b9f4eb8d,0x1b06ffcdb010,0x3739d82d0b72a,0x3739d82d4fbee,0x1b03b895050d,0x279273dce6ceb3,0x279330293172d9,0x3b626021813288,0x3b62602180f09d,0x3b62609eaf1ee1,0x5e7f1b15a124,0x3b6260217fb488,0x288a27aeb89a,0x288a2b5edb87,0x2880f5f5d444,0x1b03b91c3298,0x279428c5046a1f,0x5e8048d4e37b,0x288a2ad7ad23,0x2a3af92001b5,0x1cbdbc466009,0x18b4c1b117706b4,0x18b3e9dd49d638f,0x18c167633824b4f,0x288d5f345f0d,0x4119fda09e92cf,0x4119f46b358b8c,0x56fd1b2cd355f2e9,0x56fd1ad0bdd4099e,0x577d983c418db69f,0x8a6c35be4d8f41,0x8a5eb88173ed92,0x56fd1b7f42d6d21f,0x3b6313b8b95f85,0x56fd1b7f42d6d21e,0x3b55967bdfbdd6,0x3b5c551a4c8bbf,0x56fd1ad0bd3baa67,0x56e95fc9be77c8c3,0x3b62602171c3d9,0x3b62602172c720,0x3b62605fd1d394,0x3bba175ebf8b0e,0x5e7f1b1596e3,0x288a27aeb8b3,0x3b62602170af06,0x288a2b4fd650,0x3b62602170af05,0x2880f5e6cf0d,0x1b03b90d2d61,0x104a82be62f6a9872,0xb1fe9f6175e72e,0x4242c0d829894e,0x10528a8f59da25c28,0x4105c1c22f31d5,0x8a6c32b90e43f9,0x3b57e86a954547,0x27957447c96f67,0x8acaa68b844fda,0x8aca9d561b4897,0x104a82b8a1f9119a0,0xb1fe9acf8e77aa,0xb1f11d92b4d5fe,0x3b626020f88595,0x104a82b8a1f911829,0xb1fe962e9934bc,0xb1e3a055db32f9,0x3b54e785142fd3,0xb1e3a055db32d9,0x1d7f1abb0a06,0x351e4bc69dde1,0x351e46ab0a2f7,0x351e46ab4e7bb,0x1b03b895050f,0x56fe2fb3bb52368e,0x3b631d26bedb25,0x3b62605fd5d7f0,0x2792cf7221eb88,0x3b64f288a51dc8,0x2a86eb938319dabd5,0x39f80de02f9645ed,0x3b64f288a96298,0x2a86eb93831a1f0a5,0x56fd1b2c622590ce,0x2792cf7862a6a4,0x56fd1b2c5be4c435,0x39f80de02f96448d,0x56fd1ad12d6eed91,0xf18599686c3f298e6,0x56fd1ad12b3edcc6,0x3b626020f885ec,0x3b6261066ce5ef,0x56fd1ad12b3edc29,0x279274417bf1ff,0x2a86f10ef308b634f,0xf62f3f7aa345f587,0x2a86f10ef308fa81f,0x577d983bd05d5484,0xa80fdee69a6a5a,0x577d983bca1c87eb,0xf62f3f7aa345f427,0x58d7632c2c0d2a92,0x3b626021fa091a,0x5f192db214319465,0x3ca62759590161,0x58d7632c2b0ba6c8,0x3ca62707a40b3b,0x58d7632c2b0ba717,0x3b626020f8859f,0x8a6ca8e033787a,0x8a6c3129e25ef0,0x27932b883c22b0,0x3b63f9e69159d2,0x584330c5a3c91ff1,0x56fe2f57ab78baa8,0x56ea6ce388ace4c5,0x3b63f9e6959ea2,0x584330c5a3cd64c1,0x3b631cee2266c7,0x3b559fb148c518,0x40272f5628461e,0x40272f562c8aee,0x3b6266932870c9,0x3b54e9564ecf1a,0xcad84b38ed14a7d7,0x3b62606f88d1db,0x3b62606f8d169f,0x2792e677a86c19,0xcad98f00257523c3,0xcad84bb0a36a0631,0x8a79b71e6a85ed,0x8a7a259f56dcdd,0x288a7967f925]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_2 : LevelNA s31_T 8 s31_d_8_2 := levelStepA_fast (nl := 1013) (nx := s31_x_7) (decHints s31_P 4148 [0xc1d9d930dc25c30d50d99b25cd9030d1,0xd9950db8df1d30d02b525c30d30d425,0x21d30d30df04c30d9930dea3c30de9d3,0x3d53d3353db90e53d30d315c6f4ceb4c,0x3d33834cb950db936e3c50d4e3b91e35,0xdd25c50d33415cb98f4c0d4c91d353d5,0xfb4c4a8c4c934c30cd2e39950d33b953,0x79339950d3321d3b9b9e25c3515c1d4c,0xdf25c3799f4cb90e79514c79379b9379,0xb938abd5e3b93388035c3321d33b98ab,0x4c0c4cb933505c335c33db8d3c338abd,0xb50d50d635c50db953d8435c33af4c2d,0xd33a34c50d82d50d8e3c1e50d4e379b,0x35c82d50d735c1e50d3615cbf4cbbd95,0xd93c25c50d3e3cfd82d50d95d50dae38,0xbb953d31b33715c82dcf4c3d4c1c4cbb,0x99979950d435c50d39979935c99750d3,0x9f15c99df4c9919950dc34c70e9950d9,0xc50d50d9999a35c9950d0e9950dda4c9,0xe9950d30d30d994bf25c30de25c99d25,0xc990f3d21d9999ddf30d72f9950d2cd0,0x86a6a111025c30d815c99ef4c4d4c2c4,0x1112b3c19fdb68f7e1411b35c1e170d1,0xe1db7b4bb15cff4c5d4c1143e1cbd44c,0x8f4e1fb1e1fb2e1d35c1e145d11c35c3,0xbc15c005c6d4c3e1cbe44c3b3cacfdb7,0xd30d3cf0d905f0d90d9d9000d9db7b4,0xd30d0d9d9014c030d0bf3cd9d984b3c3,0x30d325c30d915c0105c7d4cd90d9d930,0x5cad5ca443af5a6273d2f96bd9d9c25c,0xf35c84d392bfc9c9294d1d395ac9e35c,0x81c25a55adb25a6425925a033d08915f,0xf8045c2f95ad81c5a0511c1e2422a4dd,0xa5ada2aca5a245cf9000d245c2511c25,0x1c2119caca4955a5caca5495a6ae81cc,0xf81c39593d1e5a45a5a8345ccaca5ae8,0xe39f81cdb2051d39395a45a4393941d,0xdc93944c970d4a2ada045c35ff92545c,0x191c345c23e39be3c45f3966d659f984,0x5c89701c65989000d598701c645c0e39,0x9a891291c89ce3c119f9d8900d59674,0x45c8989545c291c445c2aa0145c08989,0xa971d0909a980d490909f9c9f97984d6,0xd7290e60d090960d80909609209e9c9,0x7760d9977627960d7929921d779990d1,0x91c1a4e939e9e939e91a20b294e9391c,0x491c040089aa0491c0089845ce939e93,0x928aa9c9f9f939596c904f908989845c,0xd60de0ddbb1d3af4e0d7b3afa1da1d29,0x5d075d0e0d945c60d60d3af591ca1de0,0x94e9691c0060d60da45c75d3e0260d07,0x691c1a4e9a45ce93afe9691c1ae93af5,0xe9bbfae9ab3af1ac965d4e9e98b45ce9,0x9991c991c1e60de9d45c60de9891c1a4,0x73d59079e45c60db45c991cb9428a7,0x1dcad0e49088c45c75d0400945c075d0,0xda91cc9cacaa1dcaca5a0dcacad5ca5a,0x1d055c39394c9e0de0df45ccacaa1dca,0x1ca1dc93939d1d39d1d4e0d4d1d3939a,0x355cb1d945cb1d0255cb1d155c0e39b9,0x898900b33d0890fe3c33d8989a0d8989,0x45c6455c6598989155c33dc91cf45cc9,0x3dd91c00b0d00059290113d0119f9e9a,0x555c75d020060d0075d75d00b0db0d01,0xc0202006002266000113d2100060d60d,0xe010cad0d01f91cca1910213d013de91,0x3d23910a1c1190caca0655cf91c20ca1,0xc213d39555c0e391f3c396755c0b2901,0xb2d1a1c1e03920200855c0e390a1c655,0x1c01073d1e0600e391a1c0203900393a,0xda2a89890855c2a1c028900089aa012a,0xd2e1a4a1c119cadd0d51a49cad6a3a1c,0xecad0dcab98955c1a1a3a1cf95655cca,0x9955c5a1c250eb979bb975a1c10d90d0,0x45cb4d016a1c73d19173d0191b55ccab,0x939e9e9b55c9a0a55c6a1c05f45c0004,0x9391a051d393a4e941d7a1c593dc55c3,0x90d10d1e0b2939d55c39e97a1c1a4f93,0xf9b45c39397f3c78a7984d23921d8a1c,0x6c45c659f55c596e55c39398a1c955c2,0x4dd33daa033d9a33d19a1c1198065c59,0xdd55c9a1ca55c0f933d845c33da98f3c,0x39c9265c39c93ae35c3aaa1c5e55c33,0xc90055cc900075d055365c20e39aa1c8,0xc39c9e9e93947b4c90086bc55c75d800,0xa1c1ac9439a9d1d3939e2dd1d0e1a465,0x65c2792797939393a393979665c39e9b,0x65c3939ca1cb9249934d02dca1cb9b95,0x12dd2d1f0c000365c9a09a00865c0007,0x9fa965cfaf987bd55c1f0c004ab545c,0x933d89099a9a09a09a89a65cfa09d45c,0x5c8a789665c33dea1c9a0c90e899f3c0,0xc77a8989aa8989c65c8a789e45c78ab6,0x590897be55cfa1cb55c028989ddf7fa1,0xc75d040255c05975d0040d65cc90c9c9,0x73d73d590e65c9a05973d59000b8bf55,0x10b1c891190b8b065c75d000355c75d0,0xd8973d898905973d745c89f35caabf3c,0x2c94a4000549289895b165c0b1c73d73,0x9c5d4c5d54901b1c1b1c04a4a3e01b1c,0x4a27d4a3b1c4a0a4a0a0a4a02b1c4a2c,0x1c4a70d0a4a0af65c27d27d0a0a27dea,0xdea27dea0e27dce0a4a075c4a27d4a3b,0x9a9a9e0897e0175cea1e27d1e0a44a27,0x189899a9a000bf65c00409a9a1e08989,0x891100112a1aaaa191e11e06e101aa7e,0xe1d0dd0d111e04e10111d0d5e1aaaa89,0xa393902fe011d0dd0dcaca0011291191,0x3a3a39395b1c20d00293e03a3a003a3,0x8989001e1296aaaa1e02e107e1597e60,0xd01b4db4d19b4d191b4d19b4d191aaaa,0x2d51d12d00b4d24d0b4d6b1c08009ab4,0x4f0c00461d12dd2d12d2e012d012d001,0x355d334a4a04a34a44a354a12d61d12d,0x375c4a34a400080275c33a2d4a4ba2d3,0x1e033340675c4a008008475c04a4a3e0,0x8875c2e0335e01e3ce033011c0775c,0xa4a0011c4a63d4aa75c463d50a001e3,0xb75c0a0a875cea4ac71c4aba4a0a4a0a,0xe0a4af75c4aba4ae75c4a70d0a4a0a88,0xa085cba1e0a44a975c8baba775cbabac,0xe9e91a1a1e3e9e9331a1a285cea185cb,0xa1a4e93331ee9a9475c33e971de92e1a,0xe3797933b93b9385ca933e9e93bb75c1,0x1e7999575c337921d791eb97979b9b92,0x5c7e0485c1b3379793bc75cb9b947933,0xc004030d30d1e0c7dc7d30d275c9e058,0x1198900596485c30d385c30d003bd75,0xb33d09cd040e89b1d1e00b33d133d1e,0x2e022001e200227b1c13d2e02223e089,0x9e91a1a7ef90022685c13d007b1c7b1c,0x85ca9391ee9a9db0cdb0c390ee92e1ae,0x885ca9785c39e9e9db0cdb0c1a1a4f96,0x998b1c8b1c84d0e791eb97979b9b99e2,0x84d79798b1c8b1cb9b9429984d797922,0x9cd899cd33d9e0a85c7e0985c99785c,0x85c89885c33d009cd9cd0040145c891e,0x4ca99b1c099a89899a899a89fa09899,0xaa989a99b1ca902898909385ca99b1ce,0x9ab1cf04c99ab1c74b99aaaa99aa8a7a,0x9cb99ab1c9902989985c9989897485c9,0x1caa0891585c0c6fc6f014c0c6f11909,0x2e029aa890c6f059bb1c0a85c08989bb,0x2ef91e0f9f900cb1cb0df9f95e0f9f9,0x9c9bbc900b85cb0df9f900cb1ccb1c2e,0xfaa92b0db0d71ddb1ca9c3d80d49b0df,0x8a997afaa9b0da9db1cbb5922b0de98b,0x992952d21deb1c997a90d10d59cb8acb,0xb0d99eb1c7a59292952d792b85c99b0d,0xfab0db0d2051d5a6c9590d1d03a58a8a,0xda9fafb1cbb59e9b0d2809fa1ab0d09,0x59997928a9978a7a78acb8a298a7aa9b,0xe9e9d1d3939d1d0398ab0d998a0c1c7a,0x95f0c1a7b4a9a939a95f0c1e1a09e909,0xa34d25d99993ab951d051d22da9c85ca,0xcb98b43934d9934d0eb97797797934d3,0xd92dd4db0d2b0d2b0db0d99c85c996f0,0xcf7d1c1cead8e9f7d83d314cb5df7d92,0x151514c2999298a99414c62959f7dc85,0xf85ca2d14a11e85c1e14a61d85c4a44a,0x2da3d14a1e14a6611fed4a44a1515118,0x4e0de85c14a74da1da1d5a1d5fb162d6,0xe0d195ca1d62d16d62dfed6662dd9e0d,0xd62dfed45a14a35d5d90e5a295c0e62d,0x1666e1495cfed62dfed5a395c5a6d962,0xd595c62d001e166662dfb661e0662e10,0x3e10b195c111e0bde170d11166695c62,0x962dfed4e914a5fb11888795c0a0b114,0x9e1dfed62de9e909f85c71d1a091a6d,0xde9e909fed091ab95c62de9795c1a62d,0x971de909091a091ae9e90e09e1d62dfe,0x5c091a094e9595c09e1d1ee90e0962de,0x7914a5d9d962dd95c09c95c62de9e989,0x979762d21db9b97b96d9d962dfed62d4,0x95c62d79995cb9695c762d50d62d62d7,0x771a5c50d62d62d797970a5c7f95cb9e,0x750d1e79777095c7921d79777b979797,0xd97e62a5c7c95c62d7979a95c7b97479,0x2b80bb95c001e1460b295c1e02e107e1,0xa3c1c3c1c5a33d6aa945c295c814c159,0xa5c60d65d3a5c3c1c5a5aebc960d5945,0x960df94c9460d4c970d4a5a2ada5a5a4,0x495cb14c00d85a5c60d65d5a4c1c5a6c,0xf9f94c95a70d4a60d5a2ada0e5a60beb,0x87a5c60df95a5c1c5a6c960debc94f94,0xd60d13d011660d6260d2905921101119,0x221d84d7990d10d60d60d2960d60d660,0x3d65969a5c60d84d796c1cb947727979,0xc33d33d011433d8a5caa059011011197,0x920980909595c0909fdf83e09260d9a5,0xaa5c760d60d090960d809095909220e0,0x60d79960d77695c77024c99777cb8a29,0xcb95c134c69a07760d99775972929772,0xd7c1c83dd4d60d260d20e60d0933dd45,0xe9f7d83db5dc95c83d7c1c7c1c334c83,0x93b8090efa090983dba5c83d7c1c92d8,0xc8090959e9098909d95c0909434c82e0,0x6292960d479c9f942970d4a2ada09ba5,0x4aa5c760d797960d8c1c634c798c1cb9,0x734c76ca5c194b6ca5c7960d798c1cb9,0xc7a834cb99c1c2960d7a7a10d7aae95c,0xb99c1c197a260d7a7a60db9f95cb99c1,0x34c82dac1c7a7a2960d7a8a8ab97a60d,0xac1c7acb8a260d60d14d1a5c82dac1ca,0xd260d792921d8c1c90d10d82d60d82d,0x60d8c1cb34c798c1c760d7960d729296,0xa5c7a78a8a777da5c60d798c1cb90e79,0x77597979a5ce45c72a5c77c34c991e7d,0x9aaaaa1110011004e101aa7e17ba5c99,0x6222f9f91e1aaaa11899a00112a11911,0xf9f9001e12e26622f9f96622f9f91016,0x92e1d0dd0d111e04e10111d0d5e16622,0xa3a393902fe011d0dd0dcaca00112911,0x6003a3a3939bc1c20d00294e03a3a003,0xaa8989001e1296aaaa1e02e107e1598e,0x9d1d39fa5cdc1c0d1d644cea5ccc1caa,0x1d39dc1cec1cc93939d1d0390039d1d3,0xca1d93db11c93d5a1da1d5a1dec1c39d,0xec1c64d64d0028d22dfc1ca3ffc1cb11,0xd19a0d1910b5c28d64d8fc1ce0d490b,0x4d1d1c1b4d844ca0da0d19a0d191a0da,0xab4d9ab4d0b5c1d1cb1d499a9af45c0b,0x4f93a3a293970d4aa44ce0d7d0c3a2ad,0xb44c4951b5c3a2939e0d8a1d3a6594c9,0x12dc44c09a1b5c0f8d51df96296055c,0x1d4e0d4e0d41d7d0c3a593d1ee0d155c,0x1d03a0b11c52b5c3a3a398a1de0d3a05,0x12d61d51d12d51d0ec1c051d03951d0d,0x2d12d12dec1c012d022d61d2b5c03d1c,0xd61d12d3d1c0b5cb1de0d12d61d3d1cd,0x5b5c64b5c6255cd44c1c93b5c29e9f12,0xd4a2adac95a6b5c6b5c355ce44c1599a,0x9393a5c3939254c39659f94c94c93970,0x8b5c39c9c95a5a7b5c0e394d1c64dc93,0xc5ac93939051d5a45a441d5d1c5a593d,0xbb5c5964a5c659ab5c5969b5c0e395d1,0x9ac989899a890aa0354c16d1c8911989,0xcb5c298b5c954c495a899a0b7b5c6d1c,0xdb5c3a8d1c5a409b5ca54cbb9a01bdc9,0x61d00d61d09d1c51d061d051d00d3900,0xd9d1c4dfaa5a12d61dd2d9d1c022d5dd,0xbb9a683bab5cb54c00d0b6eb5c5a0e61,0x70d4a9b2adab0d81c5c22a6fbb5cc54c,0xdb0dad1cb0d2929b0d59594c9f9364c,0x5c5c464c00dad1cb0db0d83c5c8bd1cb,0x5c21dd1c2564c1a0d41f2a0d0f901c5c,0x5c4afb1d7c5c2f96c5cdd1ca0d6e202c,0x4ac5cfd1c0044c5c39764c00d9c5c48c,0x5c0393941dfd1c39593db6f3922dbc5c,0x251dcc5c3939fd1c22d59002e395a06c,0x98964dc5c70d4a2ada897c5c5e2c5959,0x59898a2e89864cbbf6b7a29c98acb2bc,0x1d011222001102118a8a89cc5c0e1c7a,0x1d1e1c0590039393ab2d51d3e06213db,0x5989898a00110111596c90b626039395,0x70d4ad64c0ad0c02ada8bda8a898a011,0x5c0ad0c004c99c5c29ea5c4603b59d1d,0xcf92e1cf99c5c598c5ce64c0fc5c59ec,0x7934d074cfc5c793e1ce9d1df64cec5,0x40bc5c3afa5c4041dad0c0593d22d2e,0xd1dbc5cd1dac5c01d5c51d0d5cad0c00,0x9e2dd1d391ad1d0d5ce94e1c03939039,0xc39393a3939b3f39d1d4e1c64dc900e3,0xe1c25d20393902d34db905d1d5c796e1,0x3a3970d4a674c0bd0c2ada034d3934d6,0x85e0293a390bd0c04590429c9f903a29,0x9c903a3a39bd0c0040040393941dbd0c,0xd22b0de9fa2a971d7e1ca9b0d80d49f,0xd298a52da9b0da9a97e1ca96b0d09a9b,0x952d792b0d9921d8e1c9990d10d52d52,0x913dc9295999b0d99998e1c996799292,0x114919490080186a10a0d11da2a09f90,0xd1d00081e0401cacacad0121e1caa0d1,0xd1d9e1c021e039391e039e0d39d1d41d,0xbb1d1e01e101e119b1d2266259603939,0x28909890913d1e200d0e89011289b1df,0x92d5c80909209890980981e0982e09c9,0x227997991e7991e7b1d22b1db1d22090,0xa0d111e04e10111a0d5e1772d5c99772,0x114d5cca3d5ccad001124e1a0d]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8_3 : List (List Nat) := decSt W_tab 375 [0x288a796c3de9,0x288a2ad7acbf,0x28f8abc403af,0x1b7b6eea6203,0x8a79b71e6a975a,0x8a79ade9019017,0x8a79b724ab5276,0x8a79adef424b33,0x8a6c354d1d2a3a,0x3b6264c1edd2da,0x8a5eb810438715,0x3b54e785142fb5,0x8a6c32fb102eac,0x5e816d268526,0x891aeda349ff04e,0x891aed0ff36e90b,0x8a6c371e57c851,0x8a5eb9e17e26a2,0x5e7f1b167e55,0x8a6c32fe34d853,0x5e81704b2ecd,0x2bdd599f1825c27,0x2bdd590bc1954e4,0x8a6c30fab82963,0x8a6c30fabc6e27,0x8a6c30ac27dcfd,0x2792e677a86c41,0x8a6ca8644a980b,0x8baff7e48858e9,0x5e7f6cce7fdd,0x5e7f6cd2c4a1,0x8a6ca8627d3b57,0x5e7f1e3e3377,0x5eed9f2a8a67,0x1b7b6eea622b,0x5e7f1b199b3f,0x5e7f1e3e44e4,0x5e75e8d53da1,0x1b03b8951565,0x8b4acc4a6ee15a,0x8a6c354d1d2d27,0x8a5eb810438b78,0x8b4acc4a73262a,0x5e7f247f0000,0x5e75ef15f8bd,0x1b03bed5d081,0x8a6c354d1d2a62,0x1b08598a5134,0x8a5eb81043873d,0xd8b1cb0ae0f,0x219d815db7a0,0x15004ba081e37d3,0xe55a49557d03,0x288a31323914,0x3b6260275311c9,0x2880fbc931d1,0x1b03beef9025,0x2885967db284,0x1b0859a410d8,0x3b626020f896f6,0x27927362621977,0x3b54e7852def6c,0xd8b1cca6dd3,0xd8b1cca6db3,0x584330c6f41c08be,0x5848c6a98a6fed80,0x3c40fbc2687847,0x3c40f28cff7104,0x584330c52612e2bb,0x16da8683c4ff87e,0x2a86eb937f2c4af97,0x1d082335c8dced7,0x2a86eb937f2c4af96,0x1d0822a2724c794,0x39f78704f801c803,0x3b5baf4c6cd7a9,0x27993b29a101c9,0x3b626027395212,0x27927362485e30,0x39f78704f801c68c,0x3b54e78529a4e9,0x3b54f0ae000570,0x56e95f23f09814ba,0x13d6c706d52a90,0x13d6c706d52a70,0x15004ba081e37ac,0x296a8e1954f539,0x584330c6f4204d8e,0x3b6261ef05f035,0x5848c6a98a743250,0x3c40fbc8a944f7,0x3c40f293403db4,0x584330c52c53af6b,0x16da8684290c52e,0x3b62636510ccd6,0x2a86eb937f9057c47,0x1d0823362ce9b87,0x2a86eb937f9057c46,0x1d0822a2d659444,0x56fd1ad974f71b1c,0x27927c8b3430f2,0x3b626deb22a031,0x5c03f56516a378d,0x288ebf4fc888,0x3b626dead9a882,0x1b11827626dc,0x1b03bed5d079,0x56fd1ad974f719a5,0x27927c8b342f7b,0x2880fbc4e2fe,0x3b54f0ae00057d,0xd94459c83d7,0x3b54f0ae00055d,0xd94459c83b7,0xe5637b99da77,0x56fd1ad04c0b4563,0x39f78704f7fd7eef,0x27993b299cb93f,0x288a2c6b1414,0x2ea8bfda9fcd0d,0x3b62693d3c3f58,0x5c031d479dc0f51,0x3b5baf4c688b92,0x1452e40509ec,0x3b6264c1edd2c9,0x27993b299cb8b5,0xe5637ebe841c,0x56fd1ad04c0b6309,0x57c0cd43e39724f09,0x56fd1ad04c0b6298,0x2792736248786e,0x56fd1ad04c0b43ec,0x39f78704f7fb599e,0xe55a49557cd9,0xd8b1cbfff4a,0x56e95f23f091c3db,0x57c0cc6c59d8df947,0x3be7f818d0caaa6,0x5843234c8a2e8cf9,0x56e95f23f091c36a,0x13d6c706ced940,0x194421597961c2,0x3b54e785142fa4,0x3b54e78514302e,0x13d6c706cebd93,0x13d6c706cebd82,0x13d6c706cebe0c,0x3d18cf8cd9a4b2,0x4271f72d233f2f,0x1b03b8955e7b,0x2a9cfaa690d569e,0xa7f68b634dea3b9,0x1b03b89721a7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8_3 : LevelNA s31_T 8 s31_d_8_3 := levelStepA_fast (nl := 1013) (nx := s31_x_7) (decHints s31_P 3638 [0xd0024e06c5c390020d3920dd1d02fe0,0x909809098ef9006d5c395d5cd1d9e1c2,0x9a9a9890e098909e74c2bd0909e6f098,0x5c895d5ca92bd093d5c092f92bd09890,0xd7f74cbe1c77784d799779e28d5c097d,0x6d5c99be1c74d5c72e27999984d77784,0x1d1e02e107e11b6625e69d5c77d5c84d,0x94909ca9d5c898d5c33d001e126b1db,0x93b09809c3d1e09a94980d09093b0949,0xd90d77197a719197a709092b8092190,0xca997291974d5c74b77a79977a1e7991,0xa9d6da9d6d1a0ea939a9e90ea93e3977,0xd3a3a51d51d3a3aa9a939d6da9203939,0x5c990e3999e6d99e6db91e99790e9951,0xa09fa09fa09fa2999939e6d99290396d,0x909592098090981e094b091b21efa2f,0x9fa09e90971d0980d49f9f909c909898,0x9898090962090989098090981e098920,0x79977cb8a7a298a278a78a78a7295970,0xd790d10d8acb9977592979d5c7897997,0x8a78a78a9978a70e8a7a297227779721,0x196219291e01e101e1198acb99776297,0xe101666e1623dd3d13d011666d3d0b19,0xdbd5c13d001e16626ad5c23d661e0662,0x980e092b090920922b092b0966cd5c23,0x198197a38d090923d809091909a980e0,0x192cd5c723d777999977799775b99719,0x8097e1ca9b0d09d3db0db0d2775b9977,0x8a52da9b0da9a97e1ca9609a9b0db0d2,0x6997992b0d9978e1c9974b9952d52d29,0x661e0662e101666e199b0d99998e1c99,0x11966ed5c62ddd5c62d001e166662dfb,0xd13d0116660d60d6260d2900021e101e,0x26fd5c60d661e0662e101666e1660d60,0x920920960d661e5c60d0e5c13d001e16,0x960d80909609809dd5c0e09c84c82e0,0xd5c777d84c99777aa5c760d760d60d09,0x11917760d9977621e5c760d779960d7e,0xcaca2e5c01211caca19d0d1e01e109b1,0xc9e1c02000e393a399e1cb2d9e1c7e01,0x3d289592960904e5c12bd119039393e5,0xe5c2092b13d0e2b13d0913d094c89091,0xa1e01e102e11b62266260e893e5c2bd2,0xb0d1e05e5c20113d0100e8901120e89a,0x394c1a0df6f200d06e5c13d013dde1c0,0xbe5c289e5cee1c8e5c2207e5c21ee1c2,0x11218e5c9b111e04e10111290c5e18,0x20d3920d9e1c02fe011fe5cca8de5c,0xd002f5c3980f5c9e1c20d00209e5c39,0xd694ccbf0913d2289b1d203f5c12bd1a,0x9021c82b0f5c2bd1bae5c89a913d0913,0x8909809092892b13d2b13d6f5c092bd0,0x9a9a9890e098909794c2bd0909dbf09,0xf5c097f5c891f5ca92bd09ee5c09213d,0xbe1c7894cbe1c777fe1c79977b1d8e28,0xb2f5c99be1c7fe5c722799996e5c777,0x6ce5c891e02e107e11b6625e69f5c71b,0xd1f1c000f1cee09f5c891b5f5c001e12,0xc1f1c20d00191e0521c28d0020d28d20,0x1e093e3b09ca3b0900bf5c28daf5c521,0xca3b0e093b09b94c2f1c0909ca3b092b,0xf5c09cacaaf5ca92f1c09209193b09a9,0x777a77a777197a7a1ed0d7d0d7ad0d7c,0x9d0d7fe5c4b799ca4b7774b7c94c3f1c,0x5e1198e1df5c7cacabf5c993f1c72971,0x5c24d00116119124db4d1e02e1014f1c,0x3a3913e0c9a4c03e0c1190df5cb4dcf,0x1e3920293a3903e0c065902393903a29,0x4ca9d6d39a9809a939248d09a9809d3d,0x1d1e3a293aa939d6da90a9a93939a9aa,0x9ba4c99e6d999979923958d7999977a5,0xe39b2d3e0c6e09939e6d9900e9939399,0x939d6dd6d0ea98e3903a3a393e0c2e00,0x39039a9d6d3939a9a90e39a9d6da9a93,0x9951d8e3aef5ca93939d6dd6daf5ca92,0x9399999393999e6d99993939e6de6d0e,0x6de6dbf5c99293a03a392f5c3999e6d3,0xd12d20d7f1cde051d8e0ff5c993939e,0x5c12def5c61d7f1c20d00600061d12d2,0x81e09890989fafa0982e092bd89092ff,0x6c8982e098f5c8909898090960980909,0xf1c89098909809091e8909890989fa00,0xf1c09cf5c096892098989098909ca4c8,0x7799770e8aaa2277992e78989ef5ca98,0xaa7a89897992e7cb9977679f5c789799,0x89897897da4c9f1c77a77a771eaa7aa7,0x3e61668989ff5c999f1c7df5c763b297,0xe1268989000890111891102e1892e189,0xaa1e01e103e189896606161191e89001,0x8a1e02e106e16e68a8a89011cb8a8989,0xaa92e64d1e1a8a8a006c89001e15968a,0xa51aaf5ca9d21ca90e6e0c1a1a64dae1,0x9b95206ca9106cdad6e0c6e0ce91a491,0x2eb9022d22d28d64ddada3fc8f93d55b,0x10dbf5c9928d7bdad28dc8f28d05d05d,0xc25d28ddad28dc8f2eb9306cdadc8f79,0x10db95b99925d997bdadc8fceb999406,0xce022d7e0506c99106cdadc8fc8f79b9,0xd00190804df0b5c20daf1c20daf1c22d,0xcbf1c3ed4d02feca0b8206c4dfaf1c20,0xc2ca10dca49ca92deadbf1cead92dab4,0xc3d2e094b09606cead106c92dbf1cbf1,0x9a4b094b0e091e4b099a4b09c3dc3d09,0xfa09199a4909a924d0924d09bb4ccf1c,0x9ab6adf1cda2a606c24d206ca9cf1c09,0x95d0db9d0dcadb4cb9df1cd0d1195b94,0x11b4d0e7a7191b4d1706cb9cab9df1c2,0x4d7b4deb4c0e7a79a24d0706c1ef1c19,0xc10d90d24d306cef1c8a10d24db4d99b,0xb9ca0c4cb9df1cd0d0eb977aca4b7df1,0x7a3ed0d7ad0d6e7a806ccab9df1c29b9,0x1cff1c298190e7a1eca95d1c4cff1c3e,0x7dd77a77a2e77adf5c7caca406c95dff,0xcef1c7a77a777b4d24d99806c7ef1c7a,0x9ef1c78a7197a10d799b55c7ef1c72c4,0xe90305c539265c3a205c606c24d506c9,0xe93971dff0c405ce9ff0c80d491af9c9,0x8b4793a906c239e9ff0c1a409fa39392,0x393a293921d8cf505c798cf90d10d3a4,0x6b06c29605c4a06c2939798cfb9478a2,0x3d12d0012d365c11bf705c01bf119059,0xf9465c805c496c94aa8906c01bf049a3,0xd09905ce90980d4909490909f9c9e9c9,0x2dfa09c06ce9090940920909e9e90971,0xd72988e06c7297a05c10d729d06c51d2,0x4d779797565c21d7b05c79790d10d710,0x5c9a33d54d061d33d08a7c06c7977428,0x83d83d92dd4d0e3921e39239a9665cd0,0x83df05c83dd8d83d92dc06c83db5db5d,0x216ca9a9fa09116cd8d92d8e983dc85c,0xea9906c8954d09a98093ba961d33d9a,0x7929116c86da90e9a961da9015ca986d,0x3ab9291e79051d479393941d002c593d,0x2d22d1901e51d59316c7939002cb9294,0xc82d15d3a22d22d3a2923914d14d82d8,0xa0416c03a3915d22d03a3a393982d215,0xd10d9912d315c99a06caaf3d0316c6ba,0x7a2b94ed4edb9b93ab93a29b9b905d05,0x6ed93db9b925db939b9415cb96ede06c,0x799934d393902d002cb9b97929516c39,0x4d716c79616c39002cb9292e793a3a29,0xd34d816c8a82d34d615cf06c8a14d793,0x5d23914d14d82d82d95d7a0e3a293a82,0xeb95d3a416c393982d715c82d15d82d9,0x9f3d7999974b998516caa0e998a79939,0x46d9907999765c99815c9946d9999cb9,0xbad000590b06c0890102c100119116c,0x3a0b216cbad0051d012d0865c0915c,0x461d12d61dd2d8a0c0022d61d1e061d,0x39a1d593de0de0d4e0d3940e61d8a0c0,0x2ca1df939d1d390d1d4e0dd1d41dd1d,0x39e2dff0c0e1a1ee90e3905916c0e392,0x3a4793a3a4a16c3939ff0c1a7b4a9b3f,0x98cfb98b49934d393902d8cfb9b90e79,0x461d916cd2d1bf7e0c16c43ab16c793,0xc3a20d41dd1d0800040316c8a16c1bf0,0x9c55c0e16cd1dd1d302c0600d1d40d16,0x4da90e1a1ee9d1d39f16c392b64de903,0xa9a9026c001c1a7b4a939a9a9001c1a6,0x793a88226c993a9905db90126c51d22d,0x1cb98b439e16c99101cb905d3bb9b92e,0x51d0a9b3f051d39d1dd1d09999026c10,0x86d61d12dd2d61d022dd55c061d61da9,0xd86d4dffae90e61d86d61da94df61da9,0xf3939d1d402c1a1af16c39e939e9e961,0x93939526c39402c1ae9f9e9391ad1db3,0x502ca9c900e39d1d502c1aa939d1de9a,0xc83dd8dd8d83d92d83d02fe39d1da939,0x397939e939d8dd8d92d931c92dd8d026,0x1aa9a9e9d1d398626cd8dd8d106c92d2,0xda9fa0a961da9b3f4ea961db3f39dba9,0x26ca9826cb3fa9b3f2ea9b3fa9626c86,0x6ca986d86d0ea961d61d86d61da961d5,0xaa9061de9a986d61d51fa961da94dfa1,0xd3a39393e51d726c61d86d86d206ca9f,0x22d22d3a3a393915d15d82d22d22d051,0xd22dbb293a51d51d1e3a39390e3a3939,0x2d99051d22d34d3a3a03a3a393915d15,0x2d12d12d0926c12d34d9951d012d0991,0xd9912db16c9946d12d61dd2d46d022d2,0x961d46d306c8a7961d12d46d12d61f12,0xb96ed6edb95e3ab905d05d39390e05db,0x3d3a05d05d39396ed25d3939226cb939,0x905db26c79a26c25d39396ed6ed29b99,0xd95d34d326c82d15d0e3a393902d34db,0x6c82d34d3915d25d293a34d393915d34,0xd82d95d82d6e3a393915d34d95d34dc2,0x290e3a926c34d1e3995d25d393915d15,0xd3bb99999793a99393915d15d406c95d,0xd998a09934d9934d3e9934d25d399902,0x12d9961d9934d2e9912dff5c99626c46,0x946d46d0e9912d61d12d46d99a26c25d,0x8a99012d799961d46d9925d9925d61d9,0x61d0badbad000726c61d46d46d506c99,0xdbad051d71f022d022d022d51d0c16c0,0x2d059051d51d61d12d51d51dbad12d61,0xdf9c93a51d926c12d826c61dbadbad2,0xcc15c04b09d26c33d6965cb15c0c9f98,0x959f9fa809fa5909890982e09fa59a65,0x9e26c336971d0e691a3e697ef9898090,0x136ca933e9e98f26c690b49b3333ee9a,0x909136c33d602ca989090e9a89fa09a9,0xd80d49f9f9c90b33da9602c9a0c90e8,0xa9702ca96b0d09c9e9b0d2a971d702cb,0x90989098090980e09c90e1bc9a9b0da9,0x36cb5d9edf7dd4d892289fa89809096c,0xaba5cf7d9edf7df15ceadf7d2e8983d2,0x336cf7d9edf7dead2e89626c9edead8f,0x2899ed025c9ed10fead9edeadce89f7d,0x9c9726c116c9ed9ed606cead8a89fa89,0x80e09a9e909436c271d0980d80d0949f,0x933d09fa236c8090959e90909fa125c,0xa09225c80909a91efa636c0e09536c0e,0xafa0e891ec3dfafa5e89336c80909dbf,0xbdb0efa8989fafa8989631c325c631cf,0xc736c992fa8989826c216c631cbbc3db,0x2c119aa596825c659596725c736c625,0x6c02999aa892b525c802caa0999a8918,0xc75919836c2990d296aa89316c802c70,0xaa0e7ab25c7194b6a36c7936caa67a25,0xa8989731cc25c731c8a8a3e7a6aa8a3e,0x26c416c731c731c7a7acb2e8a89898a8,0xcd25c831c3eaaae7aaa0e7a298a89899,0x26c516c831c831c190e7a297a1e89831,0xd297960d60d135cb36c035cb36c8989a,0x76260d79299960d21d77235c99790d10,0xaaa8a7435c78a8a729335c797760d997,0x6c29894bf25c802c0eaa89897802c77,0xa2960d60d7a0e8a89616c802c806caaa,0xd60d14dc36c82d902c835c82d902c0e7,0x90d710d29760d82d82d902c7acb8a260,0x978ab65c935c99778a7a7972721d790d,0xa2779721d790d10d2978a236c9977597,0x8a898977992e78acb997759278a998a7,0xaa7cb997768a8a997a8a78a78a78a78a,0xa7c65ca35c9977a0e8a789777d36c777,0xb8a7997a8a8a7992e7aa7336c9977cb8,0xd65c70d11b35c0162a12ada1cb9977c,0xd06c2b436c0114629666c9f9eb5c6459,0x110b6291e6c959f940070d102ada1116,0xc1e02e1c35c04e11919118e19624bf90,0x6bb1c6012b2b6bd26c001e12a199b4b5,0x5c0590e65c111d35c01e119159bb1c59,0x15989596896892b2b636c01169a33d0c,0x3e18e190e890116aa598900011011911,0xaaa8989001e12a19aaaa1e02e1010e19,0xa]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_d_8 : List (List Nat) := ((s31_d_8_0 ++ s31_d_8_1) ++ (s31_d_8_2 ++ s31_d_8_3))
theorem s31_l_8 : LevelNA s31_T 8 s31_d_8 := (LevelNA_append (LevelNA_append s31_l_8_0 s31_l_8_1) (LevelNA_append s31_l_8_2 s31_l_8_3))
def s31_x_8 := toC16 s31_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_8 : 697 = s31_d_8.length := by decide +kernel
def s31_d_9_0 : List (List Nat) := decSt W_tab 375 [0x288a27ddf607,0x288a27af2eee,0x3b62621e279c2e,0x56fd1b2ca10713a9,0x8a6c30f14a2c62,0x3b62ca073058c5,0x56fd1b35914dcb5e,0x3b554cca56b716,0x2792d8a78ae136,0x280517468cec06,0x3b626088ae1f07,0x288a928d4651,0x8abd294b81bfb7,0x3bb358c37b56a4,0x3bb34f8e124f61,0x9e2ea4cef3b2b9,0x28c16e6c14c4,0x3bb358c0527e2c,0x3bb358c0529cef,0x28c62ed88c37,0x3bb358c09934b6,0x28c16eb50984,0x3bb358c0a839ed,0x8a79ee61feedf0,0x5eb661d29b7a,0x3bb6c3989344c0,0x28c16e6c17b6,0x28c16e6e3d05,0x28c16824e9b6,0x288a27aebe85,0x3bb358c0526838,0x6bfc57eee692,0x672148145b948e2aa,0x8d5221f129b205,0x4667465ea3a4bea,0x6721481457a6fe66b,0x466745cb4d144a7,0x3b626020fcf5fe,0x3b62e1098dff63,0x3b626020fd2367,0x3bd511d8727f50,0x3b626020fd0792,0x20bc98fc1c864f6,0x3b62602118bdcf,0x3b6260214c3d67,0x292fef5871b2,0x3b62602145cd74,0x7982d078c064,0x3b62605fd1847a,0x3bba175ebf3bf4,0x3b62609eaec586,0x5d401ca6acc5538,0x3b642356e9fd69,0x8a79b71b419a3f,0x5e7f1b1547c9,0x288a27aec11d,0x3b626020fccff3,0x288a27aeb852,0x288a27b74d95,0x3b626020fccff0,0x288a2adbf73a,0x3b626020fccfef,0x2880f572eff7,0x3b626020fccff1,0x1b03b8994e4b,0x58b9bf7df6fa1b86,0x3c91eb2c5953e6,0x898078b91edb7e709,0x5dde3047c323d3b,0x3c55379aaa76b8,0x56fd1ad0bd5bdfe6,0xb1fe9f60fdbd76,0x3b62c0d1e78716,0xcad84b38ed34dd43,0x8a6c30ac481269,0x3b62602118baed,0x3b626020f88572,0x3b62605667c967]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_0 : LevelNA s31_T 9 s31_d_9_0 := levelStepA_fast (nl := 697) (nx := s31_x_8) (decHints s31_P 3996 [0xd9837d691fd6a91d2e6a91d6a6a91d6a,0x6d0b44867d6a6a57d1fb1d96947d5e41,0xb1d9695bd3e43e6a470d48e2a68d1880,0xda2e2a8bd18877d0b446a6a2a2a78d1f,0xf929f94e4da4443e6a70d0e6a4447e2a,0xa6a2a2a59d173d0e49f9496f959f99bd,0x1d2a0b0e492fd187d01d4949f9f9446,0xde0da02c47de0da02c4901df9f49492a,0xa01d2a29296be0d401da02c6a2b74d5b,0x49491101d19e0db1d01d29c9f949e0d2,0x9111969d01d496be0de0da02c4901d8b,0x5e178d1e157d01e11911191c3f190191,0x1111911101d01d62e12912159d1111e0,0x980dbe49c95e4911bbd01db6d01d1100,0x80d77d80dd3f80dd3f06de9d3fd3f0e4,0x80dfa0e80d201d0ee901d0ed3f01d71d,0x80de9e9d3fd3f49490b49b6d0901d80d,0xd4796a04d2adada10da8d0998d01d80d,0xd3e10d1191901d4901d2a2a2989d7901,0x4d01d21da6d7904d56d7904d10d90d01,0xe01d798a7901d79292901d201d7901d0,0x1d04d0e10dcbd01d797904d10dbbd71,0x10d01d3fd7a01d01d2901d14f7901d79,0x4d21d04d7bd790e04d49d7904d04d9e,0x9798a79201d87d0e7901d7904d04d01d,0x8d01d1e7904d04d10d10dda10d01d7a7,0x3e18bd1e168d0111de19597e19dbd79,0x1100111919da199a69d11aa1112fd11e,0x1101006e10119e19598e191b0ba8dab,0x8989119a9a00111919da1911aa19a9a0,0x95e545555e6a70d1e6a56ace2ada3e2a,0xf91e492494fd6f9f959f9da0b4949c94,0xa5fd1224949f9f9556a6a2a2a2224949,0xa6fd129af1f9f9ff9f23e54e6a56abe2,0x11019111198fd199d27fdf9556a6a2a2,0x12929223e1292922101e1190e2922219,0x200111196111212226fd122229291e10,0x80d0e4980d4e49c949c99e491e129292,0x90971d80d0fd80d22091a0fd80d3e49,0xb4980d80dfa80d222091a80d81a80d22,0xb2929ebd0980d80d221a1a0fd0949490,0x1e290d0e10d90d0e10d0e291b8e29da1,0x227721d90da7d90d227b9a7d90d0e10d,0x90d8a90d1e299d90d2277a7990db990d,0xbd710d10d22b9b9a7d710d10d1b2990d,0x6e1010e1910e1910e1910e1959de19f,0x111919da19118fd15fd19a9aaa11011e,0x3e80bfd6a5afd339fd11fbdaaebd9a00,0x8cfd6a51cd0300cd6a55b8d335556a6a,0x24925556a0ee02c5cd056aa9d33cd355,0x5101931d2a555efd2dfd22920e02c552,0xfd31de02ce02c552224925554949228e,0xf02c1f02c5556a0e196cd0552224955f,0x9db0d52d6e52a5580192919492e19551,0x2d282cb0d551919f02c155801e19555b,0x9cb97d97d49cb97db8d97d19195524f5,0xe497cd495ab9d49495a5a49cb97d97d4,0xf5a494934f5a97d97d49495a10f490b1,0xe2a7e56a6a2a2a8e6a56a820f4949ba,0x94922c82c1b82c1192bdadacaf229255,0xf31d556a6a0e2a1e249daf20e2a7cd24,0xe56a6a2a2a2e6a56a44f12a2a22249ea,0x556a6a0e2a40f1274f18854f2550e2a1,0x926a0e1910cd012cacd12a2a50f28faf,0x994f21919290e19102249252e1911224,0x12c1191920e190e49daf24949222a0e1,0x1292922101191970f122249191960f00,0x1222929510111019112929226a3e1191,0x200112a1da1e1190e29492a4f12e2192,0x9221e129292211cd112c111191129292,0x9d0112c111280f2240f2229291010292,0xe56a6a2a2a6e6a56a90f1c4f1292922c,0x90e190e2a490e1910f00f361c550e2a5,0xcd361ca0f00f556a6a0e2a11919da192,0x34f393a0db551edb8e519192a2a1919b,0xf3accd4ba5da5dda555c9d03a060f555,0x3cd0fd249224924949249249d4f055b0,0xf2221a282c81a220fd0fd80d0fd220fd,0x2988e4f80d22ccd1a0fd0fd0b4980da0,0x2a7da7d90da7d22a7da9da7d0e291b6e,0xda7d1b2990dbcd22250f2b924f90db92,0x6a56a2a2ada6e2a88fcd90d22b0fb9a7,0x6a6ada2ac4f1d0d170fbafcad0d3e54e,0x195191196a191191dd1fcdd0de4fca55,0x11e010e194e1012a1910e19291949191,0x110e1910e1910e1911120f89aa10e191,0x912dd191191191191110ddaadcd89001,0x89aa100aa06cd111aa1212c15cd212c1,0x1c0faaecd89d4f0212c1da1917b4b8cd,0x1d4949e9ff9f49492ae9f2a0b49491dd,0xda0da1d5a1d74da0da0d312c6a312ca,0x9b1d49492a2ae9f2919296638d59e0da,0xd4938da1d312c49e9f2938dc9f98b494,0x660e192e1011919da1918e19a0da0d38,0x9194966620e19d3d38d60660e191e061,0xd3ddd3d001119196191b29da19619192,0x1a1a0e4980d7e49c9ae49661919d9d38,0xa1a71d80d412c80d09412cfa09412c09,0xd80d280d3dd09fa80d81a80d091afa1,0xdc3dfae9d23d1a1a412c0949490b498,0x59597a4923d5b96a512c2adada2b80d8,0xb910d10d90d90d2e10d2a2a2919197a6,0x7a23d23d38d797a9bb9b921d7a7a738d,0xbb9512c10d0e90d2990d29d9d738d8a2,0xd77a8a38dabb9b97512c0e10d90d7aa,0xa90d77a8a7512c7b9b99e10d2990d7a9,0x23d78a7990d7a90d77a8ab9b921d90d7,0xdabb9b9512c710d10dda10d290d7a90d,0xa2d69a2d4a6aa2d91d4a90d90d7a8ae9,0x15fd94a805f34ba2d699fda2d0e691fd,0xd0fa2d369e4d8f9d4a835f4a6925f690,0xbf4a75f6986dd369c0d695dd3e0fa2d8,0xb91d6e69884c2c395f6985fa2d4bf4a3,0xdc5dc5f6985bf336925f0e69369696a1,0x6969e5f1e69d5f18d6bf3334c5d70dc5,0x1e69fc2c18d8f5f6969333069d90e693,0xf31c2e337d0e7b4a536a391d4a806f33,0xa311f334a26f033d94a16f693334aa3d,0x34a8bfa3d4e321fa3d46f33d5d3336f4,0x9d32de7d32de7d89bf1e366fa3d56f4a,0x35f32de7d6a32d91de7dafd32d33e7d2,0x463d43b70d0e63d96f338886f311f338,0x9888f6f33e6f693888b6f3341f32da6f,0xa88888dd3a1f391f32d8871fe7d061fd,0x9d94ad900bfd0d90d9d90004a6a091d4,0x37f027f086f4a5bf4a7f2cd9d94a69d,0xad90bdd0d90d9889ddd973f002ad01ad,0x1110101011010d9088883ad0b1f4ad94,0xf414170d0115e027f07bbbeb8f9d6a10,0x88897f0085ad01013001001cdd0108d1,0x3c5f69e4d70d0ee4d4e54446a2e80101,0xc0d698ad36e400d9c0d87ad33037fabf,0xad0edd3c7f0b4412fc0d802f559ad030,0xd96f3d5d3370d0ed5d4e5444556a2e5a,0x22f5530303335e4d7f030d936933301a,0x2ad63d33d0f554444e5e7f01e344338,0x41cf308f380cf554440ed03032f44433,0xbabeb55f70d0ded05e54446a2e518f04,0x8623c582e0842f6e400d9000d91e09,0xf19ddd99babebe0f4446e80088828f44,0x482f18888868f5544472f1d9441d9848,0x69650c69536a391d6947de0d69a1d0b4,0xd337badd33695dd3a8f333a1d693369,0x8f033d9348fe0d42f3e0d3698ad3434e,0x6933c2fe0d88a2f693336992f336969b,0x69332e696a1b91d69b8d37e6983ed333,0x52f469043c6933369697b47f6969f33c,0x143c6969069d96933369693696958f5a,0x91d69d9000698d8f6969336969e2f5a8,0xf3e5f69c0d643c0ed9000cd0690696a0,0x5cf1ed90032f030c0d4d940d9d90d9e6,0xd9d9f2f08943cd905ed0d906906992f3,0x696a1010110101011010d9003f37cf69,0x100690690b4100114e01e43c0103369,0xd9d9000d90101336969008f8f010130,0x9f6f33153c0ed9330030d95d96a0dbd9,0x300d933691ed9003034d940d9d9030d,0x101011010d9033d9d9337ed089cfd90,0x15e0119f001bdd0cbf336dd6a1010101,0x300113f0acf0015ed03341410072f10,0x1c57d000241c010139f329f3008bcf01,0xed0309ad049fdbf3365f001cd03024,0x9f053f38ed343f088dcf00833f3323f0,0x71f8bf6975f56a91d56a56a56a6a56a7,0x9558ecf70d6adcf0d90d969a2f5e80d9,0xc70d0b41d41d6a4a91d11dc9f08899f6,0xa11d4a04ad98073c4a3f63c694a8d63,0xbf4a0a11dcfd0a11d0a11d67d0a11d0a,0xcf0a22f0a7b87bb1f4a881f56f4a8ab4,0xd41decf11d7b4b1b4b6b5b9b68f0a5b0,0x8888873c0b41d41d0a11d88888273c41,0xab7f0a11d2cd0a11d0a11d39d0a11d8,0x41d7b4b1b4b6b5b9b78f0a5bf7f0afdd,0x70d446a4488888e73c41d41d89f11d0b,0xbc2f0fb91f9bbb85f6e5583c445df1e4,0x3c08886df41d41d5570d443f07ed06b5,0xe6930e0b40e69b83c0e696a1b91d69a8,0x69c7f697b57f33696995f0e6938e6900,0x933369697cf0e693693cfe928f3e9369,0xb69e83c0e698c83c336dfe9ab273c696,0x31a693cd1a6906d5b691a69bdf693695,0xd71d8b29f388fe96b08fe937bc1fa1f,0xb991d91d3388093c37dfe9ab8b99f697,0x3693cd933693334798493c1e3393c36a,0x3b953da9d3b9b933b9356d79b9b953d0,0xe398f796b1cf37979337937b67f8dd2e,0xc53d8793c33883c79ab8ba9fb98b39f7,0xb9b953d38d93c33798b93c3a93cb9993,0x62f797b7b77f34c2cb953db953d49d79,0xc3983c79ab8bb9fb970d21d303f1ed79,0x169001401a3c011d90086a1018db093,0x1d9007f9b9ba5f01010101011010d90,0xc00ab1df0101d9001d905b6b82f1015e,0xd93a3cd90d9002a3c0d90006b4b3bc83,0xe7f0aad17f9b9bb5f5cd0d90d968d000,0x4b3b1ba83c0ab9bc9f070d05b4cf18f0,0x22e4d09d27ad09df9549dfd25a5af96b,0xd22c94f94f9225a3c424c91e24a3cf92,0xe20e5a09d88a3c227a3cf909d6a3c073,0x25aa7f09d5a712c2a5ada712cefd2db1,0x2e25aaa3c42c93e209d09d70d0e09d2e,0x9dea3c5a6da3c59ca3c3e2c924ba3c4,0xc01f9549001f98880b3c1e2fa3c5a09d,0x9f9404c9000f900ef94a3cf90812c812,0x61e1f91e1004b3cf90f9812c0020c94f,0x606000f970d616616111f91012b6da1e,0x9001e166291e60b6466f9665df9460b6,0x41e20e912c55446e51e66b3c60d5b3cf,0x2c554442e21e42220a12c22920912c44,0x73d1b12c3e58b3c0441e27b3c8912c91,0xc9c90f906059aa3c52dc90c95959f940,0x448e808bb3c40ab3cb12c809b3c2e402,0xd5a3c60d4440e8d73de8d60d65d1ee8d,0x44eb3c073d444073d65ddb3c60d05973,0xc01c3c60d0c3c65dfb3c3afe8de8d554,0xd4922492249e0d49f94949a1d49442c3,0x42422c12cc12c1e2e0d8adc12c0ef9a1,0xc493e2db3ce0d9b3c1e24220ef92f922,0x1985c3c1e24c3ce0df9f9c12cc12c3c3,0x60595913d22903bd03bd013bd5490021,0x2c9f901e24040eb3c000222660f90f96,0x2e2001019d3d0d3d002207c3c3bd02,0x8c3c13d2229203bd1e209ad3bd10e3bd,0x3d3bd3bdbc3c02ac3c1e29c3c003e260,0x5493e5da52a555ec3c01e2dc3c0cc3c1,0xcd0dca073de12cca49495556a0ee12c5,0xc3c073d0e493c3c496e5101973d6b6a3,0xc00d3cca494955fc3ccade12ce12c45b,0x4f9f9c9f9f970df95aff92af9daf91d3,0xfd1a39f9f9e91a1a5af6f9590ef929f9,0xe9f9f90e5af39f9f9e912f5af1a4a1cf,0xf93b7c3c392ef9fb3ce91b7b3ce939f9,0x4883d3c39f9f92d3ce95af5affc3c1a4,0x41d0e08dae57d3c446d3c44c9444c94e,0x51dd1d6b7a3c3a39008d08d393908d,0xd1d08d08d5544dc3c0390d1d394c3c39,0xad3c09d3c398d3c392d3c]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9_1 : List (List Nat) := decSt W_tab 375 [0x3b6264f11c4d06,0x3b54e7b442ab57,0x56fd1ad07b39bfa1,0x2792739176d577,0x288a27afae5f,0x28195321d35e8b,0x288a29eba6b4,0x50e69410ed5f776,0x3739d82d0b71e,0x56fd1ad0bd8f5f7e,0x3b6260214c3a85,0x3b6260a1d7b10f,0x56fd1ad0c6a9a749,0x279273dce6bd1f,0x288a27af1a6c,0x3b62614b8f3579,0x288b556e5cc3,0x5860d473d7fae0c4,0x8b5f0825b553df,0x3c55379daeeacc,0x3c552e6845e389,0x18b4c167081b951,0x4119fd9d75a45a,0x56fd1b2c5c320955,0x577d983bca69cd0b,0x8a6c30ac75220e,0x3b62609869b41a,0x56fd1ad0bd3baa53,0x3b6265331e37b9,0x56fd1ad0bd3baa52,0x3b54e7f644960a,0x288a27af102b,0x104bbfb771d1a400a,0x104bc532e1c07f784,0x3b62622ddeec71,0x8acaa6885b6165,0x104bbfb76de4143cc,0xb1fe9f6402318a,0x104bbfb76de4143cb,0xb1fe962e992a47,0xb1f118f1bf889b,0x288bd97009ee,0x4dd031eb7d860c1,0x351e46ab0a2eb,0x3b631d26ba9655,0x3b62605fd18198,0x56fd1b2c5be4c41f,0x3b62605fd5c65c,0x56fd1b2c5be4c41e,0x2792cf7221d9f4,0x3b62602190e499,0x577d983bca1c87d5,0x3bba175ec37dd6,0x577d983bca1c87d4,0xa80fdee0599daa,0x3ca627079fc66b,0x8a6c3129de1a20,0x56fd1b8871ff0cb3,0x3b62609eb30768,0x3b631ce7e19a17,0x3b559fab07f868,0x3b6260240c0a41,0x5d401ca6ad0971a,0x5d3f443fbb297d0,0x2f2d2c27a447,0x56ffafc450bdea38,0x3b642356ee3f4b,0x3b626022361df6,0xcad84b393ba4f431,0x3b62606f88d1cf,0x8a79b76cfad247,0x288a7967f919,0x8a79b71b41975d,0x8a79b71b45dc21,0x8a79b71e6a85c6,0x8a79ade9017e83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_1 : LevelNA s31_T 9 s31_d_9_1 := levelStepA_fast (nl := 697) (nx := s31_x_8) (decHints s31_P 4053 [0x2c71d0ef9494927e492ec940ec943ec9,0xc2225b3c0ef91e2022c022c22e9c7f02,0x9f9f9022c022c49494c92220c3ce9bb3,0x10d222cb9e3f6e2295e28bd3c228d3ce,0x9edde3f21d0ee3fb9222c2279b990db9,0xc3c79cb3c2220b4b3c8a84de3fe3f227,0x229d3c793d3c84de3fe3f0d3cb942221,0xf94fd3c005973d596f96e4d05498dd3c,0x5973d2b3caa073d010bd00011973d2c9,0xc04d3c0bd0073d073d1b2c3c3e066059,0x73d073d000e3c05973d6073d0000bbd3,0xe0bd6cd073d073d00101973d073d1e3c,0xa008b9a3caa890bd899a0bd0aad0bd10,0x33d0bd0bd1d3c0409a6c3c898b3c0899,0x2e5c9c94455ed3c89cd3c9aad3c05d3c,0x3e3c552221ec93e402e3c22c9c9470d4,0x10194e0890059066e05e3c022c9c9448,0xa9a009a008989105e3c0322c09a9a3e0,0x6a8989009a9a00322c322c004000aa09,0xa552929552a2a6a6a29296a6a2a2a6a5,0x9222a2a556a6a0e292229292a2ada1e2,0x221012b6da666160e29221e16e3c1292,0x29294606660629292270d61666162929,0x10111e6292922001e1292942e29c94e2,0x60292922612929221d7f422c610e2922,0x62929228e3c0422c17e3c10e29222929,0xb0d52d00029592940522c152d5e59e3c,0xdb0d4052d522c801e4000292b0d0603b,0xa0ed0d55622c3e5da622cda52a558052,0x19d0d490ed0d04e0cd0dd0dcaca5556,0xe0c45d0d0d0d0cad0dd0d4e57e3c1d0d,0xa4e4ae3c0d0dd0dcaca55d0dd0d4e0c4,0x3a00af3a3a393941d0e3ace5443a2e43,0x55443a03a0393a3a8e3c03a03a3a390e,0x296d5d080be3c03a3a39393a3a0af0af,0xd2f01aa000101193b29204059aa5929,0xa890aad2f00aa0891e06605959aa9aaa,0xa0d2faaaa08900059aa59aa60d2f000a,0x90e7fd2f11eaa0aa089006e3caa1019a,0xad2fd2fae3c0400eaa000899a2eaa898,0xce3c470d44e54455aaaa8989be3c0aaa,0x3c55fe3c030ee3c333e40de3c63d63d3,0xe52a5da544554f3c03f3c32f3c34480f,0x9f922c929e40a4d1e2f9270d0ef94446,0x3c01e2f9f944a4da4d552e2f92e26f95,0xa3c23e40a4da4d2a4df94444e544555f,0x8f3c27f3cf944a4da4d556f3c020f9b,0x3c0722c63d722c32f0722c1492809f3c,0x659222c9f902244059059229222401ee,0x22c000101900e29223e022bb1c0722c0,0xe292220010fe3c0822c029292200ed08,0x2c822c006000202226f3c02229290000,0xe9e91a1a1e2c92c97e21e02929220082,0x922e908fe9922ce91a1a80de949e9222,0x2e9e9222922c922c71de92f3ce9922ce,0xe922e9e9922c922c1a1a42e9e9fae922,0x27979b9b90e29793e29793e29ddfa9e9,0xc7922791cf79a22c79b9b9797910d792,0x9227979222a22ca22c21d793f3c79a22,0x9a22ca22cb9b942979798a791e28f3c7,0x197e059060cf3c7e0bf3c99797922797,0x104f3c0c7d0c7daa89c7d018f0c7d010,0x7d0040009f3c05f3c089aaaa0008b3c0,0x2a19da1905e1900bf3caaddf8900c7dc,0x70d0b22c0b22c52db0db22c0001959eb,0x59c90df3c0f90b0d52d0595945e05959,0x3cb0d00b22cb22c1919292905945902e,0x52da0d552d5198b49595900ff3c52def,0xd052d0292959c22c152d42f74db1da0d,0x52dfbb1de0d9b3c452d52d29c9f9f9b1,0xd52d004cb1dc22ca0d52db1d52db0d06,0x35dd22c5a519b9db0d5a5a49b1d52db0,0x4cc9c903bb0d3bb0d29c9f91d22c52f,0x204c8d22cf22c63bb0d52db0d6af5a41,0x10e595191904e190e5919196af0eb0d,0x52d463e059295920e5961152d1032c10,0xc52d304cb0d005959032c11919600b0d,0x1d0001efad0051d0be564e464e406404,0x4c00fadfad55442e00b004c003a0005,0xd52d4b0df90f9c959c91b0d519008885,0xd2af28f71dfa1ab0d1ac3d80d4963bb0,0xd8bfae9e9bb3cb0d2c9c9faf9f9fab0,0xfb0d1a8bfab0d504cfa2afc3d8bfafab,0xfa1ac3dfafab0db0de9b0df91bc9fa2a,0x1d0efa1afafa282c1ab0de91a80dfa49,0xee9b0def3cfa20efa2afb0de92cf2af7,0x4ce9fafa2af2afc3d1a4fa304c0efa0,0x2959cb8a183f519197afafa904cb0d6,0x2d7a7a90d10d659cb8a52db0d4a04c29,0xd8a29298a28a83f52d38f21d8a7a24f5,0x404c8a52d8ab0d52d8a797952dff3c52,0x290e8a52d83f0e7a8ab0d704c8a83f7a,0x7a90d8a10d8a7a7a0e8a52db0d79b04c,0xd83f7962f83f21d0e8a7a8a8a7a7a79,0xa8a83f83f7a7a41e8a0e79cb3c22e8ab,0x4c470d44e544558a8a904cb0d804c798,0xc155014c6d96d98e04c3e4611d04c1c0,0x49a1da0d5a1d519614c6888214c44114,0x4de04ce0d0e132c160d48fe0d132ce0d,0xd296660dfbb1de0ddb3c60de0d4e0d7,0xd29ebc9f9e0df9b1d60d65d44e0d29e,0x495190e5ae0d714c0e60de0d132ca1de,0x5df04c5a232c232c1232c58f5a232c5a,0x9ebc9f960d65d6af5a4814c65d5a65d3,0xd65d5a232c5a44c9914c5a65d6595a2,0xd0ef94444e52a5da544555aa14c65d6,0xf966c9f9b14cf929f98e461160df9f97,0xd14c60d1ef944332c155c14c673d661e,0x2f0116196619191119119119119e14c6,0xd60d6606000eb3c061666014c6162e17,0xd00111196629292e6291e626c14c660,0xd65d44e9e9165d5191e6024c60dfdf6,0xcfe9f3f80d491a091a44f9c9e90b60b6,0xe90c3c65de971d214ce9f3ff3f09f3f3,0x1ae92ebc9e9c9f9e9f909fa65dbbfae9,0xd65d0ee90965d091ae9124c60de9f3f,0x909fa1a091ae9e90909f9e9c9e909fa6,0x9f3ffa0960de988fe9f3fe980de949e,0x2e9fdf09fafa1ee971de9314ce9f3fe9,0x9324cfa224c60de9e9f3f091a0940ee9,0x6590b60d65d60d47914bd5191960de9e,0x8f794bd7910db9b977a4429424c7960d,0xeab8a0e7960d21d414c794bd4bd760d9,0xc60d794bdb90e79297929024c7ab8a20,0x724c8a60d60d797974bd7624c7a79524,0xe7910d7978a77a7979772979824c797,0x9514c794bd7974bd8a74bd791ed794bd,0x7479279d14c7978a8a0e791c3c7921d7,0x60e597979924c8a224c60d79794bd7b9,0xc6162e182f0111e1915e1966e5965959,0x966aa666e14c61b714c0002c3c066614,0xa2a0e6a56a662b0b0b124c0011191945,0x92829290e2a5529292a2a556a6a29292,0x29292a2a249556a6a0e292a2ada2a2a4,0x929221012b6da666160e29221e1a24c1,0x62229294606660629292270d61666162,0x6292922001e12929c92e29c9296d61e2,0x22612929221b8f732c610e292210111e,0xc0732c1c24c10e292b24c22929602929,0xf9494922498b498b49e24c6292922d24,0xdb1d220ef922cc1c92fcc1cb1d492249,0xf922622296df9222b1db1d220ef922b1,0xdb1d22f9f9228f24ccc1ccc1c8b491e2,0xda1da2f832c5e490b490b492a2e49b1,0x50ed0d832ca0dd0dd0d49832c496a0ed,0x1d0dd0d19a0da1da0dd0dd0d493c3c49,0x832c832cc949d0dd0d8b498b1e49c24c,0x49234ca0dd0dd0d4949d0dd0d134ca1d,0xe0df9334c3ae0d429474d2be0de0de9f,0xaa1d53a593de0da1d434ce0d3a29c9c9,0xe0d43a3ae0d07d41d3ae0dc2fe0d07d3,0x9003a3ae0d004ce0d3ae0d4c3c39e0d4,0xda1de0d534c3a393a07da1d3af24c3a3,0xd3ae0d3939e0d634c3a4e0d07d07de0,0x3a39b11c3953a59b93d3aa1d07d734ce,0x7d07d3a3a3907d3941d0e3aa1db11c0e,0x9e0d0e3a39034c393a393ad24c01e3a0,0x98834c3a3a39393a3a07d07d134ca1dc,0xdf9fbb1d5929296e0da34c74df8db1d4,0xa3eda0db1daaa0d1aa119b1d29c9c9b1,0x59fbb1d714cb1d5c3c0aaf8db1df8d1a,0x9aa834cf8d4baab1d9a0eb1daa9a66aa,0x59aafb1b6aab1db34cb1df8db1d4baa8,0xa19a0d69da0df8d4baab1daab1db1d89,0xf8d4cff8daaaaa0d9aa0da0da24caa1a,0xa9a0eaa9a6c3c8902eaa9af8d8910eaa,0x99aaaaa2b534cf8df8d234ca0dc9b1da,0x494924949c9c949492a490b0e49aaaa8,0x4c97af7af22c9c95a043c7af70d0e7af,0x5a104c2220e0b6d34c59c34c2242c9c9,0xc5a8e34c7af7af49492220ec92c9814c,0x29c9f935d35d0e5a498144c22c9c9044,0xf5a17d593d2e5a344c5ac9c95a45a40b,0x4c45a4044c395a5a3a5a3941d17d5ae2,0xd0e5a444c0e3917d5a051d393a395a20,0x95a17d544c5a393945a395a395a17d17,0x39395a8d1c55a93d3934f395a5a3a5a3,0x3a39393a393a17d17d41d3917d39393a,0x93a393917d17d64d5ac95a03951d0e39,0x8929c9f95a844c35d1bd9a498644c0e3,0xf11bdd8f9aab11920f899ac9c95969a6,0x99a89aa9a9aaa9aa14c6af0144c1bd6a,0x4c6af1bd0e9a899a644c1bd9a669a595,0x9a9aaa3e9a599a69a8989aa9a9a6af94,0xd9a89aa9a9a1bde8f1bd19a199a8cd89,0xc99aaa9aaa09a244c9a89aa9aab19a1b,0x6e199a9a89aa9a9a1b444c1bd1bd9a9a,0xe4af2e24af5cf4af59eb2a19da1994f2,0x96dd44c3e25959488a44c2e2595970d0,0xf4af19192929259c95920e5925959c92,0x22e190e591e1959598054c1e28e44c4a,0x601e200e59611e210e5915eda32c1919,0x59354c0a32c11919c92254c2e2592959,0x554c51d04594b32c100149454c61e259,0x41d51d0f2f0eed08000659654c2c9f9,0xd1e0f24ce44c3a000390d1d40451dd1d,0xc0390954c51d40eedeed1e08754c7bee,0xd1d0060f0390d1d8093dd1d064d00a54,0x44c51d3a3907beed3939d1d41d51d51d,0xedeed22d0c90354c039039039034c39f,0x3e0b65ec951d0c54c39b54c3951dd1de,0xfa2271d0ef92e1c7cf2e1c494927e496,0xe1c2e1c4949c9c94e2fafa22e90ef9fa,0xd8a1e7a3e2297e2fafa22f9f92b754c2,0x221d0e8a3e1c03f3e1c8a8a2290d8a10,0x4c3e1c3e1c7a7ac91e28a8a22792e8a2,0xc9c949492a490b0e498a8a228a8a2b85,0x40b6122c9c910070d1c32c00e4924949,0x492221e0b6602220e0b664022292c9c9,0x1e398ce04ae0622c9c91e0c32c149,0x81c881c00c90003a2e0390393900881c,0x2e1011e1915e1964e5965e591e01e398,0x111919c95966aa69a9a66061e06616,0x95559eb2a2a29290e6a56a6689899a9a,0xe29da2a2a59eb2a2a292959eb2a2a292,0xc10011959eb2a2a292922556a6a2a2a0,0x3f08080006593a29d54c3a0429420d32,0x393a0003a4043a3a003941d3a07ed09,0xe54c3a4039093f93f1e03a3a3993f00,0x3939003a03a53a8093d3a039022d003a,0x3a00393a3a390e3a051d3a3a41d0e3a,0xa1da01151d01e3a393993f93f22d0290,0x61152d11af10070d11af006101010102,0xb0d52d6063e02929064059040c90f90,0x11906064c52df54cb0d1e01af1010606,0x95925929606020006161211106161221,0x10116622164c0115e2254c6222292925,0x9270d0ef91acf96d612e2f922af9daf9,0x2922c92592c92601e2f9240ef9611e2f,0x61e2f9f9364c096d1264c13e2f92e229,0x61666161211101661666161123e1464c,0x1e162266254c6564c26606660602006,0xf96d61a4f121f910111e6864c28664c0,0xd62b24c6f9d44c260020f961121f9113,0xd64c6c64c2b64cf9a64c096d1964c196,0x10e191e06a1e10e192e101da192abe19,0x91e19491964c1264c110e19cad0d5101,0x8de04be0111919f64cd0de64cca00112,0x354c0393a00b2d000b2d0b2d3a39b2d,0x4c39b2db2d0029003a000a64c0364c00,0x222092b090922c92c9ae21e0174c3a07,0xdfa220929f48d80d0949093dd09d3dfa,0xa9fdf09304cfa2271d0948d0948d0948,0x22074ca948d09e64c09291e2e909f54c,0x277a77591e2959598e29374c09274cfa,0x8d8a22739f58d90d710d7d9d7e32c8a2,0x64c99024c7404c8a2221d758d758d75,0x74c9958d7f64c72929222b864c3e2797,0x574c7474c8a221]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9_2 : List (List Nat) := decSt W_tab 375 [0x8a6c30ac27dcd7,0x3b626020f88577,0x891aeda317701d9,0x8a6c30ad65757e,0x2bdd599ee596db2,0x8a6c30fab82957,0x5e7f6cce7fd1,0x5e7f1b1544e7,0x8a6c30ac27dcd8,0x5e7f1b1989ab,0x5e7f1e3e3350,0x5e75e8d52c0d,0x8a6c30ac27dcff,0x1b03b89503d1,0x288a27b31487,0x288a2ad7be2c,0x3b626020f896e1,0x2880f56eb6e9,0x1b03b895153d,0x3c40fbbf3f89d2,0x1d082335964e062,0x56fd1ad04c0b4839,0x3b6264c1edd59f,0x56fd1ad04c0b4838,0x3b54e7851433f0,0x27927362485e10,0x3b63a26b2fd9af,0x3c40fbbf43cea2,0x1d0823359692532,0x3b6260273951fe,0x288a31187948,0x3b6260273951fd,0x2880fbaf7205,0x3b6260273951ff,0x1b03bed5d059,0x5c03f5648007c68,0x56fd1ad04c0b454c,0x27927362485b22,0x3b6736b0a6d57b,0x5c03f564b296add,0x28859663f2b8,0x3b6264c1edd2b2,0x1b08598a510c,0x3b626020f88562,0x1b03b89503c9,0x56fd1ad04c0b43d5,0x279273624859ab,0x2880f56eafca,0x3b54e785142fa0,0x3b54e785142fad,0xd8b1cb0ae07,0x3b54e785142f8d,0xd8b1cb0ade7,0x3b626020f88566,0x3b626020f885f0,0x27927362485cb0,0x27927362485d3a,0x27927362485e05,0xe5637b9595a7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_9_2 : LevelNA s31_T 9 s31_d_9_2 := levelStepA_fast (nl := 697) (nx := s31_x_8) (decHints s31_P 2962 [0x9293e59290e5960e5960e5960e591959,0x64c689aa66061e066162e1011e1915e1,0x474caa274c8900111919295966d64c64,0x9665966c90b1e6466670d6662b6da666,0x54c689aa66061e066162e10166166e12,0x1966574caa374c89001e1291e6aa6664,0x6166162e1016191911191c3f19101911,0x926774c6674c2e6d3d38d66066061e06,0x1011190111e6974c38d874cd3d001111,0x8c3c061152d11af100111af006101010,0xb0d1e01af101600b0d52d6064e029020,0x2e123f01166196666e106b74c52da74c,0x1e660d60d6060009c3c066c74c616616,0xe6084c60df74c60d001e126e74c6d74c,0xd13d133f96d612e2290c211198b10111,0x601e2ac3c2008c3c13d611e296d21196,0xc61e2384c13d284c096d1184c16e2292,0x12196d159f96d6180f121290c1011484,0x88884c096d1784c1684c260020584c61,0xf32c191c3f191191191191c84c6b84c2,0xccad0d100d0d0bc3c111d0d1f32c1dcf,0x84cd0de84ccad84c0f32c1291914b184,0x194c02902000e5d11e010190094c1f,0xdc3c000b2d3a39b2d0043f0b2dbe060,0x394c3a294c39b2db2d2e0393a3e03a00,0xd03a00f1c0b2d00494c0390b2db2d2e0,0x29004b284c393a0b2db2d3a39b2d00c9,0x88e2794c0694c3a594c39b2db2dd84c0,0xd48d2248d8ed48d874c8222b6dd3d48d,0x1b294c48d48de84cd3d2923ba74c2248,0x32c22bbde32c58de32c598e298894c22,0xc23bb74c2258d58d2258d53f58d974ce,0x4c221b394c58d58df84ce32c29292b84,0x166e1595966221e606661666161968a9,0xc84c6484c689aa66061e066162e10166,0xc94c896061616a94caa894c89001e166,0x1042c179f042c90f1aa14f1c10115988,0x94c0042c1094c129689aa0aa0ec3c1aa,0x3fa3f64da3f5593dee5b94caa994c897,0xa3f45da5d84c022d022d64d134c022da,0x1a99f142c01fe492a4c088f94c64da3f,0xe84ce64cca1ac3d1aca142cc3d142cca,0xcc3d3a4ccaf94c1a142c142cc9490b49,0xd0d6ad0dd7dd0dda10d2a2ad0d10d4a4,0xd1d0d1919d0d7a49d0dcad0d5b95a4c,0xb9cad7d7ad7d0ed0dcacab9a9fd7dbe1,0xd0d7a7aca7aca0ed0db99bb9b9d0dd0d,0xcaca0a4cb9d7dd7d2910df84cf64cd0d,0xd0dcab97a4cd0dd7d10dfcd10d6a4c7a,0xd7d7acad7db9b9fd7d5e10dd0d8a4c7a,0xb9d7dd7d2910dda10dca9bb99bb90d3c,0x2c1c9f242c02fe199a4c7a3a4cca1a4c,0x5919da199a234c0ae3c01d3c1242c124,0x2a5da3e544551b0b4a4c9a2a4c0242c1,0xc40f4d70d1ef4d3a39f4d45df4f4d455,0x654cc939f9aa4c393a443a1e43a446d3,0xca4c3944f4df4d556059ba4c194c03a0,0x4142a5da6da6e54455fa4c0298da4c3a,0x34c61e461e47d3c470d616661e14583c,0x68880b4c44115566291e60b6f9666db4,0x4e939e93941d39593df9e9f944c95966,0x9e9f9f9e971d71de9e980d49039393a4,0x2de96dfe9e2d0e1ae91a0b4ce9392c9c,0x54c3939e9504ce9390ee98d3c39e939e,0x2d391a1af9e9c9e94b4c39e2d1a39397,0xd71d1ee980de949e9a90e39e9e939e9e,0xae9e91ae91a1a1b4c0ee9ca4ce92e971,0x939e9a9e2de2d39e9e97dfe9e2de92e1,0xe2de2d1a1a4e9294ca939e9e9604c0ee,0xd593d93d3a29792944796b4ca95b4c39,0xd08b4c51d3a3a3944797b4c793a41d02,0xda4c3a7929297927921d21d797990d10,0x3902d3a79883c7902d1eb979b92b4c79,0x394c993a3a393a79704c0e793a3a7979,0x793a02db9ab4cb9290e799b4c3902db9,0xe7990d7910d793a8cb4c3a397979bb4c,0x7979b979b9b93b4c0e7920e7921d21d1,0xc799902d3902d7979983c7902d791eb9,0xd02db9b947939854c7979804c0e799d3,0x10190fb4c9e059060eb4c995b4c3902,0xd00a83c0d2d9e0fa4c0009a00045d11e,0xdd2d0040db534c00be3c000ad3c01ed2,0x4f0e394e593d393e59e43b1b0b4b4cd2,0x51d0e393a3901e390f4f393941d39f,0x4dae5be40c4c03e39f4ff4f554439039,0x4c393981c4c393a0f4d41d1ef4d3a39f,0xc39f4df4d55440051d3c4c494c03a0a5,0xd5593d09e5be47c4c07b4c85c4c3a4c4,0x3a3e08c4c000cb734c004ad0001e4a,0xd392d3c394e91e08889c4c4ad4ad5544,0x2de2de91ae902e393a3941d0e3951a93,0xa1a64d391a64d9c4ce939e93939e9e9e,0xc2e39e2de2d1e39e2d391a64d391a391,0x98dc4c3939e2de2d64d1ac9e92e39b54,0xde2de91ae90d4c0e39e2d391a39fc4ce,0x91a64dccd1a391a64dac4ce94c4ce9e2,0xe2df94c1ac97b439594c074c390ee2d3,0x2d3a5b993d93d1e3a479881d4c39e2d,0x2d79b97903a4d4c51d1e3a393a41d3a,0xb939b902dbc4c795c4c3a7979397902d,0xa0e02d0e3a3939b905db0f3ab9b93a3a,0x2d0a4cb92979694c174c1e3a0e390e3,0x393a02db97d4c05d3a7985d4c393902d,0xdcc4c79397902d02d79b9793a88d4c3a,0xa39c54c02d02d3902db905db905db902,0x2e04087b1d4c3902d02d1a4cb9298b43,0x51d01ed2d06fe051d0003900041d0008,0xcd2dd2d005900051d00051d0cb834c00,0x2d000cd4c51d051d051d2e03b1b3bdc4,0xd2dd4f022d022d022d7c4c00c4c0d2dd,0x1b3bec4cd2dd2d2a4c059040cb934c1e,0xc9c91012a490b0e4924949c9c91e493b,0x61e0b60ec946066622c9c970d6166622,0x9c90b65966622c9c90011494922291e2,0xc9faf9f9fae9dd4c71d54d80d4959f95,0x99a669a59dbfa89aa0ab1ab119fa2c9,0x124cfa9abd3c54dfa0954dc83c9afa89,0x69a89dc4c54d9a89fa9afa9a0efa9a89,0xa89fafafd4c9afaed4c6b54dfa9adb3b,0x7e9a899aaa9a00eab10eab19a199a89f,0xacd3c9a89899a9a54d9a54dd83c54d89,0xb4c54d54d9a9ac9fa9a9a899a89899a9,0x342cf90ee9494927e498ec98989ec4c4,0xfaf91e20ee9222a9342c22f9f90e4cf9,0x22f9f9e9e9342c342c49494c9222f9f9,0xfa2209bdf442c3e4923e498ec91e4ca9,0x94e2f9f92e4cf909fa22f9f9442cf909,0x2f9f93e4cfa220d4ca9442c094949c9c,0xb5d093cb5de9dd4d98dd4db5db5d02fe,0xb4cb5db5d3a4cd4d292c92224c904c0e,0x54dfa80dfa49faf91bc9fa84e4c1d4c5,0x4b094b099afafa2fae9fa6e4cfa71d6b,0xefadcd094b094b09093e4c0efa893ba9,0xefaa98954d0efa098909193c54dc3d0,0x2d4ca954d09c3d09dbfa274c0efa324c,0xe4cfa89fa7e4c6b54dfa9afa9a4e4c89,0xbd9aa8d9a54d9a899a1e4c9a54d0e9a8,0x599ac9faddf8954d8954d293c54decde,0x9dabed5e4c893d4c6b4c54d54d4a4c9a,0x6ae4c599e4c47929c922270d0ef5d2ab,0x98493cf5df5db9bed0e292279b9b9bed,0x292979a04c790e29222f5df5d2929227,0x9227b4c79f5df5d5a4cb94ea4c0e2922,0x93c14d0e293e192959295e598be4c292,0x4c14d14d191959591e292229292214d6,0xdf3d90d10d2929596aa62929224d4c8b,0x1f3d119197a0e8a29298a28979de4c21,0xc7a8a0ddaa77a66aa59cb8aaa890be4c,0xe8a898a89aa524c8a99aaf3d8a7aa793,0xb8a042caa6aa895d4cf3d7a474c8aaa0,0x4caa8a8aaaaa8a898aee4c6bf3d8a7ac,0xaa0aace4caa1aaf3daa1aa1919aa7afe,0xfaafbdaa7a7a6b7acbd7af3d7aaaaa89,0xc0eaa8989f3d0eaa8989f3d893cf3dc0,0xd4c9b4cf3df3d6a4c7a298a890eaabf3,0x4ed993c4ed6e2910d10d221e10d89896,0xed4ed1b2910d10d22624c7a224ed7a22,0xef5d90db910dbed0f4c7a227d4cab4c4,0x279b9b9bedae2982f4c8a1f4c1e221d0,0x4c222f5df5d22798b93cf5df5db9bed2,0x79f5df5d7a4cb92929da4c4f4c2279b0,0xe8a21d0e8a90d8a10d8a85f4c22bb4c,0x214dd93c14d7a0e8a221e7a9e291e279,0xa7a29298a8a1e2724c0e8a2214d0e8a2,0x4c8a14d8a7a0e8a228d4ccb4c14d14d7,0xe214de93c14d223fd7a14d7a6e29227f,0x29d4cdb4c14d14d8a4c7a2929fe4c8a1,0xa21d6bf3d8a90d8a10d8a298a574c8a2,0xa5f4c7f3d77a7a28a9f4c8a798a8f4c8,0xf93cf3d7a0e8a77a77a77aa0e8aaa89a,0x890e8a924c0e8a89dd3cf3d0e8a7f3d7,0xab94caf4c4e4c89ad4c99f3d77a7cb8a,0x3daa0f4c7a8acf4c8abf4c6bf3d8a7a8,0x3cf3d6b7adbd7af3d7aaa89aa6f4caaf,0x3d9a4c7a593b298a89ed3c89f3df3d0a,0x6662a2b619da195e4c89bd4ceb4cf3df,0x119595915e194659df4c62960b66670d,0xcba34c60e59000fd3c059592e11a3c01,0xa1959599b5b7bdd4c001119194661e59,0x5e190b659ef4c6296466670d6662a19d,0xf9f9595900f9f9595911f9f910159591,0x99f4c4bf9f9001119190b66595960e59,0x59005c6669a6661666ff4c1960e19595,0x6cbb34c0000e3c02e12a3c01115e19ae,0x616661e19bb5b7bed4c0011191959596,0x69a891e02e10115e199e59105c666066,0x1960e19cf4c89fd4c9a0011191959596,0x2e10115e198e599a66606661666205c,0x5e19aaaa898900111919295966aaaa1e,0x9102caa89102c102c3a3c102c59592dd,0xc1919595989aa5959cf3caa891e3c595,0x2959fe4caa8e4c89cd4cfb4c102c102]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
def s31_d_9 : List (List Nat) := (s31_d_9_0 ++ (s31_d_9_1 ++ s31_d_9_2))
theorem s31_l_9 : LevelNA s31_T 9 s31_d_9 := (LevelNA_append s31_l_9_0 (LevelNA_append s31_l_9_1 s31_l_9_2))
def s31_x_9 := toC16 s31_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_9 : 213 = s31_d_9.length := by decide +kernel
def s31_d_10 : List (List Nat) := decSt W_tab 375 [0x3b6260661ad4da,0x3b62ae63cc548a,0x3bb358c052682f,0x28c16e6c14c2,0x4667465e7115d75,0x288a27aec111,0x3b62602118bae1,0x3b62bc33e9df6d,0x3b6260214c3a79,0x3c55379a85fc57,0x3b62602145ca86,0xb1fe9f60d94315,0x3b62605fd1818c,0x3bba175ebf3906,0x3b62609eaec298,0x5d401ca6acc524a,0x3b642356e9fa7b,0x8a79b71b419751,0x5e7f1b1544db,0x288a27aebe2f,0x3b626020f88550,0x288a27b302f3,0x3b626020f8854e,0x288a2ad7ac98,0x3b626020f8854d,0x2880f56ea555,0x3b626020f8854f,0x1b03b89503a9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_10 : LevelNA s31_T 10 s31_d_10 := levelStepA_fast (nl := 213) (nx := s31_x_9) (decHints s31_P 1582 [0x70d2a37d2a6a2a41fd46a40eda2a8eda,0x947d2a2aeb0e2a290e2a29d2a3e43e6a,0x8867d492a2a446a6adada57d11949194,0xd2a6a0bc9c96a56adada2a6eda56d19,0xb0e2a290b1ec91e52a2a50bc9c91e6a7,0xd19222a0bc9c9556a6adada22192a2ae,0xe6a56a2a3eda2a0eda2a0eda2a0eda49,0x552a2a52a529556a6a70d2a6a2a6a290,0xb2a78d12949192a2a5bd2a68d2a49829,0xd192a2aa6d2977d49556a6adada2a2ae,0xd6a642c2a6a6a296a642c6a8bd642c7b,0xbbd292b6d2a8887d229559d2a552959b,0xda883fd2a14f29cbd289d5642c6a2a88,0xe570d2a6a2a6a6a592e6a56a0eda2a8e,0xb2a2a192a494959495fd2a2a52a55591,0x9886fd49556a6adada2a2a292a9af19e,0xd591d8bd591d591d1fd45591d2a2a195,0xb9d588888882cd481cd40cd48888888f,0xd549c949452a50b495498888887cd488,0xee4d2c9f94b8de4d70de4de4df95499b,0x230f4844f42c9448daf59f98b82c2920,0xf40bff9e4de4dfaf5874f2c9f9c964f,0x4442e52a4da4c9c944558894f2acdc95,0xec91e4c9440c5d2270d4a4f4c5d4c9c9,0x2244c9c944c5dc5d5522244594442941,0x22c0e295245c9d292a291b295d5d80f0,0xe29d5dd5d29292240cdd5d70d0e2956,0xd50e292229294a0f2944428c4f1e29c9,0x5544558b0f292922ccd42929d5dd5dbc,0xd463d29263d41cd463d4552a4da45529,0x4dcd4229442944444f403b70d4e4f463,0xf24463d63d55445940dd0292fcd44ecd,0x519519452a59da595192dd0441dd29c0,0x92e591eded4cfdded70d0e595595959d,0x5f1e598d9d59444a0f454f3dd592959c,0xe54455595988882bf45959dedded1950,0x591742c1742c42cd4742c42a4da45592,0x984dd592e430f470d4f9d4742c46742c,0x85dd44742c15544294e0f6594455f465,0x4bf292a291b2947d4974d49443bf5988,0x270d0e2974d3cd74d5fd80e29c9f9f49,0x9d2929c964f240e2974d74d2929c974d,0xa5f80e29c94c2c229c9c9885f1e297bd,0x9c91e498f0f29292c929298b5f74d74d,0x935da9d35d49490bc9dac987d249829c,0xfc9229c9c935d35d70dc935dc9229c9c,0xc9c959c92229c9c929c9c97be9d4c96b,0x9498f5fc9c9229c9c98d5f35d35d4949,0xb32c5959b6d1949c9492a59da5919491,0xc9f942e59b32c2c9f970d0e59b32c5cd,0x6f0e590ec94c2c2fc2c59290e59fcd2,0x95911f226fc95959801fb32cb32c1949,0x842c0bc9dac949495924949c9c91e495,0x5922c9c970dc9842c0b65922c9c91dfd,0x14949c9c929c92259591ec94c936f0b6,0x91b293e19c9c921f5922c9c946f0842c,0xe2922d32cefdd32c59590e298bf292a2,0x90e295959292940e29225959292970d0,0x2856fd32cd32c191959292959592929c,0xf19c3f59bbd12921911911959591e292,0xe5d6e5d591292e5d1ffde5d2b6da199a,0x29469bf0e0f605f59029274f70d6e5d1,0xe5d196f19592929c9288876f2206f592,0xc3fe5dc3f5e2c6d6f59b6f2941f2a6f0,0xe5de5d6cde5dbbfc3fab78d292c3f57d,0xc3f28cbf2298e6f0dd29240f0ee5d292,0x942c8eda887dd2981f2861fe5de5d51f,0x5195bcd5faf6a196a942c6a942c6ab9d,0x98dd5942c6a70dda9b96f19491949a5f,0x4c944470d70d1e42a4da417f1988ebf4,0xd447cd441d44e544545527f4447f2c44,0xf04b3bb5f442bf444ccd44450f402e41,0x1d41d454add088837f41d41d5561f056,0x593d89d593d593d541db1f4bdd447f44,0xd41d8dd570d4ab5b2b2b4b3b5bf3e41d,0xc940ec970d0ec90bc9dac9888883ad41,0xd494924949c9c949c91e49e1f0ec920e,0xc9acdc971d71d22c9c971dc971d10f71,0x1d4949222c9c926f0ec92c97b15f22c9,0x2c987fc971dc949c98cdd226b37f71d7,0x4f71d6fd49cb77d4967d4971d4997fc9,0xf4970dc9ab41f27b7bc0f20e71d271d3,0x92a29da1b292988ddd26b1ad71d71deb,0x7f592929c9292294297ad2970d2921d2,0xd14f29a6d0e292239d10d21d21d2929a,0xd0e29220e21d0e292221dbaf21d7fd10,0xd21dfbf10dabb6f1e292220e297b7b1d,0x229b7f2921d2902f10d88ad226b2ad21,0x1d99d10d210d06d10d21d21d29812f29,0x29211f7b45f294f21d21d221d21d20f2,0x9da5989bddd26b9dd21d21d07f10d70d,0x59c95922f59459d7f5970d5945deb2a5,0x5d145d18cd45d190e59dbd5e19595929,0xe593b6b3bf0e590b0f060f45d0e5914,0x194b2b3b1b77f045d11919d6f0e5921f,0x1945d190ed5932f59e7f59fdd5945d59,0xb0b70f2e45dcaf45deb7bd1949d1956d,0xb1b7badd45d45d17f1970d593bc5f6b6,0x4b2b3]) s31_cfg s31_l_9 s31_n_9 rfl (by decide +kernel)
def s31_x_10 := toC16 s31_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_n_10 : 28 = s31_d_10.length := by decide +kernel
def s31_d_11 : List (List Nat) := decSt W_tab 375 [0x288a27aebe23]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_11 : LevelNA s31_T 11 s31_d_11 := levelStepA_fast (nl := 28) (nx := s31_x_10) (decHints s31_P 40 [0x7d70d57dda829dda37dda1fdda70d70d,0x70d70d87dda88888888888839d4e70d6,0x88888882fd]) s31_cfg s31_l_10 s31_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowNA s31_R s31_T 12 := lowSearchA s31_B s31_l_11 (by decide +kernel)

def T_raw : Nat := 4539769158639827514
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s31_B (by change LowNA s31_R s31_T 12; exact s31_L) h hlt

end PEqualNP.Outside.V_meta_132986__k12

theorem PEqualNP.Outside.V_meta_132986__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539769158639827514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539769158639827514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132986__k12.upper, PEqualNP.Outside.V_meta_132986__k12.lower⟩
