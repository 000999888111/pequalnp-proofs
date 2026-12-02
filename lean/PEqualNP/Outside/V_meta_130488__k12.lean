import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130488__k12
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xffff0000ffff0000,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0x3333333333333333,0xfff0fff0fff0fff0,0xaaaa0000aaaa0000,0x5555555555555555,0xff00ff00ff00ff,0xcccc0000cccc0000,0xf0f0f0f0f0f0f0f,0xffccffccffccffcc,0xffff0000ffff,0x5555ffff5555ffff,0x8888888888888888],[0xeeee0000eeee0000,0xeeeeeeeeeeeeeeee,0xf000f000f000f,0xeeeecccceeeecccc,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0xccc0ccc0ccc0ccc0,0xcc00cc00cc00cc00,0xffcc0000ffcc0000,0x3333ffff3333ffff,0x3333000033330000,0xaaa0aaa0aaa0aaa0,0xfff00000fff00000,0xeecceecceecceecc,0xaa88aa88aa88aa88,0x3300330033003300],[0xff000000ff000000,0x2222222222222222,0x8888000088880000,0xf000f000f000f0,0x5555000055550000,0x33003300330033,0xfc00fc00fc00fc00,0xff55ff55ff55ff55,0xcc00cc00cc00cc,0xfcf0fcf0fcf0fcf0,0x1111ffff1111ffff,0xaa000000aa000000,0xffccff00ffccff00,0xee00cc00ee00cc00,0xff33ff33ff33ff33,0xa0a0a0a0a0a0a0a0],[0xffaaffaaffaaffaa,0xeee0eee0eee0eee0,0xfaf0faf0faf0faf0,0xff88ff88ff88ff88,0x3330333033303330,0xffccccccffcccccc,0xaa00aa00aa00aa,0x8888ffff8888ffff,0xbbbbbbbbbbbbbbbb,0xa8a8a8a8a8a8a8a8,0xdddddddddddddddd,0x7777777777777777,0xccc00000ccc00000,0xee00ee00ee00ee00,0xfcfc0000fcfc0000,0xfff0f0f0fff0f0f0],[0xfafafafafafafafa,0x7777000077770000,0xffaaff00ffaaff00,0x33ffff0033ffff,0xeecccccceecccccc,0xaa880000aa880000,0x333f333f333f333f,0xeeeceeeceeeceeec,0xf3f3f3f3f3f3f3f3,0xeecc0000eecc0000,0xff550000ff550000,0xeee0ccc0eee0ccc0,0xffff8888ffff8888,0xfffcfffcfffcfffc,0xf3f0f3f0f3f0f3f0,0xbbbb3333bbbb3333],[0xff000000ff0000,0xe0e0c0c0e0e0c0c0,0xfc00fc00fc00fc,0xeeeeaaaaeeeeaaaa,0xaaa00000aaa00000,0x2222000022220000,0xfcfcf0f0fcfcf0f0,0x4444cccc4444cccc,0x1111333311113333,0xfafaf0f0fafaf0f0,0xcceecceecceeccee,0x1133113311331133,0x8880888088808880,0xfaf0f0f0faf0f0f0,0xf5f5f5f5f5f5f5f5,0xf000f000f000f000],[0x555f555f555f555f,0xcceecccccceecccc,0xff55ffffff55ffff,0xffc0ffc0ffc0ffc0,0xee000000ee000000,0xddddffffddddffff,0xaa888888aa888888,0xeeccaa00eeccaa00,0xf8f8f8f8f8f8f8f8,0xaa88aa00aa88aa00,0xeec0eec0eec0eec0,0xee00cc00ee00cc,0xcccfcccfcccfcccf,0xcc88cc88cc88cc88,0xc0c0c0c0c0c0c0c0,0x9999ffff9999ffff],[0x5577557755775577,0xffaa0000ffaa0000,0xcc000000cc000000,0xccffccccccffcccc,0xee00ee00ee00ee,0xcc44cc44cc44cc44,0xdddd0000dddd0000,0x33333300333333,0xc8c8c8c8c8c8c8c8,0xa8a0a8a0a8a0a8a0,0x111f111f111f111f,0xaaa0a0a0aaa0a0a0,0xff555555ff555555,0xfafa0000fafa0000,0xfff3fff3fff3fff3,0xccee0000ccee0000],[0xeee00000eee00000,0xaaa8aaa8aaa8aaa8,0x30f030f030f030f,0xf0f0f000f0f0f,0xaa000000aa0000,0x3311331133113311,0x3232323232323232,0x3322332233223322,0x303030303030303,0x5f5f5f5f5f5f5f5f,0xe0e0c0c0e0e0c0c,0xeeea0000eeea0000,0xfef0f0f0fef0f0f0,0xa8a80000a8a80000,0xa2a2a2a2a2a2a2a2,0xff88ff00ff88ff00],[0xfef0fcf0fef0fcf0,0xeeeaeeeaeeeaeeea,0xaa22aa22aa22aa22,0x55ff55ff55ff55ff,0xfff5fff5fff5fff5,0x5757575757575757,0x6666000066660000,0xeeee8888eeee8888,0x5550fff05550fff0,0x330f330f330f330f,0xff888888ff888888,0xa8a8a0a0a8a8a0a0,0xfff30000fff30000,0xffc0ccc0ffc0ccc0,0xffeeff00ffeeff00,0xeeaacc00eeaacc00],[0xff330000ff330000,0xffa0ffa0ffa0ffa0,0x33ff33ff33ff33ff,0xafafafafafafafaf,0x6666666666666666,0xff11ff33ff11ff33,0x3330fff03330fff0,0xffee0000ffee0000,0xff03ff03ff03ff03,0xfefef0f0fefef0f0,0xaa0faa0faa0faa0f,0xaaa2aaa2aaa2aaa2,0xffe0ffc0ffe0ffc0,0x11ff33ff11ff33ff,0xffeeaaaaffeeaaaa,0xeeeccccceeeccccc],[0xffddffddffddffdd,0x3311333333113333,0x50f050f050f050f,0xeeeaccc0eeeaccc0,0xfcf0f0f0fcf0f0f0,0xffeeffccffeeffcc,0x3300ff003300ff,0xcc44cccccc44cccc,0xf5f50000f5f50000,0x3330000033300000,0xffeeccccffeecccc,0xc4c4c4c4c4c4c4c4,0xccc0c0c0ccc0c0c0,0xa000a000a000a000,0x1133ffff1133ffff,0x1133333311333333],[0x333fffff333fffff,0xff44ffccff44ffcc,0xaaffff00aaffff,0xff880000ff880000,0xff11ffffff11ffff,0xeee0e0e0eee0e0e0,0xaaee00ccaaee00cc,0xeeec0000eeec0000,0xcc33cc33cc33cc33,0xffc00000ffc00000,0x3300ff003300ff00,0xfff5f0f0fff5f0f0,0xbbb3bbb3bbb3bbb3,0xfffa0000fffa0000,0xffeeeeeeffeeeeee,0xffddccccffddcccc],[0x7755775577557755,0xbb33bb33bb33bb33,0x55ffff0055ffff,0xff22ff22ff22ff22,0x5500ff005500ff00,0xdd55dd55dd55dd55,0xfffafffafffafffa,0x3300000033000000,0xbbbb0000bbbb0000,0x3330303033303030,0xff333333ff333333,0xf3f30000f3f30000,0xf000f000f000f00,0x888a888a888a888a,0xaa80aa80aa80aa80,0xee000000ee0000],[0xfefcfefcfefcfefc,0xf5f0fff0f5f0fff0,0x330c330c330c330c,0xccee00aaccee00aa,0xc0f0c0f0c0f0c0f,0x888f888f888f888f,0xe0e0e0e0e0e0e0e,0x3737373737373737,0xc8c0c8c0c8c0c8c0,0xff33ff00ff33ff00,0xc8c8c0c0c8c8c0c0,0xcc88cc00cc88cc00,0x5500ff005500ff,0xf5f5fffff5f5ffff,0x7777ffff7777ffff,0x8800880088008800],[0xe0e0e0e0e0e0e0e0,0xc0c0c0c0c0c0c0c,0xfff0fff0fff0fff,0xa0a0a0a0a0a0a0a,0xeec00000eec00000,0xeec0ccc0eec0ccc0,0xff440000ff440000,0x7744774477447744,0x88bb88bb88bb88bb,0xbb88bb88bb88bb88,0xff88ffffff88ffff,0xfffefff0fffefff0,0x1133000011330000,0x113355ff113355ff,0x111f333f111f333f,0xffc0ff00ffc0ff00],[0xc4c4ccccc4c4cccc,0xddccffccddccffcc,0xcc440000cc440000,0xf3f0fff0f3f0fff0,0x33bb333333bb3333,0x7777333377773333,0x5577000055770000,0x333f0000333f0000,0xffdd0000ffdd0000,0x7770777077707770,0xf1f1fffff1f1ffff,0xc8c80000c8c80000,0x3230323032303230,0xcc880000cc880000,0x3377337733773377,0x3232303032323030],[0x3322330033223300,0xa2a20000a2a20000,0xbbaa3300bbaa3300,0xaa220000aa220000,0xcc000000cc0000,0xfdfdfdfdfdfdfdfd,0xeeecaaa0eeecaaa0,0x1113111311131113,0x555f0000555f0000,0x2220222022202220,0xbbb0bbb0bbb0bbb0,0xccc8ccc8ccc8ccc8,0x3332333233323332,0xddd0ddd0ddd0ddd0,0x2200220022002200,0xaaafaaafaaafaaaf],[0xeeecececeeececec,0x3131313131313131,0xf3f3f0f0f3f3f0f0,0xf3f0f0f0f3f0f0f0,0x33bb33bb33bb33bb,0xa2a0a2a0a2a0a2a0,0xfff8fff8fff8fff8,0xdddd5555dddd5555,0xfcccfcccfcccfccc,0xaaffaaffaaffaaff,0x5f005f005f005f,0xeca0eca0eca0eca0,0xa000a000a000a0,0xf0c0f0c0f0c0f0c0,0x3030303030303030,0xec00ec00ec00ec00],[0xc0ffc0ffc0ffc0ff,0x3ff03ff03ff03ff,0x8080808080808080,0xecececececececec,0xcfcfcfcfcfcfcfcf,0xeecf0000eecf0000,0xfff5fff0fff5fff0,0x555f000f555f000f,0xcce0ccc0cce0ccc0,0x1111777711117777,0x9999bbbb9999bbbb,0x8880ffff8880ffff,0xf800ff00f800ff00,0x10f0f0f010f0f0f,0x8888aaaa8888aaaa,0xcc00cccccc00cccc],[0x111f1f1f111f1f1f,0xe2e0e2e0e2e0e2e0,0x113f113f113f113f,0xeecfeecfeecfeecf,0xeec0aa00eec0aa00,0x9999333399993333,0x2222cccc2222cccc,0xf4f4f0f0f4f4f0f0,0xff44ff00ff44ff00,0xc4c40000c4c40000,0x2222ffff2222ffff,0xddcc0000ddcc0000,0xf1f1f3f3f1f1f3f3,0xcc3300ffcc3300ff,0x333c333c333c333c,0x3f333f003f333f],[0xffe0eee0ffe0eee0,0x555d555d555d555d,0xcce0cce0cce0cce0,0xf3f1f3f1f3f1f3f1,0xf8f8fffff8f8ffff,0xecec0000ecec0000,0xffc8c8c8ffc8c8c8,0x3232000032320000,0x3322000033220000,0xeeaa0000eeaa0000,0x4444000044440000,0xff22ff00ff22ff00,0x5757000057570000,0x444c444c444c444c,0x3337333733373337,0xccc4ccc4ccc4ccc4],[0x888c888c888c888c,0x333f3f3f333f3f3f,0x7777555577775555,0xf2f0f2f0f2f0f2f0,0xff220000ff220000,0xa2a2a0a0a2a2a0a0,0xaa22aa00aa22aa00,0x33ff333333ff3333,0xf8f0f8f0f8f0f8f0,0x2222aaaa2222aaaa,0xfffcfcfcfffcfcfc,0xf2f2f2f2f2f2f2f2,0xffffffff00000000]]

def s0_T : Nat := 3399988123389603631
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,4,8,32]
def s0_QM : List Nat := [16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 366 [0xa39c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := decSt W_tab 366 [0xa39c6]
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
def s2_d_3 : List (List Nat) := decSt W_tab 366 [0xa39c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12465309549160410365
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (18374966859414961920,4,[0,1,2]) := mkSliceA (w := 8) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SlicePropA s3_R s3_T (3689348814741910323,4,[2,0,3]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(6148914691236517205,4,[1,2,3]),(18374966859414961920,4,[0,1,2]),(3689348814741910323,4,[2,0,3])]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,2,3,4,5,6,7,10,11,13,15],[1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [1,4,8,16,32,64,128,1024,2048,8192,32768]
def s3_QM : List Nat := [2,256,512,4096,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 3 31 11 5 32 1162219258676257 36028797018963967 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,4,5,6,7,8,9,10,12,3,11,13,14,15],[16,17,18,20,19,21]]
def s3_d_4 : List (List Nat) := decSt W_tab 366 [0xab0ee1e,0x8f1a672,0x8f5e34ba,0x8f3b73ca,0x8f3346c0,0x8f1d2c4,0x8f150af,0x8f14f44,0x8ce903d,0x405494e6,0xb236ab6,0x8ce96e0,0x8c669d6,0xe9ea044,0x8cc8758,0xea4bdc6,0x8cc90d2,0x2f4597a,0xea03d6c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 19 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 366 [0xc976e1282,0xd46a9e12e,0x8f3b6f7e,0xcc9014ec6,0x8f150aa,0xc980d813a,0x8ce8b73,0x8ce8fba,0xc974b5750,0x8c662b0,0xe9e991e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 19) (nx := s3_x_4) (decHints s3_P 45 [0xb05288cb07b078888878318501140839,0xb0beb02981b0bdb067b6b281bc]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 11 = s3_d_5.length := by decide +kernel
def s3_d_6 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelNA s3_T 6 s3_d_6 := levelStepA_fast (nl := 11) (nx := s3_x_5) (decHints s3_P 22 [0xab1886b27b01712852480301b0]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 7 := lowSearchA s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 9476562641788044163
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,128]
def s4_QM : List Nat := [4,8,16,32,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,1,5,2]]
def s4_d_3 : List (List Nat) := decSt W_tab 366 [0xa39d2,0xa39cb,0x21108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 3 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 366 [0xa39c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 5 [0x43210]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 11212726789901884315
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,16,128]
def s5_QM : List Nat := [4,32,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_2 : List (List Nat) := decSt W_tab 366 [0x1a8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelNA s5_T 2 s5_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := by decide +kernel
def s5_d_3 : List (List Nat) := decSt W_tab 366 [0x2112c,0x2cf94a,0xa39cb,0xa3e12,0x21108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 1 [0]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 5 = s5_d_3.length := by decide +kernel
def s5_d_4 : List (List Nat) := decSt W_tab 366 [0xa39c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 5) (nx := s5_x_3) (decHints s5_P 5 [0x88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 5 := lowSearchA s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 11074801946747574705
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SlicePropA s6_R s6_T (71777214294589695,4,[2,0,1]) := mkSliceA (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SlicePropA s6_R s6_T (1085102592571150095,5,[3,0,1]) := mkSliceA (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SlicePropA s6_R s6_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SlicePropA s6_R s6_T (3689348814741910323,4,[2,3,0]) := mkSliceA (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceDA := [(12297829382473034410,4,[1,2,3]),(71777214294589695,4,[2,0,1]),(1085102592571150095,5,[3,0,1]),(17361641481138401520,5,[0,1,3]),(3689348814741910323,4,[2,3,0])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,2,0)]),(3,[]),(2,[(2,0,0)]),(2,[(0,1,0)]),(2,[]),(2,[(2,1,0)]),(3,[(1,1,2)]),(3,[(0,0,2)]),(3,[(2,0,0)]),(3,[(2,1,0)]),(2,[(0,2,0)]),(3,[(2,2,0)]),(4,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[]],[0,4,5,7,8,11,12,15],[1,2,3,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [1,16,32,128,256,2048,4096,32768]
def s6_QM : List Nat := [2,4,8,64,512,1024,8192,16384]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 15 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,6,1,3,14,4,10,15,11,2,27,7,13,16,17,9],[29,18,21,22,24,25,5,31,32,33,36,37,38,42,43,47],[48,52,53,61,62,70,82,19,20,23,26,28,30,34,35,8],[39,40,41,46,49,50,51,54,56,58,59,60,63,64,68,69],[76,78,79,80,81,83,84,85,88,91,44,45,55,57,65,66],[67,71,72,74,75,77,87,73,86,89,90,92,93,94,95,12],[96,97,98,99,100]]
def s6_d_2 : List (List Nat) := decSt W_tab 366 [0x8236]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelNA s6_T 2 s6_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := by decide +kernel
def s6_d_3 : List (List Nat) := decSt W_tab 366 [0x51c42a,0x23383,0xed0fa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 2 [0x77]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 366 [0x14df09ca,0xf1b484e,0xb530a898,0x8e91dfa,0x92a8662,0xe9e9989,0x1d96b4a81,0x27488452,0x1d96f5cb3,0x1d96f60fa,0x1d96b4a76,0x8c663cf,0x2f47065,0x2f48d7c,0xbdb9e1a,0xb2986ca,0x9267b4c,0x34e44e0,0xc12923e,0x2f48d1f,0x14b211f2,0x1476e7db,0x147d09a4,0x74ee7a97,0x9546bf92,0x950b957b,0x9511b744,0xe9e994b,0xe9f66fd,0xea588c6,0x2f51bec,0xec78190,0x31714b6,0xbdb6214,0x8f37590e,0x1476cfa3,0x25ff72f0,0x148f5273,0x148f56ba,0x1476cfaa,0x8c66305,0x8c684fd,0x8cca6c6,0x2f4705a,0x14c6829a,0x14c6829f,0x147aed38,0x1476d6b4,0x147cf44c,0x147cf436,0x1476cfbb,0x74ef21cc,0x1b3bd9baa,0x74ee7ed2,0x74e651c8,0xe9ea071,0x9868cc8,0x115a031f4,0x8cf32b9,0x74ef21d1,0x1b3bd9baf,0x74ee85f8,0x74e658ee,0x8d6bfac,0xeaef61a,0x2fe91ce,0x2fe8f0c,0xbbcc1aa,0xea4bdf3,0xbbcbee8,0x2f459a7,0x8cf0c1a,0xf568f06,0x2f47bf7,0xf568f33,0x2f49817,0x2f47be9]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 7 [0xb7590b787]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 77 = s6_d_4.length := by decide +kernel
def s6_d_5 : List (List Nat) := decSt W_tab 366 [0xd949d616ae,0xc8ba14b28,0x14e6bef8ae,0x1d47aec924,0xc974b6875,0xc8ba11d64,0x14e6bef182,0xc976e3364,0xf1b4402,0x1d47d18452,0xc976e16ce,0xcbd48b928,0x1518668d46,0x1d96f5cae,0xc8ba124ae,0x2f4667e,0xc8bc9edb0,0x36590845a4,0x8c6a195,0xc8ba14b1e,0x8ccc35e,0xc8ba14b22,0x2f48cf2,0xc978699b2,0x365ee07bf9,0x1476cf99,0xc974b6f9b,0xc97519164,0xc8ba1248a,0x153b77d3f1,0x950b7d39,0xe9e99a8,0xe9eb16b,0x14e6bef8a4,0xea4d334,0x2f4665a,0x1dce1fbf66,0xccc1295cca,0xccc1212fc0,0xccc6f9662e,0xc974b73e5,0xc8bc9ed8c,0xc974b5763,0x1d64ebeb86,0x148f526e,0x3659106e43,0x365910728a,0x3659084580,0x365ee07bee,0xc974b576a,0x8c662c0,0x1d47aec91d,0x147ae1cb,0x1d47aec91a,0x147ae612,0x1476cf8e,0xc97c1e066,0xa727231dee,0x74ee7a86,0xc9751803c,0xc8ba11362,0x14e6bee780,0xc97c1e06b,0x986815b,0xa727231df3,0x74ee7a8b,0xc974b5e70,0x8ce96e0,0x8c669d6,0xc974b5e74,0xe9ea044,0xc974b5766,0xc8ba10f18,0x14e6bee336,0xc97517c0e,0xc97517c0c,0x8cc8758,0xc97517bf6,0xea4bdc6,0xc8ba117aa,0x2f4597a,0xc974b577b,0x14e6bee91b,0xe9e994b,0x14e6bee90d,0x2f456b8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 77) (nx := s6_x_4) (decHints s6_P 283 [0x8b93fb51bcb3cb19fa28eb2eb0800707,0x98f98110d030b9889030d3b04ba93888,0x60d70d60d080a5150d5d910bf91913bc,0x90d22980d80de913a092a64a7982a229,0x9a0d81b6a090d04a0886a030d25a2798,0x4b1655a8191880b32d02be90b0b22d08,0xd7bab129889a70d889a170d8d0dd0d0,0x3a8baa268ba19a62b01d2a388882b0bc,0x21d44a490bca111d12262d091bba152d,0x7a71d61dbf961d095a861d0872d4a003,0x881d08b2d0631d8a2d692d3600a49da2,0xaca390b91d10d2d3939891d40ba3b8da,0x92b91d148a190941d098a1d80a2dc1d6,0xbb1d2149f1d7b831ba1d241a8d1d51d1,0x2d54b0bbbda050d8802d5e2d62d212b0,0x1bc1d151b0]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 86 = s6_d_5.length := by decide +kernel
def s6_d_6 : List (List Nat) := decSt W_tab 366 [0xc974b5754,0xc976e1282,0x8c662d4,0xc974b5759,0xe9e9929,0xccc129587e,0xc974b73e0,0x3659106e3e,0x147ae1c6,0xc974b574d,0x8ce8b73,0xc974b574a,0x8ce8fba,0x8c662b0,0xc974b574e,0xe9e991e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelNA s6_T 6 s6_d_6 := levelStepA_fast (nl := 86) (nx := s6_x_5) (decHints s6_P 311 [0x10d803110b9004084b43b4880b408431,0x1a0118f9088905930d1e1820d0d90c90,0x88a0d290d26b280d2808933214a48888,0x87a0b0d22b3b040d3b06932d6b222d22,0x127bb9040889a03101e0d04800d0d798,0x811d5b24052d5b0a201d4442d2224334,0xd33811d2362d39b90d24b99888831d31,0x1a5b00fa8a2d00330192d033da288872,0x6398a1d091d60d2d0886b72d04ba0d00,0xb442310888d1d398c1d1082d6393b42d,0x60d19423d4194884bbb5bba4094cb7b9,0x1318812d096bb2d1471d7b191b5b5a09,0x881b2b2b6bc2d114b1b1b5bfb4bcb3e,0x281b0b6bcbda2ab241d2f0d22a311224,0x3b1b7b81d127b5493a54ba92c3d52b3d,0x63d49]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 16 = s6_d_6.length := by decide +kernel
def s6_d_7 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelNA s6_T 7 s6_d_7 := levelStepA_fast (nl := 16) (nx := s6_x_6) (decHints s6_P 23 [0x8830d1888810d318a93188db39b187]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 8 := lowSearchA s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 9997862253056985791
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,1,2,3,4,5,7,9,11,15],[6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,2,4,8,16,32,128,512,2048,32768]
def s7_QM : List Nat := [64,256,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 2 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,3,4,5,6,9,10,11,13,14,2,7,8,12,15]]
def s7_d_4 : List (List Nat) := decSt W_tab 366 [0xab0ee1e,0x9a73a0c,0x98929de,0x8cf28b7,0xf7f7056,0x8ce8b89,0xb2d9d52,0x8ce96e0,0x8c669d6,0xe9ea044,0x8ce90e3,0x8cc8758,0xea4bdc6,0x2f4597a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 14 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 366 [0xc976e1282,0xc974b5774,0xc974b5759,0xccc129587e,0x8cf28b2,0x3659106e3e,0xc980d813a,0xc974b574d,0x8ce8b73,0x8ce8fba,0x8c662b0,0xc974b574e,0xe9e991e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 14) (nx := s7_x_4) (decHints s7_P 32 [0x50b1b70182b608886083885808302839,0x81b9b0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 13 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 13) (nx := s7_x_5) (decHints s7_P 21 [0x889b19b086185b015083180b0]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 7 := lowSearchA s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 11502087481254191007
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [1,2,4,8,16,128]
def s8_QM : List Nat := [32,64]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 3 6 2 4 1365 4095 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,4,1,2]]
def s8_d_2 : List (List Nat) := decSt W_tab 366 [0x9ee2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelNA s8_T 2 s8_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := decSt W_tab 366 [0xa39f2,0xa3e12,0x21108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 1 [0]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 366 [0xa39c6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 3) (nx := s8_x_3) (decHints s8_P 5 [0x83810]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9488947729744757679
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SlicePropA s9_R s9_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SlicePropA s9_R s9_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SlicePropA s9_R s9_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SlicePropA s9_R s9_T (3689348814741910323,4,[0,3,2]) := mkSliceA (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(14757395258967641292,4,[0,2,3]),(18374966859414961920,5,[0,1,2]),(3689348814741910323,4,[0,3,2])]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2)]),(1,[]),(2,[]),(0,[]),(2,[(0,0,2)]),(0,[(2,1,0)]),(0,[(0,0,2)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(3,[]),(2,[(2,1,0)]),(0,[(0,1,2)]),(0,[(2,0,0)]),(0,[(2,2,0)])]
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[0,1,2,3,5,7,8,9,15],[4,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [1,2,4,8,32,128,256,512,32768]
def s9_QM : List Nat := [16,64,1024,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 14 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[3,2,9,1,5,6,4,8,15,42,16,19,25,7,10,18],[20,21,22,23,24,27,30,31,32,49,12,58,61,13,64,14],[17,26,28,29,33,35,36,38,40,43,48,50,52,53,54,56],[57,59,62,65,67,0,34,37,39,41,44,45,46,47,51,55],[11,60,63,66,68,69,70,72,73,74,75,76,77,78,79,81],[82,83,87,94,71,80,84,85,86,88,89,90,91,92,93]]
def s9_d_4 : List (List Nat) := decSt W_tab 366 [0x720263a4,0xecd9cee,0xecdb4ae,0x1109ea76,0xecddbd6,0x72025f7a,0x91a2c6e,0x91a4d50,0xf60e418,0x8ceacd6,0x8cecf3f,0x8f5a4b4,0x8cf4f4e,0x8c72244,0xe9f58b2,0x8cecebc,0x9267708,0xefead76,0x34e492a,0xecd9cc4,0xea4d3d1,0x462ad862,0x7202fc92,0xea0476e,0x8ceac86,0x8ce8c00,0x8c6afe4,0xe9ee652,0x72028030,0x72025f53,0x71fa3690,0xe9e9a46,0x8ce8be4,0x8ceacc6,0x7b80d304,0xf60e3f1,0xf60c7f3,0xecd9d23,0x118bb4924,0x8ce977d,0x8f56cf2,0x8cd67ce,0x8f64a8c,0x8ce96fa,0x8d6bfac,0xeaef61a,0x8ce8bf4,0x2fe91ce,0x8ccac84,0xa1391d8,0xbbcc1aa,0x8c6a198,0x8c74841,0x43b63fa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 2 [0xd0dd0d]) s9_cfg (LevelNA_nil s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 54 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 366 [0xdbb8e21ee,0xc974b963c,0xcc901531c,0xc8ba11d64,0x14e6bef182,0xc974b5802,0xc974b6fc2,0xc977a5a90,0xc974b57ce,0xc9751b7fe,0xc8ba14b24,0x14e6bf1f42,0xc974b975f,0xc99bed5b6,0xc974b96ea,0xc974bf06e,0xcc9014ef2,0xc974b740c,0x8ceac7c,0xc980d8166,0xc974b96b6,0x8ce8bf4,0xc974b9632,0x8cecea2,0xc974b9638,0x8c6a198,0xe9ed806,0xd1dc0641e,0x14e6e7c1b5,0xecd9c45,0xc974b57d8,0xc97519164,0xc8ba1248a,0xcc901ec0a,0xc974bf047,0xc8c7bc1a8,0x14e79995c6,0xc974b577e,0x8ce8ba4,0xcc9016fa8,0xcfaaf1d7e,0x72025f4e,0xcc9014ecb,0xcc8f92608,0x5bf8e6b67e,0xd03736f26,0x15fc56f4e8,0xc974b73e5,0xc8bc9ed8c,0xd03739008,0xf60e3ec,0x8ceac55,0x8ce9057,0xc977a5a6c,0x8f565cc,0xc980d813f,0xc980d8586,0xc974b5837,0xda1390438,0xc974b5e70,0x8ce96e0,0xc974b5e76,0x8c669d6,0xe9ea044,0xc8ba10f18,0x14e6bee336,0x8ce8fd4,0xc97517bf8,0x8cc8758,0xea4bdc6,0xc974b5838,0xc974c3c10,0xc974b5821,0x14e6beebca,0xc8ba11894,0x8c74770,0xc8ba11892,0x100faba9d0,0xc8ba1187d,0xc974b5750,0x2f4597a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 54) (nx := s9_x_4) (decHints s9_P 205 [0xa9688881b798db68bb80809cb18bb33,0xaa060b1bd904904082b9a08889a0b904,0xfa0f0d85980bca8e0d5fb8b57b58181b,0xd10d0821d384bfb3b7a1912bfa800d38,0x5b091920d251d99331241d8911d12b00,0xd1eb8bc93259850d11a5588884b19d0d,0x1d0b1a1b7860d1da72b40d4915690b50,0x104b591b3a4060dd94883a202a3b40d8,0x3a42a0da1de90b693b80d169ba30b90d,0xa1d4070d44b1d0a8b083b90d12f9694b,0x1b4a14c0d7b0d0b1d442b]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 81 = s9_d_5.length := by decide +kernel
def s9_d_6 : List (List Nat) := decSt W_tab 366 [0xc974b5754,0xc974b5774,0x8ce8b9a,0xc974b5759,0xc974bf042,0xcc9014ec6,0xc974b73e0,0x8ceac50,0xc980d813a,0x8ce8b73,0xc974b574a,0x8ce8fba,0xc974b5750,0x8c662b0,0xe9e991e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelNA s9_T 6 s9_d_6 := levelStepA_fast (nl := 81) (nx := s9_x_5) (decHints s9_P 268 [0xfb000bb1393286b2022bb0ab08123b2,0xd688888e0d6ca6888ba688888b90899,0xba021831d021d110d119008911d39320,0x1d2040d361dcb2981a2220d251d21122,0x290d29bf952023a380d370d1860d34b5,0x1a1d2110d159bdb521a0d22891d1150d,0x16a191d3281dca0fb1188b1d2b0d516a,0x2d0059d1d592b3b6b20d4e81888d1d1,0x232383b02d3232ea3283230342d59888,0x985b12d7b0269e1d2a31d2acbcb2d2d3,0x22d73b8b6b1a48cbc9103d32008892d6,0xd4063d74ba0d441d47b788823d484b4b,0x8b816b30d5adbab5aeb4e1b2d72b0b32,0x5b2b2b0b42d]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 15 = s9_d_6.length := by decide +kernel
def s9_d_7 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelNA s9_T 7 s9_d_7 := levelStepA_fast (nl := 15) (nx := s9_x_6) (decHints s9_P 22 [0xaa18888b981a91888db0cb08ab07a]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 8 := lowSearchA s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 1080598924223254271
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,0,8)]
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
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[0,1,2,3,4,5,6,7,9,10,11],[8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,2,4,8,16,32,64,128,512,1024,2048]
def s10_QM : List Nat := [256,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3458535811912249343
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,4,5,6,7,8,9,10,11,13],[12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,8192]
def s11_QM : List Nat := [4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 7 13 3 8 78536544841 549755813887 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelNA s11_T 4 s11_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelNA_nil s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 5 := lowSearchA s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 11240874717076233215
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceDA := [(17361641481138401520,5,[0,1,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[0,1,2,3,4,5,6,7,8,9,11,12,15],[10,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,4,8,16,32,64,128,256,512,2048,4096,32768]
def s12_QM : List Nat := [1024,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 7 13 3 8 78536544841 549755813887 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := decSt W_tab 366 [0x8ce8b6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x6e0]) s12_cfg (LevelNA_nil s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 11074914380401475571
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SlicePropA s13_R s13_T (18446462603027742720,8,[0,1,2,3]) := mkSliceA (w := 16) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SlicePropA s13_R s13_T (2459565876494606882,4,[2,3,4]) := mkSliceA (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SlicePropA s13_R s13_T (71777214294589695,7,[2,0,4,1]) := mkSliceA (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SlicePropA s13_R s13_T (1085102592571150095,8,[3,0,1,4]) := mkSliceA (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SlicePropA s13_R s13_T (1080880403494997760,5,[0,1,4]) := mkSliceA (w := 8) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SlicePropA s13_R s13_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SlicePropA s13_R s13_T (361700864190383365,4,[3,4,1]) := mkSliceA (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SlicePropA s13_R s13_T (1085086035472220160,5,[3,0,1]) := mkSliceA (w := 16) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SlicePropA s13_R s13_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SlicePropA s13_R s13_T (12297641735351828480,4,[1,2,3]) := mkSliceA (w := 17) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SlicePropA s13_R s13_T (3689292520605548544,4,[2,3,0]) := mkSliceA (w := 16) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SlicePropA s13_R s13_T (71776119077928960,4,[2,0,1]) := mkSliceA (w := 16) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SlicePropA s13_R s13_T (23925738098196565,4,[2,4,1]) := mkSliceA (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SlicePropA s13_R s13_T (6148914691236517205,5,[2,3,4,1]) := mkSliceA (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SlicePropA s13_R s13_T (3689348814741910323,5,[2,3,0,4]) := mkSliceA (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SlicePropA s13_R s13_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SlicePropA s13_R s13_T (723401728380766730,4,[3,1,4]) := mkSliceA (w := 1) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceDA := [(12297829382473034410,7,[1,2,3,4]),(18446462603027742720,8,[0,1,2,3]),(2459565876494606882,4,[2,3,4]),(71777214294589695,7,[2,0,4,1]),(1085102592571150095,8,[3,0,1,4]),(1080880403494997760,5,[0,1,4]),(17294086455919964160,5,[0,1,4]),(361700864190383365,4,[3,4,1]),(1085086035472220160,5,[3,0,1]),(17361376567555522560,5,[0,1,3]),(12297641735351828480,4,[1,2,3]),(3689292520605548544,4,[2,3,0]),(71776119077928960,4,[2,0,1]),(23925738098196565,4,[2,4,1]),(6148914691236517205,5,[2,3,4,1]),(3689348814741910323,5,[2,3,0,4]),(17361641481138401520,6,[0,1,3,4]),(723401728380766730,4,[3,1,4])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(1,1,2)]),(1,[(1,1,3),(1,2,3)]),(0,[(2,3,0),(1,4,0)]),(2,[]),(3,[(0,1,2),(0,3,2)]),(4,[(1,1,2),(0,4,3),(0,1,0)]),(5,[]),(6,[(0,0,2)]),(7,[]),(8,[]),(1,[(1,2,3),(2,3,0),(0,5,0)]),(4,[(0,1,3),(0,2,0)]),(5,[(0,0,2),(0,1,2)]),(1,[(1,0,1),(2,3,0),(0,5,4)]),(6,[(0,0,2),(0,1,2)]),(9,[]),(9,[(2,0,0)]),(9,[(2,1,0)]),(10,[]),(9,[(2,2,0)]),(11,[]),(12,[]),(1,[(1,2,3),(2,1,0),(0,5,3)]),(1,[(1,1,3),(1,2,3),(2,0,0)]),(4,[(0,1,3),(0,0,3),(2,4,0)]),(4,[(0,1,3),(0,0,3),(2,2,0)]),(1,[(1,1,3),(1,2,3),(2,1,0)]),(1,[(1,2,3),(2,3,0),(0,5,0),(1,6,1)]),(1,[(2,0,0),(1,4,3),(1,2,5)]),(1,[(2,0,0),(2,1,0)]),(4,[(0,2,0),(2,1,0)]),(4,[(0,2,0),(2,2,0)]),(3,[(2,3,0)]),(3,[(2,0,0)]),(4,[(0,2,0),(2,3,0)]),(13,[]),(1,[(0,0,1),(1,4,3),(1,2,3)]),(0,[(1,0,2)]),(6,[(2,1,0)]),(6,[(2,2,0)]),(3,[]),(1,[(1,1,3),(0,0,4),(1,2,3)]),(1,[(1,1,3)]),(3,[(0,1,2)]),(3,[(0,3,2)]),(3,[(2,1,0)]),(6,[(2,0,0)]),(4,[(2,2,0)]),(3,[(2,2,0)]),(14,[]),(15,[]),(4,[(0,1,2),(1,1,2),(0,5,3)]),(0,[]),(1,[(0,0,3),(1,4,1),(1,2,3)]),(1,[(0,0,3),(1,2,3),(2,1,0)]),(9,[(0,0,2)]),(0,[(1,1,2)]),(0,[(2,1,0)]),(0,[(2,2,0)]),(1,[(2,3,0)]),(1,[]),(1,[(2,1,0),(2,3,0)]),(1,[(2,2,0),(2,3,0)]),(6,[]),(9,[(1,1,2)]),(1,[(1,1,3),(1,2,3),(2,4,0)]),(1,[(0,0,1),(1,2,3)]),(1,[(1,2,3),(2,0,0),(2,1,0)]),(1,[(1,2,3),(2,1,0),(2,3,0)]),(4,[]),(1,[(0,0,1),(2,0,0)]),(1,[(0,0,1),(2,2,0)]),(1,[(0,0,1),(2,3,0)]),(1,[(2,0,0),(2,1,0),(2,2,0)]),(1,[(2,0,0),(2,1,0),(2,3,0)]),(1,[(2,0,0),(2,2,0),(2,3,0)]),(1,[(2,1,0),(2,2,0),(2,3,0)]),(1,[(2,1,0),(2,3,0),(0,5,2)]),(4,[(0,1,2),(2,3,0),(1,5,4)]),(1,[(2,3,0),(0,4,1),(0,4,2)]),(4,[(0,1,3),(1,2,0),(0,2,3)]),(1,[(0,0,3),(1,4,1)]),(4,[(0,1,3),(1,2,0),(0,5,3)]),(4,[(0,1,3),(0,2,3),(2,4,0)]),(4,[(0,1,3),(0,2,3),(2,0,0)]),(3,[(0,1,2),(2,3,0)]),(1,[(1,0,1),(0,4,3),(2,1,0)]),(4,[(1,1,2),(0,1,3),(0,4,0)]),(3,[(0,1,2),(2,0,0)]),(1,[(1,0,1),(0,4,3),(2,2,0)]),(1,[(2,0,0)]),(4,[(1,1,2),(0,1,3),(0,4,3)]),(3,[(0,1,2),(0,0,2)]),(1,[(1,0,1),(1,2,3),(0,4,5)]),(4,[(0,1,3),(2,4,0),(2,2,0)]),(4,[(0,1,3),(2,4,0),(2,0,0)]),(4,[(0,1,3),(2,2,0),(2,0,0)]),(3,[(1,1,3),(0,4,2)]),(0,[(1,0,1),(0,4,2)]),(4,[(1,1,2),(0,4,3),(0,2,0)]),(16,[]),(17,[]),(4,[(1,1,2),(0,1,0)]),(4,[(1,1,2),(0,4,3)]),(3,[(0,3,0)]),(4,[(1,1,2),(0,4,0)]),(3,[(2,3,0),(2,0,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,3,0)]),(3,[(2,3,0),(2,2,0)]),(0,[(2,1,0),(2,3,0)]),(3,[(2,0,0),(2,2,0)]),(1,[(1,0,1),(1,2,3),(0,0,5)]),(1,[(1,0,1),(1,2,3)]),(0,[(1,1,2),(0,2,3)]),(4,[(0,1,3),(2,2,0)]),(0,[(0,2,3),(1,1,4)]),(1,[(1,0,1),(2,1,0)]),(4,[(1,1,2),(0,4,3),(2,2,0)]),(1,[(1,0,1),(2,2,0)]),(1,[(1,0,1),(2,3,0)]),(4,[(1,1,2),(0,4,3),(2,0,0)]),(0,[(1,1,2),(2,0,0)]),(0,[(1,1,2),(2,3,0)]),(0,[(1,1,2),(2,2,0)]),(0,[(1,1,2),(2,4,0)]),(0,[(2,0,0),(2,2,0)]),(4,[(1,1,2),(0,4,3),(2,5,0)]),(0,[(2,2,0),(2,3,0)]),(0,[(2,1,0),(2,2,0)]),(0,[(2,2,0),(0,4,1)]),(3,[(1,1,3),(0,4,0)]),(4,[(1,1,2),(0,4,0),(2,5,0)]),(4,[(2,2,0),(2,0,0),(2,3,0)]),(0,[(2,0,0)]),(4,[(1,1,2),(0,4,0),(2,3,0)]),(4,[(2,1,0),(2,2,0)]),(3,[(2,1,0),(2,3,0)]),(3,[(2,1,0),(2,2,0)]),(1,[(0,0,3),(1,2,3)]),(1,[(0,0,3),(1,2,3),(2,0,0)]),(3,[(2,1,0),(2,0,0)]),(4,[(2,1,0),(2,3,0)]),(4,[(2,2,0),(1,4,0)]),(4,[(2,2,0),(2,3,0)]),(6,[(0,1,2)]),(0,[(1,0,1)]),(4,[(0,1,3),(1,4,2),(0,2,0)]),(1,[(1,0,1),(0,4,3)]),(1,[(2,0,0),(1,4,1)]),(4,[(0,1,3),(1,4,2),(0,5,0)]),(8,[(2,2,0)]),(1,[(1,0,1),(0,4,2),(2,3,0)]),(0,[(1,3,0),(1,1,2)]),(16,[(2,0,0)]),(0,[(1,3,0),(2,1,0)]),(0,[(1,3,0),(2,2,0)]),(4,[(2,1,0),(2,0,0)]),(4,[(2,2,0),(2,0,0)]),(4,[(0,1,3),(0,0,3)]),(1,[(1,2,3),(2,0,0),(1,5,3)]),(0,[(0,2,3)]),(1,[(2,3,0),(0,4,0)]),(4,[(0,1,3),(2,0,0)]),(1,[(2,1,0),(0,4,0)]),(4,[(0,1,3),(0,2,3),(2,5,0)]),(4,[(0,1,3),(0,2,3),(2,2,0)]),(4,[(0,1,3),(1,4,2),(0,2,3)]),(5,[(0,0,2)]),(4,[(0,1,3),(0,2,0),(0,2,3)]),(4,[(0,1,3),(0,2,0),(2,4,0)]),(4,[(0,1,3),(0,2,0),(2,2,0)]),(4,[(0,1,3),(0,2,3)]),(1,[(2,1,0),(0,4,3)]),(1,[(2,3,0),(0,4,1)]),(4,[(0,1,3),(2,4,0)]),(1,[(1,1,3),(2,0,0)]),(1,[(1,1,2),(2,0,0)]),(1,[(1,1,2),(2,1,0)]),(1,[(1,1,2),(2,3,0)]),(1,[(1,1,3),(2,1,0)]),(1,[(1,1,3),(2,2,0)]),(1,[(1,1,3),(2,3,0)]),(1,[(1,2,3),(2,1,0)]),(1,[(2,3,0),(0,4,2)]),(1,[(2,1,0),(2,2,0)]),(1,[(1,1,3),(2,4,0)]),(1,[(1,2,3),(2,0,0)]),(1,[(1,2,3),(2,0,0),(2,3,0)]),(1,[(2,0,0),(1,4,3),(0,1,5)]),(1,[(2,0,0),(1,4,3)]),(1,[(2,0,0),(2,2,0)]),(1,[(2,0,0),(2,3,0)]),(1,[(2,0,0),(2,3,0),(0,5,2)]),(4,[(0,1,3),(2,2,0),(1,5,0)]),(1,[(2,3,0),(0,4,0),(1,5,1)]),(3,[(2,1,0),(0,4,2)]),(4,[(0,2,0),(2,1,0),(2,2,0)]),(4,[(2,1,0),(2,2,0),(1,5,0)]),(4,[(2,1,0),(2,0,0),(0,5,2)]),(4,[(2,2,0),(2,0,0),(0,5,2)]),(4,[(2,0,0),(0,4,2),(2,3,0)]),(4,[(0,2,0),(2,1,0),(0,5,3)]),(4,[(0,2,0),(2,1,0),(2,3,0)]),(4,[(0,2,0),(2,2,0),(2,3,0)]),(4,[(0,1,0),(2,2,0)]),(4,[(0,1,0),(2,3,0)]),(4,[(0,1,0),(1,4,2)]),(4,[(0,0,3),(2,1,0)]),(4,[(0,0,3),(2,2,0)]),(4,[(2,1,0)]),(4,[(2,1,0),(0,4,3)]),(4,[(2,2,0),(0,4,0)]),(8,[(2,1,0)]),(4,[(0,2,0),(2,4,0)]),(4,[(2,2,0),(0,0,2),(2,5,0)]),(3,[(1,1,0),(0,4,2)]),(9,[(1,1,2),(0,0,3)]),(4,[(2,1,0),(2,2,0),(2,0,0)]),(4,[(0,2,0)]),(4,[(2,1,0),(0,4,3),(2,2,0)]),(4,[(2,1,0),(0,4,3),(2,0,0)]),(4,[(2,1,0),(2,2,0),(2,3,0)]),(4,[(2,1,0),(2,0,0),(2,3,0)]),(4,[(2,2,0),(1,4,0),(0,4,3)]),(4,[(2,2,0),(1,4,0),(2,3,0)]),(4,[(2,0,0),(2,3,0)]),(4,[(0,1,2),(2,2,0)]),(1,[(0,0,1),(1,4,3)]),(1,[(1,1,3),(0,0,4)]),(4,[(0,1,2),(1,1,2)]),(0,[(2,3,0)]),(1,[(0,0,3),(2,1,0)]),(1,[(2,1,0)]),(4,[(0,1,2),(0,2,0)]),(1,[(0,1,3),(2,2,0)]),(4,[(0,1,2)]),(1,[(1,2,3),(2,3,0)]),(4,[(0,1,2),(2,0,0)]),(1,[(0,0,1)]),(4,[(2,2,0),(1,4,1)]),(4,[(0,1,2),(2,3,0)]),(4,[(0,1,3),(1,2,0)]),(1,[(1,0,1)]),(4,[(1,1,2),(0,1,3)]),(3,[(1,3,0)]),(4,[(1,1,2),(0,2,0)]),(3,[(1,1,3)]),(4,[(1,1,2)]),(4,[(1,2,0),(0,2,3)]),(4,[(1,2,0),(2,2,0)]),(4,[(1,2,0),(2,3,0)]),(4,[(0,2,3),(2,0,0)]),(4,[(1,1,2),(0,4,0),(2,2,0)]),(3,[(0,0,2)]),(4,[(1,1,2),(2,0,0)]),(4,[(0,0,3),(1,2,4)]),(4,[(2,2,0),(0,4,3)]),(4,[(2,2,0),(0,4,1)]),(4,[(1,1,2),(2,2,0)]),(4,[(1,1,2),(2,3,0)]),(1,[(1,0,2),(2,1,0)]),(1,[(1,0,2),(2,3,0)]),(3,[(1,1,0)]),(1,[(0,0,3)]),(1,[(0,0,3),(2,0,0)]),(1,[(0,0,3),(2,2,0)]),(1,[(0,0,3),(1,1,3)]),(4,[(0,1,0),(0,2,0)]),(1,[(0,0,3),(1,2,3),(0,0,5)]),(1,[(0,0,3),(2,0,0),(2,1,0)]),(1,[(0,0,3),(2,0,0),(2,2,0)]),(1,[(0,0,3),(2,1,0),(2,2,0)]),(1,[(1,0,3),(1,2,3)]),(1,[(1,0,3),(2,1,0)]),(1,[(1,0,3),(2,2,0)]),(1,[(1,0,3),(2,3,0)]),(1,[(1,0,3)]),(4,[(2,3,0)]),(4,[(1,1,0),(0,4,3),(2,2,0)]),(4,[(1,1,0),(0,4,3),(2,5,0)]),(1,[(1,0,1),(0,1,3)]),(4,[(0,1,3),(1,4,2)]),(0,[(1,0,3)]),(4,[(0,1,3)]),(1,[(0,1,3),(2,0,0)]),(4,[(1,2,0),(2,1,0)]),(4,[(0,2,3),(2,1,0)]),(4,[(0,2,0),(0,2,3)]),(4,[(0,1,0)]),(4,[(0,2,3)]),(4,[(0,0,3)]),(4,[(0,2,3),(2,2,0)]),(4,[(0,2,3),(2,4,0)]),(1,[(1,2,3),(0,0,4),(2,5,0)]),(1,[(1,2,3),(0,0,4),(2,0,0)]),(1,[(1,2,3),(0,0,4),(2,1,0)]),(4,[(0,2,0),(0,0,3)]),(1,[(2,0,0),(1,4,2),(2,1,0)]),(1,[(2,0,0),(1,4,3),(2,1,0)]),(4,[(2,2,0),(1,4,0),(0,1,5)]),(4,[(2,2,0),(1,4,0),(0,5,3)]),(1,[(0,0,1),(0,0,3)]),(1,[(0,1,3)]),(1,[(1,2,3)]),(1,[(2,2,0)]),(4,[(2,0,0)]),(4,[(1,1,0),(0,1,3)]),(4,[(1,1,0),(2,2,0)]),(4,[(1,1,0),(2,3,0)]),(4,[(0,1,3),(1,4,0)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,0,0),(1,4,2)])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[[]],[0,1,4,5,6,7,8,9,10,11,13,14,15,16,20,21,23,24,27,28,31],[2,3,17,18,19,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,16,32,64,128,256,512,1024,2048,8192,16384,32768,65536,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s13_QM : List Nat := [4,8,131072,262144,524288,4194304,33554432,67108864,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 313 1023 21 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1049601]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[6,35,15,3,40,8,100,49,52,20,18,32,50,38,9,63],[60,17,69,7,56,16,47,21,46,39,58,233,101,42,134,33],[45,1,43,154,4,210,44,48,14,59,61,145,29,90,115,85],[57,137,136,37,55,183,122,231,0,97,106,192,158,109,243,64],[125,185,187,247,126,146,113,164,19,108,123,138,144,104,180,26],[62,139,142,81,107,157,212,88,93,163,219,141,237,284,304,117],[176,191,23,172,245,120,239,264,313,31,103,248,111,149,161,236],[277,124,177,178,53,119,114,128,129,305,345,110,205,226,175,328],[30,105,190,196,324,326,329,338,353,232,257,289,290,315,67,160],[227,2,348,350,351,355,11,207,325,344,465,148,181,186,209,278],[282,317,319,327,330,346,347,354,65,66,130,291,314,316,331,349],[352,364,375,381,445,173,261,274,318,323,337,341,362,370,373,374],[376,383,392,403,404,406,440,460,473,179,182,208,303,321,322,334],[357,361,365,366,367,382,385,397,398,399,412,414,34,41,72,441],[444,446,462,470,474,477,92,98,516,535,116,143,162,184,229,306],[320,335,336,339,340,342,343,356,363,371,372,377,384,22,386,388],[389,391,393,394,400,401,411,415,416,71,438,447,448,450,461,467],[469,478,505,526,575,627,174,1287,228,252,258,332,358,368,378,380],[387,390,395,407,410,413,54,70,74,429,437,443,83,84,455,463],[464,471,486,502,506,528,532,534,537,538,545,568,572,588,591,131],[671,702,704,705,748,1078,206,1236,1299,262,359,13,379,396,402,408],[417,68,421,424,73,428,432,442,449,452,454,457,468,472,475,484],[94,485,488,503,504,513,515,533,546,547,118,121,561,563,589,590],[594,626,727,758,850,910,918,1027,1046,1115,1119,1180,1237,1263,1283,1296],[1298,1309,1311,1314,1343,238,256,275,333,360,369,24,405,36,418,419],[422,425,426,427,430,79,439,80,82,451,453,456,458,459,466,91],[96,487,489,494,500,507,510,517,524,527,529,536,541,542,548,551],[553,566,574,576,577,579,581,586,595,611,617,620,624,629,631,638],[639,667,692,694,697,699,710,711,718,740,749,750,751,753,159,769],[782,167,829,856,858,879,889,902,919,932,940,943,954,955,956,1020],[1021,1025,1028,1034,1037,1048,1051,1054,1056,1062,1063,1072,1079,1113,1114,188],[1156,1157,1177,1178,1179,1187,1228,1232,1238,1245,1276,1278,1285,1295,1297,1300],[1302,1303,1307,1310,1327,1350,235,250]]
def s13_d_2 : List (List Nat) := decSt W_tab 366 [0xeef22]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelNA s13_T 2 s13_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelNA_nil s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_2 : 1 = s13_d_2.length := by decide +kernel
def s13_d_3 : List (List Nat) := decSt W_tab 366 [0xe6209,0xe61e2,0x1495b068,0x8cf2a42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelNA s13_T 3 s13_d_3 := levelStepA_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 2 [0xe04d]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 4 = s13_d_3.length := by decide +kernel
def s13_d_4 : List (List Nat) := decSt W_tab 366 [0x148f696d,0x14902a5c,0x148f69a7,0x148f6986,0x148f6807,0x14979512,0x2620384f,0x26038b61,0x26038b3a,0xc976a3828,0x5e69887,0x148f6afa,0x148f6af0,0x14e3373e,0x1497e0c2,0x147ae259,0x147ae232,0x8c734da,0xe9f6b48,0x8cf2a22,0x8c6fd18,0xe9f3386,0x31ceb699,0x14b21670,0x14a7f4d4,0x14977fc0,0x4974dd36,0x14977feb,0x1497aa64,0x1476f649,0x31b00661,0x1d41dcec58,0x14977fe4,0x14977fe1,0x14980a2c,0x14b267be,0x14b22049,0x14b21c0a,0x148b4640,0x57c1b7ff,0x16698812,0x150c01ad,0x150c0ba6,0x1476d5fb,0xd841f4f7,0x5599cc3a,0x616c5df,0x389eb06df,0x150e16ea,0x157a61fe,0x14a7f4e7,0x149dafd8,0x49aa021e,0x86836bf7,0xeb319e2,0x1e523ea2e,0xead07d0,0x15021f1a,0x1501d7a5,0x1501d366,0x148b46a4,0xc9b9dd87,0x554c3f96,0x56b5ea26,0xeb319c9,0xead07b7,0x4964831d,0x7abe8e28,0x148fa841,0x148f5d2d,0x148f6688,0x148b500c,0x2613f349,0x148f5d13,0x14853dfa,0x260de137,0x14a7eda4,0x1476df82,0x4910c941,0x14852180,0x491f0b3f,0x2fcd6a3,0x160157d9,0x153d1e52,0x20440805,0x17963249,0x558972ab,0x5e6916e,0x166d9ea1,0x38d6e5f71,0x150e20ec,0x1476e001,0xdb2e1a31,0x5e69b70,0x8c81b0b,0x5e899be,0x6a245fe,0x153dc598,0x14901981,0x148f85fd,0x12558cc9a,0x1592ea05,0x15cc24fd,0x5eaa502,0xbbd8cb2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 13 [0x880e04d56d58d0b804d56d8804d]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 105 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := decSt W_tab 366 [0x141c8db74e6,0x1424bf3ff3f,0x1dd700aed2,0x1dd6dfff04,0x86f9aec10,0x1dd6e008d6,0x86ffce7ee,0x871233876,0x86ffce95c,0x1dd6e00600,0x1dd6e62382,0x365910853d,0x86fad3efb,0x1d47cf792d,0xc974b83c1,0xcba5cca42,0x15157a9e60,0x365911462c,0x141c88bd198,0x1d48e369f6,0xc974b69a6,0xe44df09a0,0x169ffcddbe,0xa2ff84f18a,0x1d6508894a,0x86fad3d7a,0x1d64f018fa,0x1d64ec0272,0x148f695a,0x3659108556,0x36591083d7,0x3659290ae8,0x365f014156,0xc976c1cd2,0x86fad3f35,0x86fad3f14,0x86fb77476,0x8814017b3,0x1d650aa9fe,0x881215f8f,0x36591086ca,0x36591086c0,0x1d9f7aa9aa,0xe1a4f401ba,0x10b6ca196aa,0x863ec5ffa,0x1515d668be,0xc976c6882,0xe24da7d0a,0x1d7164a87a,0x1d47cf7967,0x1d47cf7946,0x1d47cf8e82,0x1d47aeda67,0x1d70985756,0xcba5caf1f,0xc976c07d1,0x8ce8c01,0xc974ba77f,0xcba5cee00,0x15157ac21e,0xc976a0347,0xcba7b49c8,0x1515991de6,0xc976c07aa,0xc974bf1d7,0xc974bf1bc,0x8ce8bda,0xc8bb9cb2e,0x14e6d79f4c,0x47098a6bba,0x15159923bd,0x47098a68f8,0x870010ccc,0x86f98b687,0x1d47d18490,0x1d47d18486,0x863e51cfe,0x869bd536c,0xcbd4911cc,0x151866e5ea,0xcbd490380,0x88fd8a5f1,0x151866d79e,0x86f9ad6f4,0x8b2d148b3,0x1d969bdafe,0xc97869e30,0xd1db83b8c,0x1d41dcccf6,0x86fad41c4,0x687bc38234,0x863ec60c5,0x1d64fc4fb4,0x1d87f925ac,0xa2ff6441bc,0x86f94a49c,0x1d64e7d986,0x86f94a49d,0x1d64e7d97c,0x1d47aeca50,0x870cf6a92,0xa20146017,0x1d47b5438a,0xc8ba164e7,0x1d47af1375,0x8719198ce,0x1d47b5353e,0x1d41dcfed2,0xc8ba1569b,0x201c69278c,0xc94e41b38,0x14f001ef56,0x439c64faa,0xc97c1e09a,0xc97bbca0c,0xc8c0b5d32,0x14e7293150,0xc9819c506,0xc94cfaa90,0x14efed7eae,0x439b1df02,0x439b1dc40,0x52c78966f1c,0xd9b817dba,0x1d70984c08,0x8ed3d3bf0,0xc976c07c8,0x5bf9636fb2,0x1074546ddf6,0xa2ff84f182,0xd038bf65a,0xc976c0780,0x86fb75f24,0x1d650aa2d2,0x1d65088942,0x881816ab6,0x1d881bdb26,0x1598fb44ed,0x1030b9f5280,0xd1acc2a26,0x14e6cd3559,0x86a392c28,0x9104e8c72,0x9105cce70,0xe24da7d02,0x1d7164a872,0xc976c078f,0xc9850f502,0x1d47cf795f,0x1d48b466d2,0x1d47cf7919,0x1d47cf8312,0x1d47aecef7,0x1d70984be6,0xcba5ca3af,0xc976c1b44,0xcba5cadaa,0x15157a81c8,0xc9759a927,0xcba6aefa8,0x151588c3c6,0xc8ba9710e,0x14e6c7452c,0x47097a119a,0x47097a0ed8,0x79325b0a36,0xd1bd1bdda,0x864485a8d,0x864486486,0x863e43cf7,0x8ed3d3bce,0x869bc7d63,0x869cabf61,0xa2ff84f1b4,0x1d47cf7944,0xc976c07d0,0xc976c58be,0xc974ba4a3,0x15157abf42,0xa2ff84f5ca,0xa2ff6441af,0xc976c07bc,0x2c22217cd9e,0x15157a7257,0xc976c07b4,0xd038bf6cc,0xd036b4687,0xcba5c9e67,0x1d65088959,0x86fb553b9,0x1d4da7af99,0x1d47cf7929,0x14977f99,0xc976c07ab,0xc976c3224,0xc974b7e09,0xcba5cc48a,0x15157a98a8,0x86fb75f4f,0x86fb789c8,0x88fb9f5b9,0x1d73848804,0x1d6508978a,0x1d8819cfde,0x1d712d7842,0x1d65088956,0x1d6508a8b2,0x1d65088d8a,0x1d64e7d96f,0x1d7098464a,0x3681f1c297,0x12004db700d8,0x8814021be,0x8a492b152,0x881816efe,0x8811d476f,0x8ed3d3632,0x36e26144ca,0xc976c07d6,0xc976c07a4,0x86fb75f48,0x1dc28bf03e,0x8df04d1b2,0x1031459718e,0x1d9f7aa9b6,0x1ddcd8e536,0x1d9f7aadea,0x1d9f59f9cf,0x8a111c0bd7,0x1d70984675,0xc976c07a1,0xc976c07b6,0x10b6ca19716,0x10b6ca19aea,0x10b6c80e6cf,0xcba5c9e68,0x1515d66cfe,0x478cec8028,0xcbaf5e68a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelNA s13_T 5 s13_d_5_0 := levelStepA_fast (nl := 105) (nx := s13_x_4) (decHints s13_P 136 [0x88888804d04d96d0e48d96d0e04d801d,0xcd4b80b58d86b56d2b09d3b97d3b58d8,0xb97dbb58dbb56db7d8d5d882b8cd1b8,0x8806f883fd36b5ad88c7d8c7d896d6b8,0x1d0e82b8c7d83b8c5d3b19d0bd5d9cd,0x9af5d04dcaf5dbb8c5d29d801d29d29d,0xccd888ccd500cf5df5d01dbcdcabcd1b,0x500c56dcaf5df5d4b9a04decd08ccd88,0xadecda7d17d09d0bdcd97d39d56d500c,0xd7dd7dd5d0e4bbcd17d6]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := decSt W_tab 366 [0xcba5c9e6f,0x15157a7270,0xe7999926e,0x1d71233fee,0xe24da7d76,0xe24da814a,0xe24b9cd2f,0xcba5c9f22,0x1d7164a886,0x1d7164acba,0x1e661134af,0x482da65937,0xc976c079b,0xc976c2dda,0xc974b79bf,0x15157a945e,0xcba5cb92a,0x41ce1957a76,0x1d47cf796b,0x1d47cf9faa,0x1d47aeeb8f,0x1d7098687e,0xcba5cc047,0x1d47cf798c,0x1d709e6aec,0x1d47b4ede7,0x1d709e6ad6,0xcba62c29f,0x1f7ebc197e,0x1f7e9b69af,0x1d41dcec3c,0xc8ba14405,0x1d70984704,0x470971e1b7,0xd6fabe9ba,0xc9469ac2e,0x14ef87804c,0x47123a4cba,0x47123a49f8,0xc974d19c9,0xc99d7612b,0x439974c8e,0x4399749cc,0xc976c91ec,0x47097206f9,0x151640b6d2,0x8f951c6aa,0x8bbf38f5e,0x8bb8f67cf,0x8ed435ad4,0x863ea5be7,0x8ed435abe,0xd1ad244d2,0x85e12cc4c,0xc8ba1b660,0x8ed3d365d,0xd0e8de0dc2,0x86fb75f45,0x86fb8034c,0x86576e21e,0x863e43805,0x86674570e,0x14ef87ea1c,0x1d96aa18ac,0x1e172a55a4,0x1d9695b206,0x1d4dc25042,0x14b22042,0xc9786a809,0xc9786a3ca,0xc975fce00,0xce06e7628,0x1d972ada1e,0x1d4e1c31a6,0x150c01a6,0xc97e0896d,0xc97e09366,0xc974b5dbb,0xd60eeb320,0x86fd0058a,0x8706d498a,0x1d93e4cf36,0x86fcfe61d,0x86fcff016,0x86f94a9b8,0x8b2cb1b77,0x86fd03bda,0x86fcff463,0x86fcfea72,0x86fa914a8,0x8b2df8667,0xaed7c7736,0x871875c2e,0x87029d5c7,0x87029da0e,0x86f94a463,0x9335fc35f,0x8b2f80da0,0x993cf45a0,0x86fd0058b,0x86fcfea9f,0x86fc19bd8,0x8b2f80d97,0x1d96c29fe2,0x93fe8d60e,0x8b0b7a056,0x8706d498b,0x8706d4dd2,0x86f94a4e7,0x993cf4597,0x1e7799d7e2,0x86fcff184,0x86f94ab26,0x8b2cb1ce5,0x1d9695af30,0x86fcfea8d,0x86fcfea73,0x8b2d13a67,0x1d969bccb2,0x86f94a4a1,0x85e12a003,0x1d41dd324e,0x86fd0807a,0x8b3a7d66f,0xc0df2580f,0x7d59b3d160,0xd1ddf1b6a,0xbc972aabfe,0xd1db84565,0xd1db84126,0xd1dccb1ba,0x8644a79cc,0x863f49473,0xd1dc8985e,0x93937f9d1,0x1e6ed58634,0x1d79710e41,0x93937ff89,0x1e6ed59036,0x1d42513c61,0x1d41eb1ba9,0x1d41e4f9e8,0x1d5f1e0a04,0x44dc48db1,0x792c4bada9,0x1d93a9a521,0x1d93b7f3f4,0x86fbd94b4,0x85e34f171,0x872a9a31b,0x8722ae16e,0x8706727bf,0x870672c06,0x86f94a4a2,0x98b0af3ef,0x86fbe4bb4,0x85e38f8d7,0x8988e7dc3,0x1d7c59100e,0x85f6782b5,0x46affa644,0x870f24264,0x29005229574,0x86f9bb438,0x8682bd013,0x10f3a642a8,0x85e361963,0x1d797108a0,0x93937f9e8,0x1503f7f6a4,0x86fbb7585,0x881b68f9a,0x1d881ff1aa,0xa550a40a2,0x93993f06a,0x8e23259b6,0x94ac09dba,0x8e18cc9b7,0x8640b2816,0x79321dd7ae,0x8647d7f6f,0x8647d83b6,0x863e437c3,0x93937f9c6,0x1e08a23e34,0x1503f7f68b,0x68edb363c4,0x86f9b23d2,0x85e12808f,0x1d64fc4fc3,0x1d87f925bb,0x1d41eb0923,0x1d93a9929b,0x86fa31920,0x85e1a75dd,0x1d64fc4fc7,0x1d65918a5a,0x1d64fc4fc0,0x1d65627d3c,0x1d64fc49fb,0x1d64fc4fad,0x1d64ee00e2,0x1d5f15ca7e,0x36706f46cb,0x1d87f925b8,0x1d87f925e2,0x1f3e821cd2,0x1d87f91ff3,0x1d87f925a5,0x1d87ff476e,0x1d41dcba6c,0x6875e92f5b,0x1ee3b9d0f6,0x1d41eb096e,0xc97dc812a,0x1d483ff2fa,0x1db3cec236,0x1d41eb093b,0x1505868556,0x2e00e50951,0xc98e214de,0x1d494586ae,0x865521322,0x150e0cea,0x86fe460be,0x870361dc0,0x86fa2f593,0x8704c954a,0x13961ad2822,0xc984ee9be,0x1659da450e,0x870b8f45e,0x86fad41d7,0x687bc38247,0xcbb022a41,0x1515d668d1,0x863ec60d0,0x1d87f925bf,0xd9b87add2,0x1d79710e58]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelNA s13_T 5 s13_d_5_1 := levelStepA_fast (nl := 105) (nx := s13_x_4) (decHints s13_P 87 [0x8888a6d09b9cde7d96de7d500cd7db7d,0xb3ba6d3b3ba6d88f7d888806dca8878d,0xf022f58880b8880ba6d3b8c6d83b78d3,0x1dca009a29d01d22f04b0b88a6dca16,0x6d9adb9a00c9ad8b96925d1b9a8004d0,0xe0dd04d89ad49de]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := decSt W_tab 366 [0x93937ffa0,0x5bf942bb72,0xa2ff8b219a,0x107452629b6,0xd03922672,0xc97723798,0x86fbb75ac,0x1d650eb95a,0x881b68f9e,0x1d881ff1ae,0xc11f50e1d6,0x156a39916d,0x156a398d2e,0x156a4dfdc2,0xc032b0b180,0xd66c6edd6,0x2b5994a697e,0x14e6cd3550,0xe99c4edda,0x1dc292205a,0x2d2d2816f8a,0xcc3c685e2,0x547ee18896,0xe309119fa,0x1d79b89cca,0x25e08c2c96a,0x151e9ac472,0x151e533aba,0x5415adb4b8,0x2f86c68fce6,0xc977237a7,0xc97727ed6,0x1d47d5a977,0x1d47d5f0a6,0xcc3ba4682,0x1d47d5a931,0x1d47d5a4f2,0x1d47c33fcd,0x1d79710e36,0xcc33565ff,0xc97723d24,0xcc3356ffa,0x151e534418,0xc9772344f,0xc9759c5ed,0xcc32f5de8,0x151e4d3206,0x1e523ee66,0xca8e2c302,0x1504009720,0xcc3356677,0x53af5fdffa,0x151e533a78,0xeb30fe0,0x53af5fdd38,0xa550a40a6,0x2d2d27b3f72,0x93993f06e,0x8e2325f6e,0x94ac0a372,0xcbb023426,0x47f62059be,0xe308ae9e2,0x1d70f43cd6,0x25dfffe6976,0x1515d672b6,0x15157a786a,0x478cec85e0,0x8e18ccf6f,0x86a1877e8,0x8e18cd8f2,0x8e19b1af0,0xcbaf5e68e,0xcba5ca427,0x15157a7828,0x8640b284f,0x79321dd7b2,0x7932902f1e,0xd67cc818a,0x8647d7f75,0x8647d896e,0x863e43d7b,0x93937ff7e,0x869bc7d5a,0xa4041be3a,0x869cabf58,0x1e088dd78e,0x1d4e12079e,0x1501d79e,0xc97d65f65,0xc97d65b26,0xc975fce64,0xd52669bb0,0x1e0922ffa6,0x86a478676,0x8701fbce6,0x871896776,0x1d94348692,0x8701f9d79,0x8701fa772,0x86f94aa1c,0x924c340ff,0xbd14d33e66,0xd9b60d7cd,0xd9b60d38e,0xd9b754422,0x864a25e38,0x1e172a5fa6,0x1d42513c78,0x1d41eb3c8b,0x1d41e51aca,0x1d5f1e2ae6,0x44dc4ae93,0xc46bf00890,0x792c4badc0,0x1d93a9c603,0x1d93b814d6,0x86fec97d0,0x85e63f48d,0x872d8a637,0xa2ff644b95,0xa2ff644756,0xa2ff78b7ea,0x14e6cd3537,0xcc90162e0,0x5bf8fb36e0,0x5bf8f524ce,0xeb30fc7,0x8cd204774,0xd40d1bec4,0x10744ca42c8,0x10744d884c6,0x869bc7d41,0x869cabf3f,0x49648316,0x88171109d,0xd036b506d,0x864381468,0x688193914b,0x68761210a4,0x14e6e7c79c,0x869bd86e2,0x1d64fc4fea,0x1d41eb094a,0x1d93a992c2,0x86fa350e2,0x85e1aad9f,0x1d64e82aca,0x1d64fc651e,0x1d64e7e355,0x1d64e7df16,0x1d64fc4faa,0x1d41eb092a,0x3653448577,0x1d6508978e,0x1d64f01065,0x1d64f00c26,0x1d64ebf9dd,0x1d64ebf59e,0x1d64fc4ff9,0x1d64fc9b72,0x148fa83a,0x1d64fc4fb3,0x148f60c5,0x1d64fc4fbe,0x148f5c86,0x148b460a,0x2613e947,0x3659108258,0x36591cc5e2,0x365ef4fc50,0xc975fd7cc,0x365916b3d0,0x365eeeea3e,0xc9759c5ba,0x1d880148b9,0x1d880152b2,0x1d4d870580,0x1d87fd3231,0x1d87fd3c2a,0x1d47aecf10,0x1d87f925f1,0x1d87f93b16,0x794f3011d6,0x1d651522a2,0x86fad460d,0x86fad30d3,0x1d6518e369,0x1d6518ed62,0x1d64e7df40,0x1f2a0d5e4a,0x1d8993f406,0x1d87f925ab,0x14a7d9a9,0x1d87f925a2,0x14a7e3a2,0x1d87f925e0,0x1476d580,0x4910bf3f,0x1d93c20fb9,0x1d93c219b2,0x1d64e7e923,0x86fad3a94,0x86f94b384,0x8811d56c1,0x86fad30c1,0x86fa2f582,0x8812b98bf,0x687bc37b04,0x687bbb4dfa,0x6881938468,0xc974b6742,0x687bc98ff8,0x6881a1c666,0xc9759a940,0xc8ba944f4,0x14e6c71638,0xe99bebdc2,0x1dc28bf042,0xe999e17d5,0x1dc26b91ca,0x1dc26b4a55,0x1dc26b4616,0x1dc27fb6aa,0x1d41eb09bb,0xbc0521c777,0xc98b114ca,0xc974ba8d1,0x14e7336836,0xc974b5da3,0x1d4914869a,0x202b0600f2,0x1d47af1aa1,0x1d47aecf8d,0x1d482972c2,0x1d42513c56,0x1d47c33fcc,0x1e6039081e,0x1d47c349ce,0x1e60390825]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelNA s13_T 5 s13_d_5_2 := levelStepA_fast (nl := 105) (nx := s13_x_4) (decHints s13_P 183 [0xc00c98daadca0ddaadca98df5d98d98d,0xd2b00d26f995fd99cad8800d800dbad8,0xbcad2b0bc00c3b00dbad3b832f00d5f,0x59dca881dd88881bcad32f2bad00d00d,0xad869d8f7d1dd89d06d3b59d89d06d3b,0xd80ba8d0bfb0bd6d8fbf7dfb06dca8,0xd842f42f7fdb91942fb93dd02d83dd8,0xd00d8b8d04df95b5bb998df5dcaca0,0xd5b00d82b99d9a6ddf98f98899d9ab8d,0xd1b899d00d1bead9a00d00d1b4dd9a00,0xb96981b8ddb9910c888ddb9fbb9a3db8,0xd910c836f36fb8d80b9ddb9b90b0b9fd,0xd00d1b7b8bcaf5d0b88dd0b4b84dd8d,0xafd00d8b8d0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := decSt W_tab 366 [0x1d47aed8e8,0x1d47c3497c,0x1d41eb1310,0xc8baf6ad9,0x1d41e501bf,0x1d47aecf73,0x1d41e500fe,0xc8ba958c7,0x1d47c3a66c,0x1d5f1df4ac,0x1d5f1df496,0xca8e24c5f,0x1d41eb0989,0x44dc47df7,0xca8e2c194,0x15040095b2,0x104731b8fd,0x55e9b4971b5,0xc9819d372,0x32a8f1bf9e5,0xc97686d2e,0xca8f11070,0x15040ee48e,0xc974d2967,0xc976131b1,0xc9958b099,0xf1d1ee0ad,0xc974cc3e5,0xc9760c953,0xc8bb7a79c,0x14e6d57bba,0xc4660b92b5,0xca8f09b34,0x15040e6f52,0x44dd2cfa6,0xc975fd7cf,0x15040e7529,0x44dd2cce4,0xf807a79de,0x44524f9ea,0x14fb609f6d,0x44524f728,0xca9757a54,0x1504934e72,0xd6f9fabda,0x2e0c913d3a,0x2e0c913a78,0xc9811a612,0x1602438526,0x44dc4a339,0x1505868b0e,0x2035b929,0x7931ff2344,0x7937cf2ca8,0x7937dd6ea6,0x86552135b,0x793364c2be,0x1e63256ad2,0x1f8d380cce,0x7a4d6d51de,0x7931f701ad,0x7931f6ec73,0x793223e40a,0x792c4bad9e,0x7931f6ecc5,0x1d9471d891,0x7931f6f6c7,0x1d93adb30c,0x1d93a99c88,0x1d93b7de9c,0x1d93b7de86,0x8705cf96a,0x8711f1dad,0x8705ceffb,0x150e0cf1,0x8705d036c,0x97c6e7b91,0x1d47cb9600,0xc8bb7b75d,0x86fb14458,0x86fb14442,0x86400d76b,0x85e28a6b3,0x870362378,0x8728b1f4b,0x86fa2f5e1,0x8728affd7,0x8705ae426,0x5e71170,0x863ec6a3e,0x407fdb260e9,0xc9819f84c,0xc983c985c,0xc974b6849,0xea556b774,0xc99efe3f5,0x865b02d48,0xc98c2d181,0x863ec7493,0x3552914a171,0x13961ad3224,0xc974b67c1,0x863ec7440,0xc974cc82f,0xc9960e358,0xc9794f009,0xcb4cdffec,0x150febd40a,0x459b0345e,0x8668ae2b4,0xa4041c83c,0xc97d04348,0x86483b53c,0x886ffc132,0x886ffbe70,0x85e28cbf5,0x8728b2519,0x869cc2b88,0xc98124d58,0x160332ab3a,0x869cbb4de,0x869d0e555,0x869c2aec7,0x8cd2066e8,0xa2ff749e8e,0xcc9018255,0x869bc9cb5,0x869ccca83,0x14e6c989a4,0x869c2b035,0x14ef87b980,0xaf7c66db48,0x8a4825737,0x8d5dc5c90,0x36cb007230,0x9369fa827,0xa7991321e0,0x863f49443,0xd037ba366,0x869bd86e3,0x14e8518bb2,0x86f94a4ab,0x86f9b614c,0x85e12be09,0x1d41dd5054,0x86fd1fcc8,0x85e495985,0x1d4213ebd0,0x86fd1f89a,0x8670da6e3,0x1d4ad8392e,0x4397ecf64,0x1d64fc4a07,0x86fad9d57,0x86fad7c5b,0x86fad2b95,0x86fad3214,0x86fa91b98,0x88131bed5,0x86fad2b7b,0x1d64ee1a9f,0x86f9ae50a,0x881238847,0x86f94a487,0x8814a3f01,0x86fadf635,0x1d6604125e,0x86fad4623,0x86fad3241,0x1d6514d850,0x86fc19c5f,0x86f9b261d,0x88123c8bf,0x86fad2bdc,0x1d64ee5ae8,0x1d6518e7bf,0x870f847d8,0x86fc5b930,0x86f94ab0e,0x8a42e94cd,0x1d87f91fff,0x1d87ff44a7,0x86f9ac890,0x8a434b24f,0x85e127db3,0x86fad2b8e,0x1d93c2140f,0x871b03d83,0x870fc6990,0x1f44295058,0x86fad5a08,0x86f94d2f8,0x8811d7635,0x86fad322f,0x86fad3215,0x86fa500c6,0x8812da403,0x1d64f8364e,0x1d41e71d6e,0x3653407ea4,0x86fad76bc,0x1d64ee412c,0x86f9ae678,0x8812389b5,0x1d4aa54d4a,0x365bfeae80,0x365910a1cd,0x8703e46d0,0x869be4504,0x86f9b574a,0x86fee9a80,0x871649caa,0x87b55988d,0x867039989,0x98082e452,0xe21cdcd12,0xa28d8b1c8,0x86f99d9ac,0x871359df4,0x35cbd7d4d2c,0x1d48cae313,0x870bd01bd,0x1e644132f2,0x863e43813,0x870d58817,0x870d58c5e,0x86f94a4f4,0x8700113eb,0x87000f8ff,0x86fc19bf4,0x87139b079,0x86f9b5300,0x85e12afbd,0xc345c0aa2,0x1f2a48a4fa,0x87000ffe4,0x86f94ab42,0x8f8edaa25,0x87000f8ed,0x8f8f3c7a7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelNA s13_T 5 s13_d_5_3 := levelStepA_fast (nl := 105) (nx := s13_x_4) (decHints s13_P 94 [0xad0bafd52f49d00d72d0b6dd72d0b99d,0x1bd6988b00d8fad0e832f32f52f0bd8f,0x88b9d562f36f1bd4bafd9ad81bd0e36f,0xb9cdd8b98991c549de6d52f80b0bb9d8,0xdbbfad40d9b290b8b9dc10c8cddb10c,0xbd88a9db9eddedd882bdad04d50b6fd0,0xfdd0bdfd3bd1bedddfddb0bd25d0e2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := decSt W_tab 366 [0x85e12c80b,0x87092189a,0x9c8692f87,0x870921fc0,0x9c86936ad,0x8bb9fc463,0x8713bbb5a,0x8702be552,0x86f94a42a,0x86f9ac8d2,0x1db3d4dce2,0x86f9bea8c,0x86fa500d7,0x8704c954b,0x1d41e735bc,0x8713bbb5f,0x8702bec78,0x86f94ab8d,0x9364be5bd,0x86f94ab50,0x86fa50126,0x8d01482eb,0x1db3df1536,0xa721532e54,0x1d47aef85d,0x86fde3c30,0x1d47f8619b,0x86fde3c1a,0x8642dcf43,0x85e559e8b,0x86fad3200,0x1d4833ac84,0x8713dd210,0x875773a83,0x1d5941ccce,0x29005207908,0x86fa500f1,0x875771b0f,0x1d5941ad5a,0xca30611f8,0x8707faeef,0x447f06ae8,0x290051c5b74,0x85e122596,0x8704c9992,0x8707fb336,0x870f22d0c,0x2900522801c,0x86f9ac8e6,0x866db60d7,0x5e06cae,0x10c805cf48,0x86f9a97b6,0x1d4aa56598,0x10c7d8d770,0x967c06d86,0x87098361a,0x1e48d82462,0x2bdee982651,0x863f49444,0xaaf49b370,0x8669928fc,0xc8be4a0e2,0x14e7027500,0x86483d4b0,0xcf4d91786,0x154ff6eba4,0x8c74a1802,0x8c74a1540,0x85e55c3cd,0x875774051,0xd499e30a4,0x15a4bc04c2,0x863f494a5,0xd6f9b927e,0x863f493d3,0x25aba7736a,0x25aba3820e,0x44825af44,0x86705a4cd,0x10c80e1bcc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelNA s13_T 5 s13_d_5_4 := levelStepA_fast (nl := 105) (nx := s13_x_4) (decHints s13_P 17 [0xd82f80ed83972f14d885d2b2bd85d9ad,0xfdd4bd049]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := ((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4)))
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := (LevelNA_append (LevelNA_append s13_l_5_0 s13_l_5_1) (LevelNA_append s13_l_5_2 (LevelNA_append s13_l_5_3 s13_l_5_4)))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1041 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := decSt W_tab 366 [0x13a22555324a,0x13a22534827c,0xc0000337320,0x1cc0d29c324f6,0x141c8db709a,0x1ccc89cb1185a,0x1ccc89ca8eb50,0x136a790351cca,0xc101ba7ffd6,0xc0fa98d1f14,0xc101b8b7786,0xccb88a1303b,0x2aa9343e5e96,0x136a790146cfc,0xccb9451a434,0x136afdf880e2c,0x86f94a3c3,0xbfedbf6e570,0x136a7901476ce,0x86ffcddee,0xccb8e7b6672,0xc101b854e92,0x87123342a,0x86ffcddef,0xc101b854492,0x86ffce236,0x1dd6dffeda,0xf252edf09ba,0xccb8e7b67e0,0x136a7901473f8,0x136a7901a917a,0xc289db5cc6b,0xc976c075d,0xc0f8c76ca31,0xbff01ee2b3a,0xc075d0bff58,0xc0fa98d1f27,0xc0f8c5a5cf8,0xbfed0467e55,0xc974b5786,0xbfed94a03bc,0xc073467d7da,0xbf67e2c382e,0x1cc25abeb83f8,0xc987ff826,0x1cc0c9aac81be,0x1cbfc1023c7b0,0x1cc046b419bce,0x1cc0cb7c2d6b4,0x1cc0c9a8ff96e,0x1cbfbde7c1acb,0x1cbfbe758e550,0x1cc044276b96e,0x1cbf38c3b19c2,0x12475fff4f1a,0xc95442c428e,0x4db3559e4caa,0xc0fa9afda4e,0xc289db5caea,0x365910852a,0xc0fa9956028,0xc0fa99149a0,0x86fad3ee8,0xc289db5cc84,0xc289dd05bec,0xc28a3a8925a,0xbfedc136dd6,0x4db355a06d5e,0xc0f8c74beda,0x127555235dca,0xbfedbf0ae57,0xbfeff01f4d8,0xc075a1fc8f6,0x120207156532,0x120085575c52,0x14b1b69ea05a,0x12007d3ebcfa,0x3b5c8e8bf306a,0x29dc87ae7b6a,0x1d47cf791a,0xc976c0776,0xc976c1cb2,0x12007c726bf7,0xc974b6897,0xcba5caf18,0x12007c726bd6,0x15157a8336,0xc0f8c76ca6b,0xc0fe421faae,0xc0f8c76ca4a,0xc0f8c76df86,0xc0fb829b84e,0xbff01ee1017,0x29dcad8b3e72,0xcd3e99948e8,0xcfdb148e7ae,0x863ec602f,0xc976e12c0,0xbff01ee4ef8,0xc075d0c2316,0xbff020caac0,0xc075d2a7ede,0xc3d7bbe9b8a,0x12369e113e6e,0xc075d2a84b5,0xc3d7bbe98c8,0x1e28e2b68152,0xc976e12b6,0xc0fdb3aedcc,0x86fcfea68,0xbfedbf6d054,0x1200a275ef7e,0xbff6263b40e,0x12c07d64e906,0xc0f8f691c8a,0xbf67e0fa037,0x29d429acce92,0x12004db6e176,0x1200854b22bc,0xc289db5cf34,0xbff086bc196,0xc0763400026,0xc0f8c7ae0a6,0xbfedbf0ae85,0xbff07c64680,0xc0762e41a9e,0x12475ff31584,0x12f2abc2216c,0x4db355921314,0xc0fa98d24cc,0x9560f15d44ec,0x29dc7bf1d4f4,0x12004dc52903,0x11efb4bc6f24,0x1de1f961b4e2,0xad457aa7d06c,0x2a492239605c,0xc0f8c626ede,0xbfed04e903b,0xc974b5d3e,0xbfedc0f55c0,0xbfee4d39a90,0xc073ff16eae,0xbf689b5cf02,0xc95440fba3e,0xe9092155c1a6,0x12475fde9f56,0xeb4669c6374,0xc072b64378b,0x12475fde9f4c,0xbfed046639b,0xc0fa9a18fbc,0xc0fa98d1f61,0xc0fa9ba16ec,0xc0fcc9e65b4,0xc0fa98d1f40,0xc0fa98d3035,0xc0fa99351fe,0xc0f86820b7e,0xc2897db87cb,0x2a064378b626,0xbfedbf09dfc,0x4db3557d9ce6,0xbfedbf09dfd,0x4db3557d9cdc,0xc1007108614,0xc11488c60de,0xbfedbf09e0e,0x29dc878dcba6,0xbfedbf09dea,0x29dc878dcb9c,0xc0f8c5aafe4,0xbfed046d141,0x29dc7be3ff9c,0x870cf6646,0xc10215d7b0c,0xc0fe405725e,0xc7c2705d10b,0xc0f8c540fde,0xc0f8c540f16,0x1d47aec956,0xc0f8c5a80b6,0xbfed046a213,0x29dc7be3d06e,0xc0f8c72befc,0xbfed05ee059,0x29dc7bfc0eb4,0xc0f8c72bace,0xc0f8f5ed604,0xc0f8f5ed5ee,0xbfed9232db7,0x29dc84c05c12,0xc0f86820ba9,0xbf67e055f4f,0x29d429a28daa,0xc0f8c540fba,0xbfed047951f,0x11efa0580f08,0x29dc7be3cab8,0x1d47aec94c,0xe79e2fb8d2a,0xe79e2f36020,0xcfdb12c5f5e,0xbfed046639c,0xc974bb00a,0xbfedbf0f5b1,0xbfed046aaa0,0xc072b647ebe,0xc974bb03e,0xc974baff1,0xc9751d1ba,0xc8ba164e0,0x14e6bf38fe,0x12004e294704,0xbfed97d1d60,0xc07349af17e,0xbf67e5f51d2,0x11efa0b1f4b6,0x1de1e557379a,0x1200f72ee30a,0xbfefc262574,0xc075743f992,0x120079969c76,0xbf6a10859e6,0x11efc35afcca,0x1de208003fae,0x12004e2123f1,0xc974ba1a5,0xbfefc202bb0,0xc07573dffce,0xbfedded922e,0xbffb436ae2e,0xc0329aef64a,0x11fc4c01992e,0xc0329aef388,0x1dee90a6dc12,0xc9751c36e,0xbfed046632b,0x60a0768942a,0x11efa0a9cd5c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelNA s13_T 6 s13_d_6_0 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 629 [0x1d56db0d04d56f48d104d116b9a1569,0x7d555001d50885958d0b804d01d9a56d,0xfb91a7d1b916909daa509d5a97d5bd09,0x118a01d556f018cd10415ea009da7d56,0x9595ad08cde90b97d393946ad9b15ad0,0x888888cd1a1a86ad0695b0b1b56f19d5,0x871918705907d80b807d88b7d330bc5d,0x804d68d80b868d8806f330bc7d8c7d15,0xbcd88888887b4bc5dcbc5d29d8acdacd,0xcd888878d01d5b1bf5d0e01d4b07d5b8,0xb7d1bd6d88fbabd5dc6d3b1b8817d4bd,0xd0dd56d4bd5dbcd338816f322f330c88,0xd30998ddcd826f309388880b49d81b29,0xcd886fdb7d88879d309aad333093881d,0x1b2dd098b4b75d330c85b1b1dd09bade,0x4b1b69d094be5d8fbcad25d330c30b4b,0xdd5fdb6d0b8eba6d88fdd6d6ddebe7d8,0x89fd49098fd88d59dfb38ad6dd3bc6d8,0xdd0b9fd8a9d349197dd3306d59d31919,0xd19199bead9b4dd89b5b80b69d0b9dd2,0x55501dc4d0bbdd96d19498dd96d96df7,0xd1addd99591bd1bfad88fad55501d01d,0xc8b9db0d8881bd5bd2b0bdc0d0efd97,0x1bb9d9ad9db0d69880d46fc9b9d22f33,0xbb92692a0b80d69d9dc909d21bc9d5a8,0xf99820d9915197191197099b7b92a7d8,0x1d71d0e7d9ad9d01d9a27972f2b2172,0xb6d71d78d08dedd1ba3da6d80bbfd9a8,0x995b49a02bdf7d8cfd06d991cc6d2bd,0x3bd6dd9a56ffdd13bd1106941569dfd2,0xd3982f10ed118dcfd57dd1e1442fdd99,0x76fe96ad66fd90a66d5adab6982f7a0e,0x9a2f02dabf9f919d4a1c995992f8b5dd,0xb66f18bbb8dd7a1c18d58d1a86f0a9f,0x3197153fb1549197187726b69493bd88,0xb2f31970ed19db153ffd717315191971,0x29896f16bd7add110bb2f51ed7a9d558,0x2bb6f810fb40cd2f8c2fb6fab6988b2f,0xce2fc40c9976f39e988d2f71966fb6f,0x2b1c2082bd2f49194a1c19191b1cd4]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := decSt W_tab 366 [0xc8ba15694,0x12004db71352,0xbf67e058491,0x60a0764a2ce,0x1de1e54f131a,0x14e6bf2ab2,0x177c24f4493c,0x5db513e51091c,0x12007c72607f,0xbffe028cebe,0x12007c726088,0xc0fb829ad00,0xbfedc1358cc,0x1247600168a2,0xc4e3e08a726,0x12475fff4f12,0xc95442c4286,0x12f2abe4d6e6,0xbff4833475e,0x12007c727744,0xbfedc135884,0x4db355a06632,0x4db3559e4ca2,0xc0fa9afda46,0x9560f17ffa66,0x1598fb44e6,0x29dcad8b3746,0x12007f5e7fed,0x12369e070060,0x1e28e2ac461e,0x86a39182d,0xc07dda0865a,0x86a392226,0x9104e8270,0x12007d3ebcf2,0x29dc87ae7b62,0x1d47cf7912,0xc976c0749,0x12007c726062,0xc976c1142,0xc974b5d27,0xcba5ca3a8,0x12007c726066,0x15157a77c6,0xbfedc135893,0xbfedc54c0c6,0xad457aca85e6,0xc0f8c76ca63,0xc0f8cb83296,0x864485a86,0x2a49225c15d6,0xc0f8c76ca1d,0xc0f8c76d416,0xc0fb829acde,0xbff01ee04a7,0xbfedc136c48,0xbff01ee0ea2,0xc075d0be2c0,0xbff01fc50a0,0xc075d1a24be,0xc3d7bae416a,0x869bc7361,0xc3d7bae3ea8,0x12475fff4f44,0xc95442c42b8,0xbfedc114d34,0xc976c0774,0xc0f8c76ca48,0xbfedc1358d4,0xbfedc13a9c2,0xc075d0c203a,0x12007f5ec31e,0x12475fff6ff0,0xc4e3e08b56e,0x12475fff5d5a,0xcf989ec23b2,0xc4e3e08ab6e,0xc07dda08125,0x837e8c153a2a,0xc95442a373e,0x12f2abe2cb9e,0x12007f2b57f2,0x29dcb95c4a16,0x840bf29ef0be,0xa2ff84f17e,0x1d1f50c99a77e,0x12475fff535a,0x12475fde9f3f,0x12007c725b2d,0x837e0894714e,0xbff0e028f7a,0xc95442c46ce,0xe90952fd5d6a,0xbfedc1358c0,0xeb466bf1ea2,0xc075d0bd34f,0xbfedc1358b8,0x129aef29984e,0xbff483347d0,0xbff48313c16,0xd038bf656,0xbff01edff5f,0x129b15064a3a,0x120085577d28,0x12004ddfaa6b,0x12327092a30c,0x4db3559e4cb9,0xc0fa9afda5d,0xbfedc114d19,0xc976c0759,0xc0f924f009d,0xc0f8c76ca2d,0x86fb75efd,0xbfedc1358af,0xbfedc138328,0xbff01ee2582,0xc075d0bf9a0,0x12007f5e9c84,0x4db3559e5aea,0xc0fa9afe88e,0xc0fa9adcefe,0x9560f17def1e,0x12007d078cc2,0x2a064f439ffe,0x2a06496b698e,0x1d6508893e,0x4db3559e50ea,0x4db3557d9ccf,0x4db3788ee350,0x4dbbd3acb76e,0x12007c725aca,0xc28a3e9e562,0xc289e11aef2,0xc0fa9afda5a,0xc0fa9aff9b6,0xc0fa9f142c2,0x881816ab2,0xc0fccc120e2,0xc0fa9afde8e,0xc0fb829a742,0xc28c983238f,0x2a06752051ea,0xbfedc1358da,0xd5dcf521532,0x1356f148bd1e,0xbfedc1358a8,0x10cd79ff2a89e,0xc1007334142,0xcf550449288,0x29dcaa9f1c0a,0x12004dc517f7,0x123270781098,0x1e24b51d5656,0xbff5f716fe2,0xc072b727561,0xc07dda080b7,0xcf550364688,0x1ee0b72e2f2a,0xc07dda6a55f,0x91054a160,0x1599015f92,0x1030b91095e,0xc00697fc2be,0xc0fb609ee2e,0xbfedc114d16,0xbfedcf63abe,0x2a59de6de93e,0xad457ac87a9e,0xc0f8c74bee6,0xc0f8d59ac8e,0x1d9f7aa99e,0x2a49225a0a8e,0xc0f8c74c31a,0xc0f8c540eff,0xc0fb53d8bee,0xbfeff01e3b7,0x14299d4da627e,0x17e552c14bf3e,0x10b6ca1969e,0x12755523620a,0x12755502adef,0x12757813f470,0x12007c725abf,0x12007c787f67,0xbfedbf6c1d7,0xbfeff080858,0xc075a25dc76,0xbfed04689be,0xc072b645ddc,0xc394e172a4a,0x12007c725af5,0xc394e172788,0x1e24b50f1055,0x1515d668b2,0x29dcb38413a6,0x120085576092,0x123f27d211a0,0x1e316c77575e,0x29de69dc0676,0x14b1b69ea49a,0x3f785e05a9ace,0x12007cfd546e,0x14388d6e1c7e,0xe24da7cfe,0x29e50689486e,0x1d7164a86e,0x12007d3ec13a,0x120171eb492f,0x1233949e41d0,0x2c6844ece6ae,0x3b5c8e8bf34aa,0x3b5c90bafc710,0x3b5d166cd9b2e,0x29dc87ae7b76,0xc976c0756,0x12007d77f85e,0x29dc87ae7faa,0x29dc878dcb8f,0x29e505bce62e,0x12007c725ab7,0x1d47cf7926,0x29dcaa9f2d32,0x1d205bcfd194e,0x29dcaba4afbe,0x5e15b1127cd8e,0x29dcaa9f120a,0x1d47cf7d5a,0x29dcaa9f122f,0x1d47aec93f,0x1d7098462e,0x29dcaa9f1217,0xcba5c9df7,0x12007c725afa,0x12004db6cbf7,0x12327069c498,0x1e24b50f0a56,0x12007c787fa2,0x12007c787f6c,0x12007c787f77,0xc97517c17]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelNA s13_T 6 s13_d_6_1 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 797 [0xfdd6fa2fe40c0b1b10f519bdd1ede40c,0x157a1c0b81bc6f11952f6bd3b1c3b1ca,0x6969e9df2f17bd7bd690b2ed8820f20f,0xf6f888bd8bd1e6df2f696930f1e6d30f,0xed03faa89bd07d4edb2d5ac8dc5d3ed8,0xf83317fca7bdca29095edb2dca07f0b4,0x117ffb150f0b13f217f40f27fca3ed13,0x650c33f70d60f0970d3332937f160ffb,0xed2abd2edd5d88847f8f2d837f0913f8,0x8bbd298ed0980f50d09db3888882b9b4,0x967fb7d6b0929881b8ed0927d1e3893,0xed77f0b0b1bbbd096975d77f81b53f29,0x696ed09209f9d80b1b90f0910de5d9b7,0xc03d0e1c69c92b8be6feb70f186edebd,0x2e1c70d80f1e1c1eb70febd03d8881e1,0xb37fd9cb60f83f43ff2d27ed73fb927d,0xdbdb9b9cbd87fbbeb33f9990ff50cdbc,0x9e9d97f7b9edb9b94bb9893f0923fb9,0x2f697bd0b88a3fce1c330c888a3f3e9d,0xacd97f3a3f69e9d09e9d6930f2db039f,0xe1c1bae1cfe1c11d360c8de1c811d30f,0xe1cf94bd2de1c814d0ce1c80f1c091bb,0x8bd23f1c11d11d2f1c81f1c000f1c10f,0x611d8c7f33c911d11d333f1c8bd311d4,0xf001db0fb0d360c4ac7ff94bd25f1c7a,0xed0c3f798888888c3f3c8d09b3fc8db0,0xf8202c01d84b1bb3f01d001d9bd660ca,0x7d0cd5ac5d2bff1c0e7f793bcf1c3bd7,0x5af7fea0cdea4edb3faaf5d0cdea3ed0,0xdaedccd3c3fbcd602cb2dc8df7f09c8d,0x24d602c2b0cdbb2bb0f01d4ed2b29d01,0x7f17d1bbbdf1cecdbbcf1c888902c01d,0xbed660ce7d0340bb02cd7d09ff1c25de,0xf01d95d95d0802c52dbede7d660c702c,0x3ff7f18fea2b9bd888d0f01d18f95d03,0x7a202cb6d0b02c212c78d0902cd0f39d,0xaf0f0bf3f88e0f8312cfae3fc6d9a08f,0x10de5d698b7d0cd1cd2d5d13f1cd38fe,0xb3812d01f21d4b4a333f21d23f38f27f,0x7f147f244d01f35d294a835d01f812dd,0xf070c11fabde1d09f9d6946ed070c85,0x8f11d8c12ce4d011d811f11de1dd6d47,0x1f12c048f67f0c12c3927d0bbb6abd25,0xd8ad21f29b12c022cfcd58f7a43f27ed,0xf6bc12c14f3522c11d814f2cdc904fe1,0xdb988cbd20d0ad60d53f493fb0904a48,0x2911d622c2911d2922f49ed1f12c09db,0xd1b78fd4d1b622c873d822c11de1d78f,0x2c29022c16f1b73d11d11db22ce1d8d3,0x49d11d88e22c2cdc9d22c47f9ad21fc2,0xbe22c854f11d232ce4dc22c44f57f11d,0xc9b22c500cc9f9d380b2bab4a2bf22c2,0xd0931f4a898f11d8f9d31f500c88532c,0x932c0dd888887b44f932c702cc9abd0d,0xaad11dc9e1da32c11d8abdb8f802c24d,0x242ce0dc9232c41fe0d27dc8fe0d902c,0x2cd32c22dbad642c22d54f67fe8fc988,0xcad2b11d942c11d94d83b242c22dc9a0,0xa34f81dced4ac91b2bd8f94dc9a8f7ed,0x290b2b442c81dc9432c08f81d43f5fd4,0xc12d12d53f3c8fb42c389d2aa8d4a79d,0x851f12ddb3242]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := decSt W_tab 366 [0xcba62c298,0x12007c787f56,0x15158096b6,0x12007d40c832,0x1646f9c5505e,0x498c401035d9e,0x12327069f97e,0x1e24b50f3f3c,0x120174d76467,0x1646f9a4a08f,0x498c400e2adcf,0xc8ba143fe,0x12004db700bc,0x14e6bf181c,0x12327069cd2a,0x470971e48a,0x12007c725b84,0x1e24b50f102d,0x1e24b50f10e4,0x470971e1c8,0xbfedc13589f,0xbfedc137ede,0xc075d0bf556,0x12007f5e983a,0xc7c33142ea2,0xbfedc54c50e,0xbfedbf09d7f,0xc07ba8f3a06,0x1200dce1dcea,0xbff01ee1a22,0xc0fe421faba,0xc0f8c76ca6f,0xc0f8c76f0ae,0xc0fb829c976,0xbff01ee213f,0x29dcad8b4f9a,0xbff5f71810a,0xc0f8c76ca90,0xd382f5b1d02,0xc0f8ce52a6a,0xc0fe4636322,0xc6b77004ff2,0xc0f8cb836de,0xc0f8c540f4f,0xc1015ad0e26,0xbff5f7165ef,0x29dd0b0e944a,0xbffa01fe06a,0xbff60770396,0x8bbf38b12,0xbff5f7165e2,0x864485ece,0xbff5f716657,0x863e4373f,0x8ed3d3616,0xd1acc202a,0xc102180363a,0xc0fe421feee,0xc7c58ad6ccf,0xc0f8c5a339e,0xc0fb82fcbe4,0xc0fb82fcbce,0xbff01f42397,0x29dcad9151f2,0xc0fb829a76d,0xc3d7ba61187,0x2a1b27433fe2,0x12369df8c140,0xbfedc1358a5,0xbfedc1358ba,0xbfedd834412,0xcfdb148e81a,0xcfdb2b8d372,0x86576ddd2,0xcfdb148ebee,0xbff01edff60,0xbfed04655b3,0xc072b642961,0xc07342cb92e,0xbffb4533abe,0x863ea5c53,0xc3d846e7c8a,0x1236a6c11f6e,0x869c29251,0xc3d846e79c8,0x1e28eb666252,0x6b88a327603a,0xbfedc13fcac,0xc3d7ba636c9,0x14e6bf81ec,0x6b88a3236ede,0xc075df6e292,0xc072c5351e6,0x12fb06dff9d5,0x184569dc88fce,0xbff8b4f3af4,0xd01e48d5ca8,0xbfedbfeef43,0xd01e49b9ea6,0xc072d7fc43a,0xc0f8c540fbc,0xc0f8d4956ba,0x118b57ef6c9e,0xc072b656c12,0xc088a10eb36,0x1de33acd3152,0x2f0b3cb795976,0xc0f8c540f5b,0xc0f8c5a3403,0xc104188cb2c,0x1276b6a3b852,0xbfedbf6c304,0xe00bfa13766,0xc072b64e164,0x12004db78448,0xc07342d4994,0x1200567fec78,0x18456a682ac02,0xc0fdb3aeddb,0x1200a2842d2c,0x120123046a24,0xc0fdb3aedc4,0x1200a26fc686,0xc9786a802,0x1200a304ee9e,0xc97e08966,0xc0f926787b6,0x86fcfe616,0xbfedc2bdf7d,0xbfedc2be976,0xbfedbf0a318,0xbff24ff4b40,0xc0fc415566a,0xc0fdb3af7c2,0xc0f926795fe,0x86fcff45e,0xbfedc2bedc3,0xbfedc2be3d2,0xbfedc050e08,0xbff2513b630,0xc12154eebd2,0xc0fdbd01fda,0xc0f92c17762,0x87029d5c2,0xbfedc85cf27,0xbfedc85d36e,0xbfedbf09dc3,0xbffa593f328,0xc0f9267a726,0xc0780f5bf7e,0xc0f926787b7,0xc0f92678bfe,0xc0f922c45a0,0xc07801d19af,0x29e52bba480a,0xc0fdb3aedd8,0xc0fdb3b08ea,0x86fd00586,0xd383ae2a892,0xc0fdc13939e,0x8706d4986,0xc0fd88a14f2,0x86fcfe617,0xc0fdb3aedc2,0x86fcfea5e,0xc0fdb3aee18,0x86f94a400,0xc0fdb3aedcf,0x8b2cb15bf,0x1d9695a80a,0xbfedc2beae4,0xbfedbf0a486,0xbff24ff4cae,0x1200a26fc3b0,0xbfedc2be3d3,0xbff25056a30,0x1200a275e132,0xcb6b080d820,0xbfedbf09e01,0xbfed046cfcc,0x12004db746ce,0x1268c0abaffe,0xbff6265b550,0xbfedbf6c2b9,0xbff62ee9caa,0xbff6263c536,0xbff628452da,0x12c07d7326b4,0xbff6263a89e,0xbff628452de,0xd1db8455e,0x8644a65d1,0xbff625d86d2,0x8644a6fca,0xbff6437b6ba,0xcaedbcff1ba,0xbff625d8b1f,0xbff625d812e,0xbff6271f1c2,0xbff625d8840,0x8644a7138,0x863e43e9d,0xd1db84288,0xbff625d812f,0xbfed046557f,0x12c07d64daba,0xbff6263a5de,0xbff6263a6c9,0xbff6263a5d7,0x863ea5c1f,0xd1dbe600a,0xc0fbe01dda1,0xd0a3fb15b24,0x12017aaf9ab4,0x29d43dfec22d,0x2a491c674bbd,0xc0f8f4e913c,0xbf67df514e9,0x1200854b22c1,0xc0fbe01e359,0x19048e26dd599,0xd0a3fb98834,0x12475ff31589,0x12f2abc22171,0x12017aafa4b6,0x10cdfef53d659,0x29e4d70fa919,0x1d41eb0919,0x12004dc53029,0x12004dbf0e68,0x12006af81e84,0x11efb4bc764a,0xc072b8b01e9,0xc0f923aac74,0xc0f86a8d609,0x1d93a99291,0x86f94bc01,0xc0f868a3f94,0x86fa30ad4,0x85e1a6791]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelNA s13_T 6 s13_d_6_2 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 721 [0xbdc1dabd8f24f0b51f4b4a30adc2d24f,0xc96dcd1c2a63f4ae8f319864fc1d2a3c,0x70c4b51f7b4a29b8d35df70c642c8052,0xf34f81d3b64ff4d2a29dadf4dab742cf,0xc4ddab942c0b2b74f05d2a4adbd99df8,0x32c2b61f28d4a34f9edead552c34f652,0xf932cbed660c1b269404a3393431f085,0xd69fd1c4eb4b8f95dced6a8f08b32c11,0xc03d71f71f0e1cc9f97a4a4aa9a93903,0xa52cd0f71f03d71f8852ce4d6971f752,0x81d4a88b52ce0dc9852ce9e0d2e1ce0d,0x4d81bb52c81dc9952c28f3e1c81da95b,0x3d22d1b0bc52c94dc973f062c4a05b9,0x262c6dd0b0bd52c22dc96922d312c22d,0x52c393958f7a0c12c852c39b12c752c4,0xbd52c51d99442c21d59d8fc52c59c8fa,0x22c44d22162c1af9f8f00f12c062c04,0x3d71f8462c2cda903d04f4a921f262c,0x639959b42c39662c522c7a614f462c39,0x59c1d03a0f5901f999974f595999595b,0x9f01a1a82d580c762c20d61f5959762c,0x1a1af91a762cf4dab01af4d552cafd01,0x862c01d520d399393942b10d71d59430,0xfcab62c5aca229a62c38862c1e529f09,0x8dedca94fca6b09172ccab2dca888839,0x39fc4da62c872c5594f750cb62cca888,0x5b472c1d62cc4d88885bdedc4d172cbb,0x58a62c4369f80d49fcbf62c895b59f6a,0x182ce62c082cc4d888889f39fc4d862c,0xf5c4d94f7bea172c4482c49f282cf62c,0x682cc4d888682cc4d582cbb4dedc4d29,0x5780ca933482c469f882c672c782c59f,0x192c52d88888bb5b872ca82c58a82c0,0x4b3ba72c88888bb582c192c4972cb82c,0x4888892c4682c392c082cc82c01d55bb,0xc39892c4782c492cc72c97d8c92c4395,0x92c4282cfbd72cfad0a2c4a439048e92,0x44b3b79f00bd8cb5bf82c4a881a2c399,0xb99f45b092c5bd1bd0ec4d3b1b2ba92c,0xd0b881f0b21d0b99f294a8892c32b1b2,0x2ca287a2cc9c9157a2cc9eb452403944,0x9ba2c2d915ca2c219a2c5b7ca2889a2c,0x598aa2c40a8a2c599970d99ca2c260d9,0xd90ada2c676b5ea2c90dda2c397cbe0d,0xdb0e9959da2c6db99e932dd9ea2c270e,0xc9862c0b2c0b2cc9fa2c5451d99ea2c2,0xb2dc0d2c0d22c981b2c58b7a2c298390,0xba62cca3b2cca92dc0db62c8a2c3b2c,0xc3ab9a2cd62c8885b2ccac0d1b1b2cc9,0xc972c1750c49f69abba2c33abaa2ce62,0x3ba9fc0dc992d92da72c092d3ba9f872,0x53b5b2c55b72cc9505c0dc0d8ab2cebd,0x1e70defd70d7b2cc72cbb5c80c8cb2c5,0xd79f0c0dc0df2d8efd0bcb2c70d5d9f,0xc0d8db2cf2d58b2cc0dc]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := decSt W_tab 366 [0xbfedc198e14,0xcb6b080dd91,0xcb6b08f3ef4,0xbfee4ddd2e4,0xc0fc3da2c53,0xc0fc3e04e1c,0xc10b37ad5f2,0xc0f92fec95a,0x8706727ba,0xbfedcc3211f,0xbfedcc32566,0xbfedbf09e02,0xbfffd3f23b8,0xcae55631bfb,0xcae55693dc4,0xc0f86f67c69,0xc0f86906163,0xc0f86821298,0xc0fa3bb22b4,0xbf69261a661,0x1de21c6ad59c,0xc0f92552dc0,0xc072b86eccd,0x29e4d7241b28,0xc1058e9ba44,0xc07344b3a2b,0x29e4dfe86886,0xc1055f76501,0xbf6b572f705,0xc0f8f77728c,0xbf67e1df639,0x29d429bb2494,0xc10bc3f38c2,0xd38294bbac1,0xc6b70f0edb1,0xc0f86a8e893,0xc0f868212c5,0xc0fc6cc6954,0xbf6b572ed01,0x29d461101b5c,0xd383aa77e7b,0xd383aada044,0xc0fd84eeadb,0xc0fd8550ca4,0xc0f86a4c0e0,0x86fbd8c20,0xc0f86a4c0ed,0x85e34e8dd,0x1d41ff7b28,0xc0f868212b3,0xc0f86821299,0xbf67e0f91eb,0x29d429acc046,0xc0f8f690e5a,0xc0f8f690e6d,0xe04f3086d54,0xc0f8f690e53,0xc0f8f690e4b,0x866f9363b,0x1d4ac3c886,0x86f94a44f,0xc10c2175419,0x85e1310f5,0xdb9ad7354f1,0x4396a5ebc,0xbff0ac2ad8c,0x12008833248e,0x11efd1f784e2,0xbfed1eb62b4,0x118d233eadfcc,0xc0133088d90,0xbfedc1a4514,0xcb6b08711f9,0xcb6adbda0c4,0x118d23cd1db86,0xfc3f7ec0b94,0x11fc5a9e2146,0xbfed11f01dc,0x2a9cb163adde,0x124bc291c8e35,0x124bc1d808db0,0x124c4789e61ce,0xc1012c50f2a,0xcbf05ceb244,0xcbf05c6853a,0xbfedbfeef44,0xcbf05d4c738,0xcbf0bacfda6,0xbfed26606a4,0xc0f8d32dace,0x29dc7cbc2a86,0xbfed047cfb6,0xc000ecdebb0,0xc0869ebbfce,0x11f0d602c306,0x1de31aa805ea,0x2bac42ad1bea,0x2a8fdd47be2d8,0x2a9062f99b6f6,0x12004dc5189f,0xc11a60bb156,0xc10d0b7f2aa,0xc0f8c5a3404,0x2a9cb169c88a,0xeff94d8cf2a,0xeff94d0a220,0xeff9aa8d88e,0xbfedbf6c305,0xdce97160838,0xdce9cee3ea6,0xbfedbf6c27f,0xbfed0465e33,0xbfed0470eb4,0x12004db785b6,0xbfed90f76e4,0xc07342d4b02,0x1200567fede6,0x124bc263aacbe,0x124c481587e02,0xbffe02ce542,0x1200854b1d20,0xc0fbe01ddb8,0x1e9dde4dda24,0x1200854b22cf,0x29dcb377d45c,0x1200853cd3ea,0x123f164f95d4,0x1e315af4db92,0xc07aee4f4a6,0xcb27747a864,0xbffab6c2994,0xc072b642c34,0xbfedc176f00,0xc954430590a,0x12f2abe8ed6a,0xbff48375de2,0xbff086be26c,0xbfedc1fa079,0xbff07f53874,0xbfedc176ee5,0xc0fa9b3f0ca,0x9560f18410ea,0x123fe5c504d2,0x1e31c13676b2,0x29dcb3636db2,0x12004dc51825,0x123ef924cec8,0x1e313dca1486,0xec51726a6fa,0xbff5466853a,0x8e232556a,0xbff086bc5d6,0xc46c37257f6,0xc007536516a,0xc0fbe5dd43a,0xe504d6800da,0xc0763400466,0xc0762e40a1a,0xc465a3e8418,0xbfedc176ee2,0xbfedc178e3e,0xbfedc89e5aa,0xad457ace9c6a,0xc0f8c7ae0b2,0xc0f8c7b000e,0xbff085f7df2,0xc0f8ced577a,0x8647d7f6a,0x2a4922602c5a,0xc0f8c7ae09f,0xc0f8c7ae4e6,0xc0f8c540f2d,0xc0fbe01dd96,0xbff07c6355f,0xbfedc177a3c,0xbff07c63c7e,0xc0762e4109c,0xbfedbf6c205,0xbff07cc5a00,0xc0762ea2e1e,0xbfed046cb82,0xc072b649fa0,0xbff07c635d7,0xc45d6c3e87a,0xc0762e409d8,0xc45d6c3e5b8,0xbffd45ddad8,0xbfedbf6c2bc,0x1201147c52b4,0xc104d33134c,0x137424747764,0xbffe00c3b06,0xd0a3fb17c06,0x29d43dfec244,0x2a491c674bd4,0xc0f8f4eb21e,0xbf67df535cb,0xd0a39db1ed0,0xbfedbf6c2bd,0xbfedbf78422,0x12004dc51dbe,0xbfedbff391a,0xe9092163ff54,0x12475ff31597,0x12476088502a,0x12475ff30fcb,0x12475ff3157d,0x12475fe4c6b2,0x837df711f582,0xc95440faece,0x12f2abc21bb3,0x12f2abc22165,0x12f2abc8432e,0x178645914fb32,0xc072b642c1b,0xbfedd359c46,0xc00a0e517f8,0xc290fa5b0c4,0xbff4816b3a6,0x956940f9a988,0xc0fa98d1f4a,0x86f94a3ea,0xbfedbf71d32,0x4db355921323,0xc0fa98d24db,0x9560f15d44fb,0x12004dc51da3,0x86f94a97b,0xbfedbff1280,0x2a064386f3d4,0x4db355921327,0x4db356274dba,0x2a064f3760b4,0x2a06495f2a44,0x1d64fc49f4,0x4db355920d5b,0x4db35592130d,0x4db35583c442,0x4db3670c6784,0x4dbbc22a3ba2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelNA s13_T 6 s13_d_6_3 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 482 [0xcbb4c4d0b2c0ea3b2c335960d3ebca2c,0x9f89ffb2c590a88a1fc4d888a1feafb2,0xc8b2c382cab7b2c9bb9f182c4082caba,0x8192c1b4ac9a82cb82cc94c2c9bf9780,0xf82c692c5c2c5bd82c4c82c392cf9c9f,0x95dbe0d59e0d90d892c5d9f395092c6b,0xd0533da92c81d00a4a8c2c4a8e9f90d3,0xf9f32dbb599f1a22dc80cc80c1be9f33,0xe0d393981ff9e92c7ad92c4c92ceb40b,0xd6be9f21d03991f0e21d8cc2c398ac2c,0xd4adb44a4aa95bf9f51df93951defdef,0xd5a2c00054a3a2cc0d0cc2c4a45c2cc0,0xd0ec0dfc2c84a2cc0d3b8c2c7a0c0dc0,0x9a2df9fea2ca0d3b9c2c44ddb06a2c44,0x941b010d06930d02859300d83cd4c2c4,0x20d60d0010069696319e919393960d06,0x2c21b2c0d2c2911d80d2c50d2c11d452,0xc034026911d402d1d2d2c2b2c1d2c2d,0x9d5d2c01d4d2c43d2c9ab9d3d2cb0d39,0x8b03d6d2c6910d6954d237d695d2c5ac,0x790c299d2c690c8d2c29a4f296d2c03d,0xf111da4f111d403d234f890c024f8d2c,0xcad2c11d9d2c10622c8d2c650c11da4,0x2ca4f03d8bd2cc9bd2c6944bbc978f95,0x203d888dd2c03da91b4d2c03dfa2c482,0x10160e0ded2cdb991c9dd2c1990ccd2c,0xc0a4a33d8ba38a0d381d7a2611d0e2c,0x940a9c1d41d20d59ab21d990e592a8c9,0x11d100a22c032f05d82d79088fad2c27,0xd0d2c11d1e2c29f11d29f1e2c1e51e2c,0x9ab192e2c79309092e2c11d19d1d69c0,0xaf558b99bd54b93e2c70d393e2c117a6,0xe2cb0db2d7e2c0086e2c000b1af5bd81,0x2c195bd8ae2c5588e2c03d2c555aa058,0x8bca00df6f8c1fc5d8e2c3edd9d01dae,0xf2c888884af00d3af00d6e2c8c1f0cd,0x88]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := decSt W_tab 366 [0x12006aefdefe,0x2a3871d5e8cc,0x2a386bfdb25c,0xc0fa98d1f59,0xc0fa98d24d8,0xc0fa9ba16e4,0x2a068995106c,0x1d87f91fec,0x2a493f726acc,0xc0fa98d1f13,0xc0fa98d24c5,0xc0fa993468e,0xc0f8682000e,0xc2897db7c5b,0x9560f15d4522,0x415b6f240be22,0x9560f15d3f33,0x9560f15d44e5,0x9560f16366ae,0x9560e5b2f9d4,0x956940d0cdf2,0x12004db6ceec,0x35c2fe5c6ff4e,0x29dc7bf1d507,0x12004dc5442d,0x11efb4bc8a4e,0x1de1f961d00c,0x29dd6e6a3bb6,0x1201403d845d,0x134a5cdf5880,0x1f3ca1849e3e,0x12004dc51e20,0x12004dc51dee,0x2a8bf56435d4,0x12004dc51da0,0x29dc7bf1d500,0x29dc7c58027c,0x29dc7bf1cf3b,0x29dc7bf1d4ed,0x29dc7be38622,0x29dc991c963e,0x29d43dfec222,0x11efb4b436ab,0x120174d76e42,0x12004db6d8c4,0x12006aefe8e0,0x11efb4b440a6,0x1de1f9598664,0xeef9f434d44e,0x11efb4bc6522,0x1de1f961aae0,0x11efa047bee8,0x1de1e4ed04a6,0x121967dcc6f0,0x1e0bac820cae,0x627233789c2,0x12004dc51dbb,0x1de1f961ac7b,0x1e0bac821285,0x62723378700,0xbfedd564c3a,0xbfedbf732a4,0xbfedc81b89e,0xbfedbff0e36,0xad457aa7cab3,0xad457aa7d065,0xad457aadf22e,0xad4dca1b5972,0xc0f8db9be0a,0xbfed06d2851,0xc0f8c5aa474,0xc0f8ce52a6e,0xbfed06d2dd0,0xc0f8c628006,0xc0f8dc1eb1a,0xad456f2455a4,0x2a4922395aa3,0x2a4922396055,0x2a49223f821e,0x2a491c674bb2,0xc0f8c540f2c,0xc0f8c540f6d,0xc0f8c5a4060,0xbfed04661bd,0x86fe456be,0xc0f8c6264dc,0xbfed04e8639,0xc0f8c547b80,0xc0f8c5a33d2,0xc0f8cf588d6,0xc0f8c6260ae,0xc0f8cc68b72,0xc0f8f4e7be4,0xc0f8f4e7bce,0xbfed912d397,0x86f94a993,0xbf67df5052f,0xbfed046ca14,0xc072b649e32,0xbfedcbf0ede,0xbfedc0d3dba,0xbfedc6323a4,0xbfed921226c,0xc07343ef68a,0xbf67e0356de,0xc983c845a,0xbfedc67302a,0x13961ad1e22,0xc996bc86db2,0xbfedc00fa56,0xbfee4c54bb4,0xc073fe31fd2,0xbf689a78026,0xbfed0e1aa2c,0xc072bff7e4a,0xbfedc921756,0xbfed90f2f68,0xc07342d0386,0xbfedc921cda,0xbfedc921720,0xbffb722bb20,0xc0812408f3e,0xf6807cdb072,0xbfee4bf51f0,0xc073fdd260e,0xbff73f47628,0xc07cf124a46,0xbfedbf840da,0xbfedbffb2a0,0xbfede20abd2,0xbffb436a2be,0xbfedbf843b6,0xbfedbffb858,0xc03124e1c8a,0xbfedbfeeef3,0xc073fdd03eb,0xc03124e19c8,0xbfedca88eaa,0xc08325f9bb6,0xc072cf2bae6,0xbf67df52a71,0x870b8ea5e,0xe4bedd78432,0xc289db5cf47,0xbff086bc1a9,0xc0763400039,0x120085575c65,0xc0f8c7ae0b9,0xbfedbf0c9af,0xbff07c661aa,0xc0762e435c8,0x12f2abc2217f,0xc0fa98d24df,0x9560f15d44ff,0xad457aa7d07f,0x2a492239606f,0xc0f8c628a08,0xbfed04eab65,0xbfedc362bcc,0xbfee4fa709c,0xc07401844ba,0xbf689dca50e,0xbffe02ce546,0x1200854b22d8,0xc0fbe01e370,0xbfedc176f54,0x124760057f2a,0xc4e3de7f2e6,0xc954430590e,0x12f2abe8ed6e,0xbff48375de6,0x1200854b3994,0xbff086be270,0x120085577d2c,0xbfedc1fa631,0xbff07f53e2c,0xbfedc176f0c,0x4db355a47cba,0xc0fa9b3f0ce,0x9560f18410ee,0x123fe5c504d6,0x1e31c13676b6,0x156a399166,0x43f2afe0b2c8e,0x29dcb3636db6,0x12008536b65d,0x12008536b21e,0x1200854b22b2,0x12004dc51ddd,0x123ef924d480,0x1e313dca1a3e,0x1356f14eed3a,0x1200854bbbae,0x10cd79ff8d8ba,0xcc3c68a1a,0x12008592b14a,0x151e9ac8aa,0x2f86c69011e,0x29dc87b4ab7a,0x1d47d5a92a,0xc97723761,0x1200854b22c6,0xc97723322,0xc975fcdfd,0xcc33565f8,0x1200854b22b6,0x151e533a16,0xec51726a6fe,0xbff5466853e,0x8e232556e,0xcbb022a26,0xbff086bcb8e,0xc46c3725dae,0xc007536516e,0x12007cce5156,0xc0fbe5dd43e,0xe504d6800de,0x1515d668b6,0xc0763400a1e,0xc0762e40fd2,0xc465a3e89d0,0x86a1863ed,0xc07aeded2da,0x86a186de6,0x8e18ccef0,0xeeab10e4292,0x29dcb38413aa,0x12008557664a,0x123f27d21758,0x1e316c775d16,0xbfedc176f1b,0xbfedc178e42,0xbfedc89e5ae,0xad457ace9c6e,0xc0f8c7ae0eb,0xc0f8c7b0012,0xbff085f7df6,0xc0f8ced577e,0x8647d7f6e,0x2a4922602c5e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelNA s13_T 6 s13_d_6_4 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 665 [0x4af5f2c53af50581bca00b907f793f2c,0xb95f2c8b4f5edbfd005d2c9ab97e2c00,0x6b0f2c506af6af4b9e2c088888f2c6af,0xb7b4b5e2c3f2c50eb4b1af6b5af501d5,0xc5abf2c0900af2c39f2c090988b4fb96,0x3fb2de0f3bca2af875dc1fd5ddf2cdf2,0xafc992d003cc92ff2c9aef2c1cdef2cf,0xb9fc95afc97afc90f2c5b2c4afa9fc93,0x9294f2c8b2c81d11d203c7b2ce0d2f2c,0xc00d203c1b6b24f2a4a2a2a4a4a7af32,0x3c0909ff2c394a911d403c403c00d303,0x3cc91003c39503d03d4030909991950,0xd2cc903d4703c6970d595bd2c703cc96,0xc59a90080d9f59c9c9b9ab2c06afc9fc,0x5903c8b9803c76d5697af1e5db2c0cb2,0x99a03c39469eb81db9dbe0d903c76db9,0x1f21db03c59a03c70d3970d9970d99db,0xd801bb9b03c58b9203c55569c03c459,0x3c764db9803c15319b73153371899b74,0xd99a03c1691bc1dc2d32b903c4cd15d0,0xc8af6939b03c1949194920d20d999920,0xb9169df2caa58303c010f03c13d2ac03,0x3c8313c888113cc5d013c56fb91013c1,0x922b213c613cc1f113c875d513cd5d11,0xd8813c8713c20f15713cb9013c22b92b,0x30f1e6db13cc13c1a13c8a13c2690b2e,0xe13c390cb9d13c8bd1e6d8c13c696929,0x3caa8cb113c023c298f6fe13cf13cc8d,0x323c8223cb2dca07f29213c223c4ed12,0xca023c69723cca88423ccaa13cca2929,0xd623c6a0c3523c8f1d3423c40f33823c,0xc23c29e13cb23c250f1b723c2923c254,0x298333c0e29888f23c299afe23c0e298,0xc228733c2b00d00d633c1b22b00d533c,0x888c33c2b33c00d133ccbc23c933c813,0xcf1df1d8243c29143c29c33c1edb3298,0xdb329882b143c295b1b333c99e23c443,0x282b543c2929e33c843c00d1b222954d,0xaf00d1b1b2b243c2b00d533c9af2b43c,0x2b343c2902df23c88d43c00df33c00d9,0x4f323c053c03d153c03d053cd23c0b1b,0x53c29153c69313c29453c690c353c29c,0x33c653cf23c8a0c0b353c653c2977f5,0xc5bc4f233c4bc4f133c8753c753c103d,0x3cb95b353cc53c298caf29953c37d413,0x1e53c11423c291c53c533c0b5b453c43,0xc063c70de53c170d650c623c2929f53c,0x7bbafe1d6a60d8f2d8f53c1723c0b650,0xcf9d733c653cd3d5bc53cd4d6b3b553c,0xbd933c463c6edebd69833c6ed1269833,0x3c663c70f1dbc4fb33c563ca33c463ca,0xa33c03d888863c03d763c69c4f5b6b91,0x663c70febd563c]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := decSt W_tab 366 [0xc0f8c7ae0a5,0xc0f8c7aea9e,0xc0f8c5414e5,0xc0fbe01e34e,0xbff07c63b17,0xbfedc1782d0,0xbff07c64512,0xc0762e41930,0xbfedbfeef15,0xbff07d48710,0xc0762f25b2e,0xa4041b43a,0xbfed04ef892,0xc072b6cccb0,0xbff07c63b8f,0xc45d6cc158a,0xc0762e40f90,0x869bc7358,0xc45d6cc12c8,0xc072d3c562e,0x136379d4d565,0x136379d4d126,0x136379e941ba,0x219aaf7da77ae,0xbffd45de36c,0xd6a57823838,0xbfedbfeefcc,0xd6a57907a36,0x12011467ec0e,0xc97d65f5e,0x120114fd1426,0xc0f92b73f12,0x8701f9d72,0xbfedc7b96d9,0xbfedc7ba0d2,0xbfedbf0a37c,0xbff96f770c8,0xd9b60d7c6,0x864a24a3d,0xbffe006193a,0x864a25436,0x19048e26dd5b0,0xd0a3fb9a916,0x12475ff315a0,0x12f2abc22188,0x120123047426,0x10cdfef53d670,0x29e4d70fa930,0x1d41eb0930,0x12004dc5510b,0x12004dbf2f4a,0x12006af83f66,0x11efb4bc972c,0xc072b8b0200,0xc0f923acd56,0xc0f86a8d620,0x1d93a992a8,0x86f94dce3,0xc0f868a6076,0x86fa32bb6,0x85e1a8873,0xbfedc489130,0xcb6b080dda8,0xcb6b08f5fd6,0xbfee50cd600,0xbfed2208d54,0x3b5c8e89e8a6e,0x2ae7e57022fe,0x1904092ec01f5,0x1904092ebfdb6,0x1904093006e4a,0x1904087500170,0x19048e26dd58e,0x12004dc51e71,0xc10475ef91a,0xd0a39db2764,0xd0a39d2fa5a,0xbfedbfeefcd,0xd0a39e13c58,0xd0a3fb972c6,0xbfedbfeefa9,0x12004dc51e12,0xbfedbffb132,0x12475ff32c5c,0x12f2abc23844,0xa2ff644b8e,0x12475fdea925,0x12475fdea4e6,0x12475ff3157a,0x837dd9e7342e,0x12475fff5d5e,0x12475ff3ae76,0x12475ff31583,0xcc9015d1d,0x12475ff3158e,0xcc90158de,0x5bf8fb2cde,0x8cd203379,0xc9544098d02,0x8cd203d72,0x12f2abc2216b,0xd40d1aac9,0x12f2abc22162,0xd40d1b4c2,0x10744ca38c6,0x12475fdeaef3,0xbff0da6a88c,0xc4e3d8c0bf8,0xc4e3d9a4df6,0x869bc733f,0x12021e5598f6,0xbfedd35a1fe,0xc00a0e51db0,0x881711096,0xd036b5066,0x86438006d,0x864380a66,0x4e0f3fc5d6a4,0x6881939144,0xc28a385de4b,0xc2898045da4,0xc072b8d0d3e,0x12004dc53473,0x11efb4dd17f4,0xbfedc1fafe0,0xbfed06f4306,0xbff1384f3f0,0x4db35592134a,0xc0fa98d2502,0x12004dc51dca,0x86f94a9a2,0xbfedbff4a42,0x2a064f22fa0e,0x2a06494ac39e,0x1d64e7e34e,0x4db3557da6b5,0x4db3557da276,0x4db35592130a,0x4db349e1a630,0x4dbba4ff7a4e,0x12004dc51daa,0x4db3559e5aee,0x1d64f0105e,0x1d64ebf9d6,0x148f60be,0x4db355921313,0x3659107c95,0x4db35592131e,0x3659107856,0x36591cbbe0,0x365ef4f24e,0xc975fcdca,0x1d880148b2,0xc0fa99547d9,0xc0fa99551d2,0x1d87fd322a,0xc0fa9913151,0xc0fa9913b4a,0xc0fa98d2511,0xc0fa98d3a36,0x86fad4606,0x1d6518e362,0x14a7d9a2,0x1d93c20fb2,0xc0fa98d24cb,0x86fad2699,0xc0fa98d24c2,0x86fad3092,0x86f94a982,0x8811d4cbf,0x4e0f39f5ac69,0x4e0f39f5b662,0x4db3557da2a0,0x3ebe701fe4a02,0x9560f15d44eb,0x687bc36709,0x9560f15d44e2,0x687bc37102,0x687bbb43f8,0x6881937a66,0x9560f15d4520,0xc974b5d40,0x4db3557dac83,0xc289db5c804,0xc289dad9afa,0xc28a385d168,0xbfedbf0ace4,0xc289dbbdcf8,0xc28a3941366,0xbfedbfeeee2,0x1356f148bd22,0x12007c72f95e,0x10cd79ff2a8a2,0x29dcaa9f1c0e,0x12007c7264b5,0x12007c726076,0x12007c86d10a,0x12004dc51daf,0x123270781650,0x1e24b51d5c0e,0x1356f1281735,0x1356f12812f6,0x1356f13c838a,0x207bf90e28f0e,0x12043de15fa6,0xe999e17ce,0x12004dc5b68d,0x11efb5971920,0x2a8c01003c0e,0x2a8bfb28059e,0x1dc26b4a4e,0x10cd79fd202b5,0x10cd79fd1fe76,0x10cd79fe66f0a,0x10cd794360230,0x10cdfef53d64e,0x12004dc51e3b,0x12004dc51dd9,0xc974ba8ca,0x29dc878dd575,0x29dc878dd136,0x29dc87a241ca,0x29e4d70fa90e,0x29dc7bf1d539,0x29dc7bf220b2,0x1d47af1a9a,0x29dc7bf1ea5e,0x29dc7bf1d4f3,0x1d47aed325,0x29dc7bf1d4fe,0x1d47aecee6,0x29dc7bf1d4ea,0x1d47c33f7a,0x1d41eb090e,0xc8baf60d7,0x120174d76e46,0xc975fcdfc,0x24f64dd405dee,0x12004dbf05d4,0x12006af815f0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelNA s13_T 6 s13_d_6_5 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 1136 [0x692b927d963c70d180f863c1c33c990c,0x3f343ff2d043c27edb63cf33cb91e33c,0x90cc63cbbdf53c243cb90cd98ede53c8,0xe63c0ad063ccb3d63c9990ff50c343cc,0x9bb9b9d63c9bb9843c29923cb9cbd87f,0x3cb9b93bd53c8a43ccbb91943c0bb969,0xe43c32fa23cb9b9363c8a0cd43cdbdc4,0xa82b299299edf43cb9b94bb90bc63c29,0x2dca8888173cca073c5aca229daf37dc,0xcc4ddaf873c5594f690c073c8673ccab,0xc1273cc4d8888a73cdedc4d673c6b173,0xf2d573c7b473c89c73c59f70db73c472,0x3cd97ca288083c2ca2f73c713c20f69f,0x70d99383c260d99283c2d915383c2108,0xd073c94ff73c483cb2dc0d22c0d2299,0xac0d583c813c2ed0bdafcaded483ccac,0x83c34bcb373c34bcb273c472c888fafc,0xceaf1773c690c573c69f694b283c59fa,0xd8c83cebd4b583cc0dc0da73c4bbb873,0xbb5c80c8d4f554b9bb73ce4d555c0dc0,0xf2d8efd0bd4f70d5d83cefd70dabc73c,0xda83c9b383cc0d8f83cf2d59be73cc0d,0xe9d6969fb300d9b3633c2b00d00d2960,0x293c69193cca288193c2ca2b13c30f22,0xc69e4fd9d9593c690ed90e1b228393c2,0x3c3b00d00d0bf9999593c691e6b69790,0xd9993c21193cd9102d02d8e4f6902d89,0xf2929099970d99993c29999393c2d91,0x996a3fb319892b93cd9d9a93c69d95b4,0x98b93c6910d50f2ab9c93c9999a93c69,0x3c8a0cb9c93c1b3be4f1b8993c129abb,0xb311b70d37d29abb98d93c2893c02d49,0x83232cad13c8bdbbb9b9198f93cbb0e2,0x1d92a3c21d91180a3c311ca2331a3c22,0xbb91970d992a3c21b9960d9970d32bd9,0x1a3cb90b81b0a3c81bf19192bf93cb9b,0xcb97a3c00dba0c60daa0c52a3c9a0c69,0xb9f13c5aa8a3ce13cc8db2db2db4f7a3,0x4edca6900df6faa3c5bd8aa3c5588a3c,0xea3c8888ea3cb3d00d82b8a3c023cc1f,0xdf6f3b3c29c5d1b3cf930b3c33bff9,0x8bb9aca00d8bca0e00d84b3c2e00df6f,0xd8b3c00d7a3c3b3cc1f00d8bca86b3c,0x90c3c00dfb3c00d8885bf0e00d89b3c0,0xb3cf98881c3c5ad94b0b4b3c295bf292,0xd882b1c3c5a995b0b5b3c633cf9d8dd,0x9b3eedcaca00d00d1b2c3c5a00d800d0,0xd9b300d25b00d2b00d00d1b3c3c5a3b,0xfbbb907fb907f00d00d1b4c3c5afb3c0,0x3c198c3c54b3cb9ac3cb988c3c0bb907,0xb9dc3cb98bc3cb94b9a21bcac91bca9c,0x8fc3c82bfec3c58b3c5cc3c1bc3c6b3c,0x9ab9b4fb971db9b982d3cb9b94bf71d8,0xc3c7d3cb4fab613cb9b9884d3c1e4b0e,0x9888889d3cb96af8d3cb9fc3c9a9ab9e,0x1db9b90d3c4bf71d2bfb9b99a3cfd3cb,0xc5bf501d8b971db980e3c6afb9b96af7,0x4d3c65d6bfa3dea3c2d3c01d2e3c59d3,0xdbd3c0b3c9a1a3d883e3caa4bad3ca3d,0xbcd3c72d5d3c60daa3c72d72d6e3c170,0x3c08d1b3c0eb9691b9572d82b3e3caa3,0x3c71d5bba3c0eb908db91b4e3caab9fb,0x84d3c83d71db91b5e3caafd3c71db90c,0xc3c50d3a3c299d3c29097d3cb96d3c89,0x3c6a319bd3c31989198889e3c5adb1b8,0x3c5a691bf80db9b9882b9e3c5aeb1b9c,0xf3cb91bbe3c5a82ab9b9190f3cb91bae,0x9881bce3c5afb1bac3c5a3c6b09dd3c1,0x3c4c3c29be3c3c3cae3c2c3c4b82e3c2,0x5d3f3cb2dc8d2f3c69e9d7e3c1987b4e,0x7d89389373d09db309ca3b3ce1d3f3cd,0x23c2f3c29091ad8928a4dd3de5dd4d8b,0x9a9a6b9a3b694f3cca2334f3c2ca232b,0x8886f3cb3dbb0e9a5f3c8a3cc23c3f3c,0xc892ad347d8f3c8937f3c62d6f3c83d8,0x800d232833c09733cf9d2bf3c503c9f3,0x995b3c99ef3cd94b3cd97bf8bf2337bf,0x933cabd92dff3c603c02d02d8bf4b322,0x2bf004c583ca33cc99b3c5f3cb3d8b3c,0x80f8504cc9da3cb3d228889bf24bf00d,0x4b6bea3c9b6f3c8704c22d5bffafc33c,0x8cbf6999c9db3c7f3cca69888904c2d9,0xa698f04cd0d904c2995b6b3bf783caaf,0x8f3c883c27d800d214c6999114c0b3cc,0xff33c7ed695cd0eca88314cd0dbbf29b,0x983c043c43f692221b2b2bb04c202dab,0x289db30b2b2bc04c20c3c00d2b3caf3c,0x143c32929604c338714c3db3504c300d,0x8ed32929]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := decSt W_tab 366 [0x11efb4bc6db6,0x1de1f961b374,0x12004dc528e1,0x120174d76e4d,0x12004dc527de,0xc975fd7fe,0x15cdd07426a5,0x12004dc5285b,0x24f64dd405df5,0x12004dc527a0,0xc974b6718,0x12004dc5278c,0xc975fd7ac,0xc8baf6ad2,0x12004dc52790,0x14e6cd3ef0,0x12004dc51dda,0x11efb4bc7d70,0x1de1f961c32e,0x12004dbf15ca,0x12004dbf163f,0xc8ba958c0,0x12004dbf157e,0x14e6c72cde,0x11efb4bc60d8,0x1de1f961a696,0x12006af80962,0xc9760349c,0x12006af8092c,0xc4660b92ae,0xca8e24c58,0x12006af80916,0x1504002076,0x11efb4bc696a,0x44dc480ca,0x12004dc51e09,0xc975fcdcd,0x1de1f961acc9,0x1de1f961ad59,0x1de1f961ac6d,0x150400264d,0x44dc47e08,0xbfedd564c3e,0xbfedbff5fb4,0xbfedbf0b83d,0xc072b8b01de,0xad457aa7d06b,0x7931ff0f49,0xad457aa7d062,0x7931ff1942,0x7937cf22a6,0x29dc878ddb43,0xc0f8c5c4ba4,0xc0f922c5508,0xbfedbf0a2f1,0xc0f923a971c,0xbfedbfeeef1,0xc0f923a9706,0xc0f8db9be0e,0xbfed06d2e09,0xc0f8c62d184,0xc0f8dc1eb1e,0xc10a7ca7a3e,0x29dc7c0aa7e2,0x7931f701a6,0xc0f8c542a0d,0xc0f8c5414d3,0xc0f8c810c6a,0xc0f86a8d5fe,0x2a492239605b,0x1d93ad9f11,0x2a4922396052,0x1d93ada90a,0x1d93a99286,0xc0f8c5414e4,0x8705cef6a,0xc0f8c541525,0xc0f8c626d70,0xbfed04e8ecd,0xc0f8c541ee6,0x8705cef71,0xc0f8c541f27,0x1d47aed8f3,0xc0f8c541e94,0x86f98c9ec,0x86f94b368,0x863e44691,0xc0f8c547b84,0xc0f868a2a3c,0xc0f8c5414c1,0xc0f868a2a26,0xbfed04e81ef,0xc0f8c6260e2,0xc0f8cf58e8e,0x86fa2f57c,0xc100cecd8ba,0xc0f8c6260c1,0x86fa2f566,0x863f2888f,0x86f94a9e1,0x85e1a57d7,0xbfed04ef724,0xc072b6ccb42,0xbfedcbf1496,0x863ed6534,0xd8febb85f62,0x120062423298,0xbfedc0d3dee,0xbfedc9226c0,0xbfee4d18f4c,0xc073fef636a,0xbf689b3c3be,0xf1cd3c13159,0xbfedcbf0ae6,0xbfedc0db2da,0xbfed05d4600,0xc072b7b1a1e,0xc9819c4f3,0xc983c8461,0xbfedcbf1e98,0xbfedbf206c9,0xea556a379,0xc0184dd9fcc,0xbfeddfde80d,0x865b0194d,0xbfedc0e6590,0xbfed05df8b6,0xbfedbf19e6b,0x863ed653b,0x13961ad1e29,0xd8febb86964,0x12004dcd7410,0xc97682430,0xc8bb7b756,0x14e6d58b74,0xcb6aab0ca29,0xbfed05cd0c4,0xc072b7aa4e2,0xbfedc0d3df1,0xbfeddd725fc,0xbffa2b014b4,0xbfedc0d3db8,0xcb6aab0de24,0x86400d764,0xbfedc0d3da2,0x869d90dd2,0xbfed05cd956,0x85e28a986,0xbfedbf0ace7,0xc072b7aaab9,0x85e28a6c4,0xbfed0e1afe4,0xc072bff8402,0xbffb43080f2,0xbf689a15e5a,0xc073fdd03dd,0xbf689a15b98,0x11a03bba08f2,0xbfedc921d0e,0xbfee4bf9c48,0xc073fdd7066,0xbfedc921cd8,0xbffb72ae830,0xc081248bc4e,0xbfedc006dea,0xd235112ef26,0xbfede20b18a,0x86483ab3a,0xbfee4bf4f14,0xbfedc0070c6,0xcb6aab6f318,0xcb6b08f2986,0xbfee4bf327a,0x8728b02aa,0xbfedbfeef41,0xc073fdd03da,0xc073fdd0439,0x8728affe8,0xbfedcb6dd86,0x863ecea40,0xc0846d45a3e,0x86a82b7ba,0xc072cf2c09e,0x85e1a7d19,0xc95440ff64a,0xc0f8c5a7dda,0xbfedbf09e61,0xbfedbf78f92,0x12004db799ba,0xbfedc652654,0x12004e25307c,0xbfedc652226,0xc073496daf6,0x120056e97dda,0x1de1e5532112,0xc954409914f,0xc954409875e,0xc95441df7f2,0x12475ff30fd7,0xc072b72753f,0xbff0da6a00c,0xc4e3da0740c,0x12475fe4e06f,0xc4e3d923d7e,0x869d0de2f,0xc0f8c7f0294,0xc0fc3e038c4,0xc4ea0efcde0,0xc95440fb03c,0xe9092155b7a4,0x8cd20338f,0xc9544098e70,0x8cd203ee0,0xa2ff6448b8,0xc954409875f,0xe9092155b35a,0xc95440fac0e,0xc95447bfe2a,0xc95440fac07,0xa2ff6a663a,0xbfedbf772fa,0xd382eff2d80,0xbff8576fbf0,0xcf9896f7ff4,0x12f2abc21bbf,0x12f2abc84067,0xcf989759d76,0xeb4669c636d,0xc072b642d89,0xc01f9c1d7f8,0xbff0da6c800,0xc4e3d8c2b6c,0xbff0da6a00d,0xc4e3d9c593a,0x12475feefc1e,0xa490605e3,0x869bc74ad,0x837dd9e32086,0xc072b64293f,0xbff0da6e4b4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelNA s13_T 6 s13_d_6_6 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 953 [0x6d8914c343c90fdbf2a243cbbd714c4a,0xc329704cebfc14cd950debf29ebf96d9,0xc593cd14c299b2929804c88888888d14,0x824cd9299b292981cf40d350d904c1c3,0xc3cfbf35d40fd98924c40d350dbbf12d,0x4d8d24cb04c3c3c40f80b1b1cf6950d2,0x373dab69290981b2cf10d50de4ff14cf,0xb35c3c643c69994a5a0c99cbff24c62d,0x1b2a8134cf04c6c3c5a0c33cf91d1cf4,0x89336aab693cf20d2cf10d30bf743cf9,0x3a83c214c3534c62d8334c3329114c32,0x99334c6a0c2300d9b3824c800d00d893,0x4c00d6a0c57dd1f91d924c4b30ad3b69,0xda24c10d3cbd02df920d434c4cf00d31,0x69c43cdbd3b00d05f00d50f00d2d1f20,0xca5a328929514c834c8af4b3bb24c10d,0xa34cca00d934cf03ceed9b3c24c3ca83,0xd2bd24c300dc34c8bcaca00d02d10d8,0x3b2be24c6950ff43c9ed0ba34cca50f0,0xbd909698bf1e6d7bf5199503c169bf3c,0x8b22d9e34cd9d34c69d9d97bf4b294b0,0x2ab9b999f34c99d34c6999996acb3cb3,0x2e34c5d34c29abb98e34c0bb98bf8a0c,0x44c03d603c03d1ff3cf34c60d1b9989,0x4c8344cb98144cc903d1044c70d5463c,0xd3c26afb9444cb83c563c144c1d3c24,0xd3c691544c2d3c9bf65d2888544c22b9,0x4cc9b9844cabfe6d1744cf4f60d644c3,0x544c9bf0e3cb44c22da44cd9d9c83c94,0x995b744cf4f1e3c22ebdd9d98c44c2d9,0xbb969ebdb999991bc44c20e99d83c99,0x5504cc9b9b902d0bd44c2844cabfb9b9,0x96976db95054c8b9803c76d569604c2e,0x4c22d154cf83c81db9d4fe0d5b944cc,0xc5a44c354c76d565d804c5576d5254c7,0xc511e22db44c254c22ddb76d554c5454,0x6d854cbbf3e3cd91754c1654c1a1d2e3,0x511566d85cf60d1c44c66de0d0b454c6,0x4c6b5d97cf0b5cf11d44cb04c94d17cf,0xd114c691d986cf21d9c04c5e3cd90b55,0x3c2f2d314cf970db96e3c691214cf972,0x4c5ddc54c0e70d9970dc54c70d414c8e,0xd70de54c7e3c9970d5dd3b854c170de4,0xc9960d9992f4b5cf160df44c92f92f60,0xc5698064c5993b6cf260d99093c99d54,0x15f2105fb9f2db9b91bb9e54c58b9514,0x4c264c1915197133dbf2a714c4a02d2b,0x4c154cc14c71bc1dc2d40d340dd03c05,0x54d10e96df14cf4dfbf0b12debf96d36,0x7780cf8464c158564c7150d77157464c,0x2915864c224c764c16b5764c21d90cf5,0x4c378424c5964c291d9964c21d91324c,0xdc64c354c15424c177db0c15b64c71a6,0x64c12d291bd64c454c8e64c15d64c7a5,0x35d35d558374c340d7654c12d12d8bb4,0xc8474c131d71f4df4d110b374c593d75,0xd84b274c40d8674ca24c31d924cd9824,0x2fa74c60d540dc2d374cc2f83f854c40,0xa74c20d140dc1d474c00fb74c5cf83fc,0xca74cb915b24c05d574c15ff50cd900f,0x5f50ce24c28d1c74cd24cc74cc24cb40,0xd1f82d534c2434cf9334c691c0cb74c1,0xc260d991920d99c54c4cff9d74c1d74c,0xc25f87f992c0c2c0c9960d9970d99974,0xe74c20de54c19c40ca74cb920d60dc40,0x8af69834c1d40cb74c160d87fd40c70d,0x34cb93c0c15264c7164c15f74c15064c,0x3c0cb9184c17084c8a0c11b9f03c13d9,0xc74cb9b9c34cd6fa34cb9b9b34c13db9,0xd2e2c30d30d0bf8284c88293c870d6f8,0xf2d9d9fbdd949302d30d8284c2893c02,0xd9d99cf90d5c0c39190d8cfd9b5dd98c,0xc1949a951d999cf2db999932dd99cf21,0xd96c0cd99cf0b684c1b8cf684c90dc93,0x4c0ba284c7c0c784c0ad90aba6c0c6ba,0x8c0c79984c984c0a88]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := decSt W_tab 366 [0xc4e3d923eec,0x869c2922f,0x837de2a15062,0x14e6bf5150,0xbfedbf7678a,0xbff4818c058,0xbff481756a2,0x8d5dc5c6b,0x8a4825732,0x881711097,0x8817114de,0x36cb006b0a,0xbfed0465999,0x129ae35ea474,0x8d057ef7f,0x864380083,0x864380bd4,0x863e43e6d,0xd036b4d90,0xbfed046554f,0x863ea5bef,0xd03716b12,0xbf6b85f167e,0x1de21f56ff20,0xc5ac638d705,0xc5abab750ac,0xc072b8d07a4,0xc2898045f12,0xc072b8d0eac,0x4dbba51a0e34,0xc28db11eb80,0x4dab31ebfaf6,0x869bd86de,0x1de21f570922,0x1202bc234cca,0xd2bac228e20,0xef0243d134ae,0x1202bc2353f0,0xd2bac228e25,0xc9966170ec2,0xef0243d13bd4,0xbfed06f627a,0xbff1386ff34,0x120090f77636,0x11efdabbd68a,0x124fb81a9bce,0xc0fa9a18fcb,0xc0fcc9e65c3,0xc0fa98d1f75,0xc0fa98d45a7,0xc0fa9936770,0x2a064378cb98,0xc0f8690492b,0xc0f92328db0,0x29e4d7017b18,0xc0f8c5a5740,0x29dc7be3a6f8,0xc0f86a8d05b,0xc0fd84ed2a3,0x86f94a415,0x86f94ca47,0xc0f868220d0,0x86f9aec10,0x85e1248cd,0x1d41dcdb18,0xbfedbf09e0b,0xbfedbf75aac,0x12004db764d4,0xbfedc2df628,0x12004dee0050,0xbfedc2df1fa,0xbfed941d6ac,0xc07345faaca,0x120056b24dae,0x11efa076ae02,0x1de1e51bf0e6,0xc0fa98d7086,0xc0fa9a1aada,0xc0fa98d290f,0xc0fa98d1f1e,0xc0fa9a18fb2,0xc0f86904932,0xc2897e9c57f,0x4db355920d67,0xc289db62ac7,0xc0fa9a18fcf,0xc0faa36d016,0xc0fa995561f,0xc0fa9954c2e,0xc0fa9913f97,0xc0fa99135a6,0xc0fa9a18fc8,0xc0fa9a1e12e,0x86fad7c56,0xc0fa9a18fb5,0x86fad34df,0xc0fa9a18fc6,0x86fad2aee,0x86fa91472,0x88131b7af,0xc289db5bf84,0xc289dc2030e,0xc28a39a397c,0xbfedc0514f8,0x4db35583ddff,0xc289db3cc80,0xc28a38c02ee,0xbfedbf6de6a,0xc0fcca68e73,0xc0fcca692ba,0xc0f922c4588,0xc0fa99547ef,0xc0fa9955340,0x2a064f22f738,0xc0fa9954c2f,0x2a064f2914ba,0xc0fcca277eb,0xc0fcca27c32,0xc0f8c540f18,0xc0fa9913167,0xc0fa9913cb8,0x2a06494ac0c8,0xc0fa99135a7,0x2a064950de4a,0xc0faa1e3a9a,0xc2898024cb8,0xc0fcc9e65c0,0xc0fa98d1f65,0xc0fa98d415d,0xc0fa9936326,0x2a064378c74e,0xc0fcc9e80d2,0xc6b93d55792,0xc0fa98d3a37,0xc0fa98d1f4b,0xc0fa9ba16e2,0x2a06439f7b0a,0xc0fa9ba1739,0xc0faab59bb6,0xc0fa9ba685e,0xc0fa9ba16e5,0x86fad4607,0xc0fa9ba1723,0x86fad2b1b,0x1d6514d12a,0xc0fa9be2923,0xc0fa9be2d6a,0xc0fa98d1f48,0xc0fcc9e65ea,0xc118327628e,0xc0fce3939c2,0xc0fcc9e65ad,0x86fc5adc3,0xc0fcc9e65aa,0x86fc5b20a,0xc0fcc9e65e8,0x86f94a3e8,0x8a42e8da7,0xc0fd8675573,0xc0fd86759ba,0xc0faa03a826,0xc0fa99347fc,0xc0f8682017c,0xc2897db7dc9,0x2a064378ac24,0xc0faa03a82b,0x870fc5e23,0x86fad26af,0xc0fa98d2630,0x86fad3200,0x86f94aaf0,0x8811d4e2d,0x1d64e7e078,0xc0fa98d1f26,0xc0fa98d1f39,0xc0fa98d1f1f,0xc0f8681fd32,0xc2897db797f,0x2a064378a7da,0xc0fa99343ce,0xc0fa9ff95ea,0xc0fa99343e1,0x86fad2b09,0xc0fa99343c7,0x86fad2aef,0xc0fa98d1f0a,0x86f9ac872,0x881236baf,0x1d64edfdfa,0x1d41dce51a,0x3653364650,0x4e0f39f5b0bf,0xecd7225d260,0xc5ac068b830,0xc5ac0608b26,0xc5ac638c194,0xbfedbf0a46e,0x9560f15d3f3f,0x9560f16363e7,0xc5ac066a8a8,0xc5ac63edf16,0xbfedbf6c1f0,0xbfed0465da4,0xc072b642ee8,0x104576641bc3,0xed5cd43b1b0,0x4214d526dfb58,0xc289db5e778,0xc289dadba6e,0xc28a385f0dc,0xbfedbf0cc58,0xc289db5bf85,0xc289dbde83c,0xc28a3961eaa,0xbfedc00fa26,0x4db3558df9ae,0x4db349dd9562,0x4dbba4fb66a6,0x12004dc131ee,0xc289db6042c,0xc289db3cdee,0xc28a38c045c,0xbfedbf6dfd8,0x4db3529bc53e,0x4dbbadb99682,0x1200567f61ca,0xc11285f16b2,0xc0f8cfdb1b9,0xbffc2cd2faa,0xc081deb03c8,0xc1007108627,0xbfedc9a4062,0xbfedc9a4030,0xc1007ba28ca,0xbfedbf79826,0xbffcb998930,0xcae4a9b9b18,0xc072c470943,0xc0f86904976,0xc100710d786]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelNA s13_T 6 s13_d_6_7 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 774 [0x84cb84c59884c059e93ca84c5959a84c,0x990d90d9b1a0b984c209c0c1a02d02db,0x194f93c193e2c1c84c79331179317943,0xa0a34d84c0a3319e84c7919d84c7979,0xc81ac84c0e193959341959fb3449f84c,0x10a30094c0a3332d1a33d791a1a19f84,0x8a0d90d333d9b5dbb32d9c9bb1e3194c,0xa294c63d90ad90a5ba394c90d294c493,0x3b7a32dd9394c23d9d9f84c194c0ed90,0x51d0e1b9959294c649999921d21d7b59,0xa4be84c81bf8c84c51d99394c2499999,0x297911a594c594c0394494c6a3cf84c0,0xd394c5c0ca0dd9ac0c4a194c29094c1a,0xa7e2c01d9a9a56e2ccc0c42dbc0ca2,0x1d1a1af9594b398598e2c01dea01d859,0x50a002c694c4a4059e2c01d501d52d0,0xd3f395488bcf50558a01d050588794c5,0x7a0082b1b794c0ae2c591af45dd94c39,0xf5b5bd5bd0b1b1b894c0be2c202c5e2c,0x94c490b80b8694c781b1bacf01ae3fe1,0xc81b3cf90b3c1a4c3bfdb030d82bf0bd,0x45b3c0cd2af2a4cc1f2a4c2a4cc5d1a4,0x1d30d30d8dcf4bf71d4af9b3c3af7b3c,0x1a4cf9a3d885a4ceadcfa3da3d5af9a7,0x4ceaeb3c72d2f2c72d88a4cf95dddb3c,0xa4cea30dfb3c08d3f2cf930d72d83b5a,0xd2b7a4cea0c3c71d4f2c30d08d30d2b6,0xa9599c3c0aaa4c885c3c1b85a4c71d30,0xdc3c594b39cc3c0a9b119a2d331aac3c,0x505a905f2c9a5bed01df6d01d4f9411a,0xc71d9a0d3c52d9a9afc3ce1f845d45d5,0x1b4c0dcf0b4c1d3c8ea4cea4c71d8ca4,0x3d3c6b4c595b4c595bda4c82b4c0a0a,0xa3d1a1a3b2b4c071d71d7b4c59591b4c,0xc9b4cb4f9b4c1a6d3c4595d3c8b4c40a,0xa3ada3d8aa3ddb59f2c59a508d3c07f2,0xfeb4c4b72d39bd3cdb4c4a3d88ab4c00,0x3c072d83bab4c05967dcd3c72daf2c1a,0x2bbb4c01a08ded3c08dbf2c01a6945dd,0xcb4c071d7afd3c71dcf2c5e2c0008d0b,0x567d67d1e3c82c4c3ad3addcf71d82b,0x4c4cda01d0a501d35f1accf055bcf59,0xd3d0ca3da3d0b4c01d01d6c4c0a55c4c,0xa0d0b5c4c8ac4c190d1a3d887c4c9aa3,0x8a6a4c0a8c4c0a510a588ecf398aab4c,0xc4c08acb4c7a4c9c4c0e0afc4c0aecf0,0x88ec4c1b8aa2d2b4c6c4c0ea3dfcf0ad,0x4c1d4c9bf9839db4c1a4c4e2dda4c454,0xac4c0596e3c2c4c4e2d4b3976f1d4cd9,0xa9b8b4c72d72d2c4c4eb4c392d4c5959,0xf0397e3c3d4c59597b59472d86bbc4c9,0x90c4c8e3ce94cf1f7a21d595945f59ec,0x42df94c2d4cf951d0e72d0df59dc4c03,0xc4cfa01a69f91a1a0e08d85bec4ceb39,0xb4c1a4bfcffa00a4c0e1a71d71d1a4bf,0xb4c88de3ceb4c1949db4ca98ab4cb988,0xb80b8bc4cdb87c4cfb884c4c0980f3cf,0x4c8e0f80bd5d2a4cea0df2c0b3d4c190,0xf3cef2c8d4ceaea799d4c1cdea8d4c8d,0x30d5]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := decSt W_tab 366 [0xc100710900f,0xc100710861e,0xc100724f6b2,0xc0f869049c3,0xcae49c7077f,0x86f94a40e,0xbfedbf750aa,0xc100710860d,0x86fee8f13,0xc100710860a,0x86fee935a,0xcae4f930170,0xbfede28d496,0xbfedc81c6e6,0xc072bd8a83e,0xbfedbf09dab,0xc0f8e8c4666,0xc0f8ce538b6,0xc126fab46ae,0xc0f8c54605b,0xc0f8c540f95,0xc0f8cceb2ca,0xc0f86f67c5e,0xc0ff87407f2,0xc0ff87407f7,0xc0f8c541614,0xc0f8c6886a8,0xc0f8690503c,0xbfed054a805,0x29dc7bf1cf47,0xc0f86821a6f,0xc0f8c540f7b,0x29dc7be39fdf,0xc0f868219ae,0xbfed0467177,0xc0fa3bb0d5c,0x29dc991c9377,0xc0fa3bb0d46,0xbfeed7f650f,0xc0f86904943,0xbf6926196a7,0xbfed050a9c4,0xc072b6e7de2,0xbfeed899d5c,0xc0748a7717a,0xbf6926bd1ce,0xc0748a77751,0xbf6926bcf0c,0x11efb4b451ce,0x1de1f959978c,0xc01c51fb9e6,0x11efa06c8b1e,0x1de1e511d0dc,0xbf67e19d2ca,0xc073455784d,0xbf67e19d008,0xbffb444ebe2,0x121967d8ce6e,0x1e0bac7e142c,0xc204586161a,0xc2045861358,0xbfeddc0960a,0xc09c2ba26f6,0xbf69261bbe9,0x87b4b6039,0xbfedc81d80e,0xc07fb563bba,0xbfedd875a9a,0xbfedc81b89f,0xbfedc81bce6,0xbfedbf09e1c,0xc07fad990d6,0x12011d2c33ba,0xbfed06d2818,0xc0f8c5a52f6,0xbfedbf09e1d,0xbfedbf743cc,0x12004db74df4,0xbfedc27d45c,0x12004de7de84,0xbfedbf6c2c6,0xbfedc27d02e,0xbffa2ae1c06,0xc07345988fe,0x120056ac2be2,0x1de1e515cf1a,0xc0f8c542a07,0xc0f8c540f1b,0xc0f8c8106b2,0xc7c32b02617,0xc072b8b034c,0x12004ddda630,0xc072b6485e4,0xc076bae7fc6,0x1de21c6ac5e2,0xcd5ae8dab76,0xc102165a3cb,0xc102165a812,0xc0f922c45bc,0xc0fe40773a0,0xc6b76a46070,0xc6b7c7469d4,0xbfedbf09dbe,0xad457aa7cabf,0xbfedbf6c266,0xad457aadef67,0xc6b7c7a8756,0xc0f8c5515ed,0xc0f8d1438f8,0xc105ec3df63,0xc0ff87c3228,0x2a771d35a6e8,0xe60d1a217f0,0xc0f8c5c6b18,0xc0f922c747c,0xbfedbf0a45f,0xc0f8ce74120,0xc0f923ca260,0xbfedc00fa35,0xc0f923ca24a,0xbfedc00fa13,0x29dc879e286e,0x29e4d70b9566,0xbfedccd5973,0xc1058e38044,0xbffa2a7d819,0xbffb4307b69,0xc0f8c540f09,0xc072b646c28,0x12004db70f0c,0xbfedccd5dba,0xbfede3105f2,0xc1058e9a4ec,0xbffa2adfcc1,0xc0f8c5af760,0xc07342cb65b,0x29e4dfc9e4b6,0xbffb436a011,0xc0f8c5a33b1,0xc07342cd458,0x1200567f773c,0x863ed540a,0x28ff9741b8a,0x29e4dfc9c542,0xbff9fe8b4a0,0xbff9fbbd7da,0xc0f8ce549de,0xc1056740fda,0xc0f8deacc6a,0xc0fe4905afa,0xc0f8ce52a6f,0xc0f8ce52eb6,0xc0f8c540fec,0xc1055f764f6,0xbff9fbbbcbf,0x29dd4b58eb1a,0xc0077fbb622,0xd941393d828,0xc7c272c95f8,0xbfed06d285d,0xbfed06d4a55,0xbfed0467487,0xbff1090cb16,0xbf6b572f6fa,0x11efd7c599de,0xc10215d7b18,0xc0fe4058386,0xc0f8c541032,0xc0f8c540fed,0xc0f8c5ab59c,0xbfed046d6f9,0x29dc7be40554,0xc0f8c8b462c,0xbfed0776789,0x29dc7c1495e4,0xc0f8c552e36,0xc0f8c5a3496,0xc0f8df5090a,0xc0f8c8b41fe,0xc0f8f775d34,0xe04e7580a76,0xc0f8f775d1e,0xbfed93bb4e7,0x29dc84d8e342,0x29d429bb14da,0xc0f8c541033,0xc0f8e968306,0x4ce96e62dd95a,0x35cbd7b3ef2,0xc0f8c540ff1,0xf749c28cd7c,0xc0f8c5a3499,0xc0f8d7c6c6b,0xc10a7ca5f69,0xc10a8f2bc4a,0x29de1210411a,0xc0f86a8d11b,0xc10a7cab08e,0xc11d1dd528a,0xc6c9212979a,0xc10a7ca7a3f,0xc10a7ca5f53,0xc10a7f756ea,0x2b71bf31067a,0xbfed06d287e,0xd382ef71477,0xd382ef6f98b,0xd382f23f122,0xc115148a4ea,0x870d58812,0xc10215d962a,0x8700113e6,0xc0fe3ff5a97,0xc0fe3ff3fab,0xc0fe42c3742,0xc6b769c4767,0xc6b769c2c7b,0xc6b76c92412,0xc6b70f0eda6,0xc0ff874191f,0xe60d199fee7,0xc0f8c542a23,0xc0f8c541641,0xc0f8c810dd8,0xc0f86a8d76c,0xbfed06d2f35,0x29dc7c0a5d90,0xbfed06d2831,0xc0f86825a1a,0xbfed046b1ef,0xc0f8c540fdc,0xc0f8c5a9070,0xc0f86825a04,0xbfed046b1cd,0x29dc7be3e028,0xc0fc6cc53fc,0xbff1090abd1,0xc0fc6cc53e6,0xbff1090abaf,0x29dcbc2dda0a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelNA s13_T 6 s13_d_6_8 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 416 [0x50f0f50430d89f3c48f3c72d7f3c4a3d,0xabd4c0a3dda8adb550ad4c5bd0ad4c55,0x5959bd4c072de972dad4c39394a3d0a0,0x30d004c003c4ef3c448bfff2cbd4c72d,0xa4c1507afabf4e9f4f4a4c204c4dcfda,0xa4ce04c4cbf72d1a4ca97a4c9b1bd4c5,0xc3930de9214c72dba4c014c7af04c088,0x24c4a91df1df105f7a203ccd4c598314,0xcd4c8d1f39e91b234ced4c134ced4c8f,0xdf30d30dc34cd6f403c0e30d430da34c,0xd7390c97b1b000330909503c09d6f81,0x85d5d0c17b5940ada2b99394949ebd9e,0xda9195d0c71d4f90b814d6d0c0a2dd91,0xe90d14adb30a3cb39f34c99493964190,0x91b9939397d0c4c2c39fb245944ba0d0,0x3cc9f6d42d195959365919195959365,0xfd4c22df97a71f010e0d391c9103d446,0x71f0045de0d5c90501e4c03dfd4c95d8,0xe0d591b0ab110099391e4c9a5e1f22d,0xe4c392e4c4b395982e4c394622d1a81d,0xe0d4e4c598d0c595981a691b21d59e93,0xe4cea4c394e4c594995959e0d6999959,0xc5b0e4c5e4c7e4c95d95dfd4c6e4c695,0xc52d6969344c30d244c6e4c52d95dfa4,0xe4c552d598e4c0a0859e2d40a6969444,0x88ce4c0e71d6971d889e4c1b071d4691,0xd8644cd93adae4cde4c41b9e4c71d71d,0xa0d1b4c10b4cd93d0c55f9844c009967,0xb4c59da4ce2da92b4ca2d0aeb85d85d1,0xde9e97b4cf93b7a6d0c6d0c0396b4c45,0x42d5b14d14d390e2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := decSt W_tab 366 [0x29d461100ba2,0xc000bdbc6f2,0xc0f8c5ae4ca,0xd383aab83d8,0xd383aad8aec,0xc10215d7b63,0x86f94a40b,0xc11e0e61042,0xc10229e5f6a,0xc10215d7b05,0x87000f477,0xc10215d7b02,0x87000f8be,0xc10215d7b74,0x86f94a41c,0x8f8eda2ff,0x87092144e,0xc0fe405685c,0xc7c2705c709,0x870921453,0xc0fe3ff4690,0x86fd61350,0x8bb8f6e8d,0xc0fe3ff3f99,0xc7c2705c2bf,0xc0fe405642e,0xc0fe471b64a,0xc0fe4056441,0x8bb958c0f,0xc0fd89e859f,0xc0fd852f038,0xc0fd84ed9b4,0xc0f8c540f8e,0x2a4922395aaf,0xc0fd854f74c,0xc0f8c5a3436,0x2a49223f7f57,0xc0fd854f736,0xc0f8e9a9542,0xc0f8d453be6,0xc0f8cca9c42,0xbff79be5ae7,0x29dd255b8942,0x8702be106,0xc0ff873fdf2,0x86fe45b06,0x1db3ceb83a,0xc0f8c646bf2,0xc0f8f508728,0xc0f8f508712,0xbfed914dedb,0x29dc84b20d36,0x86f94ab01,0xc0f868201a7,0xbf67df71073,0x29d429943ece,0x11efa049c02c,0xc0f8e9a9547,0xc0f8d453beb,0xc0f8ccaa368,0xbff79be620d,0x29dd255b9068,0xc0f8c54b1d9,0xc105ebfc8db,0xc0ff8781ba0,0x2a77175d7078,0xc0ff874a0f1,0xc0ff90b3b53,0x8702be10b,0xc0ff8740518,0x86fe4622c,0x8d0042d15,0x1db3cebf60,0xc0f8c560065,0xe60dd4e6e48,0xc0f8c543e08,0x86f98e960,0x86f94d2dc,0x863e46605,0xc0f868c3580,0xc0f8c54162f,0xc0f8c541615,0xc0f868c356a,0xbfed0508d33,0x29dc7bedbb8e,0xc0f8cccaeac,0x86fa500c0,0xc100cecda28,0xc0f8c646c05,0xe04f30650e8,0xc0f8c646beb,0xc0f8c541600,0x86fa500aa,0xc0f8c646be3,0x863f493d3,0x1d47bf261e,0x86f94ab1b,0x85e1c631b,0x1d41e6f566,0xc0f8d30cb43,0xbfed10470dd,0xc000bdbb2fd,0xc8bab5a04,0xc0f8c545abc,0xbfed0467ce7,0x29dc7be3ab42,0xc0f86ee4f64,0xc0f8c5a41ce,0x86fad2ada,0xc0f8682405e,0xe04f3023354,0xc0f86821b32,0xbf67df10e1b,0x29d4298e3c76,0xe04e751c689,0xc0f86824048,0xbfed0469811,0x29dc7be3c66c,0xc0f8c54ff0a,0x3a9e7545cac7a,0xc0f86821bea,0xc0f86821b1c,0xbfed04672e5,0xc0f8681fd43,0xc0f8681fd5d,0xbf67df0eea7,0x29d4298e1d02,0xc0f8d30cf8a,0xc000be1d07f,0x11efa0439e60,0xc0f8f4a8e63,0xc0f8cc688b2,0xc0f8f4a8a8a,0xc0f8f4a8d4e,0xbfed90ee517,0x29dc84ac1372,0xc102a27f16c,0xc0f8e9477c2,0xc0f8e0d903a,0xc102a27f156,0xbff73ec491f,0x29dd1f89777a,0xc0f8f4aa88e,0xe04f30857fc,0xc0f8f4a8362,0xc0f8f4a8a7b,0x866dab26b,0x1d4aa544b6,0xc100cecd317,0xc0f8c5afd18,0xc115a10f1f2,0x2a94564bf46a,0xe04e757eb31,0xc0f8f4aa878,0xbfed90f0041,0x29dc84ac2e9c,0xc0f8c5b20d6,0x86f99aa62,0x290052071e2,0xc0f8f4a841a,0xc0f8f4a834c,0xbfed90edb15,0xbfed04654df,0x86f9ac883,0x86f9ac89d,0x866da92f7,0x1d4aa52542,0xbfed9939953,0xc0216f8d8a7,0xc946989e0,0x8704c9546,0x1d41dcfd68,0x8707faeea,0x43953e2d0,0xbfed04844f9,0xbfed04789af,0xf5324031481,0xbfedbf74c60,0x3ec602b2ecdce,0xcd3e9993c00,0xcd3e9910ef6,0xbfedbf0a4a2,0xcd3e9972c78,0xbfed0465dd8,0xcb6b080d83c,0xbfede3d453e,0xbfedbf76a66,0xcfdb12e60a0,0xbfedbf09dde,0xbfedbf6c286,0xcfdb372d49e,0xbfed1c07690,0xcfdb12cf9c6,0xcfdb12734eb,0xcfdb1262dc6,0xcfdb2a6725a,0xcfdb12c555c,0xbfed046599a,0xcfdb1263390,0x9162ad0d0,0x863e43e6e,0xcfdb1262d3e,0xbfed0465550,0xcfdb12c512e,0xcfdb198a34a,0xcfdb12c51e6,0x863ea5bf0,0xdfc8c3c1f4a,0xdfc8c3c2670,0xcb7025bfab3,0xcb7025c0620,0xbff2dd3f42c,0xf8546ade420,0xf685f78db4a,0x1277c955b6e2,0xf8546b408c8,0xcb70259f698,0xc002914bc00,0xc088432901e,0xbff79c47f88,0xc07d4e253a6,0x1200f734f68a,0xce8c78990ea,0x12e1e9dc33ce,0x1ed42e8176b2,0xbfedbf6c2ce,0xf575191fe2e,0xd2ba652682a,0xbfedbf09d8a,0xbfedbf6c232,0xeef9f43aeefa,0x12004dc12c36,0xbfee7ab6d28,0xc0742c94146,0x1200651be42a,0xbfedbf7e3ec,0xbffb436a42c,0xc03153a37c2,0x11fc378cdaa6,0xbfedc00fa37]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelNA s13_T 6 s13_d_6_9 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 725 [0xf4c5559d0c262c555455f9a39000bbf9,0xe4ca3dce4cdb55571d52d81b55f5bd80,0x72d0f4c72d7f4c4394a3d884f4c4a3d9,0x8d0694395472d8f4c394f4c472dae4c,0xd1f4c71d71d08d9f4c395f4c408dee4c,0xf4c4af4c5081e5471d80b6f4c4071d71,0x5e4de4d5e4de4d33dbf4c90daf4c76db,0xf90d39166d2df90d4f4c176ddf4c52df,0x94d933d3df016f4cd9df4c33dd966d3d,0x3df0db990e21d99990e398f4c7a7f4c6,0xe44c393c4c62c4c40a590d3adc99921d,0x76d50b5d81a05901a9f44c59e9994b39,0x5c76d0a00c005ce4d00076dff4c803c,0xf4b39e0d0005ce9903c594b39205c591,0x5c90d1afa65f22d0690e1af91a22d65,0x4d0a55605c54f9f65fe9f594df3990d4,0xc9da9c2c1afedf9bb7a55fed0a4df459,0x4d5e4d50e8b0ac91c9c96c4c0a5c4c0a,0x5c76d88905c00ae4d3ad76d805c5e4de,0xa87b4df595905ccbe0de0dd05c5c4cc0,0x22d76d76d75f0ae05c05b05c0a81d0a0,0x7c4c6dfb5d0a0a7bfed5df1a5a2d6c4c,0x5d94d66d87df99c966de0de0d885f66d,0xd981d7cf0b7dff9c97cf94d7cf4a28db,0x1ac4c19dfd98515c2c9d9d99c4c81d4a,0x815c90dec4c32ddc4c2b90d0abc4c6df,0xf90dc15ce0d90d8a15c39190d85f90d8,0xdf391a0d7df95fa0d90d90decf9df102,0x59baa0d3df5be05ca15ca0dad0ca0d8b,0x125c58a5f8d9a0d5dfadf66d66d0bbdf,0xba18df0a33d33d7cf0a95f40a0a7cf5,0xa50a1ba5f3bd912b0e32d7cf32d2bbdf,0xa1d4c0b025c2d9bafcf75fa2d0ed91e0,0x399df472de972d97d72d594db99fbf97,0xb7aa9ab72d59425c72d4325c1ab72d4b,0xc0525c0f1f7a072d59325c1b12d4cf93,0x91b21d4b390df44d59e951d1a21d0625,0xb25c21d8925c398725c1b21d4b3960d3,0xd5dd5ddc25ca15c7a21d39d54c21d21d,0xc2c391b21d59db3939fbadff951d3951,0xbc2c825c995959d25c69999ac2c725ca,0x7b593b7a21d3d4c59995959c15c69999,0x95992f7b5959e25c594df459b03c5959,0x2f51dfbbdf04b3925f0e5992f5995f45,0x21d7d0ceba5f2b993942d51de25c45f9,0xc045db025c299590afc25c42d0e9921d,0x105c525c605c135c23d0035cb10c0c03,0xae25cfed1a81a69235ca00ca00c235c0,0x2d02ddb0f93b125c0423d00ebb519f1,0xc49335c55ffc2c0206bbb5f2db044d1a,0x94a9995f4cd940d4f4c293f4c335c0f4,0x5c90d391a0d66d5940a7903d03d43943,0x959435c6db99e9d90a435c616b566d43,0x5cd03c89ff4c3153cd4999a0d0baf4c9,0x888205c359105c09635900]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := decSt W_tab 366 [0xc0742c91f23,0xc03153a3500,0x1dee7c321d8a,0x609f2f3d5a2,0xbfedca88eab,0x12004dc14a3c,0xc08325f9d24,0x1de1f38dccc0,0xbf67df735b5,0x609f2efe446,0xc002914c326,0xc0884329744,0xbff79ceb7dc,0xc07d4ec8bfa,0x1200f73f2ede,0xce8c793c93e,0x12e1e9e66c22,0x1ed42e8baf06,0xc072cdc4620,0x12004f2ee904,0xc00e9fbf4a0,0xef73f8b0b94,0xbfedc00fb22,0xd7f3b5d17ca,0x13785dafbaae,0x23788a3739266,0xbfed12f5d6a,0xc072c4d3188,0x12004e9fd46c,0xf575191fe33,0xf476db9e72b,0xaaf49a803,0xd2ba6526f50,0xd2ba64a4246,0xd2bac2278b4,0xbfedbf0a4ed,0xbfedbf0a4b0,0xbfedc00fa86,0xc996bd097ec,0xc9971a8ce5a,0xeef9f445274e,0xeef9e894c302,0xef0243b29446,0xc974b868d,0xbfed089c89c,0xc072ba79cba,0xbfedc3a3590,0xc9794efcb,0x8642dcf3c,0xbfedc3a357a,0x86a0605aa,0xbfed089d12e,0x85e55a15e,0xc072ba7a291,0x85e559e9c,0xc289db5bf70,0xbffb4308260,0xe92f4550543,0x118c9e4774598,0xbfed050ab32,0xc072b6e7f50,0xbf68c8d7992,0x11efaee01c76,0xc0742c91f15,0xbf68c8d76d0,0x1de1f3855f5a,0xbfedc758074,0xc97d03ab4,0xbff7cbad314,0xc07d7d8a732,0x1200fa2b4a16,0xbffa2b00c35,0xc015043ad48,0xd235114fa6a,0x131c73679d4e,0xbfedd99cb70,0xbffb438af70,0x86483aca8,0xbfee7ab6a4c,0x1200651be14e,0xcb6aab0d5a5,0xe92f45510b0,0xcb6aab8fe5c,0xcb6b09134ca,0x118c9e4879b6e,0xbfedec43838,0xc021fbf39d0,0xfc3f215cf40,0xbfee7ab6326,0xc0742c93744,0xc072b6e614a,0xbfee7ab4db2,0x875771de2,0xca30607f6,0xbfedc00fa51,0x1200651bc1da,0xc0742c91f12,0x875771b20,0xc0742c91f3d,0x14fe23d93a,0x863e43dfd,0x11efaeec5d32,0x447f47492,0x12004dc13638,0xbfedcdba84f,0x85e1c885d,0x1de1f38db8bc,0x447f08336,0xc087b6e459c,0xbfed0b2d1f4,0xc072bd0a612,0xbf67e2a2cea,0x11efa07ccfce,0x1de1e52212b2,0xbffb430c6fe,0xc07344101ce,0xbffb4307b4f,0xbfed04655b1,0x13357906747a,0xcb6a4d6b4c4,0x12004db79570,0xc0222a320e7,0xbf67e1bde0e,0xc0734578391,0xbf67e1bdb4c,0x609ea2f83fa,0xbfedca892f2,0xbfedcdbac96,0xc072b65c348,0xc083265baa6,0xbf67df113e9,0x866dab839,0x1dee73762544,0x609ea2b929e,0xc087b74631e,0xc02ddb01396,0x11c5d5c03dca,0x4f25d03c05d7a,0xbff73f087a8,0xc07cf0e5bc6,0xbffb4369ffe,0xc030caf218a,0x11fc2f01c46e,0xc030caf1ec8,0x1dee73a70752,0xbffb4a2f21a,0xc01477d4c18,0xc09a29b2036,0xce0753424fa,0x12d99786c7de,0xce075342238,0x1ecbdc2c0ac2,0xd23510ae01c,0xc073544988a,0x120057973b6e,0xf897a1b2946,0x1b41fb917c302,0xbfedbf85d72,0xbffb4369ff7,0xbffb4383ba2,0x863ea5c51,0xd6f915a2a,0xcb6ad9f1cf4,0x11fc2efdade6,0xcb6aaaee40e,0xcb6b0871a7c,0xbfeda2ef17c,0xc07354cc59a,0x1200579f687e,0xe92f4530128,0xe92fa2b3796,0x118c9e19566fe,0x118d23cb33842,0xbfedbf8b8f2,0xc0222a9458f,0xbfedbf8ba60,0xc030ca0d2ae,0xc073457838e,0xc030ca0cfec,0x863ea5b7f,0x11fc2ed4c9ba,0x10c7dce11a,0x1200567f7a18,0x1dee737620fa,0xc0736773262,0x1dee73763948,0x10c7d8efbe,0xc073700252e,0xbfedcf42f7a,0x120154b238e2,0xc089e7f8516,0xc072b64dff6,0x1f59e05eb8b2,0x43989272c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelNA s13_T 6 s13_d_6_10 := levelStepA_fast (nl := 1041) (nx := s13_x_5) (decHints s13_P 325 [0xad91805c0932a2a332a4ad2d2a8605c5,0x53535c905c3d9ba0a535c6c9d9bae4d0,0xbd05c3635cc05c09baa05c50a2a4a4a,0x735c8735c3350d6df7d4c684c1e340d3,0xa35c3340d02f3e385f935c00f835cc2f,0xfcd0cc2fc35c994a3c2da35ccd0cc2d8,0xcd900fc35c1b2a3c1db35cd35cc1d7d,0x31db40cc35c2b2a4ab40c05d05d8dfdd,0x5cf94add0c1c0ce35c28ddd0c28de35c,0x2f87815c1e3c5f15b8735c39df1c0cd3,0x5c391a0d935c915c3340d8045c8045cd,0x5c36c0c6c0c33adf345ca0d345c90d24,0x2f545c590ac1da0dc35cbdfad0c7b8a3,0xc90da5fed0c95f545c8d940da0ded0cc,0xd31d40dc1dddf00fddf391a0dad0cd35,0xd0cd9d90a445c61d90ad90a5ba545c20,0x5c0a0a125c5545c1a31dd90ab5fb40cf,0xfd0c1745c1c0c745c6bc5f40a0a1dfe3,0x525ce9845c4845c020dd2d0addff9a2d,0x44b39d74c845c4b39459441d59625ce9,0xdb3920d60d3941d59945cf9945c8bc5f,0xc83cd51d99345c2db0e9959245c6db99,0xe9999921d21d7b4b39391e0c80e0c0e0,0xc1a20d9959cdfc40c580c999959445c6,0xc08afddff99b580c3951dd40ce25c545,0x81a1ad6fd6f55d1a790f03c235c69135,0xb745c1a1a]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ (s13_d_6_3 ++ s13_d_6_4))) ++ ((s13_d_6_5 ++ (s13_d_6_6 ++ s13_d_6_7)) ++ (s13_d_6_8 ++ (s13_d_6_9 ++ s13_d_6_10))))
theorem s13_l_6 : LevelNA s13_T 6 s13_d_6 := (LevelNA_append (LevelNA_append (LevelNA_append s13_l_6_0 s13_l_6_1) (LevelNA_append s13_l_6_2 (LevelNA_append s13_l_6_3 s13_l_6_4))) (LevelNA_append (LevelNA_append s13_l_6_5 (LevelNA_append s13_l_6_6 s13_l_6_7)) (LevelNA_append s13_l_6_8 (LevelNA_append s13_l_6_9 s13_l_6_10))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 2594 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := decSt W_tab 366 [0x11280049a0f60e,0x113e3bd01225d4,0x17f68148cebff4,0x11280049846dbe,0x1387a21eed77e2,0x1c11d131125426,0xc00003367b3,0x112800497e3aca,0xc0000336bfa,0xc02ec4676f4,0xccb944b6b04,0x1cbfbea265594,0x1ccc89cb1140e,0x124b05b480e08e,0x11621179c75534,0x113f0764325104,0xc101b85449c,0x124b05b464583e,0x124b05a8b3eb64,0x1bc238ffd339726,0xccb944b6a29,0xbfedbf09d23,0xccb8e7b5c72,0xccb944b86b0,0x124b05b45e2f4a,0x86ffcddea,0xf252edf056e,0xccb8e7b5c73,0x124b05b45e254a,0xccb8e7b60ba,0x136a790146cd2,0xbfedc135861,0x1126a5842857b7,0x11621179c75547,0x113e3aabd78407,0xc0f8c540ef7,0xbfedbf09df3,0xbfedbf0c95f,0xbfedbf6eb28,0xbfed0467e4e,0xc072b64526c,0x1cbfbea490fee,0x291a26fd4f4de64,0x291dddbca93dbf4,0x291ba04fca40ab4,0x1cc0c9a89c684,0x1cbfbea2654e0,0x1cbfbea2665d5,0x1cbfbea2c879e,0x1cbfbde7c1ac4,0x1cc043999eee2,0x1126a5844b12de,0x11621179ea106e,0xc289db5cc58,0xbfedc114d0a,0xc976c074a,0x113e3aabfa3f2e,0xc0f8c76ca1e,0x1126d3796f218e,0xbfedc13587a,0xbfedc136db6,0xbff01ee1010,0x11265ea3a83f8e,0xc075d0be42e,0x12007f5e8712,0x11265ec6b9750c,0xbfedc2be3c8,0xbff625d8124,0xc0f8682128e,0x11265e7ae7a3ca,0x19bc6f1b761d92,0x11265ea98064dc,0xbfedc177320,0x11265e7acd1156,0x11265ea9806a94,0xbfedc1778d8,0xbfedc176ed6,0x1126a584285d5c,0x11621179c75aec,0x12004dc51d94,0x113e3aabd789ac,0xc0f8c54149c,0xbfedbf0a2f8,0xbfedbf0ae3b,0xbfedbfefd0e,0xbfed04e9034,0xc072b6c6452,0x1126a5843cc84c,0x113e3add8552ac,0x11986a16c7f954,0xc9544098754,0x12e65330c2b014,0x112750d00bd434,0x1126a5842857d0,0x1126a5842868c5,0x1126a5842e8a8e,0x11265e72009321,0x1197dbfe22a942,0x1a220b10478586,0x1126f91352a0e4,0xbff48108c2c,0x11264dfefb5c6c,0x11621179dbc5dc,0x113e64736ca894,0x113e646d947224,0xc0fa98d1f14,0x11a9bf15a6f7b4,0x11621179c75560,0x11621179c76655,0x11621179cd881e,0x1162116e1d1b44,0x116219c93aef62,0x11265e720092be,0x6f166439960966,0x1127b51571c5b4,0x122135c41bb134,0x113e3aa03b87bc,0x11264dd8fdfa94,0x1132401da34052,0x113e3aabd78441,0xbfedbf09d61,0x113eb80296f1d4,0x11c1a39ef18334,0x113e3aabd78420,0x113e3aabd79515,0x113e3aabddb6de,0x113e42fb4b1e22,0x11265e720092ab,0x3bd949ccb8dfe6,0xc0f8c540f31,0x17f691f93231c4,0x113e3aa0540eec,0x12e663e12621e4,0xc0fe3ff3f74,0x113ea746831324,0xc0f8c540f10,0xc0f8c542005,0x113e3aa02d49fe,0xc0f8c5a41ce,0xc0f86820b62,0x113e3aa02d4a0b,0xbfed046632b,0x29dc7be39186,0xe79e2fb88de,0x1256f7f9036b14,0x1292b3503dc7d4,0xcfdb1262c74,0x1126d37952993e,0x1126d36da22c64,0xbfedbf0ae4e,0x12004db6da5a,0xbfedbf0ed36,0xbfedbf09d26,0x12004db71942,0xbfedbf09d46,0xc974b5786,0xbfedbf0ed1d,0xbfedbf70ee6,0xbfed046a20c,0xc072b64762a,0x12004db7190e,0xbfedc672632,0xbfedc0f4d2c,0xbfed05ee052,0xc072b7cb470,0x12004dcf5754,0x11264dc4a1b4f0,0x1132400946faae,0xbfedc0f48fe,0x11265e7add5d44,0xbfed9232db0,0x11265e7add5d2e,0xc07344101ce,0x12005693a4b2,0x11264dc4a1bd82,0xbf67e056222,0x11efa0580506,0x11265e720092e9,0x19bc6f1b6bdcaa,0x11324009470085,0xbf67e055f60,0x113240094700ad,0x1de1e4fd47ea,0x12004db71358,0xc974b577c,0x11265ea3a83437,0x11265ea3a83440,0x1126a5844b12d6,0x11265ea3a84afc,0x11621179ea1066,0x12007f5e7fe6,0x86a391826,0xc976c0742,0x113e3aabfa3f26,0xc0f8c76ca16,0xbfedc13584d,0x11265ea3a8341a,0xbfedc136246,0xbff01ee04a0,0x11265ea3a8341e,0xc075d0bd8be,0x1126a5844b1308,0xbfedc135878,0x1126a5844b33b4,0x1126a5844b211e,0xc4e3e08a722,0x1126a58449078e,0x12475fff4f0e,0x113e3adda80dda,0x11986a16eab482,0xc95442c4282,0x12e65330e56b42,0x112750d02e8f62,0x1126a5844b171e,0x11265ea3a82ee5,0x1197dc2fca4506,0x1a220b41ef214a,0x1126f913755c12,0xbff4833475a,0x11265ea0bc2fc0,0x12007c727740,0x112694c26b459c,0x19bcb61935679e,0x11621179ea107d,0xbfedc13585d,0x11621179ea1eae,0x11621179e8051e,0x4db3559e4c9e,0x113e64738f63c2,0x113e646db72d52,0xc0fa9afda42,0x11a9bf15c9b2e2,0x11621179ea14ae,0x1162119fc4b708,0x116219fae28b26,0x11265ea3a82e82,0x6f16646b3da52a,0x1127b5159480e2,0x122135c43e6c62,0xc07dda08aa2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelNA s13_T 7 s13_d_7_0 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 2806 [0x93d1d71b71948d02d19949207277904d,0xe9494909a96d90a5556d68b5ba5bada0,0x86d56d61b994b3959cb386d86d1be91b,0xcb719158771787227779cb7467995959,0x9db13771915877177227691915877779,0xcdb0d0fd11809d1891126997d158d5a4,0x155ad197d81101758d77906adb0d5a88,0x7d195ba7d53b09d498c5d119d1e16ad,0x70096a940975d00b7d77000909790cb7,0xd5afb1176cd00c7d77e5d003700b0d9b,0x90791370fd11b906f18912693fd1b968,0xe5d001d17ad5a04968dcb00494931047,0x9cd00a9056f7ad0040056f3fd1000,0x96a99cd004db111b7bcd56f1e088acd1,0xacd17bb0d093b0d71b70fd100ccd1008,0x4929d394949ab40dcd110a39d0291ba5,0x9d019ccd59e9f5d595906f31bb7d4939,0x1a5a190b296cd75d0fd890fdecd0e593,0x949825dfb33317d0e1a8dcd0269bcd1a,0xd15d7d6100146706a93b17d1198e7d34,0x4988d197046a9877718dc6d1b6d11178,0x591e49ffd15377117573777191587717,0xd5575e7d055a9619806d387b6d1959ab,0x33fcd6bd8f7d1171a6d7901401ed0b06,0x2758d2693bfcd119822f3494988adfb3,0x7718d0dd149d1119ad154fd12197d111,0x175731e71915877178788d1977126987,0x898d38749d1909d49992e49ffd153771,0x2d1e11ed0b98d557522f5a7d5569219,0xd1eb0dab17d888cad6bd8aad117116f1,0xdd191925dfb319198883ddb0d888881d,0xd25d3198899d0e19dad19330cb8dfb31,0xd330c1b26f3cad38fd38cd304d38ad6d,0x988fad330c88bdd3add389dd330c887d,0x9bb8d0ec982bababd7dcdd5ad9dd69d4,0x991c3490b49ddd72fdad888c9dc9887b,0x9198edd349097baddfb33389dcfd1949,0xd198dfd349097bbddfb3330e87490b4,0xd0bedd09bb4dd80d80d3ddabe7d6e0c8,0xaba6d66f2abb4b0bd6fd6e0c498fdd80,0x94a1c19192bfdd2a0b2bd09cbead2a2a,0xb2d1b0edf0d191909d9df0df0d7fd191,0x1c7786f151715b0d1b774a2f093dbb0d,0x6f1596f77175b722777907467b2f157a,0x6f1e5c9c9558a2f592dbb5505e5d554a,0xf75d6cd191b0b96f16db7dc7d494988b,0x71291577171b1e7fb15331b7291b0bb2,0xe7fb15fa1c29fb33a3a490b492915297,0xd81b1cfb3e2f5190b291529771291513,0xae9d1e6f6919884b1c19193b1c09098f,0xc0930968d32696b093898933887be2f5,0xed27b92696989bd33c8d31b0be6f3fa1,0x3f10bf2f53b1c16911213fd11122114,0x8913f197712691b79b7718d17f15ed11,0xb1c8d297717571b3e71915197fb13197,0xb99193a3a19fb329190919ffd1527f7f,0x5698555692198827f19095ed0e1906f1,0xb9110d3e11ed0b23f55097b20f5858b9,0x24920e6f696bd860f11097b2ed1f911,0x69697247f1ae0c33f1e15fd122117946,0xd1ad6ed2f9d4a33fb4d1a4d157f4ae9d,0x34932249497908b46db1120676047fab,0xa80dedf005ae0c519170f493db111db1,0xd027d79d9a044969d9a79080f7bdb0d5,0x7ed74d80f67ff2f53b59d01d9a9aab78,0x8ed83d43f89d85b7ed30f5a5a7888888,0xb90f42f57dcd1c6fd2ad3dd47dbbd62d,0xbdc927ad219ed5a07496967690ad7fd4,0x4a93ed2a10d10d19bd80d698580f9ed8,0x19158771749899b77a9a974447a969a9,0xa11e1c60e1c46a914ed692769fd1c790,0xc643d01790549959ab5959e9d9ba70ab,0xdd26911a9a9142191a2693e1c20602e1,0x7f74dc926061210893f173f11127d15c,0xc1a7f11a3f15ddd1269110197f114206,0xce1c16be1c0441c91e103f221018dae1,0x11c951e18fe1c1b7f11143f1562f1698,0xc982f1c11f1c1118eda1dd911ba1acd1,0x9d395f1cc9c7fc9e0dbbdb9dd0d29d11,0xf1a7f5edb6fd0d99abb6d5973ff5d591,0xc9d143df91101aed51154140883b1bb7,0x7a5d5fdf1c62693f05cf1c682bb0f1e1,0x1ae1c53f17fd2f46f81d22abc6d00c5d,0x7df918d18d8ff1c18d692b1b3b1bfe1c,0xb3b1b0f1c10ad10fd9d22d2a0fbcd1a0,0x89891010896a997f1fd1c4fb111b71b1,0x91161046967601a3fbfd5a0fd118d3f1,0xa7fe3f3ad3f4918d0cd1e3f1e172f126,0xb719191587fb17771b7fb1b769202c55,0x58771f7f197877871587719187175779,0x7f777f1d1537fb17779b7046fb1b7191,0xb0467b6b099b7191587719187717587f,0x2c19602c19191ab5ce1c1949313f197c,0x493737cfd37191ab519493902c719870,0x5b02c49a02c7e3d19ab1e1c563f4957f,0x531b7172b602c771751b7377d02c108f,0xb7f1949b02c194949391be930e49bed1,0xdd5693b702c507a4a1e5a9619818f387,0xbd113b802c17902a1e14080b18f5575e,0xb2692919f1d0e198919890b8d0f11712,0x73713778212c19bed1970f1c1912d194,0xf1c40d40d3339d356d1e3093093e0f15,0xf550993d6b550a580d4e588f3f349091,0xb0bf0f110931d31d119b12a4e181bf3,0x32dd9a2de0f29e0ff0d8b12cffd29ffd,0xd12adfd91d54a80b7bbed19093f1cdcd,0xf12c19848f873c7f1e4919e94933bd20,0x6d593b4a48f4abb86de986d5f1cd8d8,0x4b3986d39498ab4b18f54923f91d999b,0xbf7d5941d2a58f2ac1d14f3959b0f20d,0x19522c0e191b9b4bd0f14960f20d20d9,0xb9b1cd191949c3fecd1b990b290b2919,0x82d9bd6d0797a0c0f82d07ad5f7a00b0,0x822c1ed694b7b5b28f1537ffdd05d82d,0xb5b212cab50ed35d1a44d1f0c6921ed8,0xa40d7f1af91f0c819a22caedf9db03b7,0x5cdf911b22c40d5fd5f082feedb22c42,0x6bd8d22c6bd0edb07b14f115d5f166f1,0x1b8b5b312c19176ff4d1a55dc22cf91a,0x2c19b12c719ff1c1996d19d5d1948d19,0xc96d19032c19f22c0e19e3de3d193b82,0x1ce40cdbd19abd1996dc6f96de40c4a1,0x888fe40c522c19c12c96d88d19002c3e,0x6d8888732c09696988854f15844f152b,0x290988ced7baaaa2f0c8d32c17d41f1e,0x918e8f3338d8f3242c832b3d4b36b98f,0x1aa6b129242c37d732c750c6b1291112,0x44f37d29f8f750c6b188742c12937d29,0x1b2b31f77f298961d2954f2977f2925d,0xf152c298874f29851f77f29b42c2977f,0xc432cd7d9b51f09652caa26988884f77,0x964fe1dc928952cc9bb6b1c91bb8f852,0x442c090e2949e1d8e52cc988b52ce1d6,0x2c09c52c2974f0e29742c1292965d529,0xf1d495b842c60d3493749298162c2906,0x52c73d6a6a942c70d6a6a60d60d6a37,0x4f0c69280d273d819f6a062c09d52c19,0xc096984fd4d80d80df8ff2d80de8fe7d,0x9f2a113d4f0c09b9d4d562c80d0b162,0x2a13d13d2a642ca6d762c1662c2ab99b,0x62c6d3d562c2a0b262c09f9452cd3d2a,0xcd1d8888a62cd1dd1d6d1d3532c0988,0xf4a3732cfb1894f6998f172c08f62c6e,0xc95dc3d59fd1d29472cc3d423d4c3d94,0xdd1d298872c669ded6931fa62c698672,0x2c297b172c4a3ded091b862cd1d31fca,0x6a939f8182c24d889fd1d8d72c11d8b7,0x32c5fd1c72c60e23d29f3b72c382cc3d,0xbdb1d23b872cfbd7944b1d623d06f0c9,0x2c79f09f6dc3d08582c86f0cfbd482cf,0x3b8b59f3e9e9e62c3b472c0969693b53,0x2c7900f62c882c09b672ce9782ca9609,0xb1da82c4090602bcb69f2696949f6928,0x82c30443623d23d33b32c3b82c493b1d,0xc29441f1f82cb1de82c333b1d8b1d28c,0x1b1ba82c33db3341f309311d41db3c82,0xc7a6f0c792b11d8192c3331e11d3172c,0xb0d3d32c098392c0ebf94bdf82c19292,0xf17d88c92cb0d888888592cb0d0b0d79,0xea81f5aced592c5a1dd881fea9f0ca8,0x81f091b392cb0dced1b26fb0d2981a2c,0x88887a2cb0d79f4a884a2c293a2c11d3,0xc0404892c79d34a2cca2c4790792c69d,0xcb8fea2c3b492c01d3b59d01d5a2cda2,0xa3b1a2c01d080b2c01d04401d0a2cfa2,0xea02bd32c88a9f01d3b2c01d2b2c34d9,0x3dd79ab7a2c33939fdf99feb2a2c6bea,0x9009aa2c040d92c6fd09a2c07a7ac92c,0x29fafabf0ce92c7fd5a7bba2c39042f0,0xd30938d9f6beaea0888b2c0969698b9f,0xb2cea333eadb394fea8b2c32b4242c37,0x37dd]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decSt W_tab 366 [0x12007c7264aa,0x113e3ad1d4efc2,0x112694c250b328,0x11328706f5f8e6,0xc07dda080a2,0x86a391c6e,0x9104e7cb8,0x1598fb3aea,0x11265ea188756e,0x113e3aabf833de,0xc0f8c74bece,0x127555235dbe,0x11265ea0bc132a,0xbfedc11514a,0xbfedbf09d2f,0xbfeff01e3b0,0x11265ea0bc132e,0xc075a1fb7ce,0x120085575c46,0x14b1b69ea04e,0x12007d3ebcee,0x3b5c8e8bf305e,0x29dc87ae7b5e,0x1d47cf790e,0x12007c725aaa,0xc976c0b8a,0x12007c725acf,0xc974b576f,0xcba5c9df0,0x12007c725aae,0x15157a720e,0x113e3aabfa3f3a,0xbfedc13585a,0x113e3aac3ba7a2,0xbfedc54c0c2,0x113eb802b9ad02,0x11c1a39f143e62,0x113e3aabfa436e,0x113e432cf2b9e6,0x11265ea3a82e6f,0x3bd949fe607baa,0xc0f8c76ca2a,0x113e3ad1d500ea,0x12e663e148dd12,0xc0f8cb83292,0x864485a82,0xc0fe421faa2,0x113ea746a5ce52,0x113e3ad1d4e5c2,0xc0f8c76ce5e,0xc0fb829a726,0x113e3ad1d4e5cf,0xbff01edfeef,0x29dcad8b2d4a,0x1256f7f9262642,0x1292b350608302,0xcfdb148e7a2,0x1126d3796f25ce,0x1126d39f49c828,0x11265ea3a82e77,0x112694c2426728,0x11328706e7ace6,0x19bcb6190c892a,0xbfedbf6c1ce,0x11265ea3ae5324,0x11265ea3ae531f,0xbff01f42390,0x11265ea3ae530e,0xc075d11f7ae,0x12007f649a92,0x863e437ab,0x112694c2426fba,0xc3d7ba6145a,0x12369df8b73e,0x11265ea3a82ead,0x19bcb6190c8ee2,0x11328706e7b2bd,0x869bc6da9,0xc3d7ba61198,0x11328706e7b2e5,0x1e28e29dfa22,0xbfedbf14452,0x1127592b29c4e4,0x12fb06dff9ce,0xbff8b4f26f9,0x1127592b29ae02,0xbff8b4f30f2,0xd01e48d52a6,0xbfedbf21678,0xc0f8c54b61e,0x1126d3794d0d8e,0xbfedbf09dec,0xbfedce5e4ea,0xc072c534c2e,0x12004ea5ef12,0x11285806378ab0,0x1b22e3d451b14e,0x13f9e1edbf9a,0x1298b4c2124296,0x113e3b5b2de50a,0xc0f8cd6dfda,0x1276b6a3b406,0x11285806376e1a,0xc003d91a792,0xe00bf9b12be,0x1256f8a861f4ee,0x1126d428aaf47a,0xbfedbf09d8b,0x1127592b29a85f,0x1298b4c203f696,0x1b22e3d428d2da,0xbfedbf6c233,0x1127592b2fcd0c,0x1127592b2fcd07,0xd01e4937196,0x12fb06e6147a,0x184569dba43d2,0x11265ec6b9751b,0x11265ec6b97504,0xbfedc2bdf76,0x1126a584639a02,0x11265ec6b97f02,0xbfedc2bedbe,0x1129f5a4b734b2,0x11265ec74ea71a,0xbfedc85cf22,0xc0f926787b2,0x86fcfe612,0xbfedc2bdf77,0x11265ec6b97502,0xbfedc2be3be,0x11265ec6b97558,0xbfedbf09d60,0xbff24ff4588,0x1200a26fbc8a,0xbfedbf1e46e,0xbff6265a9e3,0x11271ead58db6a,0xbff6265ae2a,0xbff625d8130,0xbff625d811c,0x8644a65ca,0xbff625ec87e,0xbff625d8b1a,0x8644a65cb,0xbff625d811a,0x8644a6a12,0x863e43777,0xd1db83b62,0x11265ea98064e1,0xd0a3fab2119,0x19bc6f2fc8112d,0xc0f8681fffd,0x11265e7acd187c,0x11265ea9806a99,0xd0a3fab26d1,0x1126a584285d61,0x12004dc51d99,0xc0f922c4b11,0x86f94a971,0xbfedbf0b561,0x11265e7208c6d4,0xbfedbff0434,0xbfed04e975a,0x1126a5843cc851,0xc0fc3da1411,0x112750d00bd439,0x1126a584286feb,0x1126a5842e91b4,0x1a220b10478cac,0x11265f9ef95d32,0xbfedcc3211a,0x12213e139d8921,0xcae556303b9,0x113e42fb595be1,0xc0f86904921,0x11265e720ee8a3,0x11265e720099d8,0x11265e8f39a9f4,0x11264dd8fe01ba,0x113e42fb71e311,0xc072b8afc31,0xc0f922c5d9b,0x113e42fb4b2544,0xc0f92327f64,0xc072b643e71,0x29e4d7016ccc,0xc0f86821c95,0xc0f86a8d051,0xd383aa76639,0xc0fd84ed299,0x86f94bbfb,0xc0f86821284,0x86f9addc4,0xc0f86821291,0x85e123a81,0x1d41dccccc,0x11265e72234820,0xbfedc198580,0xbfed06918a6,0x12004dd98fa8,0xbfedbf1c38c,0xcb6b080d7d9,0x11265e720099d9,0x11264dc4abed44,0x19bc6f1b760f46,0xbfedd9bcf8e,0x11265e7ae7959a,0x11277a97a732e4,0xcb6b08711e4,0x11265e7ae79593,0xbfed92d6604,0x1200569ddd06,0x11efa0623d5a,0xbfedbf13498,0x124bc291c8e2e,0xc1012c5052a,0xcbf05ce9e49,0x12391a4d664262,0xcbf05cea842,0xcbf05c67b38,0xcbf0b9eb1a6,0xbfedbf21954,0xc0f8c54a664,0xbfedbf09e13,0xbfedccf68fe,0xbfed11efc24,0xc072c3cd042,0x12004e8f7326,0x113efad5ad665a,0x2a8fde017e90a,0x12391a41ca4078,0x1239229ce81496,0xc10d0b7ee5e,0x113efad5ad5c5a,0xc1012c50972,0x2a9cb163a3e2,0xeff94d8cade,0x13bd5c0461978a,0xdce9718109a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelNA s13_T 7 s13_d_7_1 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 3970 [0x81fdeddb3d9f3c9f38961d8930925d33,0x2c2cea0a2ccb2cd8fd7d88fb2c33391f,0x3b1f1fd642ca6d1b1bdb2ce8fe7d291f,0x39650c359f3393842c3334c2c34a3409,0x2c6a36a36a3f9f3df0c3393385c2c393,0xc2cdf0c39396a3093650cdf0c2e39394,0xa80d4a95d7a4a7a4a2b4a4a9c2c650c8,0x94a7a7a950cdb2c7a7a4af8f80d4a7a4,0x9f0d2929ac2c950c7a7a1b5c2c80d4a0,0xcfa1b29f0d291b29f0d37d291b2937d2,0xcfaf91be9ff0d290929fafaf969f780,0x51fdc2c6929cc2c29bc2cb42c1ac2c78,0xcc9c92e1d2b8d298fc2c8b1b60af46a9,0x4cc2ce1d91f1a2ce1d2c964fe1dc91d2,0x5d2cc9e1d4d2ce1d3d2ceb11d62d2c04,0x900964d11d9d2c30964d61ddade1d888,0xc64d3d2c11dfc2cbd2c11dad2c4a0290,0x3d4961f19fb3fd2c9b70911d11d88cd2,0x2c73d6a33a73d3a30e2c49f1d1973d37,0x6a0973dcd2c73d24f5d2c4b3959e9305,0x2999d09ab046a976b09298973d881e2c,0x929dd2c29f70c6d2c29fb2c29152c29,0x69d4d694dd4a24d24da962981b1e2c29,0xded2c07ad4da1fd4d694a84fd4d80d4a,0x9f1297e2c24d40d4d0b0b2e2c3b09d4,0xa10dd3d1eadd3d88e2c40d3d11da4f04,0x9d3d34f790d3db1fd3d82a452cd3d2a2,0xb30961d29db3298fd29d3d80b3e2c4b0,0x1f29be2c29ae2c11d29290b4a29092cd,0xd4af4a29db30961d1e297dd82af2929c,0xb42c0964d8dd5af2924d290f2c292911,0x4f11d5f2c11d2983f2c11d2b11d2f2c3,0x30961d1e299fd11d88f2c11d7f2c64db,0xdd298cf2c29bf2c29294aaf2c11d29db,0x4d79f34a2cb72c24d098ef2c1ec951f9,0x9dc98303c24d87afc90b4a299b4b4af2,0x5a2c11dbe2c91fc9503c2ec964fc9c9a,0xf11d888a03cc9c98cb2bb4f11d8603c8,0x361f3bdd33311d34a3113c090933888a,0x3513c6a3388213c3a03c7a2c389f3c1f,0xb5b0f2c24f36a36a3052c6a3613c324f,0x92988913c24f8713c6a30938b7af24f2,0x52c2929afde13c29d13c4ac13c309092,0xb713c29c03c298f2c29f70c29fb2c291,0x2ff0d323c29223c29123c29f0d292986,0xcf70c8a2cfb082cf70c29f0d29f0d295,0x4a88423cf70c4b213cf0d2909299b203,0x4a84f80d4afad80d0b4a0b4a0b4a0b4a,0xd4a094a1b9f2c9a2c292c2afa1f4a80d,0x11d29923c11d3092a81b3b4b4b313c80,0xddf2c11daa2c11d2a2a09f0bd11d0b2b,0x1da23c2a2a0b9ba13c2a8af11d303c11,0xa452c2a2a1bd2a11dc23c34f11db23c1,0x3c2a4b092a5af34f282c34f3afb1f0e2,0x60c552c4b49ef2c66823c34f4b3b5b41,0xcc98d23c070cc9ff2cdc2cc90c96c96,0x82c95df6d6652c0e2b09644a98f23c66,0x2b4a890affb0909eb44c9a9bbc9ca2c3,0xc47908433c95d8233cc9133c03d95dc9,0x3cb1d0d2c090afef0c00b552cfc2c133,0xc0433c790f23c4a07af3233c3959e9e2,0x2533cfa269033c69403c7a6009609303,0x3c1d2cc96c90c9633cea2c852cc9cdd,0x34d633ccdd88a33cc98833c070c733c5,0x6703c68f33cc3de33c603caaf52dfa2c,0x2d2ca944c90baaf0b2c043c6952c1ec9,0xafc9a52c5ec98888343cc903d8143c69,0x1f03d943cbb0ec903dfb2bda2c71f9ba,0x53c03df43c71f888b43cc9c903da43c7,0x3ce4db1d44b1d153ce1d733cb1dddd10,0x53cb1de4dc4fe4d693d2ce1de4d07b14,0xc9b1d4d2c243c22d2cef0c1b852ce1d3,0x3c1453ce0d1a03cb43c393b2cb9db1d1,0x97b343ce0d4b3939e0dd52c933ce0d55,0x88653ce0de0d34dc4f99b03c5d2ce0d5,0x52ca33cc9d1953c4ab1d4094d0b1d94d,0x653c94d34df98afa4f94d08b543c94de,0x81df03c6643c7ab33c4ac96c98caf94d,0xd5b2cf52c81d46f81d4aff0c81d681d6,0x53c81d34d353c2013c8d2c81d07a7a81,0x22dd9d8be1de1d2e1d69e1d0bcaf81d7,0x22d34d27b743c22d1afaf922db9fc33c,0x53c9d2cab44e5fd53cbfd8b53c22dbaf,0xde1d063c72f1ad2c09f53c460e53c291,0xc2cd34d69bd2ce1deb68163c2cd044b1,0x363ccd2c3933967de1d463cb1d2cd363,0xd2c4c2c26d9b709ed2c7a4a7a4a79c4f,0x41d3bd12a663c313c5c2cdfd54a563cf,0x3493f1d3393e9e9f42d19f1d2919413c,0x9e2d863c3393f1d763c2fd373453cf1d,0xcc2d301c0e2cf9f26d3f1d3553c613c3,0x598c2c21dc2d19f52fdc2d5301ce9963,0x1c3598a63cc2d4b4a399913c2e2cc2d,0x1d63c39c63cc1d59653ca13c4b3941d3,0x3c3e2cc1d5941d41dc1d462c1763cc1d,0x3d3a73d1973d2ba63cc1dc1d2a320db1,0xd9c2c812d9942d42d12d12df1d1912d7,0x94a80d6603e61bb63c12d12ddb3baf12,0x792b563c80d4a0967979227979222797,0xa005d0caf723c07aff0c794a081d2279,0x2d823c6e2c05d562cfdd05d07905d797,0x2d4d69d4d69d4ddaf05da63c05d2a4a8,0x5d294a1aac2c835d0ed35d401c69235d,0xc291af9953c7e2c400908daf35db63c3,0x2a6e0a23c082f173c0b53c1af955d401,0x3c2a4b0900032f3c2c002a662c2a002a,0xd0173cff0c0ff0c0ff0c273c5b004b66,0xd4aff0cf9c23c8e2c28d762c66f14028,0xdd3df9d3d9e2c00db08373c28dd63c28,0x55df4d76ff4d373cf9273cf4d1ad3d10,0x2b95285697daff4de63cf4d292a1a55d,0xd2322329fb109522573c2ab5523289,0xd9673c8b509585a9773c2233673c2ca8,0x73c36a9b6909529eaf55873c098b58b5,0x73c6a60d873c0919e8d6a70d99e9319a,0xbeaf09f912f773c2a573c01b9b9e8db,0xa912c73c24949322046a92a9712f2ab9,0x3c426798d73cc92796926600794255c9,0x9309d73c553389cb046fb0b49a9726f7,0xab594986d49fb334960b490919083c54,0xcd5f2a01794019183c86d49309e73c19,0x892283c798083c4b0979f9c73c790573,0x83c21919f0d09221a3b269f0d7b693b2,0x909268928969094b23b28d0c4324612,0xc68383c793b773c383c22333230d2223,0x59e0de0dfaf59583c39395959e73c701,0xe59e0da99959994b3939594b39395999,0x3c64d09b0900920e7968d0c309279990,0x60d349883c399499b6925798d0c27978,0x6a09783c4b39599959e93e8d33ae8d3a,0xa12f010d12f179794079e8d983c9960d,0x2f02d79983c4b0979790383c02dc73c2,0x46fb093a97783c3db99596909571d51,0x83c79a83c0958a83c53309483c553895,0xba73c333883c3393e933993b2b83c591,0x83c39595930bfaf339598c83c2fd3339,0x9e8dd4f5959c1d0359cbb73c5941d59c,0x999912d4b39951d999942d19d83ce8d1,0xd1b01a283c1a55df91a1a12ff912fd4f,0x9093c1b772977f83c1b0d71a1ad4ff4,0x97baa269493cb2d393c1aa29778193c,0xb2daa8888893caa0bf89e4fb2d593c5a,0x3cb2d093c7e93c3393c4d93cd1d6a9a9,0xf6db2dea88880a3ceaf93c895aea2449,0x2d193c1b76a3cb2deaea593c45a3cc3d,0xeab2d8a3cea7a3c046a9b2d2b489e4fb,0xc3d93cf6d0bf01df6d05b2dea8889a3c,0xdf6d7a3c95d95d7b5a3ca9f6df93cda3,0x1de5df83c01d8a2f82b3cf6d883bfc4,0xcc4d0be93c885b3c01d4b293c01d4b3c,0x8885bf01dc4d4bfc4d0b6a3c7b3c88b3,0x9dbb0dba51a3c13b0d71b72c3cc4d888,0x46c3c8a883c3c45bf8a3bf299a3cb0d0,0x6a3959e9a93c3c7d7c3c3443976bf333,0x98c3c393c3c4db3c390b3c19aa3c396a,0xc3c0ac3c096a9439090eb3c39349c3c3,0x4c3c4fb3c39cb3a3c3939b93c7a1c89b,0xf7a7ac93c4a057a7aa96dc3c39cc3c39,0x2db2dec3c7a2b1b5c3c4692bf00e7a1b,0xb3c5afaf9fa269f9fa296cdb2fb2d89b,0x794446a923a98fa82b1b6c3c42c3cfa3,0xa3ba55b71b752796494932666892a94b,0x45d6560d98a55fc3c48b5da09ba5c95b,0x39dbcb345d5945d490d3c5945d59ab59,0x41d3c799395959fc3c41b99e96a5945d,0x704623d3c727962d3c776652066c9220,0x217226d3c72125d3c7724d3c2217225b,0x942557226b122888d3c75e27d3c26b12,0x7d3c24d3c5b72796bd3c552666227907,0x1757c92ea288dd3c222ea2790cd3c462,0xc478b1ba5dac95d9dd3c8b1ba57c95b7,0x6f24e3c04655b73e3cd98b12e3c580e3,0x393b0e3ce999fd3c3939590b9d3ce0d9,0x39592d3c999e3c3939598e3ce0d86e3c,0x1e3ce0d40e395999db39db993b5d3c39,0x2797981d566a93e6be3c993939ae3c59,0x6f8e279793b1b2e3c546797922797922,0x23b1b3e3c22d41e2fa4b22fa4b2222da,0x7090779ce3cab4017293d3c2948fa4b2,0x4fe3c094d3c093cee3cab00de3c77403,0x558fe3cbb5c95c9505ce3c555293c545,0xc2977292bde3c3a5d3c3a3992d81f3c5,0xc778b55f3c1777074f3cfb153f3c16d3,0x3c8389f3d8f3c1c0d7f3c272029156f3,0x7f3c3b0b3f3c097d3c2ca698393c839f,0xd4e5850bf05ca8888bfca7bfcabf3c83,0xa592dc0d5204c5529c0dbb5bf3c9bfc0,0xdf4fc0d54f3c5aaf9aa5893caa5aa5a,0x4cc0d88504c5aa5f9abf92df97bf92dc,0x129778d3c577993c71b70707792df980,0xf9bbf197901c15904c70929504c158bf,0x6db04c1970d5bff3c70d9d3ca93c1919,0x596f3c1916d16dad3c9970d60d3a80e1,0x216d70d1b904c70d0916d704c70d204c,0x9c0d004cf2d05855c93c501b05558569,0x79794d93cc0d7f3c22a01cf2dc04c550,0x8cbfc3d6bc0d0446bc0d793c0d795c3d,0xb391b1cbfba7ba0c0d8f3c246c0d7979,0xe3c090f04cea9f3cf9c0d24b239e04c4,0x8114cea014cebea0096a9b2d3489b2de,0x1c6bea790bb49af3ccd3c49b2dea888,0x790bf3cf93c014cb01c00805f2b403b,0x92dfe3cc95ea0be93cea0bf04c2b4c0d,0x214c792d888914ceaf992dc0d0dbf7bf,0x14cef3ced3c2a3c48b41b05fdd3c1a3c,0xf514c5692b714cff3cfd3c314c49349a,0x2d0352d95d352d7940da3c95d0004c1b,0xc01c33352dc01c793294439bf30952d5,0xf5429c80c53cbf2e53bf2b095505d14c,0x4c45d393e04c45d0b3c079048f14c5fb,0x416defd45d204c3e0d45d3939db39312,0xa79002b3c29400094a08224c45dfbf39,0x92d92dc0d01bf14c7a4790790c0d7907,0xcc0de1f29c0de1ffa69f93b3c2992df9,0xc9bb5424c554b3cc0dc0d1b0cf6b4d14,0xd9b3c924c52d4881cf555d01c524c505,0x4c0a24cf9dbff4f524cc9552d85b3c52,0xd0a24cc0d05c3d7b3c8888c24c52db2,0x50e92d492d44bfc0d008134cc3d0c0dc,0xef0cdb092db24cc0ddbfabf92d0f3cc9,0x8a55c9c95c95c90c9592dc0dc0d8334c,0x45c80c334cc80c914c3bc24c8a8a55bf,0xa34cc95394439934cc80c888534c8a5,0x2be24c604ce0db6f3986bf399bf9b34c,0x88f34ce0de34c0e3985b534c39efdebf,0x9efd434ce0d704c1f3ce0d1cf0e39efd,0xc90544c7a0444cefd8abd1fe0d393943,0x7a0c0d0f24cc0d02cf7a0c3cdb0644c0,0xa7ac0d0844c081d07a744c7ac0d9b4cf,0xdc14cc0d804c2f3c81dd2f0e7a1c3c7,0x92df9f9944cc0d5b2b834c81d7a7a40c,0x22d10f2c3cfaf992df992df992d92df9,0xd5b2b934c22dfaf94f9c0d3cfc0d824c,0x596a3390d534c30e3c3c3c3337944cc0,0xcd1f90dfbf40d90d1e3cfc3c80b6a593,0xd050555da555b44c90da44c1b6a09e01,0xc44c33da44c5009f01c33d6b55c3c580,0xda2d6c3c32d1a291af0d29901c29901c,0xb44c32df909934c32d0cf32d3e3cd932,0x4339494989cb0096a9449194909032d8,0x40333900304bbf093979031939d44c8b,0x1d0d44c5e9b34c194e3c7c3c0194e44c,0x34c51d6e3c9c3c19e44c19f921d8c3c2,0x4c49349394919496a1be91949319393d,0x24c054c493959e34c7e3c333ab1939f4,0x9354c3254c339033b04c30e39154c331,0xe945d7b59144c199e3c154c19454c193,0x11cc04c59c2d9921d1bf44c21d45d45d,0x4c1951d0e16d19554c21da44c21d06a0,0x96a444c51d324c812dbe3c9951d42d35,0xe1f692c0da01ca01c6951d8bb44c51df,0x44c44ddb044d1a35dec3c44de1fc0d69,0x9191654c19111318911126911744d7bc,0x41385cf33854c269754c3300d9b33290,0x14111cb91115f1b9691211754cc91b91,0xfb129118c54c092918b51854c291fb11,0x4c0919f8d6a60d15f39319e54c36afb3,0x69f5f5cf80d654c7a692b9f8d6a81bc5,0xf912a16cf2a17114f5f80db90bd54c09,0x4c4949311046a911b7411c1b9064c109,0x64c00264c1110069161e041114119116,0x1464c493fb1113389cb046fb0b491b73,0x9264c19ab59ab5949fb334900b490919,0x64c00654c80d4a4a50a96198564c4930,0xf9100114100400764c08464c3b090691,0xb269f0d292919198919864c0664c1109,0xd010754c8764c1919f0d09364c1a0fd3,0xb330d30d09093008984d89ca09964c30,0x64c016cfa64c06b5cf88a64c333964cd,0x4c1060010414964cd64c10110421201b,0x393959f64c3959264c59014111c010e6,0xc074c594b39e0d459e64c59db3915f4b,0xc22d4277d1a364c1a1af97b1a691a111,0x29a9d64cdb31329098929891a1afa074,0xb1292988174c296b0909ab08929896a9,0xf8d33af8d3a70d349474c3174c49fb3d,0xf8d88574c6acb59593a711c59e9e64c3]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := decSt W_tab 366 [0xdce970fe390,0xdce9ce819fe,0xbfedbf09dd7,0xbfedbf09d8c,0x12391a4d663cbf,0x12391a41bbf478,0x1239229cd9c896,0x1a28502c6c4f41a,0xbfedbf6c234,0x12391a4d6c6167,0xcbf05cc9a28,0xcbf0ba4d096,0x124bc2922a8da,0x124bc1d72448e,0x124c4789015d2,0x11265ea98064ef,0xbfedc177333,0x11265e7acd2c80,0x11265ea98064f8,0x19bcbe7438a944,0x1200854b1cfc,0xc07aedecd24,0x113e3ad7ad1c34,0x11265ea9868c56,0x11269d1d603e24,0x11328f620583e2,0x1126a5844f295a,0x11265ea9808168,0xbfedc178fac,0x11621179ee26ea,0x12008536b652,0xbff086bc18a,0x11265ea9dc5b7a,0xc076340001a,0x113e3aabfe55aa,0xc0f8c7ae09a,0xbfedc176ecf,0x11265ea98064d2,0xbfedc177316,0xbfedbf09d5d,0xbff07c63558,0x11265ea98064d6,0xc0762e40976,0x1bb8382e4906b4,0x1127c19e24ab5e,0x132e091c15e152,0xbfedbf1e74a,0xbffd45dcf6b,0x1127c19e1e83da,0xbffd45dd3b2,0x11265f38b19a8c,0xbffe0061384,0xd0a3fab2130,0x19bc6f2fc81144,0xc0f86820014,0x11265e7acd395e,0x23c3c520d6abc94,0x12a49eb73bd7ee,0x12a49eab8b6b14,0xbfedbf1e8b8,0xd0a39db1363,0x12a49eb735b06a,0xd0a39db17aa,0xbfedbf09d92,0xbfedbf0a2f6,0x1a220b1055c334,0x12475ff30fc4,0xc954409874c,0x12f2abc21bac,0x1126a5842857a3,0x1126a584285d55,0x1126a5842e7f1e,0x1197dbfe229dd2,0xbfedd3597fa,0xbff48108c24,0x116219c963bf88,0x11265eb536f936,0x11264dfefb50fc,0x11621179c7556a,0xbfedbf09d4a,0x11621179c75afb,0xbfedbf0a2db,0x6f166439a44714,0x4db355920d54,0x113e64736ca88c,0x113e646d94721c,0xc0fa98d1f0c,0x6f99c4dd3c6e6c,0x9560f15d3f2c,0x11621179c75533,0x11621179c75ae5,0x11621179cd7cae,0x1162116e1d0fd4,0x116219c93ae3f2,0x11265e7200874e,0x19bcb1eb8beb14,0x12004dc51da7,0x1201403d8456,0x1ba64cc7511e14,0x1805c467e3fcf14,0x3bd949ccc71d94,0x29dc7bf1cf34,0x19bc6f2fc81127,0x12004dc517db,0x12004dc51d8d,0x12004db6cec2,0x12006aefdede,0x11efb4b436a4,0x19bc6f2fc81122,0x1de1f9597c62,0xbfedbf09d59,0xbfedbf0a2d8,0x11265e72275784,0xad457aa7caac,0x113e3aabd783f3,0x113e3aabd789a5,0x113e3aabddab6e,0x113e42fb4b12b2,0xc0f8c540f29,0xc0f8c5414a8,0x113e3aa0540ee4,0x2a4922395a9c,0xc0f8c540ee3,0xc0f8c541495,0x113e3aa02d3e8e,0xc0f8c5a365e,0xc0f8681fff2,0xbfed04657bb,0x11265e7acd0fe8,0xbfedbf09d5c,0xbfedcbf0a92,0x11265e72009130,0xbfedbf6ce90,0xbfed04661b6,0xc072b6435d4,0xbfedc67262a,0xc996bc863b2,0x11265e7208b5ac,0xbfedbfef30c,0xbfed04e8632,0xc072b6c5a50,0x11265e720084a2,0xbfedbf09d5a,0xbfedbf109b0,0x11265e7208b17e,0xbfedbf0a2de,0x122d2808c0f6ec,0x11264dc4915ad0,0x1132400936a08e,0x11265e7acd035a,0xbfedbf6c202,0x11265f58dced76,0xbfedc921706,0x11265e7acd0326,0xbfedbfeeede,0xbfedc6319a2,0x11277a97a7204e,0x11265e7acd0324,0x122d2808c71e6e,0xbfed912d390,0x11265e7acd030e,0xc073430a7ae,0x11264dc4916362,0xbf67df50802,0xbfedbf0a2f3,0x11265e72008751,0xc072b6c5beb,0x1132400936a665,0xbf67df50540,0xe4bedd77a32,0x11265ea9806aa7,0xbfedc1778eb,0xbfedc176ee9,0x1126a584285d6f,0x11621179c75aff,0x113e3aabd789bf,0xc0f8c5414af,0xbfedbf0a3ab,0xbfedbf0c965,0xbfedbff1838,0xbfed04eab5e,0xc072b6c7f7c,0x11265ea9806ab0,0x1126a5844f295e,0x11265ea980816c,0xbfedc178fb0,0x11621179ee26ee,0x12008536b656,0xc9772375a,0xbff086bc18e,0x11265ea9dc5b7e,0xc076340001e,0x86a1863e6,0xeeab10e3892,0x120085575c4a,0x113e3aabfe55ae,0xc0f8c7ae09e,0xbfedc176ed5,0x11265ea9806a8a,0xbfedc1778ce,0xbfedbf0a315,0xbff07c63b10,0x11265ea9806a8e,0xc0762e40f2e,0xbfedbf1e74e,0x1127c19e1ea074,0x136379d4d55e,0xbffd45dcf71,0x1127c19e1e8992,0xbffd45dd96a,0xd6a57822e36,0xbfedc7b96d2,0x864a24a36,0xd0a3fab26e8,0x1126a584285d78,0x12004dc51db0,0xc0f922c4b28,0x86f94a988,0xbfedbf0d643,0x11265e7208e7b6,0xbfedbff2516,0xbfed04eb83c,0xbfedbf1e8bc,0x1904092ec01ee,0xc10475eef1a,0xd0a39db1369,0x12a49eb735b622,0xd0a39db1d62,0xd0a39d2f058,0xd0a3fab26c6,0xbfedbf0a3a9,0xbfedbf0a34a,0x1126a584287434,0x12475fdea91e,0xcc9015d16,0x8cd203372,0xd40d1aac2,0x1126a584285d5b,0xbff0da69491,0x1126a584285d52]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelNA s13_T 7 s13_d_7_2 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 3768 [0xa64cfb164c4af5f4a69f5f1b00a960,0xc111410d1104000f5f874c0574c3b090,0x9149fb189411c10674c109000b64c374,0x2918774c1fb1811c1c64c111fb10896a,0x1a74c1974c33fb1113891046fb0931b7,0x12d0b29a74c59664c0159564c0974cfb,0x4c88b74c333fbe54c333474c3393e933,0xd0359574c25f59c2d59b74c7b5959347,0x5959064c59c74c4b0e3959e74c5959c2,0x9d74cf8d19f8df74c5959c1d4359674c,0x9f5f12d8e74c12ddb39942d074c812d1,0xa1ae74c35dab01a764c1a35d6921a1a6,0x4d2980e1a864c1afafaf91a1af9411c1,0x291529771291571777315871a1af74cf,0x8929fa1c29284c64d45184c17084c749,0x9293f3c299af0e291b184c29384cb3d3,0x291142918784c29684c29299cf291b22,0x4c129a84c1984c111384c29129111291,0x84c60d6a3a77c9b84c19cf4f3cc92128,0x884c2a111c84c80d1b784c80d85526a9,0x94c18e84cd1dc3d6a9a9d84c692a13d,0x1c18294c2e1092c01194c11311173403,0x961d891e38594cb0d0440494c5ae2f91,0x9294a697b691b1c588bcf33388794c38,0x7b6924d29ab08e94c29d94c294b194c2,0xf11d29e94c2a4c111291a4c2987d0a4c,0xc294a4c29894c10e2937d2912b1c1dc,0x9297a4c2985a4c2929ae2c0e29f94c69,0xd2e1d23b1c1ba4cc96aa4c46a988a4c6,0xfe1dacfda4c594c1e1de1dca4cce3c34,0x8881b4ce1d69c9c9be2c688ea4c044dc,0x929da529db31b11cdb37291b729e1d88,0x988b4c297b4c292b4c29090929298b12,0x73d3a373d17f1d197339e9319fb37292,0x6ac1f4b39395a4c59e9e90a4c373d33a,0xa972909298973d881b7b4c293b4c196a,0x96b294c29294b1c29892909002946629,0xf587da96fb4c62981bab4c29294b4c2,0xa7a7a4cd4d6b394cd4dd4d4a69d4d692,0xd401d4d1b0b1b8b4c7b6980d80d2af07,0x3d12ed12c4c401c4c015b4c2a0401187,0xa2a3af79001a4cd3d35fd3dd3d2a10dd,0xd60d2289b3d29d3d0b0b1b9b4c29f92,0x649493266a92046a923a972a1116a3a6,0x53c4c629098b55badb3297691b769279,0xd33a593a5960d494c4c59491965290a5,0x72977e8d0e593c4c6196a4b39e8d59e8,0x2232c779462084c76c4c193c15c4c1b7,0x59c4c774517772128c4c7727c4c22172,0x84c56c4cac4c184c64d0b5c4c193c291,0x92d8ecf5558ac4cbb5c0d5432c5c0d52,0x556a3a6f3c9c4cdb3895f3c291b88c4c,0x71cb00494931008b49046a9131b780d8,0xb0129110aec4c029fb18b51db329711b,0x97b59f8d33a593a59de3c49fc4c5949c,0x532c046a9a97f8d0e59ec4c0196af8d5,0xc8922172096909898962212fcf772522,0x1d4c98fe6fd1d2122d4c7721d4c56d84,0x80df22800d7f3c222698f1f2ded3d4c2,0x3d4c221122932c179460e84c19d4c228,0x92269a32ce9d096096f84c212ad4c112,0x297629ed4c2288bd4c289b3db98f3c20,0xc59fcfcd4c17d4c297d1d209bd4c10df,0x98918913b9d4c2a17910b1bad4c6a2d4,0x1e4c10e4c1116b0904416a93ab031110,0xe4c2216b1122b32c1044162094c49291,0x390e4c49490b2e4c112123e4c111e232,0x2d80d57a394c1e4c50b693e4c70d6a19,0x4c776e4c151715d32c046a9475e4cb9f,0x7109269aa09898907888e4c006cd157e,0x6cd15de4c77ce4c15be4c1079494c9b7,0xdf6f855f2981fee4c3be4ca8f7bdb0d,0x5790888884f4c2881f4c00d8e4c8bca0,0x2f4cc91b9aa0104af4c691f4c8b92f0c,0xb9e4c5b8ff2f02df085e4c5594c78d7b,0xf4c53d3f4c9aee4c3df9a9ab9df4cb91,0x94cff4c5ab9ae4c009a888888005c9af,0x5c09fed1bcab907fc8f30f090090796,0xb4f4c297029888887b3b8af4c894e4c8,0x6ade4c597e4c5bcb5f4c297b0d7095bc,0x5c8f4c2a101c05c7f4c80d5055b405c,0xdf3269db30944fdb3ab9f4c6b1b7ab0d,0x9885f336df375f55ff1f38cf25d344f5,0x9f88df33387df3ca2690f4c45f389290,0x3dc9a15c5a3915caf3cd9f22815cb3dc,0x4cacf9cfc991fc921f4c232adfbf3c2b,0x15c754c7bfcafe3cd8f8bd7dfc975fac,0x9db3098988888bdf282bee4c1ba15c2c,0x2cc8d515c296df425c29425c298950d2,0xc50d89bdf4f4c0df854c8bf673c40f44,0x2909309925c324b33309309893888525,0x909330938a25c3350d89a5f5f4c7d4c3,0x25c6f4c8d4c3ef3c35a0c333684c8930,0xa0c3336a36a32892e38c25c33525c890,0xdb3d26928e25c33625c89125c3ff3c36,0x4ce8f9bd8df4a85fccf784c80da1f80,0xca2ab3d3380b0b0b1b725c897f4c5cf0,0x5f884c2ab1f2a8335ccaebb5f8f4c6cf,0x25c899d4c773c50f642c3ed9df2a02f3,0x7225212552ca94442a9535c780b0b1b8,0x8922690922209735c7898962212635c7,0x2d09a4c297212835c7722adf50628a4c,0x52c4ed09609062ba4c36929bfe6d1b75,0x92c35c288935c2236af2092b9ebd2697,0x975ba1c92095269935c2975d916ab06a,0x6a835c204c9960d59635c3959e9a35c2,0xa9445d35c1c35c2a1b9101790850b35c,0x5c16262221c5f1122e35c2df2215852c,0x2c15c145cdf4c6205ca4c692216b1504,0x4fc91e35c52dda4c345c1221245c1122,0x626620bc4c1b4c445c3df95f53d145cf,0x45c95f105c2e2b9abfebd0f3cb52c03f,0x1c916a45c00541945c69122888545c24,0x12545c1bdf205cd911d911504c15c52c,0x9c912c9d45c1511c9691a1dc45c1b45c,0xe45c12ddf1a5f65fba118b152b4c169c,0x2c5ed393b4cb6d21c91055c1a1df45c1,0x3939ecfd0d8888155c125c405c604cd5,0x99d0d99245c15f704c70d1f3c59c5f4b,0x11855c514050d0d86b1bb45c2745cd0d,0x2845cb5ff91b91e52c1015b4c143d691,0xa7adc4c6b4cc6d2691e2643d1b655c11,0x325c605c22b9804cf2d2f3cf52c17f07,0x76b09046fb0b498933b20b6b1bc45c22,0xa9425c2e7298a55c49349945c4949298,0xfc55c492929772954d157c55c7137046,0x9e91940d40d8d55c49ab4c625c062c27,0x45c0e40dc54c904c873c83f312d4b395,0xa507a5a55c81e5a9640d8f55c40d3a7b,0x93d0bf55c5697725c6b55d54c5162c54,0x5c31d11eaf1262c12a17901b55c2e140,0x265c54d77124b39b1e731d8065c11782,0x45c15925c71919b1e754d157365c7189,0x37709a5d715565c789465ca5d71b269d,0x996a196a33665c196a37b4c33365cfb3,0x9e45cec4c90d3c4ca0d196a6a3565c6a,0xd5580d580d81e569240d8765c40d3a0,0x93d0b765c56909a25c0a58b4c56980d8,0xc1109b25c9b19b4c112a2a112a12a4e1,0xd7713777046a92973fb31973d31d8865,0xb09046a9749294949098b4989f1d15f1,0x34934936a49298a65c49493055c49496,0x15f1d7fb1377899b77172691b7899b77,0xbb4c06d6980d5a65c531b7bbf0739f1d,0x62c60fcb4cf7d82a1b65c1e25c19f23f,0x5c79b155c3f1d3194b3959e9c65ccdf4,0xa49319075c3493193a1bc65cf1d85b66,0x98175c49349255c491949391be919493,0xb3f1d375c70d9960d3a3a3f1d333f1d1,0x319f1d8475cd55c7eb355c3f65c493af,0x8675c19e55c09455cfb3191970d1960d,0x5c6a70da75cab19975c60d49875ce919,0x5919d75cb04c49c75c39555c075c3ab7,0x25fc04c5921d91d0b1b2bd65c0e60d7b,0x6af75c395991de75c6bf55c693a9991d,0x85c70d085c3959655c064c70d4b3960d,0x20d20db73c87f5941d20d0b1b2be65c1,0x2d07a13d80d57a0220de75c6b065c13a,0x37f0c4cd6d13d8079f2db97a0955cb9f,0x4782de75c6b165c169035c82d82d562c,0x855c15135c1749b771b7269285c78989,0x85c1414131b41b7ab04cd15f75c709b9,0x4cdb9085c171235c111b914f911b913,0x85c114013d113d0335c585c802a1485c,0x5cd185c116913d435cf91762c12c4c15,0x1b9785c18911269685c1b95df5b11177,0x85c5291529771291517744f158cf0fd1,0xf1988d85c1919c85c25d1988985cfb38,0x11395c27b92698195c55f885c095c1f1,0x1595c11495c175f195c5c85c121685c1,0x19771319713f197712692977718d695c,0xb2919ffd15795c7716df175732e71915,0x556921988795c197cb785c1b99fb3290,0xf85c1b91e11ed0b895c55785fe85c8b9,0x95c54f15c95c1b95c76bd8995c11702f,0x11741f1e6d8881a5c31f0a5c2696988d,0x9a5c885c911c187a5c2e16a5c115a5c1,0x95c9af38cfdb38ba5cced29aaaa2f0c8,0xf88888888fa5ccaea5c2b3d691b4b3bf,0x9bb5c9af888b5c9af29c95c299af298c,0xc29881c5c298fb5c9afeb5c298cb5c22,0x9bbbb5c296b5a5c985c5885c5c9af4c5,0x9dc5c2987dcc5c7b69bc5c0e2989c5c2,0xea5c1a85c18fc5c299c5cec5ccb5c112,0x29292d5c0e29ac5c690c291d5cdb5c29,0xa5c690c6b129111291295d5c2983d5c,0x6b1886d5c12937d291aa6b129fa5c37d,0x697b0bb9eb5c290b5c137d299d5c690c,0x2961db85c0e9bb9b9ad5c296b09091b2,0xbd5c291bfc5c2929bc5c77f296a5c61d,0xf21e5caa269fb5c888dd5c2929cd5c29,0x1d1b5c4e5cba5c13e5cfbc85c12e5c51,0xd6964fe1dbd5c2885e5cb96b1eb0c5ce,0x292b5c1b11c1e29729e1d888888e5ce1,0x9e5c2974f0e296d5c1292965d5291c5c,0xd5c60d4b5c0b29729298fe5c29ee5c29,0x5c9960d60dcc5c73d73d17f1d19761f7,0xee5c29ae5c19052c73d0b0b8d5c70d3d,0x929094f5cb9291227b6970e2973d881b,0xf5c2929be5c4c5c29cb7a5cd85c29898,0xcd4dcb8a5ce85c587d6927f5c22982b1,0xfe5c7b6984fd4ddd5cb99d5cf2deb5c5,0x5c09fb9113d6c5c187d1b91d4d1b1b1b,0xb7c5cd3d7b5cf85c1bf5c189f5cb91ce,0x1b1b0f5c29f9452cd3ded5cb913d13d4,0x2cf5c2ab552232892b952855697d3d0b,0x8df5c2ca800d222322369b3d29291252,0x98b58b55d9df5c8b58b585769006c228,0xe8d192bff5c999b692529206c55106c6,0x9960d106c6919e8d9970de8d9960d60d,0x912f12f006cb9cf5cb911b9b9e8d406c,0x6cb2d506c1aa297712fb9b90b206c69f,0x6caa806c89e4fb2d706c5a6b1aa26960,0xe2e06c26b1221722b95c7b2daa888890,0x15316c778b5216c17226b12288f06c75,0x506c83e4f616c83516c1c0d416c27229,0xa416c716cca216cc95c54fe06c2ca698,0xe585806cca888a16cca916cca816ccac,0x2dc0d5f16c5529c0dbb5816ce16cc0d2,0x9916c92dc0d026cc0d5d95c5906caa59,0x92df9526cc0d88226c5aa5f9126c92df,0x729226c15a16c1f06c577a06c764d2e7,0xc70d3bb06c19f9726c197901c15626c7,0xd0b116c9970d60d16d826c1970d5bc16,0x16d70d1b626c70d716d426c70df16c70,0x926c557c0dd16cf2db95d06c55585692,0x91a26c191e131891112691117a01cf2d,0xb5c290b5c300d00db26c3ca216c29291,0x211c26cb91b911188888d26c269c26ce,0xd26c2912911171111cb911336c1b9691,0x26cad5c0b2929129118436c129118b51,0x19f8df8d9960d336c70d316cf8d195bf,0x5f036cb9a26cb95692b9f8d881b436c1,0x6cb91b971117f5fb9b90b536c169f5ff,0xb7126912911411c1b9836c11f91b9113,0x95c17269697291b9936c1e1236c116b1,0x1f31fd36c1c36c2212b36c772a36c52e,0x36c2e36cca2800dc36c4b32a36cf95cf,0xc26900d416c1e269346cf1f246c2288f,0xc1946c00d22269888546c3e26900d446,0x6b12288a46c15e2e36c26b12211221a5,0x8922b3d0bb9516c09222692a5c095c22,0x56cb922269888d46c1e26920bb9d36c2,0x65dd1d256c729d46c1546c297d1d2291,0xe46ca4dd9d9a46c1d9d9646ca4df36c5,0xb146c9b69692a4d456cd965d356c6929,0x2b8]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := decSt W_tab 366 [0xbff0da69e8a,0xc4e3d8c01f6,0xbfedd3597fe,0x864380066,0xc28a385de44,0x12004dc5346c,0xbfedbf0b9ab,0xbfedc1fa5de,0xbfed06f3904,0x11621179c75b22,0xbfedbf0a302,0x4db3557da6ae,0x3659107c8e,0xc0fa99547d2,0xc0fa991314a,0x86fad2692,0x4e0f39f5ac62,0x687bc36702,0x11621179c75aeb,0xc289db5b409,0x11621179c75ae2,0xc289db5be02,0xc289dad90f8,0xc28a385c766,0xbfedbf0a2e2,0x12007c7264ae,0x1356f128172e,0x12004dc5b686,0x10cd79fd202ae,0x29dc878dd56e,0x1d47aed31e,0x12004dc51d93,0xc974b6155,0x12004dc51d9e,0xc974b5d16,0x12004dc51d8a,0xc975fcdaa,0xc8baf60d0,0x12004dc51d8e,0x14e6cd34ee,0xbfedbf0a311,0xbfedbf0b836,0x7931ff0f42,0x113e3aabd789ab,0xc0f8c5c37a9,0x113e3aabd789a2,0xc0f8c5c41a2,0xc0f922c4b06,0xc0f8c5414e1,0xc0f8c542a06,0x1d93ad9f0a,0xc0f8c54149b,0x86f98b5f1,0xc0f8c541492,0x86f98bfea,0x86f94a966,0x863e43c8f,0xbfedbf0a314,0xbfedcbf0a96,0xd8febb85562,0x12004dbf05df,0x11265e7208be40,0xbfedbfefba0,0xbfed04e8ec6,0xc072b6c62e4,0xbfedbf0ad16,0xbfedcbf0a9d,0xc0184dd8bd1,0xbfedbf0ad93,0xd8febb85569,0xc974b6723,0xbfedbf0acc4,0x863ec7394,0x863e4468a,0xbfedbf0acc8,0x869bc7cf8,0x11265e7208b1b2,0xbfedbf0a312,0xbfedbf109b4,0x11265e7208b17c,0xcb6aab0ca22,0xbfed04e81e8,0x11265e7208b166,0xc072b6c5606,0xbfedbfeef12,0xbfedc921cbe,0xbffa2b00ab2,0xbfedbfeeedc,0xcb6aab0d422,0x863f28888,0xbfedbfeeec6,0x869cabef6,0xbfed04e8a7a,0x85e1a5aaa,0xbfedbf0a341,0xbfedbf0a2e5,0xc072b6c5c39,0xc072b6c5bdd,0x85e1a57e8,0xc954409877e,0x1126a58428582a,0x1126a58428a4d1,0x1126a5842ec69a,0x11265e720ed086,0xc0f8c540f0e,0xbfedbf09d9a,0xbfedbf0ea41,0x11265e7200ceaa,0xbfedbf70c0a,0xc072b64734e,0x12004db71632,0x1126a5843ce4d8,0x112750d00bf0c0,0x1126a584287435,0x1126a584575ab6,0x1a220b107055ae,0xc954409914a,0x1126a58428619f,0x1126a5842857ae,0x1126a5843cc842,0x1197dbfe30e6f6,0x1126a5843cc85f,0x1126a584d208a6,0x1126a5843d66f2,0x1126a5843cc845,0xbff0da6a2d7,0x1126a5843cc856,0xbff0da698e6,0xc4e3da06ce6,0xbff0d9e86ea,0x113e3add8552a5,0xc0f8c7ef727,0x113e3add8552a2,0xc0f8c7efb6e,0x11986a16c7f94d,0xc4ea0efc273,0x11986a16c7f94a,0xc4ea0efc6ba,0xc954409874d,0x8cd203373,0xc954409874a,0x8cd2037ba,0xa2ff644192,0xbfedbf09d86,0x12e65330c2b00d,0xd382eff2213,0x12e65330c2b00a,0xd382eff265a,0x112750d00bd42d,0xbff8576f083,0x112750d00bd42a,0xbff8576f4ca,0xcf9896f78ce,0x1256f82ab96286,0x1126d3ab025dcb,0x1126d3ab026212,0x1126a5849ee0b6,0x1126a5842e808c,0x11265e7200891f,0x1197dbfe229f40,0x1a220b10477b84,0x1126a5849ee0bb,0xc01f9c1cc8b,0xbff0da694a7,0x1126a584285ec0,0xbff0da69ff8,0xbfedbf0a4b3,0xc4e3d8c0364,0x12475fdea648,0x1126a5842857b6,0x1126a5842857af,0x1197dbfe229af6,0x1a220b1047773a,0x1126a5842e7c5e,0x1126a5849ace7a,0xbff0e3196e2,0x1126a5842e7c5c,0x1126a5842e7c57,0xbff0da698e7,0xc4e3d9220e6,0x12475fe4c3ca,0xa490605de,0x869bc6d87,0x837dd9d8e832,0xbfedbf09d7e,0x1126f91352a0dd,0xbff4818b4eb,0x1126f91352a0da,0xbff4818b932,0xbff48108c96,0xbff4810a74a,0x881711092,0xbff48109622,0xbff48108c25,0x864380067,0xbff48108c22,0x8643804ae,0x863e43747,0xd036b466a,0x116219c963bf9f,0xc072b8d077f,0x11626d640f8f20,0xc5ac638d700,0xc28a385de45,0xc28a3b4c4c6,0xc28980457ec,0xc072b8d0786,0x4dbba51a070e,0xcae55632040,0x11264dd926cabc,0xbfedda3f852,0xc9971988df0,0x11264dfefb526a,0x19bc6f55c5746c,0xbfedda3f857,0xc9971988df5,0xbfedbf0b9c1,0xbfedc1fa74c,0xbfed06f3a72,0x12004ddfb174,0x11264dfefb4e20,0xcb6aab0ce6a,0xbff137cc6e0,0x120090ed3de2,0x11efdab19e36,0x11621179dbc5eb,0xc0fa98d1f23,0x11a9bf15a6f7c3,0x11621179c75595,0x11621179c77bc7,0x11621179cd9d90,0x6f166439961ed8,0x11265e720ed06b,0xc0f922c4563,0xc0f8c540ef3,0x86f94a3c3,0xbfedbf09d75,0xbfedbf0c3a7,0x11265e7200a810,0xbfedbf6e570]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelNA s13_T 7 s13_d_7_3 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 4302 [0x99c46c70d0e99b36cb4db4d6960d9b69,0xb9b4d556c60d60d356c6919056cb4d99,0xc1adb9946c1ad246cb913db911656c0e,0x1269756c291e11adb9b98456c69f9156,0xb1223a5c1291956c1856c1116bfb16b1,0x22d56c19c56c18e2b56c2a56c6b12216,0x19198f56c19e56c6b3a56cb9191226b1,0xb56c2369893ca4a5c41f756c3198166c,0xd915311171ca466c333366c0e83c36c3,0xe19d11c18566c2e1366c1066c291c56c,0x970d70d1919d56c99191970d856cfb32,0x56c50e0b690b6921970d766c19566c11,0xd666c1edf466cb9166c69edff2d8a5c9,0x5c17269aa7fed8866cb9edff2d766cf2,0x55fced6cd15c66c77b66c15a66c1159a,0x76c26988d66c8300df6f0b5ca66caa5c,0x5c00d866c8bca00df6f676c55f888880,0x76c800d00d88776c8bca5aca00df6feb,0xc8b92f0c086c00df76ccae76c00d888a,0x9b92f0cb9b969776c9ad66cb9bbb92f0,0x91b9aa9a0eb98286cb9186c9ab9690bb,0x486c9ab9253db9aa876c9ae66cb91aab,0x90b966cba5c195c9ab9b9aa8586cb969,0x3d4b9a976c9af66c9ab98886cb9786cb,0x888d86cb9c86c9ab9b86c9aa86c9ab95,0xe5ab9e56cb9fed4b9a9a296cb9196cb9,0x295cb9596cb9b98396cb9b9a86cb9b90,0x56ccab907f09696cfed1bcab907fca5c,0x6c5a5ab907f5b1b186cb9b95a895a5af,0xa76c297b0d72988c96cb9b96cb988879,0xb76c83d076c1066cb0df96c7298bd86c,0xd8880a6c5a29896c83d396c6b57b1b5b,0x62d62d1d8d1918bf86c276c195b11983,0xa96c62d496c9960d8b1b386cad5cc66c,0xcb9166cb95692b9b962d882b0a6c5a19,0x9b91b1a6c5a69b96c47db9e76c47d376,0xd0eb9f76c2ad476cb91190e6b11947db,0x2691b92972adb9b91b2a6c5af9c96c2a,0x9b9086c57d576cb9266c8989b9b9bbb9,0x7fdb325d344f57db9b91b3a6c5a196cb,0xb26cca269676c346c61d2961d887a6c7,0x9234b32a36cb3d8b5c7a6c888888aa6c,0x8a6c5b6c34b6c22881b6c2ca800d2228,0x6c3337b6ccaca446c8336b6c23699b5c,0x95a38b83b26ca66c716cab5c9a6cca8b,0x3dfb5c51f88888cb6c269889b6c0e5a8,0x222b3d23c6c239b6c2b3d22c6c816c2b,0x27c6c2884c6cb3d692223776c00dd66c,0xc6cc26c916ccadb1b5c75f64faa6c75f,0xc6c22bc6c87b8e66cca28cb8ab6cca28,0xd6c3294d6c093293d6c22d6cca88888c,0xc296df74fba6c296df6d6cca2694d6c5,0xcc6ca76c546cd26ca16cdf5c40fdb2b5,0xc40f88fd6c40fcd6c88cd6cf0d88889b,0xb4c6c40f9bbb366c5bf36c40f3b4b1b6,0x2698989338886e6c40f8882e6c8950d7,0x6cc76c746cdb6c32b6c32c5cca6c33ca,0x33de6c35a0c893a309388ae6c32e6cec,0x6c36b046c3e26cb16cef5c5a0ceb3b5c,0x6c5a0c3a3ab7d6c8938b5c6c5a0cab17,0x46c34b5c361f3ca2698989339e6c88ee,0xc893a34f6c3881f6c34e6c0d6c276c31,0xcff5c6a0c052cda6c36f6c35f6c236a0,0x6c8939b6c6c6a0ceb6c33b6c3f26cc16,0x3d6926922692692887f6c6a0c3a3bb8d,0x8b6c036cd16cdb6b5c85f84ffa6c85fb,0x881b4b1b2b2bbb9d6c89699bdb466c5b,0x6cca6c5c09f2b3d3bcacadf6c3ca83ca,0xcca7c6ccaf76cca476cca00d0c6cca13,0xfca8007ccaff6cca2b0b7b6b7e6c2d6,0x6c50feb7b5c02f452c0b6c02fca207c5,0x3b1bcbad6c810d5b246c50f4b6c50f00,0x5122fd5c69722269307c7bf6c50f5b0b,0x269e16ce6d0e5c297212407c77222c6c,0x9507c1e23b93b22893c6c23696919122,0x690922b9ebd22692e5c395c2607c2191,0x9888707c1e269226923c6c2b9ebd26af,0x5d707c2975d91c928b526922b07cb926,0x54c6cd9507c286cd965dc9c07c78b516,0x9d9d9e07c65dd07c6929807c1ed965d1,0x907c6c6c9919386c9960d692f07caa26,0x60d99407cf16c9960d99198017c9960d,0xaa59999217c60dd07c6919a07c1e990e,0x6cb9607cb913db91b91b9696b16969aa,0x3db9b92be07c69f9b07c43db9f913d7c,0x28c6c417c786c22153e5c16b15317c14,0x17c1417c026c4e5c617c1221517c1122,0x6c22986cb9886c69ac6c2817c53d53d7,0xb9126cebd8e5c495c228888917c222bc,0x88e17c1e2917c22ac6c2c86cb9ebd3e2,0x5c1c9c9128427c1511327c1e2227cb98,0x727c16be17c1cc6cd86cd911226c159e,0x7b586c1c9b27ca1d18927c111827ca1d,0xc21d9f17cd9d9a1d1d9dc6ca1dd9a17c,0xcb96b18037c1a1dd9f27cd9e27c18c27,0xf86c70d326cae5c595c269d0dd0d2237,0x27cd0d991d6cd0d0d6c99c17c8b686c,0xd0d99d0d9988737c70d8537cd0d85bab,0xd99127c9999d0dd0d99517cdb426c70d,0xc37c1d0d99b37c99a37c70d5b627c2d0,0x3db9d17cb91ce5c1143dab690e6b16b1,0x37cb95b3be27c121f9227c43df92d6c4,0xdb9526cf2dde5c695c222693e243df9d,0xd37cb95b3b6b727c3e23d6c2296cb9f2,0x7c5d6cdb312976b09093b91269291b22,0xc54d7712694d6c1e7298e37c0b292932,0x56d6c7147c71911e754d157047c71265,0x729a5d715247c7465ca5d71b269427c1,0x72915347c29117572977175730e2950d,0x7c191f5c8d6cee5c795c3047c0b29297,0x6c106c83f6a6a8247c70d9960d40d844,0x5f2d5e37c55569240d8647c7627ccb62,0x193d0b647c79d6c536c5fe5c580d80d5,0xc7ad6c206c10f5c12a2a1113d1f37c2e,0x329a47c729f0d2929947c16b531d8747,0xa47c72988b47c2929827ced6c29dd6c1,0x57057c71f47c54d77175cd6ce47c54d7,0x2257cd9771291fd6c7157c5d975754d1,0x6c29117291557cd915457c1d9175357c,0x6c7957c7857c1a5d7172918657c1e10e,0x9a5d715b57c7a57ca5d72975927c151e,0x7175e47c729f0df0d1f0df0d5f0df0d2,0x8c57c1b750d29b27cc07c5f96c1256c5,0x50d2940d40d067c16b5729f57c1e57c5,0xc40d4e6c0a6c566c356c83f3ab3bb47c,0x567c83f8367c40d8167c19c27c40d5e6,0x7c83f6ad57c40d3b1b357c83f0e40d88,0xd40d88867c83f3a40d50d2e40dd27cd0,0x93d5757c5c47c565d65d565d565d5540,0xd5d993dd96e6c93d1a6c666c80de57c,0x1d165d511d67c7193dd981b5b167c855,0x7c131d1e27c1e07c17e6c2a6c12a1e13,0x1d47c131d1f67cf50c1e67c1131d0b96,0x31d8e6c31d456cf50c2af57c31d1f50c,0x3d31d31dc67cf50c6b267c10d150d10e,0xf1d7719e6c77172692973f6c19f1d197,0x4f6cdb319898930929126970e29f1d15,0xc1981919277c62d298077c0b2929037c,0xb9b96f6cfb3191190b297726c137c5f6,0x50e60d69219bbb9b919067c89193b20b,0xc766c2f5c895c696991d91db9f2d077c,0x1b991d377c167c1b997f6c91d1f6c4a6,0xc1b9337c8f6c5a6c70dcbb9160d70d19,0xc10df920d20db913d177c1577c70d477,0x7c1920d9f6c20d2f6c556c87f3f5c995,0x537cf1d777c19677c70d9960d20dfb26,0xd1960d3191b777c19f1d8877c447c79b,0x19198b77c19547c29637c3afb3191970,0xd567c20e1970d1b9919d77c60d31960d,0xd8d087c9970d60df77c70d19e77c1960,0xd737c70d017cd8d70d19a77c3a19d8d,0x287c826c31970d19d8d70d187c667c17,0xd19198387c767c2e1960d837c2c0c19,0x9991dcb926c91d9991d0b4b1b877c6e6,0x6a6c91d998587c867c647c6960d3a60d,0x487c70d1920d9960d60d70d70d787c19,0xc120d20da37c70d217c70d836c70d20d,0xda87c9b70d987c70d887c20d587c967,0x406c87f0e20de77c87f1b977c20d20d7,0xd20d687c87fa67c747c10d20d3a0e20d,0x9f2d13d0eb90bb9f2db9f2d56922b920,0x37cb982d587cb67c1b982daf6cb9f2db,0x3db913db913db982db9f2db9f2db9b9d,0x847c10db90bb982dbf6c82d8f5ca95c1,0xc177172698b87c7782d82d687c5bc67c,0x5a3b2692974cd15787c77b9c37c15cf6,0xb919d67c1919aaaadf6cfb3191aa8919,0x987c171ef6c111b911b918d87c1119aa,0xcb9097cb9aa6b1b9cb0eb9f87c14cdb9,0xdb913d1eedb94be67cbbb9107ceed007,0xf9207c5cdbf5c11f91097c6b11cbb913,0x946623d15cdf9a87c4bf67c169113db9,0x161ba092796197c116ae0c279629f227,0x39f69266045a911d4cd1d69697197c1b,0x9397c046a9fb09672679297c11237925,0xda09d1d6767597c15497c761575d62c8,0xe9496709a9797c15697c761329717509,0xc86d19fcf4b3986de93897c1be93e62c,0x17900179408997c86d0b497c6297c2d4,0x93b2289b97c79997c116d5f179f62cf9,0xcb97c21b0b597c621f0c249f1a4b2696,0xd4cfbd14b2391b1ba41b046d36c20c36,0x9c97c2ea288c97c222ea279460e36c23,0x8f1f246c0be97c146cf97c2d97c046c6,0xa7c690b0e6b5a4da4d7d4c692446cded,0x7c69790ca9746cf97c69a4d2a7cd9d91,0x99991a7c691b0e99846cb4d8d4cb4d3a,0x69db0946c1ad9d4c5a7c0e30db4d4a7c,0x32266079a94b792331ad30d30d0b2a7c,0x9ba30ad99b1c93cbfc9106c927964949,0xba0aba6a7ca9d9bad9ba8a8ababa1bad,0x297c99ab597a7ca9e949ab596c3da9d9,0x7ca99959994b3939594b395999e04c59,0x9bad9bacbd91fbdba16fbd995959e96a,0x7c9b014d59014d06d9ba0aba8a7c6bad,0x794601fbd990e598a7c6599959995919,0xfbdaa7c185d9a7c1d9111ba1fbd12fbd,0x8b1d9c97c8b1ba85d1ba7cfbd11185d1,0xd1ea7cd98b185dba8ca7c418b1bad98a,0xc39395b14db46c482c33f2fa7c0460fb,0x7c39395b14d880b7c814dca7cdb99e97,0x3959990edb99c46cad4c39395bcb993b,0x82c47f6e24b7c9939814d592b9a7c40e,0xa4b222b0b2baa7c41e2fa4b22fa4b225,0x65b7c7760206682c8920096a9f6d2bf,0xaba6b7c60bd9bad9e11cd97091b76092,0x9959cb35b7c9959e2d59fdfe2d6d9ba0,0xda4d709cd4c1b769209990e596b7c61b,0xcd9d97b7c69b1bad9ba5a4dda3f11ca4,0xe919b4de94919f46c9b7c89a96a4d8b7,0x4b39599959e9056cb4d1df3fcfab7c1b,0x6c1aded4c2a14079b4dbb7c99997b7c6,0x1ad02d791b8b7c6797901ad010d1fd15,0xa97394bdb991b1ba1d9ba696a943b71d,0x13b2a8cb7c1b77099a7c3697c59316a9,0x1713d1d1709309d1daa7c29797c2292a,0x4d4a3d1dd1d09d1dd9175eb7c67d978b,0xd9d9fb7c6929a4dd9ba7cb5dd9d9a4da,0x7c8eb7c31c7c5a0d35ca7c353a4d0c7c,0x82c7ca0da0de9da40d87bda7c90d0b6a,0xad9baa0dd929ba4c7c0aba13ba5ba709,0xd2d0c7c12a15c7c0e0ad90abaa0d6dab,0x4da4d6c7c0a0a2c7c0da0a8b7c2a7c0a,0x7c69dad9ea7c32d0ed9a2dd929a4d29a,0xcb8bebf97c89a961709a966c7cd9d93c,0xc1b7c897c8c7c3e930b7c9b69241d079,0x959591be9e949fb319e9492b7c86d8c7,0xc1919e919397a7c597b591959e949361,0x91c7c691b1e99b4db4d19a919a95b3b7,0xc9c7c041d59039ac7c0e59b4d9c7c999,0x4dbc7c59592c7c07b59bb7c556c59997,0xb7c51d0e99a97c6942d9b69b4d19b4db,0x220066782cf9dbc7c99993c7c69e9994,0x2200663cd3cd6bcb7c002e6222006062,0x3b0a7c00002d656cfd4c00882c6ed6e0,0x91ad1adcc7cbb001b0b6bdb7c600002d,0xa3b6c7c1b01a55d1ab97cf9cc7c1e1af,0xc7c77663266982c892a94446a9a971a1,0xba3d90a7fb13118a1b7310609602796d,0x7c48a0bd9da8b18abad98a8b18a0ada3,0x4d393959e9ab598b46a960d98ababaec,0xab1b991edb99393dc7c314d391be9491,0x44123d4999395959ec7c4ab1b99db0e,0x333492796fc7c1126667932166b82c22,0x79349279649493226607966227907942,0xe7907979194979793a56c2e4c00d7c0e,0x494d7c1979079793d7c492d7c301d7c0,0xea2494932e2ea4927908b462b56c2333,0xd7c311133138b1331332379034633492,0x2d7c8a3ba318d7c37d7c1313336d7c15,0xad7cba9d7c3438a8b1bad9da8a8b1bb3,0x5949fb33492cb0444960493bd7cd98b1,0x4931939cd7c319dbab19493d7c3949ab,0x56c3e4c339393fc7c49194939394914d,0xdd7c599d7c34491939ab1b99db0e393d,0x22797a79e82c70f66a94e6ed7c193939,0x3b9e2797980b3b5d7c4679279220e792,0x3b6d7c42e24d7cfa3b22fafa4b22f82c,0x310d7c793179331043dbfa4b22ed7c19,0x1d7c7919f56c194e4c179e56c8fd7c33,0x7c0a3331982e7c19191e7c7901941919,0xc5949fb3449049884e7c3341e7c85d2d,0xc166cfd7c00019397e7c49341914d3d7,0xc00409e7c39008e7c07e7c7a4e7c42e7,0x190e7c1919ae7c039395e7c479079266,0x79fb3490b8e7c19196e7c44bd4d7c1a,0x1b07a466c021c69cb0049493cb044979,0x409be7c154371893ab46fb090777470,0x5054a85d5de7c40333ce7c0029790791,0x73091e36d7c32d2932d0bbe7c2933d4a,0xc85d3297d7c0a3309ee7c15737173093,0xddb338d7cbb2e3091f7c10f7c330fe7,0xe3d11cb5d2f7c333d11cb5db5d3b5d35,0xa4f7c90d3f7c34930e90d40d39bec7c7,0xa4e7cd933d0b0f7c54a0e85dda85d5b,0x11cd11c29d11c5f7c33d3f7c33d0333d,0xdfb30e32d9bbd7cd932da2d1bee7c29d,0x49331939497e7c7a014de932d84f7c32,0x4d7b5919493959304919191bdb39ab19,0xd9921d766c21d821d021d05b0e14deb1,0x91919812d6e196f7c21d21d3f7c04921,0x9edf51d6f7c194f7c194951d51ded7c9,0xa8e7c835d44d0e4bd694bd692edfedf6,0x46ad7f7c8e4c44d6f7c44d5f7ccb01,0xf7c08f7c007f7c09e4c1e0492c9a5e4c,0xf7c0a098f7cae4cb0d5a5a7cf7c00889,0xcbe4cb0d5bb0d7cf7c1abf7c59af7c09,0x55790379050790790792c5079a904df7,0x111e05892c69161e044541ff7c00ef7c,0xd6e4c5036d54f83c5108c00008c11010,0xbddf7c0208c01dce4c5005992c01d55b,0x7908c5bd808c088508c5408c50308c5,0xc70408c151715a92c89a08c0096a9409,0x329710957b0ddbb0d0cb707c08c15b08,0xc399f394907ab4e08c15d08c70508c15,0x4c5959197e4c596a59e93f08c4939608,0x881b0bb08c05b0bef7cde]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := decSt W_tab 366 [0xbfed0467896,0xc072b644cb4,0x12004db6ef98,0x113e64736cb28a,0x113e646d947c1a,0xc0fa98d290a,0x11621179c75f2f,0x11621179c7553e,0x11621179dbc5d2,0x1162116e2b58f8,0x116219c9492d16,0x11265e720ed072,0x11621179dbc5ef,0x1162117a710636,0xc0fa995561a,0xc0fa9913f92,0x86fad34da,0x11621179dbc5d5,0xc289db5c24f,0x11621179dbc5e6,0xc289db5b85e,0xc289dc1fbe8,0xc28a39a3256,0xbfedc050dd2,0xc28a385dcd2,0xc0fcca68e6e,0x113e64736ca88d,0xc0fa99547d3,0x113e64736ca88a,0xc0fa9954c1a,0x2a064f22f012,0xc0fcca277e6,0x113e646d94721d,0xc0fa991314b,0x113e646d94721a,0xc0fa9913592,0x2a06494ab9a2,0xc0fa98d1f20,0xc0fa98d3a32,0x86fad4602,0xc0fa9be291e,0x86fc5adbe,0xc0fd867556e,0xc0fa98d1f0d,0x86fad2693,0xc0fa98d1f0a,0x86fad2ada,0x86f94a3ca,0x8811d4707,0x1d64e7d952,0x11626d5e3f64e3,0x11626d5e3f692a,0x11621179c75568,0x11a9bf15a6f7ea,0x152a15168a769e,0x11a9bf15a6f7ad,0xc5ac068acc3,0x11a9bf15a6f7aa,0xc5ac068b10a,0xc5ac0608400,0xc5ac638ba6e,0x11a9bf15a6f7e8,0xbfedbf09d48,0x1162117a3dde46,0x11621179cd7e1c,0x1162116e1d1142,0x116219c93ae560,0x11265e720088bc,0x6f16643995ff64,0x1162117a3dde4b,0xed5cd43a643,0xc289db5b41f,0x11621179c75c50,0xc289db5bf70,0xc289dad9266,0xc28a385c8d4,0xbfedbf0a450,0x4db3557da3d8,0x11621179c75546,0x11621179c7553f,0x1162116e1d0cf8,0x116219c93ae116,0x11265e72008472,0x6f16643995fb1a,0x11621179cd79ee,0x1162117a39cc0a,0xc291e4a65ea,0x11621179cd79e7,0xc289db5b85f,0x11621179c7552a,0xc289db3afe8,0xc28a38be656,0xbfedbf6c1d2,0x4db35583c15a,0x4db349d35d0e,0x4dbba4f12e52,0x12004db6f99a,0x14708e0a10b7ca,0xbfedc9a3fe9,0x1127b51571c5c7,0x122135c41bb147,0x113e3aa03b87cf,0x11264dd8fe15be,0x1132401da35b7c,0x1127b5161b686a,0x122135c4c553ea,0x113e3b92b3f432,0x1127a881290b48,0x11339ac5ce5106,0x11265e720ed0e8,0x1127b51572645a,0x1127b51571cfaf,0x1127b51571c5be,0x1127b515863652,0x131c1db52c41d6,0xbfedbf09da0,0x1127b51571c5ad,0xbffcb997dc3,0x1127b51571c5aa,0xbffcb99820a,0xc00de435d8a,0xcae5563a25a,0x11264dd9e0cbe8,0x11265e720ed0b6,0x113eea2549f48a,0x113eea1f71be1a,0xc100710900a,0x122135c41bbb2f,0x122135c41bb13e,0x122135c43021d2,0x122135b87fb4f8,0x12213e139d8916,0x11265e720ed103,0xbfedbf09d6e,0x86fee8f0e,0x122135c41bb12d,0xcae4f92f603,0x122135c41bb12a,0xcae4f92fa4a,0x11265e720ed068,0xbfedbf0ee86,0x113e3aabd78def,0x113e3aabd783fe,0x113e3aabebf492,0x113e42fb595bd6,0x113e3aa03b87c8,0x113e3aa03bd92e,0xc0f8c546056,0x113e3aa03ba2da,0x113e3aa03b87b5,0xc0f8c5418df,0x113e3aa03b87c6,0xc0f8c540eee,0x113e3aa03b87b2,0xc0f8c687f82,0xc0f86904916,0xbfed054a0df,0xbfede4b941a,0x120358187e8cca,0x11264dd8fdf092,0x1132401da33650,0xbfede4b941f,0x1127d681e9202f,0x120358187e8ccf,0xbfedbf0a444,0xbfedc0514d8,0xbfed054a7fe,0x11265e720ed77c,0xc072b727c1c,0x12004dc517e7,0x11264dd8fe08e0,0x1132401da34e9e,0xbfedbf09e6e,0x11265e7200a1af,0x12004db6e87f,0xbfed0467170,0x11265e7200a0ee,0xc072b64458e,0x11264dd8fdec48,0x1132401da33206,0x11265e8f39949c,0xcb6aab0d86a,0x12006aefdc17,0xbfeed7f6508,0x11265e8f399486,0xc07489d3926,0x11264dd8fdf4da,0xbf69261997a,0x11265e720ed083,0xbfedc050dd5,0x1132401da337eb,0x1132401da338c9,0x1132401da337dd,0xc07489d3efd,0xbf6926196b8,0x113e3aac689f7a,0x11265e72275798,0x113e3aabd78445,0x113e3aabd7a63d,0x113e3aabddc806,0x11265f4175ec48,0xbfedc81b89a,0xc0f8c540ef0,0xbfedbf09d65,0xbfedbf0bf5d,0x11265e7200a3c6,0xbfedbf6e126,0xc072b64486a,0x12004db6eb4e,0x113e3aabd79f17,0x113e3aabd7842b,0x113e3aac047bc2,0xc0f8c542a02,0xc7c32b02612,0xbfedbf0b837,0xbfedbf09d4b,0xbfedc1d94e2,0xc072b8afc26,0x12004ddd9f0a,0xc102165a3c6,0x113eb80296f1cd,0xc0fe4076833,0x113eb80296f1ca,0xc0fe4076c7a,0x11c1a39ef1832d,0xc6b76a45503,0x11c1a39ef1832a,0xc6b76a4594a,0xc6b7c7462ae,0x113e3aac4e0d06,0x113e3aabddacdc,0x113e42fb4b1420,0x11265e720088a9,0x3bd949ccb8d5e4,0x113e3aac4e0d0b,0xc0f8d142d8b,0xc0ff87c26bb,0xe60d1a20c83,0xc0f8c5c37bf,0x113e3aabd78b10]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelNA s13_T 7 s13_d_7_4 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 3227 [0xc0018c550fd7c50c92c85007a5000a96,0x18c0118c11010d92cf9100411e040318,0xe7c1a1ae92c0fd4b269fa196cd6cd894,0xd9f0c790d66c882b0bc08c06b0bff7c0,0xe4cdf7c0a2c80f01d78dea04e66c6930,0x718c9a46d9a9a30d618c0518cf66c9ae,0x8c276cc18c49818c176cf9718c9a8888,0xce18c55f1ba18c576cf9476c49376c91,0xc776c9a1f4c30d9f0cf18c81f0f4cd18,0xea9a0e30d8028c30d30d9f0c1e30d9f0,0x8c69230dea30d30d4ea876c9a2f4c30d,0x30d428c30d7f7c8e18c9a30d30dea822,0xd9a30d9a0e30d8528c9a976c9a3f4c9a,0xf4c5a9a9ac28c30db28c30d888728c30,0x88d28c5a0bd94b0b028c183d83d728c5,0xc62d138cf9d8d4928cc76cc18cf983d8,0x883bd28c5a1b995b0b128cd76c62d6f4,0xbe28c5a697ae76c47d7f4c230d30d62d,0x930df76c2ad8f4c4b0e2b447d30d30d2,0xc8b4930d2f930d2ad30d30d2bf28c5af,0xd2b038c5ab28c30d30d39086c57d9f4,0xcb0049493cb1e0794479fb3057d30d3,0x797900790a99a194790186c9aaf4c579,0xae11c350ae11c07909a0738c08538c00,0xa0ae11c0a0a5028c0a30ae11c838c50,0xb59fdf04790a38c0e0a938c4538cdada,0x386cef7c59fdfb38cab5943959fdf49a,0x8c0e59938c4638ce97b5959fdf5959e9,0x691a191abf0cff7c1abf0c1a1a0e9ac3,0xc9abf4cc9103b0e1a0ba38c469690e1a,0x8c08d38c061e0ea00042b49a420ea486,0xc9b18a048c18b88ac9188a0c9049a0f3,0x4248c0a88a148c40ad38cbada88a228,0x686c59008c4b39348c59439594439394,0xa9a448c4b3939148c459e38c597b4b39,0x8c4277d1af97b1a108c1a7b1a691afa9,0xea2c9a2df036d05548c27d1a1afa0b24,0x8848c0748c36d00428c0648cdf4c0005,0x886c648c208cfa2c67f01d27db48c008,0x8158c008888c48c0071d618c009a518c,0x558c3e071d628c458c71d986c3df1e08,0xc9aff4c08f7c01d5e4c958c71d1e0888,0xb2c7ed9a0088a58c5e09a9a040e9aa86,0x9ab86c9a005c9a0748ce58c6e4cd58c2,0x8888068c009a038df58c0e9a0c48c40e,0x8cc86c9a105c01d2df308c9a9a668c08,0xd00038d38d09a9a0d48c71d628c71d51,0x501d968c01d9a071d08768c0009a38,0x65f0a948c0a9baf7c501d8ed801d001d,0x1de68c01d8888b068cda728c558c01d,0x18c0a6be48ca3d078c01d0a01df68c0a,0x8c401d0a768c0a5ba58c0ada0aa3dfb7,0x8c443901d8578ca3d478c0a378c0a817,0x8c59058cf86c608c3b2cbbd9a878c077,0xc598e78c4393988886bdb268ce972d91,0x72d096c405c59a48c59abbf7c72d8088,0x96ba68c4288c59868c596bb58c597bab,0xf90f1e0a9042e0588c72d488c59388c5,0x8c400008dfba18c00008d196c4df00a9,0x808c05b2c53f7e0688c08d008b4b6bb6,0x68c400668c071dfbb18c71d296c605c0,0xf0ad1a9a9a1a4e9a788c71d008b4b6bc,0xa1a77d1a1a6b158c1ab48c1abbcf7cb9,0xaa58c83d788c1a688c1a8b4b6bd68c49,0x88c1ac58c596c89459b58c496c888c40,0x5c1b75a7090e58c805c988cd58cfed9,0x8c6b538c83d8a31e7c83d83d709068ca,0xce88c894083d888a88c00a9b10aba516,0xc37e4cf88c49ab19268c62d394919996,0x59593a5959e9368c6b638ca96c62db05,0xb96c47dc05c4a50a960062d884ba88c0,0x41e047d398c03bb88c1e047d7a692e7c,0x3bc88c1e02ad410dc96c2add05c2a10,0xc01a0896a946b1b7468cd96c02ad498c,0x1a1a568c6b738c57d3e7ce96c57de05,0xa68c3d08c593968c0ab4757d883bd88c,0x29e08c1a29b68c1b77092a102a4a504a,0x98c75f68c153b0de68c7093dbb0dd68c,0x83db5d3b0ddbb0db0d798c715698c075,0xd888898c5a2983dd94a078c6b838c83d,0x6b938c0b698c3c98c190d31178c31383,0xa0a888d98c396b40da88c6b7ca0d278c,0xc0b0d0ab88ce28c0a4e7c998c54a5ba0,0xa0af28ca98c12a30e8b131a8c0a0ad98,0xba510a7092a8c0a0ae98c4b0d0ac88c0,0xb0d378c0a0a038c0a5e7cb98c290a30a,0x7c798c2983d2983d83d3a8c0a0af98c0,0x8880a8c3bb0dd9a2d578c6ba38c32d6e,0x7e7c7a0e88c878cc18c8940678c7ab40,0x8c4a8c3393b78c19819978c3903948b4,0xb5949fb3193949d78cf12c4a8cc78cf0,0x4db088c1919ab191959ab593019db39a,0xc5a19888c99188c6bb38c62d62d19419,0xae2d3b7a7b0e59288c8b4062d887bc98,0x5959d98c03959098c4a6c59018c5a8c7,0x595a6c59118c6a8c439490e398b48a8c,0x5959e93599a8c3959e98c43959198c59,0x98c039388c39596a6c7a8c4bab1959ab,0x18cf9d8d19f962d1962d62daa8c3959f,0xd886b0a8c8bdb9942d588c6bc38c12d2,0xa8c5a01a8e7c1a318c6920e1a6947d47,0x1a418c190efa8191af92ad2ad1a1a5b1,0x69f91a291a0e57d891a1a5b2a8c0b80e,0xdf1a1a5b3a8c5a0688c0e1aae7c191a2,0x4949ca8c25dfb3d18c49ba8c5a049495,0xe18cfa8c75f8ba8cfa8c4969198da8c3,0xa1b8cc9f0969690b8c02fea8c85fda8c,0x91feaf18c2b8c7dfca8c2b8cd9f6beae,0x15c0b8c69697b1f9dfea8ca1f8dfda8c,0x1fd4b6c493b6c892b4d2b6ca96a4d368,0x27963b8c7763267b2ca92046a9a9730d,0xdba1a4dbada33a4d709ba1b7f11c6096,0x91be9494989a96a4d0ababa4b8c629a4,0x8c619b4d4b39b4d59b4d33b8c421c1be,0x22ea279bb8b4626b6c23349b4d0e594b,0x1985b8c4949379bb4919492ea2494932,0x9b6c7b8c915c1b8ceaea75b8c8b6c69,0xc3b1bfa8cea30deaab6c6930d30d4979,0xa46d9a9a30d9a30d9a08b8cbb6c9aa15,0xab8c62ddb6c409b8c83d39a88889b8c9,0xc6c49030d5b8cfb6cbb8c49eb6c8b49,0xab2c9b70096a9474b6b8c1c6c894ea,0xeb8c0cb2c9ed6cd00fb8c77eb8c0037,0x8880c8c0009a00a909a9a004000e9a00,0xd3383d74b0a0c8c1b705f00909a9a1e0,0x3d0e0a4c8c02983d83dba51c8c0a7bb0,0x2d3fb8c714c4939492c8c39494989408,0x2d0e594c8c01962d62d59e93c8c59596,0x8b4442a93c6c231b706adfc9285c8c76,0xd9ba30abada27c8c2494932230d2a9a9,0xc6c2299128c995c6c68c8c46a9d9028c,0x30d30d07c8c7907c6c69459ab5959e96,0x28b8c46d9c6c428c60c15cabea89c8c1,0xd518ca9a9bc8c4ac6c295fdbfc91528c,0x8c60246d62bc6c22888cc8c222628c30,0xc1c9728c0c8ca5f914cc9120d8c1c961,0x4b9b718cba9b1c8c0a9b8c1a1da1d1d8,0xc6c6d8cea69a1d8882d8c2a1dd9a1dd9,0x9d8c68d8c0447d8c6999c91928cab8ce,0x9d0d995b9b818cfc6cd0d025ca14cd0d,0xd6c6d8cea69d0d8ad8cd0d2d8c2d0d9,0xb6d69dd8c230dcd8c6999d0d918c2c8c,0x99b3c8c59bb8c391d6cd0d125cebfe0d,0xe2b42b400e8cd0d8ed8cd0d3d8c2d0d5,0x943d30d0fc8c2d6c43db5f94d143d690,0xcc14c81dc6d69222643d1b2b4b4d8c2f,0x8c1e2c28c30db18c00db8c7a3d6c2325,0x4d157371893046fb099b1e720b2b4b5d,0xa110d12aa25c4a5854a0d8c0490925c5,0xa733b54d157371093737309333b25c2,0xd3d28c1a7c3340d33135337091d8c73,0x3db4c8c34b8c8e340d82e8c34932d8c4,0x33d93d93d54af11c6b5ba40d84e8c349,0xf11c31393d0b0b2e8c4b3d993de28c0a,0xad2d31d31d12a87e8c10a4d8cf28c9b1,0x7b89fb331d80b3e8c10d331d31d2a7c0,0xc6989e8c49493896d8cc18cf97c38919,0x1779b7046fb0989be6cae8cf9ae6c9e8,0xc1e49fb37d8cde6c49be8cebf1d15377,0x521c99a968ce8c49349199d8c138c3a7,0x238cee6c91dc25c26dce8c07a69994a5,0x4521c8b4091dee8c91d2e8c69499991d,0x8c790f91b2a18fe8c40ad8c338cfe6c0,0x8c7b4920d20d4a7c0f6c20dd25c20dde,0xcae8cf991d1f6c9e8c6920dee8c20d3e,0x96f6cfb33cd8c5f6c491f8c62d20d2f6,0x3194930d30d4938b493b230d30d8b0e4,0x7b59282f8c4934919dd8c31e1be949fb,0x6c91de25cc2d06d692f8c30d6999421c,0x394930d91d4f8c91d4e8c69ab5921d7f,0xd5f8c395930ded8c4b398f6c30d421c,0x941d9f6c20dcdfc1df7df93f8c30df92,0xf6c1fd30d7a0220d4f8c20d5e8c7bab5,0x35c05dd6d30d07930d7a01e8c30d07aa,0xc082d4b6b6e8c10d6982d82dbf6c82d0,0x6cfb338b6b5a492898940e8c0135c6f8,0x30d47f8c019ea30d4934919eaea8b4df,0xd410d4007c8f8c2b410d40ff6cea235c,0xeed335c30d9f8c30dea2b430df930d30,0xc2b400e1fd0eed30d6b7e8c4930d107c,0xe8c691fdf95cd207c5cd435c28d188f8,0xc9360af8c5b76eb46a9af8c5cd3b6b8,0xc7594b3939e95c91606baba09a94a906,0xc6a9a9f6d6c8c1f6d735c096710c91d3,0x8009cf6d88df8c043c89cf8c00909bf8,0x9c1162209c026605c9692a9445043c1,0x57157d23c89409cfbab4a97749672603,0x9df8c7c9067767609c15509c76621c1,0x6787809c15709c76721c15297109c957,0x2d3ce98a09c49909c45de23c39ef8c49,0x21c309c835c5959e0d19635ce96a3939,0x9144790009c100408c09c45d0b509c68,0xc3b22289e09c0c09c1167901079f23cf,0xb0b609c62e1f1a22033c694b22269109,0x9660e59e2d44a9ba0abada8adae09c23,0x2266000692a9a9042209c52dc91db39e,0x979289696919442252d921c26088f09c,0x338a8a2e3709252d21919219c22052d1,0x5d336219c85df09c85d0a3ba3db3dada,0x49fb338919a948b4a9496491b78319c8,0x19519c6d0c49361919019c6d0c59ab59,0xe9e9494939394949fb33349049649649,0x2d40019619c14d49361919119c9b191b,0x79f97c8c44790607c02a1023d0052d05,0x9d14ceb293b222892719c080b319c600,0x9c21919419c6221a3b226969193b2226,0x71de5fa99a71d1971de5f9a571de5f71,0x909a71db19ce5f8919c06969819c9a9a,0xd98b15219c919cd93ad6b513ad5d9157,0x9a19c9967d04790d9d98ad9c19c40bd9,0x41b99993939e999db9967d19db9967d1,0xd9d97fb1a35c1b7692099999db99c19c,0xcd9d19c60ada1d9ba8ad98a50ebb33ad,0xdb99994967d907c029c2f19c6d9d9e19,0x9e999a07c99b35c3635c229c49129c99,0x9999329c99d19c659e93a994bdb993,0x4794043d02d7c8c0b07c43dc35c2a104,0x5935959e96306a9743dbb03be19c6790,0x7092a19b102a7905543709cfbfe0da0d,0xc0cfd9a2d2291a269f14cbad2d0601b7,0x114a39b1429cc92b0957351da0929809,0xc92b0955d9ba11529c62911d91092bfb,0xc0a55729c029629c09da4b0a1e5350a5,0xb090ec9d9715929c67d9ba17355b7829,0x9c690b1ed93d0c4ad9bb3838cd93d0c2,0x8c6a7ca0d3c29c8abadad9d9b29cd9a2,0x6b7c393]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := decSt W_tab 366 [0xc0f8c5c4310,0xc0f922c4c74,0xbfedbf0a43d,0x29dc878dd298,0x113e3aabd78406,0x113e3b728ebeca,0x113e42fb4b0fec,0x11265e72008481,0x113e3aabd78419,0xbfedbf09d39,0x113e3aabd783ff,0x113e42fb4b0fd6,0x11265e7200845f,0x3bd949ccb8d19a,0x113e3aabdda8ae,0x113e3aac49faca,0xc0f8ce739fa,0xc0f92326a0c,0x113e3aabdda8c1,0xbfedbf6c1e1,0xe04e759f36a,0x113e3aabdda8a7,0xc0f923269f6,0xbfedbf6c1bf,0x29dc8793f01a,0x29e4d7015d12,0xbfedccd596e,0x113e3b6fa2a3a8,0xc0f8ce52a6a,0x113e3aa0540ef8,0xbfed06d2818,0xc0fe3ff3f80,0xc0f8c540f35,0xc0f8c54312d,0x113e3aa02d5b26,0xc0f8c5a52f6,0xc0f86821c8a,0xbfed0467453,0x29dc7be3a2ae,0xc0f8c559f28,0x35cbd7b3aa6,0x1618b73f5f4bba,0xf749c26bf42,0x113e3aa0540f39,0x113e3c47e29cea,0xc10a7ca7a3a,0x113e3aa054605e,0xd382ef71472,0xc0fe3ff5a92,0xc6b769c4762,0x113e3aa0540ee5,0xc0f8c542a07,0x113e3aa0540f23,0xc0f8c540f1b,0x113e3aa0540ee2,0xc0f8c8106b2,0xc0f86a8d046,0xbfed06d280f,0x29dc7c0a566a,0xc0f8c540f56,0x12e663e12621dd,0xd383aab786b,0x12e663e12621da,0xd383aab7cb2,0x87000f472,0xc0fe3ff3f6d,0x86fd607e3,0xc0fe3ff3f6a,0x86fd60c2a,0x8bb8f6767,0x113ea74683131d,0xc0fd852e4cb,0x113ea74683131a,0xc0fd852e912,0xc0fd84ed28e,0xc0f8cca97f6,0x86fe456ba,0x113e3aa02d3ffc,0xc0f8c5a37cc,0xc0f86820160,0x113e3aa02d4009,0xbfed0465929,0x29dc7be38784,0xc0f8cca97fb,0xc0ff8781033,0x86fe456bf,0xe60dd4e62db,0x86f98b607,0xc0f8c541600,0x86f98c158,0x86f94aad4,0xc0f8c54160d,0x863e43dfd,0x1d47aed048,0x113e3aa02d3bce,0xc0f8c540ef6,0x113e3aa0998dea,0xc0f8681fd2c,0x113ef27a8f883a,0x113e3aa02d3be1,0xc0f8c540f09,0x140b1372f74eba,0x113e3aa02d3bc7,0xc0f8c540eef,0xc0f8681fd16,0x113e3aa02d3bbf,0xbfed04654df,0x29dc7be3833a,0xc0f8c5a339e,0xc0f8cc685ba,0x86f9ac86c,0xc100cecd302,0xc0f8c5a33b1,0xe04f30649c2,0xc0f8c5a3397,0xc0f8c540eda,0x86f9ac856,0xc0f8c5a338f,0x863ea5b7f,0x1d47b4edca,0x86f94a3db,0x86f94a3f5,0x85e122ac7,0x1d41dcbd12,0xc0f8d30cb3e,0xbfed28ad173,0xc000bdbabd7,0xc8ba121b0,0x1256f7f9036b6b,0xbfedbf09d6b,0x15e9b28a0f566e,0x198d83746a96ee,0x1256f7f9036b0d,0xcd3e9993093,0x1256f7f9036b0a,0xcd3e99934da,0xcd3e99107d0,0x1256f7f9036b7c,0xbfedbf09d7c,0xbfedbf09d80,0xbfedbf1a586,0x1292b3503dc7cd,0xcfdb12e5533,0x1292b3503dc7ca,0xcfdb12e597a,0xcfdb1262ce0,0xcfdb12734e6,0xcfdb1262c6d,0x9162ac563,0xcfdb1262c6a,0x9162ac9aa,0x863e43748,0xdfc8c3c1afe,0x1126d379528f3c,0x1126d36da22262,0xdfc8c3c1b03,0x1126d3794c6d70,0xbff2dcbcb60,0xbff2dc39e56,0xf8546b60cde,0xcb7025bfaae,0x1126d36da21e18,0x1126d379528b0e,0x1126d379bedd2a,0x1126d4400bce3a,0xf8546b6112a,0xcb7025bfefa,0xbff2dc9bbd8,0xbfedce1ca16,0xbfedc672a72,0xbff79be5ae0,0xc07d4dc2efe,0x1200f72ed1e2,0xbfedbf1a418,0x1127d681e9162a,0xbffe2fa5bca,0xbfedbf14004,0xd2ba65263de,0x120358187e82ca,0xc996bc867fa,0xeef9f434ca52,0xbfedbf09d40,0xbfedbf0a44c,0x11265e720088b1,0x11264dc4936614,0x1132400938abd2,0x19bc6f1b5d8816,0xbfedc00fa22,0x11265e7acf0e68,0x11265e7acf0e63,0xbfed914ded4,0x11265e7acf0e52,0xc073432b2f2,0x1200568555d6,0x11264dc4936ea6,0xbf67df71346,0x11efa049b62a,0xbfedbf0a461,0x11265e720088e7,0x19bc6f1b5d8dce,0xc072b6e672f,0x1132400938b1a9,0xbf67df71084,0x1132400938b1d1,0x1de1e4eef90e,0xbfedce1ca1b,0xbfedc673198,0xbff79be6206,0xc07d4dc3624,0x1200f72ed908,0xbfedbf1a41d,0xc00e9fbe933,0x1127d681e91d50,0xbffe2fa62f0,0xd7f3b4cc1f4,0x13785d9f64d8,0x120358187f25c9,0xbfedbf14009,0x120484e2e049a3,0xd2ba65263e3,0x120358187e89f0,0xc996bc86f20,0xc996bc04216,0xc9971987884,0xeef9f434d178,0xbfedbf0cc38,0x863ec9308,0x863e465fe,0xbfedbf0cc3c,0x869bc9c6c,0xbffa2b000b3,0x11265e720abcc0,0xcb6aab0ca23,0x11265e720abcbb,0xbfedbf0a445,0xbfed0508d2c,0x11265e720abcaa,0xc072b6e614a,0x12004dc1042e,0xbfedc693cdc]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelNA s13_T 7 s13_d_7_5 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 4408 [0x6d0ea0d8929c30b529ca0d388d29ca0d,0xb1da58a8a588039ca0de9da40d8c19c6,0xc0ad2d0a319c0ad2db29c12a1d2d0a58,0xa1ba439c3709339c0a0a039c4da0ae19,0xbad9ba0aba0abad2dd90abad2d29ba5b,0x29829cd9a2dd90b2ed90aba139c6dad9,0xd9239c69daa2dd9d9419ca38cd9a2dd9,0x2d4b39395959e98539c76746a9d9339c,0x944a9e2d639c3959497a7ce2d49539ce,0x2df07c89f19ca9444739ca96591b70e5,0x19c46a98939ce2de2dc29c6839c5959e,0x5941d0939c790db390029c99b38c996f,0xcfa269595941d7a60b39c4949659619c,0xa09c3909c3959e99919c38c9942d2a39,0xc124c59f39c99598d39c49c39c3959e9,0x9c6999959994b3939594b39395999b09,0xe2d49d39ce2d3939db39db995959e9d2,0x39e98049ce2de29c48b5dde2d017cfaf,0x39c19129cdb0e39249ce93909c594b39,0x8449ce2df29ce2db39c349c117c5959e,0xc1949191959591949649c49333194949,0xc1b9919129c3959e919ab59593649749,0x59449c5941d59db3939e9db395959229,0x39c47b59329c5941d217c59c09c5941d,0x941d19597b4b3959359ab59849c59590,0x39c6e99959990e5999224c5941d049c5,0xc9942d192b149c9942d991b2e9959591,0xfa99849c99239c69e942d9999d09c324,0x1a55d69faab6969fa7b1a1af91af943d,0x1a1a849c339c6981a719c1a55d1ae09c,0xc1206e2d5b439c6892a944a9006021b7,0x9c548c1045c424c34d61c91949cc9424,0x49c69d49c6c9c9843c044c49cac8c8a4,0x949cc9aafc900c952db49cc91888888e,0x59c145c0524c633c559cc9e35c0524c8,0x221445e49c1888888759c0648c236d06,0x61221f59c112759ce59c20215733c269,0x8c1ba115833c69169cc91a9a9541069c,0x9610051618369c1269c16621c1859c84,0x69c16721c1959c948cd911c915f49c1c,0xa48c933c39059c73f611869c18669c15,0xe0d591cf99c5fdb39391cf8888cbb59c,0x4a900887b1b269c6821cf59c245c59,0xe69c1160c59c100a33cf91259c100010,0xc2207a02cf359c93f2066c96c96179c0,0x59ca0f1e269207b1b369c620202cfb33,0xd59cb48c221a824cc33c77dfaf9824c4,0x92600069266000421ec91287b1b469c6,0x2022660002226660c90c9c92608279cc,0x79c596679c701c2266008479cc9c9660,0x579c9959999959e0de0d5981b479c593,0xc559c979c258c8979c20990e59e0d659,0x717c659c0b8a79cc79caaf52d358cb79,0xe79c0817c489c008888f79c2e069e79c,0xe4d126088689c222e02589ca24c458c2,0x9c52db89c692a89c52d989c42759c52d,0xc917c24be35cb24c2252d88d89c202c8,0x22888099c0201e20d48c691e238d0089,0x188499c1c9558cda959cc24cc91601c9,0x9cba689c658c0ae48cd9cc8cdada189c,0x9c91758c289cc99c2b68888799c61bd8,0xa59cd24c69f99c839ce99ca944d99c65,0xb799c61be89c59789c858c59f48cb17c,0xa9c04a9c659889c058ce9c99c2b68887,0x8ce9e9389c39c17cb59ce24ce0d73f65,0x52d0452d400884b6b899c61bf89c99ec,0xc6399c00f9fc8cd17cc59c94d1023d00,0x93f623d06aa9c6aa9c669a9c03b6b999,0x2692203b6ba99c62000221e02f24c81d,0xa158c77d77d489cf9d59c3cf22da0f22,0x692660445043c1283b6bb99c622958c1,0x1134c6c90260ba9c112589c02605e33c,0xba0aca9c6ba0ed9ba689c0ad918b0ac9,0x59349c5959da9c889c59839c6c3dd9ba,0xa3f990e59ca9c6590e9959ba9c234c99,0xe9a71d8b89c0e9a71de59c88ea9c153c,0x8b9c71d888882b9c2e9a71da89c1b9c0,0x8b15e4d169a1d0e4d9b9c1541e4d9a9a,0xdcb9c111e4da1dbb9c16b2b9cd91d911,0x410ed9a1dd9d89c3b9c8b11a1da1d1e4,0xc9c394439e4d1a1dd9fb9cd98b18db9c,0x9c5b9c394b9c39d0d39c4fa7f69d0d00,0xc0e3982c9cd0d1c9c39db9c99d0d99f8,0xdb0e99d0dd0d99f59c0edb99d0d994c9,0x2069222020d0d995c9c9939392bab9c4,0xbbb9c40228b9c7a7a2220e7a353cae1c,0x96c9c1ddfc91334c22c90227a7a2b0b2,0xad9da8ad91d9099cd9cc8c768cd9d91c,0x27cac9c629c9cef0c0ed987c9c6d9ba0,0xdc9c99998bc9cdb99299c99ec8c868c0,0x95999dbdb9939127c99745c99c5f434c,0xc02d12e04a900ef0c00e995b7c9c6995,0xb8c9c60043d399c02dfc8c227c43d845,0x90d9c6fc9c0054968c1151e143d002d4,0x2e0c9d45c51e040c9582d9c111d9c116,0xd004085d9cc950004d9c00a9076d0d8c,0x34ce0d1f1c2b1d9ce0d1c911c97d9c76,0xd9c59e0d399d9ce0d8d9cb7fe0da68c5,0x45ce0d569ce0dd1fdbe0d99e0d59e0d6,0xd9c5111dd9c51454088ad9c1ab9ce0de,0x83bad9c194d19b194d1194d094d194de,0x2d81dba369c6ba669c4cf681d05c9116,0xeb81d81d2f1c281d0081d7a2d9c81d5d,0xd690b2bbd9c1bb9cc68cd9f45c0a834c,0x222d7d9c1a22df93d9c22da1da1dd9a1,0x9c1d68cd9769c22d934cdb22d22d3f1c,0xe9c12e9cf68c151e68cc9c95c9182bcd,0x9b117e9c9b1c9c91185e9c114e9c1113,0x9c95c9c95c9ae9c9b119e9c018e9c1da,0xe9c5dac976d1d8c0a499cf68c5be9c5c,0x9c76d0f9c0add9c58ee9c050a6c9c58c,0xa13f9c61d9ba112f9c599c0ac9c9151f,0x1dd9a1dd9699c078c048cb5d5ec9d91b,0x1dd97f9cd96f9cb5d84f9c2c90ed90ea,0xb4e9ce0dd9af9cba9f9c88b18f9c1c9a,0x6d3d8cca9c899c278c148c178c90d4b8,0xd8888ff9c90def9ce0d88bf9ce9db9c6,0xc90d66d5f9ce0d3f9ce0d4b9e9ce0d66,0x850ac90de9e0dda40ac66d7c9c66deb9,0x194d190ac8ada0e8b18a8b1180ac66d8,0x10a8c9c7cf4d8c0a999c16f9c94d194d,0xc0acba1c9b0ac7cfa0ac0a8bbf9c41da,0xad9d9baa99c0ad9ba81d0ad9badadaba,0x9badad2d0ae0acbad0acbad90a60ac6b,0xc0a33dd97f9c81d0f9c0a81d5e9c81dd,0x9bcf9c681ddaba0afb9c33dd95d8c478,0x1da1dd9a1dd9a1da1dd9f0acd9a0ac0a,0x48c32dd922d5bae9c22d6e9c22dd9d9a,0xb0ac32d9bdf9c2a1ddad9d9b99c578c2,0x1044534d1c78cc7f101ac39e0df0acd9,0x1b01ac811ac1453c111678c115116916,0x31ac13951ac288c3939d78c3941ace0d,0xb5ddcd8c7b4a9c137c553c5f1cf9881b,0x9ce78c3b61ac394b394b39891ac8f9c8,0x8c237ca34c699c9ca94461ac659c915a,0x8c1ac349c9f9c60c9c59c99cf78c5977,0xd0d81acdb9902ac119c59592b2b71ac8,0xdb34c69c9c04412ac6999c91dd8c088c,0xac9cd0d996d8c99188c348c878cd0dd0,0xb2e3942ac40978c0d0d822acd0daf9c2,0xc337c653cb0ff922ac0c1ac94d152acd,0xac59019c6862acbf9ce992fed8c596a9,0x1d92ac592a9c6597a9c596d1ac7ae982,0xc753cb3f232ac07a7a91ac81d11ace94,0xe91c9c99fd8c488c59a78c21d437cc34,0x2d21acd0dd0d99d0dd0d692b62accf9c,0x78c51dd34cbafc3f2e1ac1afaf9a1ac2,0x393981b72acdf9ce9998a9c588c448cb,0x69ce34cd2ace0dc2ac99155c59969c4b,0x3ace0dc2ac88e2ac8d9c1db2c9c355cb,0xc9c9933ac5923ac4b3939e0d455ce0d1,0x5dd884b2bd2ac3e398843ace0de0dc93,0xd9c40e8b5ddbc9c5dd737c555c9bc69c,0x3ac39d3ac4b3939c3ac5dd8a3acff9c9,0xac4b393900ac059f3ac59db39837c59e,0xc5973ac99cc9cdb393973ace0d969c04,0x4ac10ac839c82ac4c9c937cf34c5914a,0x964ac5954acd69c044c99597b83ac882,0xd155c990e5920ac65974ac99590e995,0x4c99d0d992b93ac59cc9c4b393984ace,0xc91d0d894ac30acd0dd0ddc9c0ed0d14,0x88c39d0d39e0d41ac69d0d6839c04439,0xdb4ac3940acdb99d0d59119c51ac392,0x2ac39d4ac39db0e39c4ac3939388c39d,0xc92fa37c655c59e69c92f94ac59cb4be,0x4ac92fe4ac5950acad9c439db3959ec9,0x4c597ba3ac9959e97b59e0d590a9c59f,0xc5905ac59995960ac6590e9959f69c24,0x4ac59b3ac21d4bf2ac9959e941d5915a,0x9595c9c21d99b37c755c59344c21d99a,0xd9925ac99e4ac5970acbd9c6b4ac7b5,0xac51d4b03ac9999d0dd0d99d0dd0d99d,0xd0de99999079c074c444c51d992b2bc3,0xa9035ac0025ac99f4ac51d80accd9c2,0xc51e0a00c0e8c0094d855c500094d51e,0xed0a9055ac2e045ac2b00c4ac42acdd9,0xaced9c2e0f943d00f943d43d00953ca,0x5ccafc0f0007a8e043ddb00d4ac52ac9,0x62aca0acfd9c604002d1e8c02dd37c95,0xf943df943d43df9faf9f965ac02de4ac,0xa179cb53cd7f690efaf9faf945ac7b1a,0xc1af4ac72acb0ac0e9c2f94f91a9a9c1,0x926aa9ca9a9046aa9c0002644cc9165a,0x5ac2081d81d0666260839c82acc0ac26,0x6662015ac81d81d6202207a081d81d7,0xd1ac92ace0ac62224e02844c81d85ac,0x62788c1a44d1a944c44dc53ce7f69ee2,0x9c95ac5a65ac1a25aca2acf0ac1e9c22,0x7fa9c151715d53c899b77046a94fb1ea,0xf71db5ac429e5f0b9c95ac6cd15a5ac7,0xa919c83d18a83d7fb12b9c1b77ab42e5,0xac8a8c5ac42983db0d50d8b1ba53b9c8,0x2d3a5ac62d4ab194194b9c1941983de5,0x5ac41962d393a393a59e95b9c39a19c6,0x6947d7a7a47d4a5a967a7a62d39391bc,0x96b9c19447d06ac7a0bd5ac41b00697a,0x9c57d393957d890016ac896a94391b73,0x6a926ac757d3906ac39e5ac47b9c39b1,0xb7279636ac7766527966e53ca92a9444,0x79649493267966a92a94b794446a9231,0x8b1ba3ba3add97fb13ad1b7ba1609602,0xd656ac60d9ba8aba46ac40bd9da1bad9,0xbcb336ac5967d4966ac5967d59ab5967,0x6ac1994b395946ac41b99e93a599939d,0x1267996ac116686ac26679063c692047,0x67988a6ac266679692790794286ac2cd,0x6ac1d91ba1112cd169a1d62cd0412cd2,0x6ac8b11a1da1d12cd1112cda1de6ac1d,0xba8b18f6ac41bad98b1da8b1d9a1dbaa,0x363ce3f69d0d627ac042cd1a1dd917ac,0xd37ac39f6ace999d0d59c6ac3939d0d,0xd5996ac39db99d0d5967ac3939847acd,0x391bd6ac43959993939db39db99d0dd0,0x27979463c0cd66a93e6d0d9977ac4b39,0x472279792b0b1be6ac46797922797922,0x41587ac78902909896a99b9c157db177,0x164d14a554a5ab9cd6ac390d87ac3a5d,0x1a5d71597ac70964d29fb175cb9c1573,0xac3b7ac390ddb9cf6ac90dc5ac3a7ac3,0xdeb9c90dc19c07ac90d46aca0d40d97,0xadd90b3ad5ba40d90d90dc7ac3a140d4,0x3d33dc7ac01d90a33dd5ac33d93d54a3,0xac4938900896a939498b449191b793d3,0x39019a7ac890790cb040e19ab19439d7,0x7ace7ac33921df5ac21d0d7ac7ae9194,0x9f7ac1949db99593c9c57ac49392c9c4,0x93908ac3494919493a1bdbab19493193,0x19394bb7ac0191939ab19ab19ab19194,0x991d821d808ac21d67d99e967d7b5919,0x265c54d78937391d21d21dc7ac03a995,0x909309354d828ac3330d9c046a930989,0xa968848ac33091d9cfb3593593365c34,0x903e140878ac548ac5096928ac07a3e5,0x9e0f54d89f0d0b78ac158ac1fb138ac7,0x8acf1d68acf0d093d9c1a4b269e0f0b2,0x3686279649493668920409a92709a988,0x1b994b3959599959e935949a8ac35949,0xcb008b49ab46a9197ab499597b596a09,0xc49ce7c465ca5d789b5d40cb00494930,0xc64d00090098906796a94d9c00a5db8a,0x9e8ac35d9c594930d8ac0a5d4cd00c8a,0x19c8ac5959e96d9c5959565c596a3594,0xc1a1b291a1a8929f0df8ac3959596a09,0x87b1a1af8acf0d092697d9c0e1a19de7,0x777191587fb17878988d197046fb1b77,0x4a331b770909ac1537fb13873737371b,0xf0f58acc1d2a112ac2df3f48ac4b4a55,0x3a0d34912d1cd68ac0b2909ac0b29c1d,0xd49ac38819ac3738d9c34933665c390d,0x2d0ea0d7b59333665cfb39d9c59ac390,0x765cc2da44c99c2d5921dc2d19ac18fc,0xcc1d90d4b39a0d389ac393869ac53c2d,0xdc1d29acd0fc1da9acc1d99ac3959ad9,0x3b69ac13c1d865cc1dad0c20dc1d5941,0xcf8ac12d9942d12d39ac1912d0e7b19,0xa55081d2b79acdb3cd9c12db44c12ded,0xd2d0a07905dbb7a0fd9c0a33d07ad2d4,0x69ac1505d965c05d38f82d05d78ac05d,0x4d88ac35da2da2d5b69293dd993d694b,0xd9ac7743b79ac8b535dc44c35d01f1a4,0xac1589ac44b0add9c1512a472971b757,0x32d1af9a2d29e9ac1b29ed9c1b7709e9,0x712a1114b4131d19b1f9ac1140e9cf4d,0x140d2d1101aac4b42a1100aac0a99ac4,0x6ba9ac5d2d28d128d1128d128d1aac1,0x8acf4d2aac32d0aacf91a0e31df92a11,0x930938b9ac291f4dfd0cf4d11f1a55d9,0x30954d83aac3333e9c0a3ba330937370,0x885aac33094e9c40d3698c3eb7c33093,0x188aac55aac50953aac533d80d80d1e5,0x54d0b8aac16aac1fb14aac1d2d2a2a1e,0xcf0d096e9c798c32dd9a2df0d2954d29,0x429c4adb30a30933770989aac09ac7aa,0x95d9bb34a74a7094a094a8baac4a336,0x4a3d9eaac4a4adaac60a4a294ad9094a,0x29c90da21c529c6a6a33faac3eb7c337,0xd2d2a2a1e180baca0d0b6a0940ddaac9,0x90bd92bac10a0bac9bfb1eaac9b1baac,0x91bac209d932dd9d9caaca2df0d0bd92,0xc0a0adb3093ba337709be9c732bacd9d,0x64d70a4b0ace9c09883bac3307e9cdb0,0x8e9c629ca5d6bac3fe7c764d70964d09,0x8889bac0290a0964dfb10a87bacba53b,0x9c6a6a33ebac3ee9c698c337dbac3a5d,0xac6a0940d9bacb21c929ca0d4b9e9c72,0xc0a53bac0f7c80d80d2e51cac89ac8fb,0xac2a1fb11131092cac50afbac0095aba,0x2929a5d3cac10a0cac0fb1bbac19b14b,0x2d5bae9c829c798c5bac1f7cf0d29a5d,0x40d33b5d34a309e9ac881cacf0d09d9a,0xcac34f9c40d40d33898c3fb7c3e34cac,0xa36a6a338cac40d37cac3cd0c3340d85,0xaccd0c3a30931e40d5f9ca29ccd0c6a6,0xad93d0c4ad94ad980d4a4a40d40d889c,0x3d93dd993d998c2f7c80d80d4a80d4a4,0x5d34b0993dd981b2b5cac694a094ad99,0xb31da98cb5d0e2a2931dd93d0c4ab5db,0xe2a31d0bacacf931d31d6f9cb5db29c2,0xd0c2e2a31d31db5dfcacdd0cb5decac0,0xddcacdd0c3b6cac84b092a2e31d0c7cd,0xacd90a3ba363bb31d9ba3e3709331d31,0x32daca7ac350a0a3e370938f9c3380d,0xd39b1ba52940d70933340d3dac30a0a3,0xdac7b1950daf9c40d3c98c1c7c4cac40,0xacc2dd94dac0a33d54a0ea0d5ba40d84,0x30a86dace93c2f4e8cd98c3f7c5cac5a,0xc90d8dac10abf9ce98c90d9b1a0d90d3,0xd0c6cac6aacc1d31d5dac0ad2d12a9da,0xbed291e9b292b6dac39300f5e8c2c7ca,0xc4f7c3c7ced0c7aac12d3dac32dd9a2d,0xbdac3390d3a0d3331b7dacfb3df9c0a8,0x88ddac387ef9c38]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := decSt W_tab 366 [0xbffa2b00c20,0xbfedc00fa20,0xcb6aab0d590,0xbfedc00fa1b,0xbfedbf0a430,0x863f493cc,0xbfedc00fa0a,0x869ccca3a,0xc975bb44e,0xbfed05095be,0x85e1c65ee,0xc8bab5002,0xbfedbf0a453,0xbfedbf0a47b,0x12004dc109e6,0xc072b6e6721,0x85e1c632c,0xc072b6e6749,0x14e6c92146,0xbfedbf0e8ec,0x11265e7200a274,0x11264dc48d6c50,0x1132400932b20e,0x19bc6f1b578e52,0xbfed0467ce0,0xc072b6450fe,0x12004db6f3e2,0x11265e726cd6a4,0xbfedbf6cffe,0x11264e5f6ad058,0x113240a4101616,0x11277a97a0f8e4,0x12c87dd4990d96,0xbfedbf09d93,0xc289db5b84a,0x112793a8fa752a,0xbffb4307b3a,0xcb6b080d7e4,0x11265e7200a272,0x11264dc48d6974,0x19bc6f1b578b76,0x122d27fd16aeb8,0x122d30583482d6,0xbfedbf09d97,0xe92f455053e,0x118c9e4773e72,0x11264dc48d624e,0x1132400932a80c,0x11265e7200a2a8,0x11265e7200a32a,0xbfed04672de,0x11265e7200a25c,0xc072b6446fc,0x11264dc48d4cda,0xbf67df0f17a,0x11efa043945e,0x11265e72008483,0xbfedbf6c1d5,0x11265e7200849d,0x19bc6f1b576c02,0x11324009328fda,0x11324009328feb,0x11324009328fdd,0xc07342c96fd,0xbf67df0eeb8,0x11324009329005,0x1de1e4e8d742,0xc02f512f5a2,0x11265e7ac915a3,0xf6807cdaaba,0x11265e7ac914da,0xbfedc6316e2,0x11265e7ac911ca,0x11265e7ac90aa4,0xbfed90ee510,0x11265e7ac9148e,0xc07342cb92e,0x1200567f5c12,0x11265f15a678ac,0xbfeddaa1e6a,0xbff73ec4918,0x11265f15a67896,0xc07cf0a1d36,0x1200f15cc01a,0x11277a97a71d8c,0xbffa2b0050f,0xbfedbf78590,0xc015043a622,0xd23510ac216,0x131c735d64fa,0xbffb438a84a,0x86483a582,0xcb6b086fc8c,0x11265e7ac90aa2,0xbfed90ee234,0x1200567f5936,0xcb6aab0ce7f,0xbfedbf78b48,0xe92f455098a,0xcb6aaaec608,0xcb6b086fc76,0x118c9e47d631a,0x11265e7ac90ad8,0xc021fbf32aa,0x11265e7ac90b5a,0xfc3f215c81a,0xbfed90edb0e,0x11265e7ac90a8c,0xc07342caf2c,0xc072b6428f6,0xbfed90ec59a,0x866da95ca,0xc94697fde,0xbfedbf6c1e3,0xbfedbf6c1fd,0x1200567f39c2,0xc07342c96fa,0xc07342c970b,0x866da9308,0xc07342c9725,0x14ef875122,0x863e436d7,0x11efa04fd51a,0x43957ec7a,0xbfedca88ea6,0x12004db711e8,0x12004db6fde4,0xbfedcdba84a,0xc08325f95fe,0x1de1e4f144a8,0x85e125009,0x1de1e4f130a4,0x43953fb1e,0xc087b6e3e76]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelNA s13_T 7 s13_d_7_6 := levelStepA_fast (nl := 2594) (nx := s13_x_6) (decHints s13_P 2130 [0x3a0d49331eac38a0dd29c1e30eaca0d3,0xcac90d340d90d85eac8a0d4eac382eac,0xd38eac90d7eac39190dff9c90de29c7,0x4933aeacb7ac3a0d00ac6c0c1e39eac9,0xeac0fac90dfeaca0deeac3deac38beac,0x81fac1940d40d30ac8cac40d340d37b0,0x40ac40d30dac3a0d2e340d313570940d,0x2f4b2b8bddacc2d6ea0d40d3faca0d49,0xb6aa0dc2fc7acc2f9cacc2dfbacc2dc,0xd90d90d33f98c6facc2f84face9a0dda,0x90d8b0cacc1dceac90d40d7fac8a0da0,0x1d90d82b4fac39100f90d50ac90d039c,0xad0cedacc1d90dbfac90dafacad0c9bc,0xfad0c00fbcacc1d0bacc1d00feb2eac,0xcfac00f5facad0c39c1d8a3fac6a90d0,0xd1bac12d3b3b3eaced0cfdac12d6e40d,0x40d50d40d6a40d80ac239ced0c1cac12,0xa33d0a54a5dfacba0a2b0b6faced0c3a,0xc010a33d0a33dccac0a05dd2d0e0ad90,0x2d0a33d0a33d0a33d0a0aa0ac0a8b4fa,0xe8cb40cdcac05d8aac05dd2d0ad2d0ad,0xfacb40c5fac6dac0d2d8a0ada0ab40c6,0x9a2dd9a2dd993dd993dd993d93d0ed9f,0xad91a8c5f7c2cac35d9aac35da2da2dd,0xb0d3ba370986b6fac7dac6993d50dd9d,0xba510bc370900bc8a0a3430e8a2e3db3,0xd8a0a7fac450d9b190ac8a88a31d290a,0xdd9a2d2b32d32d00bc32d291e31d2931,0xacf91b0ac32d339c32d2a8c32d3cac32,0xecac0a20bc88a8b18a31d0e9b12a4b8f,0x1d2d0ad2d9b10a30bc0a8dac430a7e8c,0xa1c0c8e8c1fcac28d128d18b120bc8b1,0xbc9b12a40bc1c0cafac9dac41da1d2d0,0x7e31d0abfac48a0a31d8b18a8a0e0a50,0x4daaacf4d32d40bcfd0c32d30bc8bf4d,0xac10d31d50d31d8a31d6c7cfd0c2bacf,0x4a8c8c7c1974919093ffacfd0ccfacad,0x48f60bc301c333719860bc49490901ac,0x755585054a55a96191973d58f70bcc1d,0x763c117111f917902a1140880bc2fd55,0xc12d191a4b2692912df1df1d890b80bc,0xb490b4931ac8890bcf1d09acf0d721a,0xc86d3490941ac193a1949ab594986d49,0x9539c6c0bcc1d70bc86dc2d60bc19c0b,0x96377627967892046fb09a941d5941d4,0x2d59e951ac395962d3c7d62d4398b427,0xab59e2d6e2d6e2d62d3939590dac4196,0x277c863c022c2d0bc7946739cb0bc159,0x3f0bc39e0bc1dace9991f8c393959e2d,0x62d19419401bc49300e8b41919390039,0x19f0bc62d21d01bc59e981ac1919d0bc,0x6fbab4393cd39014d5901bc3cda1ac19,0x498943191b711bc00377070079b7009,0x11bce44c19892ecb00192dac008906a9,0xc91d99191a1a193dac02691a1a1e0b29,0x612ac1921bc62d1973d3f8c20d20d2f8,0x99e8c5a8c91d91d07a69994a526d99a9,0x6a8c0426d194091d31bc26d4dac691b9,0xc9c7c20d20d790f91b2a1841bc4022ac,0x7a0b4ac20d31bc20d5dac10d1920dae8,0x907921d3b7a062ac5921d07a41d21d3b,0xf8c377ca63c21f82d31bc05d80bc41d5,0x9291d9991d91d6961bc6dac39e9c40c4,0x8c6f7cb63c04f1a835d90bc42d42d6b6,0xb442ac39071bc4949061bc7dac19e98a,0x491939abfb319449194939ab59493498,0x1d19191a52ac39081bc4949019395934,0x5991bc04b393972ac9a8c51d1af942d5,0x5920d0e59c1d4b394b1bc3904594a1bc,0x598dac44939477c41bc59c1bc4b39594,0xc28d1398b1bc394394041d5941d0d1bc,0xdace941dd40c5f8c577cd63c14ff951b,0xd1bcf91a1e20df9594f1bcfbdb0e1bc9,0x7c580ce63c68f1a55df4da0bce1bc51d,0xcb3db9959cb333493361bcadac1939bc,0x59375c3334933b2ac302bc9959359363,0x4949fb322bc3595930312bce7ac37b59,0xdd2ac52bc333ab19832bc49493c2ac19,0x5cc2d32bc99d65c5921d2fd7b59333f1,0x9e2ac4b392fd359862bc19ac548ac347,0xc3575cc1d42bc20de65c5941d82bc395,0xbc51d9942df1df1d191b62bc29ac158a,0xac80b72bc39acf1d68ac303ac12d1922,0x33ac19ab19e93fb33a193a4949191913,0x675cc2d32bc0f0c7b59198b2bc196a09,0xf0cab598d2bcc2d4b4a4999b2bc5921d,0x941d775cc1d42bcf2bc395943ac4b390,0xd12d1e191bd2bcc1dc1d6b4920dc2bc5,0x9c590be2bc1912d294963ac1951d1942,0x3bc1b990eac20e1bcb31926de91949d3,0xf39c975c054c33875c3393e949493191,0xb9919e93fb3875c494919823bc2fd336,0x1d3959591943bc1b991eac6f7ac19ab1,0xbab5943bc41de77c5923bc41d13bc594,0x1d991933bc42d993e1953bc59592eacb,0x9e2d49e2d59e2d53bc1b993eac249195,0x9595eac41b99db39599939dbcb363bc5,0x983bc9973bc393959249c3b52bc99395,0xac40e395999db39db99087cb75c39395,0x90e1939393a3bc99393993bc596eac59,0x5993ac0e1973bc19ab1949b3bc349394,0x187c59b3bc9921d821de2de2de9e2d7b,0x12d51dd8dd8d19c3bc21d7eac7a21d39,0x1d39c3ac51d149c51d19a3bc9951d42d,0x3ac0e0c319154cab1951dc3bc8eacf95,0x75c36a3e94949319198d3bc9eac1e19d,0x5c49491988f3bc330e3acd75c3c21c3c,0x4bcaeac019193ad21c19e9f3ac3fb3c7,0xc254cd3bc59b3bc7b593cd5959191982,0xbc5959beac0ab5924bc18ac387c59f3b,0x87c590be3bc594b393cd4b394b395944,0x1d3e1954bc3959ceac0ab5934bc59594,0xdeac19491942d04ac1e0c1914bc354c5,0x60e19ab1959fb364bc26d491e19844bc,0x4c49191984ac191974bc19591959feac,0x191959590fac01e197b5959fb384bc45,0x1d9991dd3bc5921dc2dd65c26d997b59,0xd7a8c195991d94bc1fac26d91d1991d9,0x1dc1de65c8a4bc395994ace3bc4b3926,0x20d94bc2fac20d20d191e20d13bc594,0xd5941d20dc1dc0bcf920d7902a10e394,0x21d59e9c4bc595920d41d3fac4920d20,0x1d587c5921d5921d41d0e59995921d59,0x21d5921d5959e4ac59d4bc4fac039592,0xc94bc5b62bc41d5941d5941d5921d59,0xac69ac041d39597b59c40c687ce75cc4,0x9991d9991d91d9991d0e99e4bcc40c5f,0x4c554c6bcb5b72bc42d42d9942d9942d,0xab598d4bc6fac79ac6991d3a99e999e7,0xa59c4ac3959f75c4b3959195935959e9,0xd59195959e9359ab59f4bc395989ac46,0xd1920d39597fac43a4b39d4ac395920,0x54bc51d9942d42d812df4bc19aa8c1e2,0x4bc8facf939f4ac51d849c51df74c51d,0xac03939887ca4bc1e3920d0e59c1d59d,0x959085c3e3920d0e5915bc5905bc599f,0xc4e3941d5941d5941d5925bc5999ac43,0x3941d59d40ca87c185cd40cb4bc5b82b,0xc1d5945bc5935bcd40cafaca9ac439db,0xd05bc7e20d59bfac4395920d2e395959,0xbc580c5b92bc51d35bc580c51d25bc51,0xfacb9ac10d20d3a20d3920dd4f580c53,0x22207a081d622c66a93e6e4bc580cc,0x2d692200c4bcb4acdfac81da96020220,0xa44d55d0e1a44d1a44d1a69221a1a0e8,0xc1a3e82d1a82d1ad4bcefacdb01a44d1,0xddaf78f55d1a55d1a44d1a44d1a1a65a,0xab47e4bc61bcffacc9ac10d1a691a082,0x8955bcab4b1d6a9a903c0c0b1d0285c,0xa4cd4cd8965bc00d8ac71bcd9ac35ac0,0xf0d445ac7b1a7b1a1b291a26965bc19f,0x9194b5a3b269292e19ab7b1af4bce9ac,0xdb0f9f91b7073c7b1a1900bc194fafa1,0xf981bc10bc55ac00894894f96a9a90,0xc0f975bc1e03c0c0385c2a410042e0db,0x95bc1a4cd1a4cdf995bc085bca1bcf9a,0xbe01a25bc0aac7b1a4fa7b1afaf91a1a,0xac1e0d6f88f8cd6f097c585c173cb22c,0xaeedeedfaeedf9a5bcd6f8b1bc20bc1a,0x1bc30bc191a4a5bc1afafaf90e1af4d1,0x5d1a55d1a5cdf95cd5cd0ef955df91ad,0x9f955d1a4f9373cc22cf9a5bcfaf9fa5,0xef91473c0042e035bce1bc40bc2aac6,0xdb0f9f1bc50bc0f941e0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2)) ++ ((s13_d_7_3 ++ s13_d_7_4) ++ (s13_d_7_5 ++ s13_d_7_6)))
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := (LevelNA_append (LevelNA_append s13_l_7_0 (LevelNA_append s13_l_7_1 s13_l_7_2)) (LevelNA_append (LevelNA_append s13_l_7_3 s13_l_7_4) (LevelNA_append s13_l_7_5 s13_l_7_6)))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1574 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := decSt W_tab 366 [0x112800497e3ad4,0xc00003367ae,0x11265e72009388,0x124b05b45e2554,0xccb8e7b5c6e,0x11265e720092bb,0xbfedbf09d27,0x1cbfbea2654b4,0xbfedc13584e,0x11265e720099ce,0x11265e72008738,0xbfedbf0a2cc,0x1126a5842857a4,0x11265e722962d0,0x11621179c75534,0x11265e720ed05c,0x113e3aabd783f4,0xc0f8c540ee4,0x1126d3794c6654,0x11265e720092d4,0xbfedbf09d40,0xbfedbf0ae35,0x11265e7200929e,0xbfedbf6cffe,0xbfed0466324,0x11265e720092a2,0xc072b643742,0x12004db6da26,0xbfedc135846,0x1126a5844b12d2,0x11265ea3a84af8,0x11621179ea1062,0x11265ea3a83862,0x86a391822,0xbfedc114cfe,0xc976c073e,0x113e3aabfa3f22,0xc0f8c76ca12,0x1126d3796f2182,0x11265ea3a82e62,0xbfedc135c8e,0xbff01edfee8,0x11265ea3a82e66,0xc075d0bd306,0x12007f5e75ea,0xbff8b4f26f2,0xbfedbf1444e,0x1127592b29c4e0,0x1127592b29b24a,0xc0f8cd6db8e,0xc003d91a346,0x1126d428aaf02e,0x1127592b29a84a,0xbff8b4f2b3a,0xd01e48d4cee,0x12fb06dfefd2,0xbfedc2bdf72,0xbff6265a9de,0x8644a65c6,0x11265e7200873d,0xbfedbf0a2d1,0x1126a5842857a9,0x11265e720ed061,0xc0f922c4559,0x86f94a3b9,0xbfedbf0b55b,0x11265e720099c4,0xbfedbf6d724,0xbfed0466a4a,0x12004db6e14c,0xcbf05ce9e42,0xbfedbf13494,0x12391a4d6646aa,0xc1012c50526,0xdce97180c4e,0x12391a4d663caa,0xcbf05cea28a,0xcbf05c67580,0xcbf0b9eabee,0x124bc291c8432,0x11265e7200874b,0x11265ea98064d4,0xbfedc176eca,0x1127c19e1e83dc,0xbffd45dcf66,0x11265e72008754,0x12a49eb735b06c,0xd0a39db135e,0x1126a58428579c,0x11265e722962c8,0x11621179c7552c,0x12004dc517d4,0x113e3aabd783ec,0xc0f8c540edc,0x11265e72008737,0xbfedbf09d13,0xbfedbf0a2c5,0x11265e7200872e,0xbfedbf6c48e,0xbfed04657b4,0x11265e72008732,0xc072b642bd2,0xbfedbf0a2df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelNA s13_T 8 s13_d_8_0 := levelStepA_fast (nl := 1574) (nx := s13_x_7) (decHints s13_P 4589 [0x548d74d0b4951b7704d5225579574d57,0x9674d6674d6d1d5897d5558d55ab556d,0x66643e6227979a96096674d62227979a,0x9776ad5772279791e688a7d5791b8962,0x90191587771787c5d197719d1757e3d1,0x18b7d0bdb11b77d5d107d0fd1119d177,0x6f0000b13fd118c7d1119156d5e5d,0xfd29d400900acd0000fd9cd10907ad,0xd0fd3e088ccd1890bcd2e060a90f5d1e,0x5a97191587771787e3d19717571757ec,0x949d7d4925d493e3d7373717d3701476,0x6d188d5c6d49b6d778d7191ab58e7d51,0x73737f7db11c307d1c5d725697e3d190,0x2f7191ab588ad51949fcd49d6d493e3d,0x5d4904d49e3d190dd149d59ad4916f72,0xad5e0919498aad4998d49f7d1917d49d,0x9d492dd49191dd196e0c826f6e0c098c,0x747907ad774473dd198879d6e0c09096,0x372e091977fd57786fd77f3df97706f0,0x9899b7e3d7799d15dad1b77e21cb8d15,0x1e1b71b709fb175784dd77899b771726,0x7256978989e3d7e3d7e3d156dd1b7713,0x19fd51757888fd789e3d19e3d79cd1aa,0xd1952f7afd7191ab58add519a9d199dd,0x1d2698b25d0c3d6a9e3d191bd10bd5fa,0xd88d9d1988b9d188cdd5499fd1b798dd,0x94949acd08b47900b49ab44788991c74,0xe149194982bd49db134930b491b74ad1,0xdb0d5a5a8bd7d047901913bd49493db1,0x884a1c19dbc9d5888fdd1499dd1b78aa,0x7898b494929d49269896b09e3d878888,0x49dbcddd2f49b6f49a9dfb34930b491b,0x75d46648da9a91198c6f494934910f19,0x1b75c9126fc92698be7d6656d8e2f700,0xc1982b1c18d74d15c9d49dbddd74dadd,0x6d168f2f1f5d0e5d14188e6f74d884b1,0xc9bdd1c911b8d159dc9c963d24fd18da,0x4ed118d3ed18d9bd118d10f88bd882f1,0x10437f1144779060f18d8813f18803f1,0x12b1c57f147f5133fdb11b71dd189891,0x77175091b7abd77e3d118f9d111919bd,0x880f7191587178722f19771757770f19,0x2dd6a379b78867fcb074167a95096a49,0x5ab4b1c519494a1c49d9d493afd73737,0x90ad1953f190f5bbd498ed71b7191ab,0xd7ccd18a7a7d5da74e09cbd0e09cbd09,0xab20f5ffd3a2f3bfd350d50d16fffdb6,0xffddbd1cd1c563f38ed70909ffd1ffd5,0x8cd494919db149509abd749090b499ed,0x986f4972f491969d4933a19494939d49,0xd0b491e1c3096a49198fd1c3495ed194,0xabc7d39493b58de9494919492e1c4986,0xd86d39b6dd3dad386d3a3a9ad19c6d49,0x1c86d63f3bbd490b4919f9d1986dbb2e,0x5574d74d574d574d55a9565a0f19883e,0xd579d80d80d15d6949d1ed88d5068d7a,0x90f50951ed6ed1ed5b7b3bd1ed0bd580,0x511491b7414070a7f1ed82b2b1bcd1c5,0x1e1a8d110df9110014417901ae1c174d,0x1c1141012b1b73f116bd113f1e6f1b2f,0xdd6bd06d17997d011b7f1de1cd5f1ce,0xa1ccfdd5f6bd1bd12a189d2a2a10d10d,0xda3fd5f3b1bdbd153f1fb16bdd5f6bdf,0xe19e3de3d1980f1ce3d198919fe1c6b,0xdf0df0d9b3fdfa3b209d6919e3d19e3d,0x7bd1f0ca6f19edd19f0d99df0d1f0c3d,0xb0ba7f1f0ca0f199edf0d0ad190919cb,0x61d88c7f4f0c293f1c294f0c2917d1b2,0xed61d1e09c3faa1e0953d69090929b3f,0x988cf1c292961d2961d8c0f4f0c6b09a,0x8202cd1d98dd1d61d2988ff1c4f0c090,0x9609a9a934d6a9a934d80cd4a3c7f09,0x2cb1d8902c698702cd1d0602cc3dd1d,0xf1c34930938818f34dd1dbedd1d2988b,0x4437923d03911cb1d30cddb38212c335,0xd8aadb0d1cdb1df0f1e30eb1d38e0f30,0xd044b0d7900b0d11fb1d3b0f09838fb0,0x22c08f4a8848f5a8b12cb0d090ab44b0,0x1d34930917d49388804fb0d21fb0d290,0xea3246d4b3db311ff7f78f3622c3b3f6,0xe0961d8b22c1e3a22c8988f61d33822c,0x937d95d2e437d822c602c95d4409c3f4,0x909cad09032c37df22c95d448d22c090,0x61d298961d0909aed61d5e098961d6b0,0x4f629a924d61d2988f61d5bbb702c24d,0x9432c61d61d2924d61d8232c24d02944,0x61d298831f24d732c298532c090961d2,0xbb802c24db32c88f2e09aed09095fd09,0x8f24d888c8f09098ced24d8841f24d5b,0x902c34dc0f098842c0ec934d26fc988e,0x6098f8fc9044c966c9a9a934d08f348f,0xfc929851fe1d34d34d4a69bb232c2b09,0x7fc9c984f1ec959dc9c98861f34dc974,0xc90eb44c9c9e1da22c809f858fb1dc9d,0xe1d752cb1d2c9bb54fc9c96c98552cc9,0xe1d88b52cb1dc9c98952cc9c9e1d852c,0x938d064db1df52c361d09b1d1dd1e52c,0xa89432c61d64d044b1d09b1dab44b1d7,0x2c64d2961d752cb1d51f162cb1d062c4,0x34a27d33090b49361db1db1d19f64d26,0x373d321f3bed3df1c69d4933462c3b1d,0x8562c33952c3ab532c33d22c3933e9e9,0xa36a3a62c329f3301c6a862c36a36a38,0xe6a3e22c390e6a3e9e96a6a3e7f6a36,0x373d262c73d301cab74f301c3a3ab98f,0x34d4a4ae62c73d88b62c301c6a36a309,0x80d4a34d34d4a34da94af62c80d64a4a,0xdd4d7babf0f4aff1c80d4a80d79d80d,0xd19f694abb31f80d80d04af22c7a80d8,0x94fd4d849f80d4a4b562c80d4a094ad4,0x9dedb1d34d4ab1d09ab402a0b1d3092a,0x2a442a79002a14fb1d002c2a2aa8d12,0x2ad3db1db52cb1d61fb1df9bb932c2a0,0x42a672c2a02ab1d59f2a2a2b49f2a39f,0xad3f0e2a89d2a2ab1d872cb1d69fff0c,0xc2a2a3b2a7cd02a2ad3dc22cd0fff0c2,0xa2a5b662c2a4b092ad3dff0c82abba32,0x892961d2961d2929972cd3d172cff0c2,0xf0d3ddf0df0d61d2961d2961d298961d,0x22977d69f0df0dcb4b28f401c29f0d29,0x90929bb152c401cf0d29032cfaf0df0d,0x9698b53b0b94f401cf0d295b762cf0d2,0x969c72c2b9b72c0909a72c092698b52a,0x6988d72c56926b0920e7baa096969226,0x4909a72c6e09fb0e09269082cb909092,0x79249bb496649892182c4907944966a9,0x4d6582c49482c49090979382c62282c6,0x47946679a9b72c303093782c2682c797,0x1c79882c0440e79079bb494b3090979,0x2c2496a9c72c234b3093982c0e793337,0x389a82c222ea269230d2492030909218,0x6282c622266c960c95bc9c92b82c2233,0x9660279662666441e644662266790796,0x8926b0909690e092266790668c82cc9c,0x2c279882c22182c2669090920e09fb09,0x979e82c2079426669267966a96969a8,0x79382c209501269192c7922268f82c09,0x4099bab4479279796796a9701c292c3,0x93279701c7979392c64d79089e82c279,0xe933369592c0701c090b49492c336fb0,0xc339c82ce8d35936a33582c31be9379f,0xc3992c6a3892c33e9338692c3e933f82,0x96ae9e9d82ce9e9389f6a36a0ee93a92,0x6a3e9e96a3a9359392c3a3092c6a6a33,0x2a790479000790790790c92ce8d99f59,0xb82c7979682c797902a082c2a07cd02a,0x7903b692c2a2aa907979192c7979012f,0x29f0d26922890e692692269d92c12f0e,0x22691a982c22782c226929f0d6977d69,0xdd92c1a222693b792cf0d29a96922fa2,0xd881f44b0df6ddbb0d7ade92cb0d86f,0xb4464a2ca9f6db2d82a2c1e41a2cf6db,0xb2df6d8a2c47a2c4489b2d85a2c4409a,0xc95fa2cb2d44ea2cf6d88889a2cb0d44,0x4660b2c66636d622244a9636d66636d6,0xe6881b2c54489626a94ab466261e4224,0xb2c4467b2c285b2c446a9fc97fd22441,0x474db2c244cb2c688c9feb4462a94428,0x7479091f7899b775b2c276981f7899b7,0x2c2c1b7729b1f15a1f12e1b71b7fb2c0,0xaa56970a2caaaa78989f3d7f3d7f3d15,0x2c504c2c17573c2c789f3df9f3d7b9f2,0x91bb58c2caaf9faa5f9e9ff3daa6b15c,0x2cc3df3df96b1cc2c5889c2c7aa7f3df,0xd5c2c09b1b769c3d667947946679a91a,0x3d7979fc2c044790af7979dc2cc3d036,0xa2cea4983d2c2b48b42d2c0e7980d2cc,0xe9ff3da1fea31b789f3d8b2c2ea6982,0xd2ceaa4ff9f3dea3dc2c6d2c05d2c479,0x52e4a9447a2c44f3dea8889d2ceaf3d8,0x8db0af7936d0c9f9f50905c97936d0c9,0x88fd2c544f3d0c0d92d7936d092da4f0,0xafc9b8d4448a2c443e2c92d2e2c036d0,0xb4492d7e2c92d8d2c85e2cc95bb1fc91,0x8a70e0904e09009092af92d88888e2ce,0x10d2c550d8a8a76b1b2c8a5da79a2c8a,0xb1901c58e2c8afd2c8a5901c9d2c8a8b,0x95af901c8b10f2c583af8a70909901c8,0x9499bf983f2c0347901b72f2c398b443,0x2c3936adad19396b2b2c39e98aa2c393,0xd9e2c390e2c16dbd2c0e3931d2c45dac,0x9f2c45d6a87f2c0e39b4f395b3af3916,0x3a0e396b3b2c3939db3916d8af2c3939,0xdae2c391e2c39396a7b2c2c390e6a45d,0xcf2c45d4af6a3939093916d393916d45,0x36d0079079a936da90679df2c16d3939,0x80d080d5697a7a5ea2c7a7a507936d0,0x5090a01c07aa01ccd2c07a7a80dcc2c5,0x9f3df989f9ef2ca01c7a05b3b0f2c57a,0x2cfafaf9f9f3df9f3df9f3df9f3df3df,0xf0dfaf0de1ff0d99ddb2c2fafa69f9fa,0x9f92affa3e2cfaf9fafaf92d2ce1ffa,0x1291291faf9ef2ce1f5b3b5aff0dfaf9,0x9129003c84d0909ff2c09b91b9331c14,0x3c16b0984d092912984d090969097afb,0xff2cae0984d290909603c1503cb98820,0x4900497908919703c4900449679a9009,0x3c0a03c49903c49090901790803c0019,0x4790003c84d3ea3093d03c19c03c0b0,0xd32698afdb334930d30d09093703c349,0xaf1000444c9184d38013c33389f03c84,0x3c060a90444111c8af1e0803c0044c97,0xaa2e09513c111c1e0448313cc911e021,0x703c101790090984d0e098984d6b097b,0x17900679a90213c0029f03c84d613c29,0x9b13c1a13c0913c08713c09090010089,0x91e3d13c090b49c13c330479009384d2,0xe9313cf8d36a33a03c3ab593593303c3,0x123c33393431c33023c38e13c33713c3,0x413c4b393403c6a396a6a36a3223c6a3,0x6a30933a3813c6a4b3959431c6a3e96a,0xd00a9065e0523cf8d6a3423c39323c59,0xf013c00b03c0004a503c80d080d04a80,0xcf5f1e03be13c80d4a09000913c000f5,0xc03c0002a603c1002a14406e404623,0x1e03bf13c2a1ab400a13c4e0411c113c,0x2984d2984d2984d2984d2929723c411c,0x7b1a531cfaf0dfa29f0d29f0d84d2989,0x1b27b69f0d513c1afaf0d29d03cf0d1a,0x69f0d29723cfa623c1a3b023cf0d2909,0x3c7771319717572f1c717578823c7172,0x92988fd729b23c2987d8823c7e3d15a2,0xc29c23c10e293c2c2987d09290989298,0xf23c6b09092929e23c11b253d6929d23,0x61d8929292b84dd298133c29033c2929,0x33c87d61d2961d292991f2987d092989,0x3c629a9a9833c87d2961d733c61d8883,0x1d8b33c87d89290909b32cab02944893,0x2988143c87d043c2988aaf292961d296,0x989289253d6978b579553d6978b561d,0xc22543c556b092522443c256928b5092,0x6669227979a968968966653d68b52643,0x979a960966646621e6692797966743c6,0x7c43c2769b43c726979791e688843c57,0xc15e43c1f9717573f1c7d43c1757b23c,0x291d43c17790291f3d15053c77729f43,0x91153c291291fb1098918914c2c17291,0x89000fb2c00029129118c4f116bfb126,0xa91e02984d00453c2e02984d1090890,0x25d84dab3e088553c1890090084d0006,0x3c27269c7f9fd0c3d662baf276a9333c,0x122b53c2caf6953d692b95c2c0920995,0xc114472163c2288e53c89d53c222c53c,0x5f1c1fb17b6b1704417908433c149263,0xe131463c891363c2169fb316b11b72c1,0x298763c704790633cd7d4ad18563c3,0x5a5a09b9098963c7b9aab92f0cb0f9dd,0x9173c5a073c269888c63c5ab63c1463c,0x8b8c23c30988f09873c35a88888273c8,0x3db3f3a9d3a73c093eaf31b8b443cb3d,0xaf3c73c3b73c3003c34ba1fc72c3b3db,0x83c3283c3183c3888d73cb3d8b63c38c,0xc270445662a9a91b33ce7d88483cb3d3,0xc27b9f9faa522253d691c0fadd662783,0x2169d73c2983cd63c253d69209209883,0xc1bbf23ca6d122d4f288b83c89a83c2e,0xc2caab1f1d7fc9bdd162f83c10144f43,0xc63d2193c8e63c1263d222093c17af18,0x20bf188493c1393c12293c2263d12e73,0x757297091b771269729899b763d2893c,0x98950d72915993c71f73c29717572971,0x2952f709f0dab074167a95b93c7a93c2,0x50d2950d7203c19c2c7d72c565d7cf1c,0x8b56bb83c529083c50d273c1e53c550d,0x950d29f93c1e93c58c93c50d79b7291,0x76b2e091a3c0e0920e090a3c0e096b09,0x3c1f53c5553c18a7843c5da7aaf29b6d,0x50d76b092918b56bc83c529183c50d37,0x29497a3c76a3c50d295a3c11bf582a3c,0xc898933aba3c1269090919aa3c788a3c,0x196dd653c39943ce98cb033cc6d49a23,0x3c60dfb3303cac2c79f60d8df1c6afad,0xea3c3a88b4b5b593c3a383c3a3db3b06,0x43ce960d0e3a885b3c60d4b3c6a88888,0xc6a7b2c2c89f6a60d60d3bc4f394b3b5,0x3c6a2b993c892e3a7bd83c60d0e3a403,0x92692696922a969623a3a888b3c60d3a,0xd0bd50353c7a5eb133c88d5696953d6,0x5ddb663c6915d69503c80dcc2c5ff1c8,0x81bab6b1bf5e93c589696915d69483c1,0x3d6911eb3c09fb1db3c7141407015d69,0x6b11b91002c1001441790243c1810d25,0x3c1110d10bf1d4f1db673c1f91603c11,0x11c3c13d10c3c6b1fb3c1410110d0b9b,0x1d3f2a1bd179643c01fb233c06d1110d,0xe10dfaf10d163c13d0e10d082c2a13d,0x69710d10d6bf13dbb6b5a3c1f93c1891,0xeaf197c3c16c3c517578882c3c1aa725,0xc5cc3c19bc3c7ac3c7191ab588c3c519,0xe3d19ec3c1dc3]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := decSt W_tab 366 [0xbfedc176ece,0xbffd45dcf6a,0xbfedbf0a2e8,0xd0a39db1362,0xbff0da6948a,0xbfedbf0b9a4,0xc289db5b402,0xc974b614e,0xc0f8c5c37a2,0x86f98b5ea,0xbfedbf0a2cb,0x863ec5f99,0xbfedbf0a2c2,0x863ec6992,0x863e43c88,0xbfedbf0a2c6,0x869bc72f6,0x1126a5842857ce,0xbfedbf09d3e,0x1126a584287430,0x1126a58428619a,0xbff0da6a2d2,0xc0f8c7ef722,0xc4ea0efc26e,0x8cd20336e,0xd382eff220e,0xbff8576f07e,0x1126d3ab025dc6,0x1126a58428579d,0xbff0da6948b,0x1126a58428579a,0xbff0da698d2,0xbfedbf09d8d,0xc4e3d8bfc3e,0x12475fde9f22,0xbff4818b4e6,0x864380062,0xc28a385de40,0x11265e720eece8,0x11265e722962c9,0xbfedbf0b9a5,0x11265e722962c6,0xbfedc1fa026,0xbfed06f334c,0x12004ddfaa4e,0x11621179c75543,0xbfedbf09d23,0x11621179c75f2a,0xc289db5c24a,0xc0fa99547ce,0xc0fa9913146,0x86fad268e,0x11626d5e3f64de,0xc5ac068acbe,0x11621179c7552d,0xc289db5b403,0x11621179c7552a,0xc289db5b84a,0xc289dad8b40,0xc28a385c1ae,0xbfedbf09d2a,0x4db3557d9cb2,0x11265e720ed06f,0x11265f64873cd2,0x1127b51571cfaa,0xbffcb997dbe,0x11265e720f6f02,0x122135c41bbb2a,0xcae4f92f5fe,0x113e3aabd78dea,0xc0f8c5418da,0x11265e720ed055,0xbfedbf0a70f,0x11265e720ed066,0xbfedbf09d1e,0x11265e720ed052,0xbfedc050db2,0xbfed054a0d8,0x11265e720ed056,0xc072b7274f6,0x113e3aabd78400,0xbfedbf09d20,0x113e3aabd79f12,0xbfedbf0b832,0xc0fe407682e,0xc6b76a454fe,0x113e3aabd783ed,0xc0f8c5c37a3,0x113e3aabd783ea,0xc0f8c5c3bea,0xc0f922c454e,0xbfedbf09d17,0x29dc878dcb72,0xc0f8c540ef0,0xf749c26baf6,0xc0f8c542a02,0xd383aab7866,0x86fd607de,0xc0fd852e4c6,0xc0f8c540edd,0x86f98b5eb,0xc0f8c540eda]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelNA s13_T 8 s13_d_8_1 := levelStepA_fast (nl := 1574) (nx := s13_x_7) (decHints s13_P 4583 [0x3c61d8880d3c87d29fc3c2987d883c3c,0xa87d3c22953d696d3c87d295d3c61d4d,0x3c87d8929aed61dbd3c29ad3c299d3ca,0x3c87d1e3c2988ed3c292961d2961d8cd,0x225e3c22698b56953d698b561d29882e,0x89691e2aa2692692269697e3c2b96e3c,0xe3caaaa7269be3cb922269888e3c5692,0x1fe3c5aaee3c157fc3c7de3c2aa5697c,0xf91bb52f3caa1f3caa5f90f3cf3daa6b,0x291291f3df96b16f3c5883f3c7aa7f3d,0x3c84dad3c297f3c1b91b9631caaee3c1,0x84d12984d12984d27b6919f3cb91298f,0xc84d29ff3c1ef3c18bfb988af3c18929,0x99bf6953d0bb9fe3c22004c22698b6c3,0x4c2e2abfaa226969226969f4f2204c2b,0x6b1269bbfb922269888604c692896950,0xc04c2aaaa69116b16e3c181d3c1b04c1,0xe6b119e04c19aacbfaa9bf1989194ad1,0x14ce6d014c196b1f04c1194ad1194ad0,0xb98214cb9aab92f0cab7c3c4ad196b11,0x85a514c5a414c5aaacbfaab92f0cad3c,0x895aa14c5a914c2e5a2b90bb98805fb9,0x4ceaf5a5a124cb90cfaaf14cb9888ebf,0x8324cb3d6b7b7e3cb3d84d3ceafaed22,0x4cb3d88888881cfb3d84b9b8204cb3d8,0x134c2b91f3caa2253d69cd3c8c3c88e2,0xd0e691cf222234c205fb9aa2253d6922,0x69888434c8969334c222692226926953,0x934c5b2f3caadd3c9c3c26922834caa2,0xb34c2263d63d22cf63d2a34c8714caa2,0x4c7244c2963d2144c2044caa888c34c2,0xc29bc3c70909544c29444c76b1278534,0xdebf1604c5af3c13f3c78e3c565d7ed3,0x1844c58644c2918b56b434c529824c50,0x9f44c50d88c44c65d8a44c50d29944c,0xd6b534c65d50d924c50dbb6b704c65d,0x198554c50d50d88254c65d8054c892e5,0x93a193a195cf19aa854c29b6960d754c,0x4c60d195b9b9e3c60d8fd3ccc3c19898,0xf60d3a19d24c3ac24c198bb014c19880,0x4c3a19886cf60d8b644c193a193a6bd1,0x4cf60d5b9bae3c60d0e3a8825f60d8d5,0x926923a3a88264c60d8b744c892e3a6b,0xdcb114c5b6f3c2e3cdc3c696953d6926,0x6981b6b6b8b844c89696915d69e24c15,0xd4b2153d690e6b1864caa6b1764c115d,0xfaa6b1b913def3c16b1b913e3c189110,0x1f910d044caa834caa6b1f9f24c10d0c,0x964c10df9564cb96b6b354c110df910d,0x3d4e3cec3c10debaab64c13daaa64caa,0xb6b9b944c81e10d3cf10dbbf13dbe3c1,0x202c6920796a9a974d10d10d664c13d6,0x72796688d64c626c64c79662674d21e6,0x7e3fd1d7892baf70794766a97a974d1b,0x2174c6792074c791674d52953c7cb766,0xd774c2674c7974d688374c7274c77916,0x904969c3d6679a99bfc3d7910cdd1dc3,0x74cc3da74cc3d79974c0440e79874c07,0x4c2caf2074cf7fcddd1d25dc74c0e79b,0x2d74cea2269230d874c69490c3d6a920,0xddc2c222698284c2184c2288e74c892,0x26969226930d8cf2a96969f4f2b53c23,0xdd269984c30d222698889cf69289692e,0x84c6790792226600af7966174c6902cd,0x88b84c660279662666441e646622266a,0x2266c64c6797966a02c62f2266790668,0x6888f84c662679792e62227979623d62,0x3d2abfc53c44623db02cb9d226679796,0x4c24423d6888394c44624442d74c4462,0x622200606222096894c6006608fc9d79,0x69d02c46f22660066888acf89626002e,0x646d6969504c2d53c279fc2c092baf26,0x426669267966a969269279974ca92892,0xc3d7912691a4c792226888d94c792079,0x79279796796a92c3d2a4cc3d038d2d1d,0xd279c3d79798dcf79089204479679644,0xdbfd69d1d0d1d66709d1d096a95a4cd1,0xdf53cd1d0d2c09d1d093be64c7dadad1,0x7a4cda6a4c292b4b394c12b4b9cf53d1,0xd1d0ad1dba4cba09d1ddadaaa4cd1d88,0x4cdadaa4d6be74c0aa74c0edaa4dca4c,0xdbae94cd9bcfba494c8a094c0adadac8,0xb4c0afa4cbadada8da4ca9da0adcf50,0x93b4c0c3da9a9e96649a9d1d81b4ca4d,0x84c59b74ce9e949804c3474cbed72f6,0xb4ce9e9da4c192b4b594c392bd84cb4d,0xd8ab4c599b4ca9e9e98b4ce9a9e98884,0x4d904c063c591d2c6a594bf64ce9e9b4,0x9935f59694c39294c59e9e9e84ce9e9b,0x4c591ee96b6a4ca97b594a4c3a590a4c,0x666eb4c06641e6a96609666db4cb4dcb,0xe6222797966e9622279796618f991c89,0x79079022797966e9e96b7a4ca9679792,0x74c79790d0fcfd790479fb4c79000790,0x7901ad6b184c07cd01adbbf163c79796,0xc1ad0e7906b2b6b8a4ca9079791a4c79,0x226928fedd26922890e69226922690c4,0xfa1e2691ac74c6977d691a2d2c22774c,0xd0c4c1a222696b2b6b9a4ca96922794c,0x6623d62224440961c4c66623d6212c2b,0x4489626a92e466263e4227944a9623d6,0x3c44466c4c312cdfd22441e68882c4c4,0x4c44462a9444288c4c4467c4c2c04c36,0x3c08fcf79038b44fc4c244ec4c6888ac,0x790023d01949790448c4c794443cbf46,0x8d4c197d4c00df045f8b44f1f3082d4c,0xc4c24969898b8b48b4e04cfb33349349,0x194bea49874c9d4c08b4790898b49499,0x49bd4c37ab40919eaad4c0e49319eaea,0x138b1331330935b8a3713cd4c0347903,0x4c3093ed4c11df331e13db36b2c4c333,0x36b3c4c8a8ada311e4c30e4c131333fd,0x85d0e8b1d11c38af1f8aa74c350d8a8a,0x11c8b13e4c85d2e4c38a3438a8b1d11c,0xb334934949cb0444979000494934e4cd,0x194945f3949b74c4919496b4c4c4949f,0x4914d06e4c4949319395e4c4931939ab,0xc563c33939314d6a3394949cb0493939,0x4d1e393a1939496b5c4c3939e9493014,0x39397e4c14d39492e4c34491939ab191,0x790e23d00079a923da906790798e4c19,0x7aedf114c663c07a7af0f3bd80d0e7a0,0x7a7a4b1df4007a7aedfad4c00df0690e,0xad1989194ad4ad199e4cedf7a00b5e4c,0xc4bd1cd19f0dfafa194ad8194ad0e194,0x4cfac74c19fc4c2fafa6919fafaf9982,0x4bd8e4c19fa194bed4c4190efaf9fa8d,0x963c2e038f5a763c04004b7dfaf99e4c,0x4c00088de4c0ce4c00be4c00ae4c0fcf,0x7896cd863c7001b7679a904e92c1b70f,0xc01d4c1790b0da63c70077979001fb0d,0x886f4c75f4c701790882f4c006cd1f4,0x1f4c11ffddb0dd7dbf4c6cdaf4c09f4c,0xf5a5aea4930d9f0c04790414c5ab63c3,0xd9f0c84df5a88888ff4c895a269882d,0xd9f0c5a514c5ac63c5a30dae4c30dea3,0x5c893e5a230d30d88fed30d0b0b4ea30,0x8f0ed5a5a75f30d5dfeae05c30d888a0,0x6df0790009a05fd63c0002f4c0790004,0xf00085f00a9a900793e0a909a9b2df00,0xc1e03f4c0044458f82f9df9a3e088802,0x60a9004449a9bdf4c0004449a714ce63,0xf12c66f95f9a1e044888915c1e0815c0,0x9a9b3df08a5f9adbfdaf0bdf07bbe4c,0xa925c0825c0888425c0325c08125c0a9,0x2d4c914c5a073c0ce4cb0d763ca25c9,0x25c008b25c2e042e0125c005a0b40e5a,0x5a09cdf863ce25c0ea790022c76f5a0d,0xe0b45a895a03d4cea7905aa14c5a173c,0xc005a00895a79790679a908b4b85f000,0x790835cb0d5a5a88535c0435c0888035,0x6bb0de11cb0da2f3bb0d007dbb0d0904,0x7ba05c13b0d373cdbb0d096bee4c7b0d,0xb0de35cb0d8888935c29035cacf59b4b,0xae11c83d045cb0dc5f0adbb0d7bb0d7b,0xada0a9b4b7df88a83dabff4c8af1f8a0,0x145c4b0d50d0a4bb25c88a0ae11cbcf0,0x790b0d8ddf83d545c0a445c8a345c0a8,0xdfd14c37f4c21f86f5a845c4439008b4,0x5cccfe99b4b515c62d105c45f39ab59f,0x939f45c5943959fdf888886b145c1923,0x473c6a597b55f4b3959fdf62d8055c43,0x959fdf35f597b599b4b8df4b3962dfbf,0x39355c597b935c4255c3a595bc25c4b3,0x4f7a1c00a9066e0655c62d555c59455c,0xab205c00df047df14c573c009f4c0000,0x5c47d1e08b4b7ba35c4000435c00047d,0xf673c00af4c00014fb2f4405e4044475,0x7bb35c4400535c4e02adab65f002ad0c,0x893e060a9040009000855c2ad1e08b4b,0x5c007d4c00057d124c773c1e068f96f,0x7d1e08b4b7bc35c42e0825c1e057dab4,0x1a7b1abf0c522ca6f5a5a898e5a955c5,0x9df1afafa8d4c7b1abf0cf0d1a9b0f4c,0xfa755c1a8b4b7bd35c45a21a691abb4b,0xffb349b55c493a55c49269955c1a855c,0x349e55c19494df284cd55c49c55c49ea,0x65c3a73c61d349b55c493198f55c4949,0x8f61d33ea269db3605c384c389265c31,0x2665c46d3bc55c61d8465c1e3365c898,0xd2228924979765c46d6949324c2b73c,0x622cb6f2b65c2288865c8922ea226923,0xa96896646d66922799b096c65c6646d6,0x888d65c7979a96266646621e66927979,0x175c24969424cfb334934926979791e6,0x5c0e493ea194bea8cf275cea49765c49,0x524c5ac73c3475c5d2c3bd55c19ea37,0x26988575c2e5a895a4930d275cea4979,0x6d2c00078fd2f5a88888875c895a5a,0xc1e05a0b4089009d4c0000e5a090e75c,0x5a3e0888085c8905a005a00060a90f75,0xa946d1cf2d73c2485ca4f246dc9e7d5a,0xd2df22246d662585c24900575c4662a9,0x85c288685c891e246d69691e249fed30,0x8af8d2ceaa22c10fc9365ca6de55c229,0xf75c08675c4ea22cf63de73c63d2a85c,0x63d63d263d222d85c88b8df4cea628ab,0xb490963d2595c2495cea88888e85c222,0x309b6d37898933795c324b349695c370,0x85c3d65c33183c50d339d2c3f11c3309,0x95c309350d8895c33e85cdb3a05c9cf0,0xc8a34b865cda30e50d3c95c3b95c333a,0x685cf11c0e50dabff4c36be74c37b875,0xd88f95cf11ce95c3d95c38931e50d7b,0x33492a5c19494bea269898b4949350d5,0x5c1949c05c784c975c49965c49a24cfb,0x9521c893a490b495a5c31983a5c49309,0xad2c3521c3493a7a5ccb08b46a5c649a,0x49bb005c497bf74c493b24c3a283c3a3,0x95c38b49193a193a8b785c521c3a3a19,0xa269898b494933a19888a5c521c3a49d,0xf65c49c24cfb3349349892a5c19494be,0xc493295c3a1949105c49084c49285c49,0xea5c49da5c249421c893a49493198ba5,0x3c3a3bd2c3421c6a3c6d498b49fa5c19,0x21c7ba75c39494ba65ce9493d24c3a38,0x421c3a49e95c38b49193a193a9b885c4,0x96946d6926922a969626923a19880b5c,0x5d013ccd2cb22cc6f80d465c88df55c6,0x5cad4c0b75c7a375c69e24c15d483c1,0xb1b3b2b5b895c89696915d6915d69ab2,0xea6b5c4b2b42b4049035b5c15d6981b3,0xf24c10d583c113cea2a1810d246d69ea,0xaf910d5dfea65fea30d00c75c44ea790,0x5c10d0b6b7b0a5c10d10d495cea985ce,0xddbeabb5c1fdea89b5c4ea08b5cea7b,0x10db82c1fdc22cfa1c2a565c06d065c1,0xd6b184c1fd79b65c01fd10d3cf10dfaf,0x10d10d4b5c1fd4b0b4b1b6b995c83e10,0x56660842c692a9445446a9a90cb5ce2f,0xc7260688eb5c62260066db5c06026660,0x7892783c7a901b744a9f6a9081c5c1b1,0x2485c01636d02883c70076c960942c5b,0xc036d6885c5c74c5c701731c603c5c60,0x46a9a9026db5cdd2c60c9e2f9c5c28c5,0x88ac5c6226001e60006660692a9a9044,0x983c0ed2c2b623d03490931b1c492606,0x585c49a9a923d048b447c4c6a902234c,0x3d0dc5c623d024906df0496a84c60892,0xc023d61d5c490d5c49fc5c30ec5c2b62,0x69220244427938d051f2b1c3d5c22d5,0x27920444a946920ec5c24d5c4427938d,0xf0c6064f3b1c2692044208885d5c8902,0xef0c638d069334c2a83c2092783c20e,0x2a9089226604246a90260269222585c2,0x9a9daed5cc926922dd5c0268889d5c00,0x9dada1c920f69c9667092b090054661a,0x9c83c092b094bfb5c7c9fd2c8a5c9dac,0xd5c292b5d5ca1dda15acf302fb84cdac,0x95e5c0ac94e5c0eda3e5cc9880e5cdaf,0xc7df88ac84c0edad97e5cc96e5cba09c,0x90a6d5c8aa1d3edad9685cbcfba3bac5,0xcbaae5c8adada88e5ca9da50dbaad5cd,0xc044fe5c66ee5ca9a9e9c98ce5cd9be5,0xc0e2cc82ce974f2ed693f5c6649880f5,0x8df59515c39e84ce9d84c0ee9d1f36c5,0xd5cd0d0ee999885c35f59ccf3bcc5c49,0xf5c399f5c0ee988884f5ce98e5c192b7,0x91e2c39d82c0ee9998df5c598bf5c59a,0xd5c39d0d3ee9994cfd83c6a595b0c5c5,0xf5c39e9e98bfd5ca9e93a59cd5c99598,0x6f404a91e4a9a93e404106c99006c59f,0x7900043d834cd4f008c5c07900061fe,0xe5ca9400dd5c07900043d985c002d5c,0x6466306c66609666206c43d1e09b8b8b,0x660622202e2c06606052ce9d89666a96,0x669b8b8b1e5ca9602066066606622000,0x2c7bd228969226926926926922692200,0xa2277d69229c5c21a3e2cfa2277d6915,0x8b8b2e5ca96977d6969223d5c29df1af,0x1a90441af18406cf2f122206cfa2699b,0xdf012093c16c96001af184fc9122f83c,0x6c1906c1731c620806c12a85c68606cb,0x26c960c90c9c9f06c2e06c6d06c088a0,0x9c966116c21e60202266016c66600022,0x9f8bdc9516cf2f416c221e6008216cc,0x616c0452d2a34c193c68606c05e2c52d,0x6816c6025c0a5f052d22c85c716ca9a9,0x26c088888b16c6a16c20916c52d2d85c,0x6426c66606e2c0452cc8d326c2226c61,0x888526c6626660202226816c60002226,0xc44263d63d2806c444752c9bd221e600,0x63d2e26c244888a26c22263d2916c926,0xc2293c26222f83c207e2cef0c852c3ed,0x4241e26a16c222c85c2325c0ef0c2b34,0xc9c9222622336c0888f26c2660022a90,0x903f121c9c961c9c9536c0c9141436c1,0x9c9493c1c9c9a06c1c918e2c8ac91c9c,0x26ca1da26c1a1de85c8bb16c9b915c1c,0xcc9c36cc9b36ca1d88836c18636ca1df,0xbc16c9ba15c8aa1d046cc9f36cc98d36,0x146cbbc9a1d036ca1db26c8aa1df85c8,0x46c44a46c39c9888646ca1d88346c8a8,0xe2c398952c85ed2d0d8f46c688c46c0b,0xc9badf3939d0de34c593c5bb06c313c9,0xdc26c39d0dd0d8295c85b8f16c9bc15,0x456cd0d88156c399b636cd0d136cd]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := decSt W_tab 366 [0x86f98ba32,0x86f94a3ae,0xc0f8c540ee7,0x863e436d7,0x1d47aec922,0xcd3e999308e,0xcfdb12e552e,0x9162ac55e,0x1126d3794c664d,0xbff2dcbbff3,0x1126d3794c664a,0xbff2dcbc43a,0xbff2dc39730,0xbfedc672626,0xbffe2fa577e,0xc996bc863ae,0x11265e7200889c,0xbfedbf6c5fc,0xbfed0465922,0x11265e720088a0,0xc072b642d40,0x12004db6d024,0xbfedc67262b,0xbffe2fa5783,0xc996bc863b3,0x863ec5faf,0xbfedbf0a430,0x863ec6b00,0x863e43df6,0xbfedbf0a434,0x869bc7464,0xc974b5e78,0x11265e7200846e,0xbfedbf09d26,0x11265e726cd68a,0x11277a97a0f8ca,0xbffa2b000ae,0x11265e7200846c,0x122d2808c0f6ea,0xcb6aab0ca1e,0x11265e72008467,0xbfedbf09d1f,0xbfed04654d8,0x11265e72008456,0xc072b6428f6,0x12004db6cbda,0xbfedbf6c1ce,0xbfedc6313ea,0xbffa2b004fa,0xbfedbf6c1cc,0xcb6aab0ce6a,0xbfedbf6c1c7,0xbfedbf09d0a,0x863ea5b78,0xbfedbf6c1b6,0x869c291e6,0xc97517bfa,0xbfed0465d6a,0x85e122d9a,0xc8ba117ae,0xbfedbf09d3b,0xbfedbf09d2d,0xbfedbf09d55,0x12004db6d192,0xc072b642edb,0xc072b642ecd,0x85e122ad8,0xc072b642ef5,0x14e6bee8f2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelNA s13_T 8 s13_d_8_2 := levelStepA_fast (nl := 1574) (nx := s13_x_7) (decHints s13_P 2972 [0xc06c413cae2c39d0d8888756c398556c,0xc56cd0d236cd0dd26c39d0df34ce4f5b,0x93e4166c4066cd0d88d56c399b736ca9,0x26c43d044c0bf0d06cb52c13f4266c4a,0x366c0abcb9b836ca940336c43d495c01,0x27f2666a9a966566c666c9666466c43d,0x2266226c600022266e06c60be2c0c52c,0x766c6666c62200abcb9b936c6626020,0x7a2144c893c0c1f7ad52c23f26a97cd,0x6c0abcb9ba36ca960e26c7a2595c925c,0x2c60f2263d63d263d263d63d2866c236,0xca922326cbb95ffa2f06c513c2affae5,0x2ce5ff52c33f866c2466cfaabcb9bb36,0x440e0b1e42a4ce5f0e5a0988966c4429,0x1e48948945a5a6c66ca9e5f926c44d5c,0xf5a5a8276c44176ce5f888d66c890e0b,0x6638d66922096476c6446638d6062c47,0xa962644a9489466261e469266576c644,0x3d6a76c44162c57f269664466888676c,0x4888c76c6244a944263d6b76c44263d6,0xd04186c17ab409790164d63d2086c64,0x1d66c350d111fb15b8b1764d164d1895,0x50d118286c291a26c15d5cc76c1676c5,0x1dcf3ad150d50d11486c1fb1164d164d,0x6c8a776c8ada150d50d8a8b1e66c8a8b,0xc3ad8586c8912e50db26c8a6d5c8b1d7,0x6c398b443979064d150d50d8b18b1786,0xa4c67d3a339262cf9d893a986c019488,0x76ce93a3a0eab19076c39f66c3939494,0xa39393b586c193ac26c397d5ce76c398,0xa3af86c3939e86c0e39d86c67d8b86c3,0x976c39db390e3a39396a0e39392c67d3,0x2b286c893e3ad26c398d5c3939f76c39,0xa938da906790790793a3a1e39096c67d,0x915d15d07a80d0e7a19f6ed07938d020,0x2b386c8901b006915d07a7a176c0e7a6,0x2e09cbd1e09cbd0915d697a07a7a4b1b,0x6c3074367a9354d3835c35a4c3090a3c,0x7296c3090954d154d5436ced5c59b719,0x6fb0e0960e09596c54d496c1396c527d,0x266644e622797966696c66da60920e09,0x2e09227979a96668796c0909791b896,0x795c00996c00cd4c000091a3c0901e09,0x96c0909890a96c3e060a90536c1e0a5d,0x3f96c73e96c74909093d96ca5d42e08b,0x6c3796c3296c336a49330a6c31350909,0x36a4c332a3c33af30b6a3363f33fb3b9,0xa34a6c3bbd36a3881a6c636c40d3935c,0xc96c6a6a3896c6ae9336a6c35a6c30b6,0xb6a33a3c6a6a34af6a6a30b6a3a6a6a3,0x7a6ca0d09340d286c40da0d736cfd5c0,0xa5dada5da5dada5da5a9565aa6c40d88,0x80d4acd1c58580d4a057a4a396c580d4,0x3d895ca35c1df80d4a1bf580d4a0f2c5,0x9090da6c93d82b4b1a6c09593d386c9,0x79012a1fa6c1da511309fb1ea6c71474,0x1b35c12a12a118b112a12a112a001441,0xb11b6c141013b1b8a6c31d1836c10e5c,0x102a496c12a2a14b6c13b6cd2d12b6c8,0xa5a3c12a2ad2d12a2adbd110d12a2a79,0x5b2a6cfb131dd2d31d995c8a4cd2d2a2,0xd2950d2950d2989295b6c31dca6cd2d,0x6929596cf0df0d2950d2950d2950d295,0xa2df0df0d299edf0dd96cf0dfa1b2f0d,0xdd35ced4c9a4ca2df0d295aff0df0d29,0x93b1bda6ca2d5b3a6c0929b36c2e5ca2,0xc5f78a3ba4c7da354d3e35c3aa4c37e0,0xc3090954d154d5c36c3e5c550d76b6c3,0xda57e09ab6c54d9b6c18b6c5f96c77b6,0xda54e5cda5d9b95c9b1ba4c7bb6c4ada,0x6c094b9b150d7cb6c4a6e5c78a4a831c,0xe4c10a57e090c6cd9fb6c1da7da58db,0xa58d36c5e5c0a5a5dc95cc5f781c6c0a,0x5c6c090950d783c6ca5d9b10a56e5c7d,0xc3d0c5e099c6ca5dea6c78c6c17c6c58,0xe50d046c7e5c3d0c0e50d045c1e4cca4,0xed309350d50d88cc6c3d0c8ac6c6b091,0xb6c36a350d3881d6c38a8fc6c3daa0d8,0xe4c38da4ca0d340dac6c35c6c3db6c37,0xda0d146c8e5ca0d40d40de95c38145c2,0x6c6a7d6c40d884d6ca0de9340d586c40,0xc6c6a6c6c6aeb6c6a40d8889d6ca0d8d,0xdd6c40d686c40da0d246c9e5ca0d40db,0xb6c80d6eda1e6c40d88ed6ca0de96a09,0x3df95c345c3e4c93dcc6c80d7c6c80d8,0x4e6c93d82b8b4d6ca9da09da93d786c9,0xd16e6c8a8b1dada0e8b15e6c8a8b1fb1,0xa8b10ad2d1dc6c2a8c6c18b112a12a50,0xad2d346c8aae5c8a8b131d0a5c445c8,0xa2a7e6c31d2e6c0a8b5d6c4131d8a8b1,0x6c2a9b6cbb8aae6c8a9e6cd2d8a8e6c8,0xa31dd2d31d1a5c0b4cd2d31dec6c2afb,0xd6e50dbe6c31d3e6cd2d8b6d6c44b5b8,0xf4e4c1b4ca2d9c6cf0d0c6cf0dab6cf0,0xa2d8b7d6c8950d0950d646cce5ca2ddd,0x35ce6c34936a3c3393e96a332b1b4e6c,0x1d3d45c36b4c39a3c31e1c4933de6c31,0x7a3c7034763a97096a388ee6c33746cf,0xd3745c32b4c33aa3c737376a3abd7893,0x862c3f96c71b7f1d1f1d5846cde5c5f1,0x4f6c494ace6c3493f6cf1d2f6c11f6c5,0x949391be95f6c4949196a49349491949,0x986f6c493946c1949e45c497b4c49491,0x4949194933349219798f6ce9e9494931,0x1949ab19ee5c19ab591be949498b4ce9,0x799b096af6c66e96349199f6c1be9349,0x1b896266646621e622279796a92e6222,0xc255c393fb227979a9666e949fc6c379,0x39498f6ce2d4f6c119398cf6c39e9bf6,0xc0e39499b4ce2d854c29f2e1cf98ef6c,0x107c39007c0d6c39a46c39fe5cd8dda5,0xb59491949333494919ef6c3949790493,0x191be9b46c3cd1949394949f45c5949a,0x90407c003f2c00034919498207c34919,0x60a92e019ea5c49044e035cfba3c0,0x7c1942e06e4c491d6c3890507c00986c,0x1926d19de6c19ab19e93a19fb36a3c60,0x55c19ab4cfb319a62c193a194919ff6c,0x907c198707c2d6c19f46c19fa5c19490,0xcb0194a07c619a926d893a1909197a3c,0xb4c193a193a3ad13c4f2c592c26d462c,0x56c3f5c26d3a192a5c197b845c196b3,0x8b07c26d3a193d6c0a6c8919193a193a,0xa007c80d3b1bee6c8ee9a9e96e93a198,0xf2c4b562c2bfd1c6991d2b707c0207c7,0x3bba5c8b945c0b5e4c91d6cf2bfe13c5,0x1d8e07c4d6c1a6ce9e991da86c91d91d,0x1e39217c49393117c48b40b45c0017c9,0xc07c00307c44397902a119317c39e9db,0x39a45c0e395941d15ff13c3939f73ff9,0x5d6c20d39156c394f5c3920d1b5c455c,0x17c41d39398717c39617c439084be07c,0x7c799f6c041d2a3b1bfe6c39a17c399,0xda3c692c41d5b662c3b0e1c10d20d3b8,0xd20d20d4bca5c6b4b4c41d41d20dc54c,0x9b17c20df07c41d6d6c2a6cdb3920d41,0xf6c3a193a193a193a193a3a193a19891,0xf19607c19fa107c29b6942df0d191b0,0x6b5b4c42d19023cb4f792c42d5b762ca,0xc3a6ce919456c6f5c42d8bc45c8e4c19,0xe17c3398c17c3e92fd5b2b017c42d7d6,0x32fd3227c3127c32fd6a027c33a33bf8,0xb86cf1d2fd556c7f5c2fd382b3c38f2c,0x27cf1d88327c2fd4a6c327d3296c3f1d,0x6a36a36a491949727c490f0c6a027c36,0xb3a49827c196a49396a6a1be96a34b3c,0x6a496a30b4919c86c190f0c656c8f5c5,0xc1949d27c0ee9493c27c1988927c0f0c,0x325f5b3c39f2c6a49f27c33e9e949e27,0x49037c19df5c49395919e9e99f5ce9e9,0x19137c59e91be9e99d6c364919d86c3a,0x27c3a0e398337c3939db396a0e39237c,0x992ce2dd8d637c39537c39d27ce2d4b1,0xe2d756c39af5c3939d8d064c6b3c3939,0x7cd8d3939737ce2dad6c5a6c42e39d8d,0x3933cd49937c1939537c39493cd49383,0x6c593cd393164c7b3c6a49a37c33af2c,0x9b37c1919f86cab193cddf5c1b7b5985,0xc19217c49d37c39c37c59bd6c30493a4,0xc247c19398047c19e926d6a193bf8e37,0xc26d3a3a19937c196be27c1926d19227,0x3ab56cef5c26d3a193a3a223cbf2ca92,0x988347c26dcd6c6a6c3a193a19193a19,0x8b493acb08b439649a9e90b4927d33a1,0x5c391b0ee94933a3a3393e96a35f6c49,0xc3193a19e9c56ce9e93a193a49bf6c25,0xb3bcb4b327c6ee93a19647c39e9e9dd6,0xe991d096c91d264c8b3c323ccf2c91d5,0x39555c39947c91d8747ced6c7a6ca90e,0x7c3a39b47c0e39e9db39396a39a47c0e,0xc0e395941d20d5bd37c0e395941d4b42,0x941dd56c39ff5c0e3920d364c9b3c423,0xc47c20d747c59fd6c8a6c43920d0e395,0x1d4b527c39057c39f47c41d39e47c398,0xd41d20d464c4bf99f41d20d547c137c4,0x57c20d847c41d0e6c9a6c4647cdb3920,0xf2cc92c42d4b4b237c42d4b627c6e3a1,0x1e6caa6c893ae93a066c106c42d523cd,0x7a0007a000a90257c6003b1b947c42d,0x2d564c5bf007a049f97f007cd6e01b00,0xe07c2e6cba6c40007a082d3b5c007a08,0x790797a07a07a00366c0357c82d747c,0x40a9082d4b5c82d664c6bf172ca3f079,0x5d15d0e69457c82d847cf07c3e6cca6c,0xf2c94fa7f77d69269269215d6915d691,0x17c4e6cda6c8969a969755c9e4c623ce,0x7b789000090460a90557c00088b947c0,0x66c40444cd5b5c444002adb3c7044400,0x57c4cd4400a47c117cea6c7090044001,0xceb3c444003498900040460a90090006,0xe6c300444001e4196b5c490444003864,0xa90857c00009000757c194400217c495,0xd44400f910d10d4400dedae1c890460,0x317c6e6cfa6c890044400266c4044f91,0xf910d10df910df989f910df94400b47c,0x7cfafaf9657cfa10df910df910df910d,0xaf91a55d472cbe1c2f977d690efaf975,0x206cfafaf9855cfafaf91a55d723cfaf,0x357c1ac47c417c7e6c0b6c4f9466cfa,0x2afb3c1002a15e401e410d4e0957c00,0xc4cd00e47c617c1b6c1441e04cd7b5c0,0xce1c4044b57c03e40410d4e02a000a57,0xc441e0eed89b5c00eeda64c0c3c0059f,0xcd07cd07cd0c57ceed008717c8e6c2b6,0xb5c5cdb64c1c3c69fde1c444b57c4447,0x7c5cdf47c917c9e6c3b6ca947cd05cdb,0x872cb7f5e404441e0e57c0002a000d5,0x17cae6c4b6c441e0f910d00f910d10d0,0x57c55dfac57cfaa57c7e10ddb00057ca,0x10d410d0c4c55dd92c55d972cfe1cfad,0x457c55d157cb17cbe6c5b6c8]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := (s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2))
theorem s13_l_8 : LevelNA s13_T 8 s13_d_8 := (LevelNA_append s13_l_8_0 (LevelNA_append s13_l_8_1 s13_l_8_2))
def s13_x_8 := toC16 s13_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_8 : 274 = s13_d_8.length := by decide +kernel
def s13_d_9 : List (List Nat) := decSt W_tab 366 [0xbfedbf09d14,0xbfedc135842,0xbff8b4f26ee,0xbfedbf09d19,0xcbf05ce9e3e,0xbfedbf09d0c,0x863ec5f92,0xbff0da69486,0xbfedbf0b9a0,0xc289db5b3fe,0xbfedbf0a70a,0xc0f8c5c379e,0x86f98b5e6,0xbff2dcbbfee,0xbfedbf09d0d,0x863ec5f93,0xbfedbf09d0a,0x863ec63da,0x863e436d0,0xbfedbf09d0e,0x869bc6d3e,0xc974b5752]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelNA s13_T 9 s13_d_9 := levelStepA_fast (nl := 274) (nx := s13_x_8) (decHints s13_P 938 [0xd090989898cde3d88858d48804da974d,0x4de3d88807d74d09819d096ad0974d5a,0x9d74d887ad0983fde3d68d1b74d8e5d7,0x8dcd34d0939d2e095ad0909ccde3d882,0xb098e7d1e09d7d41e09a9fb090961d88,0x909888d090961dc6d61d34d878d34d6,0xb094fd0e090efb09098ad61d88f7d34d,0xa9a949da9a929ad7916f090922f09a9f,0x9a9a98aad09097998d6b090dd0eab409,0x89444859d44a9426f4445fd2cad9b090,0xda8d44479d36d0982dd40e0936d096ad,0xd886fdab44f3d44f3d36d3dd489d44f3,0x9047900999dab43e09dadf3d44b8d36,0x9047900909fb096dd0484dead09094dd,0xd84d09099dd49fd087dd09096b098fd0,0xd09819d81bd48852fa953d8bdda7d8a9,0x8ddd53d0e8999d098cb4fd0953d53d39,0xd88991c098bfd1e89846f53d89c9d898,0x884a1c53d8882f53d8fdd8989882bd53,0x8c6f53d888a6f1e898b2f53d897a1c89,0x1cddd7979d09681b1ca9a9fb07d89898,0x79a9a92eda9a9284b1c793b1c0ea924a,0x9a98888bd7930f896f2f27bd6e9d4e6f,0x4416f23dfbd5dab4445ed203f794ed6a,0x43b1c23d89444817f44a944ada2f62f4,0x833f44860f4444ad23d1e44ad23f427f,0xd09086ed04790fbb7df9d4ad4457f23d,0xa908827d045a870f427f47905a86fb9,0x1c063f4cbd0888bbd890843f047907bd,0x8bcb9ad46dfb75d09fd1ca7d8dbd5acd,0x6d83e1c4880e1ca946d897a1c89c9d89,0x88897f1e89893f46d0e8987bfb84b1c4,0x89d449d0ea978de5d898988de1c46d88,0x2f1c27d042ed0ea92b2f46f09680f1c0,0xb0f8965f1c20c7f463d3ea9293f7bd68,0x7b3dd4b6dc7dcf1c2d7f6c0f4a9a9888,0xf463da0f8ff1c867f463d96fd9d8df1c,0xa02c63d88702c4888e3f63d202c63dd3,0x44430f38d0e8944ab44498d38dc6d68d,0xd3f4c7f44d02c408f4a948989444b02c,0x312c0e0989891e4212c38d888bed2e89,0xa0e097ad096b0e09f3f0e09e0f09fb09,0xdfbdb9b8bdda0909991c0e096fd0e09d,0xd8838fda8f0f50dbed50ddabbb0fda50,0xa50df12c0958f0948f09c12c09b12c50,0x950d18f50ddabbb3fda50dfbdb9bc8dd,0xfa9e909888522c50d8804fda8022cfb0,0x7bcbaade98eb89cd893a888c22c48888,0x93a3a8be1c8cb88b89bde9e93ad2fcfd,0x4f3a88032ce98bf0f3ad0f3ae9bbc3fe,0xe93a10fedd7bcbbade93a88898fe9885,0x8b32ce98b1cda9a32c3a28f3ae9bbaed,0x57f15dc6f2bd7bb8dfb29d6ea9a8f3a8,0x82b9bcb8b38fa9a915d212c15dde1cdb,0x442c444a9a91e4d8f4ab4242c4c8f15d,0x4479010dfa1cdfd9dd444790fbf5d894,0x1f10d444790702c4c0f44410db7f63f4,0x4842c7cd4742c48e8f10dced09bcb8b0,0xc03f7cd10de2f3bdcad7cdfbbcd4942c,0xdb8f7cd9bcb8b11fa9410d7cd10dfe1,0xb8b5ed77d8bcb5fd77dfbccd6e89f8f1,0x2bc8f77d9bcb8bb12c7b89cbcf1c77df,0x3b]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
def s13_x_9 := toC16 s13_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_n_9 : 22 = s13_d_9.length := by decide +kernel
def s13_d_10 : List (List Nat) := decSt W_tab 366 [0x863ec5f8e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_10 : LevelNA s13_T 10 s13_d_10 := levelStepA_fast (nl := 22) (nx := s13_x_9) (decHints s13_P 32 [0x98c5d7b898888cd7b89888856da9804d,0x7ad898868da9888b7d89d5d89a]) s13_cfg s13_l_9 s13_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 11 := lowSearchA s13_B s13_l_10 (by decide +kernel)

def s14_T : Nat := 14771740805075471279
def s14_R : List Nat := [0,1,2,3,4,5]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16),(5,4,36)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (1085102592571150095,11,[1,4,0,5,3]) := mkSliceA (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceDA := [(1085102592571150095,11,[1,4,0,5,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,2,5,8,11,15,17,36,47,48,49,59],[4,10,13,16,43,57])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,4,32,256,2048,32768,131072,68719476736,140737488355328,281474976710656,562949953421312,576460752303423488]
def s14_QM : List Nat := [16,1024,8192,65536,8796093022208,144115188075855872]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 63 12 6 64 (ofL [18300341342965825,65]) (ofL [1152921504606846975,4095]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_11 : List (List Nat) := decSt W_tab 366 [0x8843e53be98ee]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_11 : LevelNA s14_T 11 s14_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x1dfe0]) s14_cfg (LevelNA_nil s14_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 12 := lowSearchA s14_B s14_l_11 (by decide +kernel)

def T_raw : Nat := 14771740805075471279
def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s14_B (by change LowNA s14_R s14_T 12; exact s14_L) h hlt

end PEqualNP.Outside.V_meta_130488__k12

theorem PEqualNP.Outside.V_meta_130488__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771740805075471279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771740805075471279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130488__k12.upper, PEqualNP.Outside.V_meta_130488__k12.lower⟩
