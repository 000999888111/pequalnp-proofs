import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127521__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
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
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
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
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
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
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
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
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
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
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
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
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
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
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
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
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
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
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xffffffff00000000
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0x8888888888888888
def w7 : Nat := 0xf0f0f0f000000000
def w8 : Nat := 0xffffccccffffcccc
def w9 : Nat := 0xffffaaaaffff0000
def w10 : Nat := 0xaaaaaaaa00000000
def w11 : Nat := 0xffccffccffccffcc
def w12 : Nat := 0xffffaaaa00000000
def w13 : Nat := 0xffff8888ffff8888
def w14 : Nat := 0xffffff00ffffff00
def w15 : Nat := 0x2222222222222222
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0xcc00cc00cc00cc
def w18 : Nat := 0x4444444444444444
def w19 : Nat := 0xa0a0a0a0a0a0a0a
def w20 : Nat := 0xaaaa0000aaaa
def w21 : Nat := 0xcccc0000cccc
def w22 : Nat := 0xc0c0c0c0c0c0c0c
def w23 : Nat := 0xffaaffaaff00ff00
def w24 : Nat := 0xf0f0f0f0
def w25 : Nat := 0xaa00aa00aa00aa
def w26 : Nat := 0xf0f00000f0f0
def w27 : Nat := 0x3333333300000000
def w28 : Nat := 0xffff00000000
def w29 : Nat := 0xfcfcfcfcfcfcfcfc
def w30 : Nat := 0xf0f0f0f0f000f000
def w31 : Nat := 0xffffffffff00ff00
def w32 : Nat := 0xffff0c0cffff0c0c
def w33 : Nat := 0xeeeeeeeeeeeeeeee
def w34 : Nat := 0xaaaaaaaa88888888
def w35 : Nat := 0xff44ff44ff44ff44
def w36 : Nat := 0xcccccccc00000000
def w37 : Nat := 0xf0f0f0f00000000
def w38 : Nat := 0x5555555500000000
def w39 : Nat := 0xf000f000f000f0
def w40 : Nat := 0xffccffccff00ff00
def w41 : Nat := 0xffffffffffff0000
def w42 : Nat := 0xa0a0a0a0a0a0a0a0
def w43 : Nat := 0xfafafafa00000000
def w44 : Nat := 0xf3f3f3f300000000
def w45 : Nat := 0xc0c0c0c0c0c0c0c0
def w46 : Nat := 0xffaaffaaffaaffaa
def w47 : Nat := 0xff00ff00000000
def w48 : Nat := 0xffffffffcccccccc
def w49 : Nat := 0xf0f0a0a0f0f0a0a0
def w50 : Nat := 0xff0cff0cff0cff0c
def w51 : Nat := 0x3030303030303030
def w52 : Nat := 0xaaaaaaaa
def w53 : Nat := 0xf0f0f0f0c0c0c0c0
def w54 : Nat := 0xfffff0f0fffff0f0
def w55 : Nat := 0xfafafafafafafafa
def w56 : Nat := 0xffffeeeeffffcccc
def w57 : Nat := 0xa8a8a8a8a8a8a8a8
def w58 : Nat := 0x55005500ff00ff00
def w59 : Nat := 0xffffaaaaffff8888
def w60 : Nat := 0xffff2222ffff2222
def w61 : Nat := 0xfff0fff0fff0fff0
def w62 : Nat := 0xaa88aa88aa88aa88
def w63 : Nat := 0xffff0000ffffcccc
def w64 : Nat := 0xffff00ccffff00cc
def w65 : Nat := 0x44444444cccccccc
def w66 : Nat := 0xffffffaaff00ff00
def w67 : Nat := 0xfffffffff0f0f0f0
def w68 : Nat := 0xff00cc00ff00cc
def w69 : Nat := 0xfcfcfcfccccccccc
def w70 : Nat := 0xf8f8f8f888888888
def w71 : Nat := 0x5050f0f0f0f0
def w72 : Nat := 0xcccccccc
def w73 : Nat := 0xffffffccffffffcc
def w74 : Nat := 0xffcc0000ffcc
def w75 : Nat := 0xf0f0f0f0a0a0a0a0
def w76 : Nat := 0x55550000ffff0000
def w77 : Nat := 0xf0f0a0a0f0f0a0a
def w78 : Nat := 0x7777000077770000
def w79 : Nat := 0xaaaa0000aaaa0000
def w80 : Nat := 0xfcfcfcfc00000000
def w81 : Nat := 0xeeeeeeeecccccccc
def w82 : Nat := 0xf8f8f8f8f8f8f8f8
def w83 : Nat := 0xf0f0a0a0f0f00000
def w84 : Nat := 0xf0f0f0f0f000f00
def w85 : Nat := 0x7777777700000000
def w86 : Nat := 0x7070707070707070
def w87 : Nat := 0xffffaaaaffffaa00
def w88 : Nat := 0xf0f0f0f0f0f00000
def w89 : Nat := 0xaaaaaaaaaa00aa00
def w90 : Nat := 0xccccfcfcccccfcfc
def w91 : Nat := 0xff00ffccff00ffcc
def w92 : Nat := 0xaaaa8888aaaa8888
def w93 : Nat := 0x8a8a8a8a8a8a8a8a
def w94 : Nat := 0xf0f00000f0f0f0f0
def w95 : Nat := 0xf0f0f000f0f0f000
def w96 : Nat := 0xa0a0a0aaaaaaaaa
def w97 : Nat := 0x88888888aaaaaaaa
def w98 : Nat := 0xf0f0f0f0c0c0c0c
def w99 : Nat := 0xf5f5f5f500000000
def w100 : Nat := 0xffffffffaaaaaaaa
def w101 : Nat := 0x5050505050505050
def w102 : Nat := 0xffffccccffff0000
def w103 : Nat := 0xffff333300000000
def w104 : Nat := 0xa2a2a2a2a2a2a2a2
def w105 : Nat := 0xffff0a0affff0a0a
def w106 : Nat := 0xffffffaaffffff00
def w107 : Nat := 0xff88ff88ff88ff88
def w108 : Nat := 0xc0c0c0ccccccccc
def w109 : Nat := 0xffff0f0f00000000
def w110 : Nat := 0xaa0aaa0aaa0aaa0a
def w111 : Nat := 0x22222222aaaaaaaa
def w112 : Nat := 0xffff00aaffff00aa
def w113 : Nat := 0xc4c4c4c4c4c4c4c4
def w114 : Nat := 0xffffffff88888888
def w115 : Nat := 0x8888f8f88888f8f8
def w116 : Nat := 0xffffaa88ffffaa88
def w117 : Nat := 0xf0f0f0f080808080
def w118 : Nat := 0xcceecceecceeccee
def w119 : Nat := 0xaaaaaaaa0a0a0a0a
def w120 : Nat := 0xfafafafaaaaaaaaa
def w121 : Nat := 0x5555555544444444
def w122 : Nat := 0xffffcccc00000000
def w123 : Nat := 0xffffffff0c0c0c0c
def w124 : Nat := 0x88888888cccccccc
def w125 : Nat := 0x50505050f0f0f0f0
def w126 : Nat := 0xf050f050f050f050
def w127 : Nat := 0x4c4c4c4c4c4c4c4c
def w128 : Nat := 0xdddddddd00000000
def w129 : Nat := 0x55554444ffffcccc
def w130 : Nat := 0x55445544ffccffcc
def w131 : Nat := 0xffffaaee00cc00cc
def w132 : Nat := 0x3333222233332222
def w133 : Nat := 0xaaaa00000000
def w134 : Nat := 0xaaaaaaaaaaaa0000
def w135 : Nat := 0xcccc0c0ccccc0c0c
def w136 : Nat := 0xffff3333ffff0000
def w137 : Nat := 0x30303030f0f0f0f0
def w138 : Nat := 0x222200002222
def w139 : Nat := 0xf030f030f030f030
def w140 : Nat := 0xaa22aa22aa22aa22
def w141 : Nat := 0xfcfc0000fcfc
def w142 : Nat := 0x2a2a2a2a2a2a2a2a
def w143 : Nat := 0xcc44cc44cc44cc44
def w144 : Nat := 0x3322332233223322
def w145 : Nat := 0xc8c8c8c8c8c8c8c8
def w146 : Nat := 0xffff4444ffff4444
def w147 : Nat := 0xffffff88ffffff88
def w148 : Nat := 0xffff4444ffffcccc
def w149 : Nat := 0x5500ff00ff00
def w150 : Nat := 0xffffeeeecccccccc
def w151 : Nat := 0xf0f0a0affff0000
def w152 : Nat := 0x7777222277770000
def w153 : Nat := 0xfff00000fff0
def w154 : Nat := 0xcccc8888cccc8888
def w155 : Nat := 0xf0fcf0fcf0fcf0fc
def w156 : Nat := 0x5500ff005500ff00
def w157 : Nat := 0xeeeecccceeeecccc
def w158 : Nat := 0xcececececececece
def w159 : Nat := 0x3333333333330000
def w160 : Nat := 0xffffff0000000000
def w161 : Nat := 0x3333330033333300
def w162 : Nat := 0xffff0f0fffff0000
def w163 : Nat := 0xaaaaaaaaa0a0a0a0
def w164 : Nat := 0xfffff0f000000000
def w165 : Nat := 0xfff0fff000000000
def w166 : Nat := 0x33003300ff00ff00
def w167 : Nat := 0xf0f03030f0f03030
def w168 : Nat := 0xf0f0c0c0f0f0c0c0
def w169 : Nat := 0xfafafafaf0f0f0f0
def w170 : Nat := 0xcccceeeecccceeee
def w171 : Nat := 0xffffa0a0ffffa0a0
def w172 : Nat := 0xecececececececec
def w173 : Nat := 0xbbbbbbbb00000000
def w174 : Nat := 0xd0d0d0d0d0d0d0d0
def w175 : Nat := 0xeeeeeeee00000000
def w176 : Nat := 0xf3f3f3f3f300f300
def w177 : Nat := 0xffff0c0cffffcccc
def w178 : Nat := 0xfffffafaf0f0f0f0
def w179 : Nat := 0xf0f0f0a0f000f000
def w180 : Nat := 0xee00ee00ee00ee
def w181 : Nat := 0xffaaff00ffaaff00
def w182 : Nat := 0xfffff0f0ffff0000
def w183 : Nat := 0xff33ff33ff00ff00
def w184 : Nat := 0xf0f0f0f030303030
def w185 : Nat := 0xeeeeeeeeaaaaaaaa
def w186 : Nat := 0xaaaa2222aaaa2222
def w187 : Nat := 0xff33ff3300000000
def w188 : Nat := 0xffccffcc00000000
def w189 : Nat := 0xffffc0c0ffffc0c0
def w190 : Nat := 0xddddddddcccccccc
def w191 : Nat := 0xffff0000ffffaaaa
def w192 : Nat := 0xf0f0f0f050505050
def w193 : Nat := 0xcccccccceeeeeeee
def w194 : Nat := 0xf0f0f0f0a0a0a0a
def w195 : Nat := 0xcccc4444cccc4444
def w196 : Nat := 0xff55ff5500000000
def w197 : Nat := 0xffaaffaa00000000
def w198 : Nat := 0xcc88cc88cc88cc88
def w199 : Nat := 0x8c8c8c8c8c8c8c8c
def w200 : Nat := 0xdcdcdcdcdcdcdcdc
def w201 : Nat := 0x3232323232323232
def w202 : Nat := 0xff22ff22ff22ff22
def w203 : Nat := 0x8888aaaa88888888
def w204 : Nat := 0xff00ffaaff00ff00
def w205 : Nat := 0x888888888888aaaa
def w206 : Nat := 0xfcfcfcfcfcccfccc
def w207 : Nat := 0xf0fcf0fc00cc00cc
def w208 : Nat := 0xa8a8a8a888888888
def w209 : Nat := 0xffff2222ffff0000
def w210 : Nat := 0xffff0088ffff0088
def w211 : Nat := 0xcae0cae0cae0cae
def w212 : Nat := 0x7777222277772222
def w213 : Nat := 0xff4cff4cff4cff4c
def w214 : Nat := 0xf040f040f040f040
def w215 : Nat := 0xf8f8f8f800000000
def w216 : Nat := 0xf8f8f8f8f888f888
def w217 : Nat := 0xf0f0a0a0f0f0808
def w218 : Nat := 0xf0f0a0a0f0f08080
def w219 : Nat := 0xffffaaaa77770000

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 6655295901103053916
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 1080317444951510782
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0x0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 4195730024608447034
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 4249774044783196922
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13],[0,2,8,10,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0x0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 16348879061405328098
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 1283545479150309840
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(17361641481138401520,3,[0,1,3],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,6,7,8,12],[0,1,2,3,5,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,0,1,2]]
def s6_d_3 : List (List Nat) := [[w39,w2,w0,w3],[w0,w33,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [0x3210]) s6_cfg (s6_l_3) s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 17161791198200524330
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,9,10,11,13,14,15],[0,2,4,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 15407049418151613904
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,6,7,8,10,12,14,15],[0,1,2,3,5,9,11,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 1229999262865151440
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (17294086455919964160,3,[0,1,4],true) := mkSlice (w := 12) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false),(361700864190383365,3,[1,3,4],false),(23925738098196565,3,[1,2,4],false),(17294086455919964160,3,[0,1,4],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
  · exact s9_s_3
  · exact s9_s_4
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(0,[]),(1,[]),(0,[(1,2,3)]),(3,[]),(0,[(1,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,6,7,8,10,12,14,15,16,20,24,28],[0,1,2,3,5,9,11,13,17,18,19,21,22,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 7 7 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,3,2,8,7,12,10,9,11,6,5,4,13,14,16],[15]]
def s9_d_4 : List (List Nat) := [[w21,w2,w0,w1,w14],[w21,w2,w0,w3,w54],[w153,w2,w0,w1,w5],[w132,w2,w1,w3,w5],[0x5555550055555500,w2,w0,w1,w5],[w2,w154,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w21,w2,w0,w1,w3,w5],[w26,w2,w0,w3,w5],[w18,w2,w0,w1,w3,w5],[w2,w0,w33,w1,w3,w5],[w2,w0,w1,w3,w5,w16],[w2,w0,w1,w3,w5,w8],[w2,w0,w1,w46,w5],[w2,w0,w1,w61,w5],[w2,w0,w1,w5,w14],[w2,w0,w3,w5,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 49 [0x176a221e100e154,0x1e02e10b010e00e3,0x1b03300225290801,0x110020e042]) s9_cfg (s9_l_4) s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 10 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 10) (nx := s9_x_5) (decHints s9_P 42 [0x1913302b02e18171,0x3b0025621e310012,0xe35b022414b01300,0x0]) s9_cfg (s9_l_5) s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
theorem s9_n_6 : 1 = s9_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 359167550744691964
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,10],[0,1,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8246779703540740722
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 8282246091780420336
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,9,12,13,14],[0,1,2,3,8,10,11,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0x0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3707082008861750130
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,4,5,6,8,9,12,13],[0,2,3,7,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3707306850399748080
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,22,24,25,28,29],[0,1,2,3,16,18,19,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 (Nat.pow 2 12 - 1) 20 12 (Nat.pow 2 12) (mkRep 12 20) (Nat.pow 2 240 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1]]
def s14_d_5 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 6 [0x1e100]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 18024243686822574626
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,9,11,12,13,14,15],[0,2,3,4,6,7,8,10])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16871304589761243682
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,5,9,11,13,14,15],[0,2,3,4,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 17197604490948782634
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,18,26),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s7_B s7_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,9,11,13,17,19,21,23,25,26,27,29,30,31],[0,2,4,6,7,8,10,12,14,15,16,18,20,22,24,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,1,2,5,4,0,6]]
def s17_d_3 : List (List Nat) := [[w26,w2,w0,0xff000000ff000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w26,w2,w0,w3,w5],[0x5500550055005500,w2,w0,w1,w5],[w42,w2,w0,w3,w5],[w2,w0,w1,0xff000000ff000000,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 2 [0x0]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 10 [0x26013e54213]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 7378697629483820646
def s18_R : List Nat := [0,1]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 7234017283807667300
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x1e0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 8391460049216894068
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 8536140394893047414
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 8535577436349560436
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,5,6,9,10,12,13,14],[0,1,3,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x5e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 8607636129915893620
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s23_s_0
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,5,6,8,9,10,12,13,14],[0,1,3,7,11,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0x0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 320886369787577460
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s24_B s20_B s20_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,4,5,6,10],[0,1,3,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,3,1,2]]
def s24_d_3 : List (List Nat) := [[w39,w2,w0,w1],[w18,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 4 [0x3210]) s24_cfg (s24_l_3) s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 6121611201877398772
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,4,5,6,7,10,12,14],[0,1,3,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 17867178253189707764
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,6,7,8,9,10,12,13,14,15],[0,1,3,11])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 23916525393344500
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3,4],true) := mkSlice (w := 2) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],true),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
  · exact s27_s_3
  · exact s27_s_4
  · exact s27_s_5
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(5,[]),(4,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,4,5,6,7,8,9,10,12,13,14,15,18,20,22],[0,1,3,11,16,17,19,21,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 6 6 (Nat.pow 2 17 - 1) 15 17 (Nat.pow 2 17) (mkRep 17 15) (Nat.pow 2 255 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[2,1,3,4,0,6,5,7,8]]
def s27_d_4 : List (List Nat) := [[0xffaa0000ffaa,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w2,w0,w1,w3,w46,w5],[w2,w0,w1,w3,w5,w16],[w2,w0,w1,w3,w5,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 1) (nx := s27_x_4) (decHints s27_P 2 [0x53]) s27_cfg (s27_l_4) s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 3 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 3) (nx := s27_x_5) (decHints s27_P 30 [0x4307060501e42110,0x6835e4121212123e,0x3]) s27_cfg (s27_l_5) s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 1 = s27_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 5063812098665367110
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s28_B s18_B s18_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s28_s_0
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0x1e0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 5063249140121880132
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
def s29_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,6,9,10,14],[0,1,3,4,5,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xae0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 524114403986376518
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,6,8,9,10],[0,3,4,5,7,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[2,0,5,3,4,1,6]]
def s30_d_3 : List (List Nat) := [[0xf0a0f0a0f0a0f0a,w2,w0,w46],[w18,w0,w1,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 2 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w18,w2,w0,w1,w3],[w2,w0,w33,w1,w3],[w2,w0,w1,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 2) (nx := s30_x_3) (decHints s30_P 9 [0x431133202]) s30_cfg (s30_l_3) s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 3 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 3) (nx := s30_x_4) (decHints s30_P 16 [0xe50e16110e504020,0x5e11]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 524237540698781508
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,17,21),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (281470681808895,3,[0,1,3],false) := mkSlice (w := 0) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,3,[0,1,3],false),(18446462603027742720,6,[0,1,2,3],false),(2459565876494606882,3,[2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s31_s_0
  · exact s31_s_1
  · exact s31_s_2
  · exact s31_s_3
  · exact s31_s_4
  · exact s31_s_5
  · exact s31_s_6
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(0,[]),(3,[]),(5,[]),(1,[]),(5,[(1,0,3)]),(5,[(2,1,3)]),(5,[(1,1,3)]),(5,[(2,1,0)]),(5,[(0,0,1)]),(5,[(2,0,3)]),(5,[(2,0,1)]),(5,[(1,0,1)]),(4,[]),(1,[(1,1,2)]),(5,[(0,0,1),(1,3,4)]),(2,[(2,1,0)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,6,8,9,10,12,13,14,17,18,22,24,25,26],[0,1,3,4,5,7,11,15,16,19,20,21,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 18 18 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,3,2,1,5,6,14,18,7,20,10,22,4,23,11,24],[12,25,9,21,19,8,16,17,26,28,13,27,15]]
def s31_d_5 : List (List Nat) := [[w25,w18,w0,w1,w3,w5],[w180,w2,w0,w1,w3,w5],[w15,w2,w1,w3,w11,w5],[w78,w2,w0,w1,w3],[w6,w2,w1,w3,w11,w5],[w2,w0,w118,w1,w3,w5],[w2,w0,w1,w3,0xff330000ff330000],[w2,w0,w1,w3,w35,w5],[w2,w0,w1,w3,w107,w5],[w2,w0,w1,w3,0xffaa0000ffaa0000],[w2,w0,w1,w107,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 19 [0x661e066002016600,0xbbbb55]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 11 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w25,w2,w0,w1,w3,w5],[w17,w2,w0,w1,w3,w5],[w15,w2,w0,w1,w3,w5],[w18,w2,w0,w1,w3,w5],[w6,w2,w0,w1,w3,w5],[w2,w0,w33,w1,w3,w5],[w2,w0,w1,w3,w46,w5],[w2,w0,w1,w3,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 11) (nx := s31_x_5) (decHints s31_P 166 [0xe3b004332022b0e2,0xe35e03b3b10e2721,0x2e04b802e8104400,0x5b020203321e0881,0x332e05b5b091e01e,0xcb2e01e7b106b04,0x4400e33e01e7b7,0x8ba02ea1100ebdb,0x45e0aa00b022022e,0x10e03efb09b01033,0x52255303004047e0,0x2020090b2e50c505,0xab3431c1c1e10100,0x3eab00ab]) s31_cfg (s31_l_5) s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 8 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 8) (nx := s31_x_6) (decHints s31_P 30 [0x174b143348b92b0b,0x1b19b6b143341e1b,0x7e1b34311e]) s31_cfg (s31_l_6) s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 1 = s31_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 12108112353317922824
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
def s32_Z : List SliceD := []
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := fun _ h => by cases h
def s32_C : List (Nat × List (Nat × Nat × Nat)) := []
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,11,13,15],[0,1,2,4,5,6,7,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := []
def s32_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 1 = s32_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 17872807838624577544
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s33_B s5_B s5_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s33_s_0
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,11,12,13,14,15],[0,1,2,4,5,6,7,8,9,10])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0x0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 17917844522103535784
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,5,7,11,12,13,14,15],[0,1,2,4,6,8,9,10])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 1 = s34_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 17917579952118040584
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,20,28),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s35_B s5_B s5_L (by decide +kernel)
def s35_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(47851476196393130,3,[1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s35_s_0
  · exact s35_s_1
  · exact s35_s_2
  · exact s35_s_3
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,11,19,21,23,27,28,29,30,31],[0,1,2,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,22,24,25,26])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 4 4 (Nat.pow 2 22 - 1) 10 22 (Nat.pow 2 22) (mkRep 22 10) (Nat.pow 2 220 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[4,0,2,3,5,1]]
def s35_d_3 : List (List Nat) := [[w22,w2,0xf0f00000f0f00000,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 1 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w22,w2,w1,w3,w5],[w2,w0,0xf0f00000f0f00000,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 1) (nx := s35_x_3) (decHints s35_P 2 [0x0]) s35_cfg (s35_l_3) s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (decHints s35_P 9 [0xe5431021e1]) s35_cfg (s35_l_4) s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 1 = s35_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 17817637901362853700
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,6,8,9,10,12,13,14,15],[0,1,3,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 1 = s36_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 6288809889293031238
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s37_B s21_B s21_L (by decide +kernel)
def s37_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  simp only [s37_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s37_s_0
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,6,8,9,10,12,14],[0,3,4,5,7,11,13,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := s37_t.mts.map (Nat.pow 2)
def s37_QM : List Nat := s37_t.xts.map (Nat.pow 2)
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [0x5e0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 1 = s37_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 6288985802563581764
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s38_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s38_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s38_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s38_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (12249977906276641280,3,[1,2,4],true) := mkSlice (w := 9) s38_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s38_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s38_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s38_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s38_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s38_B s28_B s28_L (by decide +kernel)
def s38_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(2459565876494606882,3,[2,3,4],false),(12249977906276641280,3,[1,2,4],true),(3689292520605548544,3,[0,2,3],false),(4222189076152335,4,[0,1,4],false),(16557098929935,3,[0,1,3],false),(1085086035472220160,4,[0,1,3],false),(71776119077928960,4,[0,1,2],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s38_s_0
  · exact s38_s_1
  · exact s38_s_2
  · exact s38_s_3
  · exact s38_s_4
  · exact s38_s_5
  · exact s38_s_6
  · exact s38_s_7
  · exact s38_s_8
  · exact s38_s_9
  · exact s38_s_10
  · exact s38_s_11
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(0,[]),(8,[]),(9,[]),(10,[]),(7,[]),(11,[]),(4,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(3,[(0,0,3)]),(0,[(2,2,3)]),(3,[(1,1,3),(0,0,4)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,6,8,9,10,12,13,14,15,17,18,22,24,25,26,28,30],[0,1,3,4,5,7,11,16,19,20,21,23,27,29,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := s38_t.mts.map (Nat.pow 2)
def s38_QM : List Nat := s38_t.xts.map (Nat.pow 2)
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 15 15 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,3,2,4,6,8,10,5,7,9,15,19,17,16,18],[20,11,12,22,14,24,28,25,29,27,21,23,26,13,32,30],[33,31]]
def s38_d_3 : List (List Nat) := [[0xe0e0c0c0e0e0c0c,w156,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 1 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[0xe0e0c0c0e0e0c0c,w79,w2,w0,w3],[w156,w6,w79,w0,w1],[w156,w2,w0,w157,w1],[w6,w79,w0,w1,w181],[w6,w79,w157,w1,w3],[w57,w79,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 1) (nx := s38_x_3) (decHints s38_P 4 [0xb9b9b0b]) s38_cfg (s38_l_3) s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 6 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w19,0x3333000033330000,w2,w0,w3,w5],[w19,w2,w0,w158,w3,w5],[w19,w2,w0,0xf5f50000f5f50000,w3,w5],[w156,w79,w2,w0,w1],[w6,w79,w0,w1,w3],[w57,w2,w0,w1,w3,w5],[w79,w2,w0,w157,w1,w3],[w79,w2,w0,w1,w29,w3],[w79,w2,w0,w1,w181],[w2,w0,w118,w1,w3,w5],[w2,w0,w158,w1,w3,w5],[w2,w0,w157,w1,w3,w5],[w2,w0,w1,0xf3f30000f3f30000,w3],[w2,w0,w1,w3,0xff330000ff330000],[w2,w0,w1,w50,w5],[w2,w0,w1,w181,w5],[w2,w0,w1,0xffccff00ffccff00,w5],[w2,w0,w155,w3,w5],[w2,w0,0xfcfcf0f0fcfcf0f0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 6) (nx := s38_x_4) (decHints s38_P 56 [0x60e2c3b0e42b9900,0xb7aa003b4b11b336,0x6b5b6b0b4361b2b5,0x378832e04b00e499,0x1e16e00e4be01e1]) s38_cfg (s38_l_4) s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 19 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w20,w2,w0,w1,w3],[w25,w2,w0,w1,w3,w5],[w17,w2,w0,w1,w3,w5],[w19,w2,w0,w1,w3,w5],[w19,w2,w0,w3,w5],[w22,w2,w0,w1,w3,w5],[w15,w2,w0,w1,w3,w5],[0x3333000033330000,w2,w0,w1,w3,w5],[w6,w2,w0,w1,w3,w5],[w42,w2,w0,w3,w5],[w79,w2,w0,w1,w3],[w79,w2,w0,w1,w3,w5],[w2,0xcccc0000cccc0000,w0,w1,w3,w5],[w2,w0,w1,w29,w3,w5],[w2,w0,w1,w3,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 19) (nx := s38_x_5) (decHints s38_P 287 [0x5e91e8be39e6366,0xe90e01e210ab0e,0x61e01e23c25e126e,0x110e22e05bb550e,0x34e81e20e17cb1aa,0xb10ea0e83e27712e,0x1be32b8872002173,0x74e108820b881200,0xeb552e80e20db00e,0x2277a1e151e26e1,0xe5334006e166410,0x42e540b0e40e92e4,0x1e520022772e160e,0xbea3aa00551b54e1,0x4fb10e65e81e2be3,0x31b34b7b00c02e41,0x7b7b001418b1be,0x4c03e4141c0e57b,0x6611662e355330e9,0x20e45c49e10e93e4,0x6b6b3e50e906c012,0xe2770e88b3775b7a,0x29e01e81e2552212,0x1e90e56e2001e]) s38_cfg (s38_l_5) s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 15 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 15) (nx := s38_x_6) (decHints s38_P 38 [0x231b4b3aba3fb30c,0xbba30b63cb1c33b3,0x28b66eb22bdb2a5b,0x1e90e82e]) s38_cfg (s38_l_6) s38_n_6 rfl (by decide +kernel)
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 1 = s38_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 17831993125178439492
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s39_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s39_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s39_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s39_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s39_B s20_B s20_L (by decide +kernel)
def s39_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false),(4222189076152335,3,[0,1,4],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s39_s_0
  · exact s39_s_1
  · exact s39_s_2
  · exact s39_s_3
  · exact s39_s_4
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,6,8,9,10,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,31],[0,1,3,4,5,7,11,19,23,27])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := s39_t.mts.map (Nat.pow 2)
def s39_QM : List Nat := s39_t.xts.map (Nat.pow 2)
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 5 5 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[5,1,2,3,6,4,0]]
def s39_d_3 : List (List Nat) := [[w6,w1,w3,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 1 = s39_d_3.length := rfl
def s39_d_4 : List (List Nat) := [[w6,w0,w1,w3,w5],[w2,w0,w1,w3,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 1) (nx := s39_x_3) (decHints s39_P 2 [0x0]) s39_cfg (s39_l_3) s39_n_3 rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 2 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 2) (nx := s39_x_4) (decHints s39_P 9 [0x1e654320e10]) s39_cfg (s39_l_4) s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 1 = s39_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def stop_T : Nat := 506469445413631812
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,0,8),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,6,[0,2,3,4,5],true) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,1,2,4,5],true) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (187647121205930,5,[1,2,3,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,4,5],true) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (264913582878960,4,[0,1,3,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,4,[0,1,2,5],true) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (71777214277877760,6,[0,1,2,4],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],true) := mkSlice (w := 40) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9570295239278626,3,[2,4,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1229782937960972288,3,[2,3,4],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (22518341739479120,3,[1,4,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (186916976765440,3,[1,2,5],true) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12249790989299875840,3,[1,2,5],true) := mkSlice (w := 25) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (23925738092625920,3,[1,2,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14699749187159851008,3,[0,2,5],true) := mkSlice (w := 26) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (56294136348672,3,[0,2,3],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (983055,3,[0,1,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (15728880,3,[0,1,4],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (3855,3,[0,1,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (16557098926080,4,[0,1,3],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1095216660480,4,[0,1,2],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4,5],false),(3689348814741910323,6,[0,2,3,4,5],false),(14757395258967641292,6,[0,2,3,4,5],true),(17361641481138401520,7,[0,1,3,4,5],false),(71777214294589695,8,[0,1,2,4,5],false),(18374966859414961920,6,[0,1,2,4,5],true),(281470681808895,8,[0,1,2,3,5],false),(4294967295,6,[0,1,2,3,4],false),(187647121205930,5,[1,2,3,5],false),(2863311530,4,[1,2,3,4],false),(13889313184910721216,4,[0,3,4,5],true),(67555025218437360,5,[0,1,4,5],false),(264913582878960,4,[0,1,3,5],false),(4042322160,4,[0,1,3,4],false),(280375465148160,4,[0,1,2,5],true),(71777214277877760,6,[0,1,2,4],false),(18374966855136706560,4,[0,1,2,4],true),(1157442765409226768,3,[3,4,5],false),(9570295239278626,3,[2,4,5],false),(37529424241186,3,[2,3,5],false),(1229782937960972288,3,[2,3,4],false),(22518341739479120,3,[1,4,5],false),(186916976765440,3,[1,2,5],true),(12249790989299875840,3,[1,2,5],true),(23925738092625920,3,[1,2,4],false),(14699749187159851008,3,[0,2,5],true),(56294136348672,3,[0,2,3],false),(64424509455,4,[0,1,5],false),(983055,3,[0,1,4],false),(4222189075169280,4,[0,1,4],false),(15728880,3,[0,1,4],false),(3855,3,[0,1,3],false),(16557098926080,4,[0,1,3],false),(1095216660480,4,[0,1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
  · exact stop_s_33
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(32,[]),(23,[]),(27,[]),(26,[]),(20,[]),(18,[]),(25,[]),(15,[]),(29,[]),(1,[]),(2,[]),(0,[]),(21,[]),(7,[]),(19,[]),(11,[]),(33,[]),(3,[]),(5,[]),(8,[]),(31,[]),(28,[]),(9,[]),(30,[]),(24,[]),(10,[]),(15,[(1,0,3)]),(6,[(0,0,1)]),(0,[(1,0,3)]),(13,[]),(6,[(0,0,4)]),(6,[]),(6,[(2,0,1)]),(0,[(1,3,4)]),(4,[]),(0,[(1,2,3)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(6,[(2,0,2)]),(7,[(0,0,1)]),(7,[(1,1,4)]),(0,[(1,2,4)]),(6,[(2,4,1)]),(27,[(0,0,2)]),(6,[(0,1,4)]),(4,[(2,1,3)]),(4,[(1,1,3)]),(4,[(1,0,3),(0,4,5)]),(5,[(0,2,4)]),(6,[(2,1,3)]),(6,[(0,0,4),(1,3,5)]),(0,[(1,0,1)]),(6,[(2,0,3)]),(4,[(2,1,0)]),(4,[(1,0,1)]),(0,[(2,1,4)]),(7,[(1,1,4),(0,0,1)]),(6,[(2,1,2)]),(14,[]),(4,[(2,0,3)]),(4,[(1,0,3)]),(15,[(1,0,1)]),(3,[(1,0,3)]),(12,[]),(6,[(0,0,1),(0,0,4)]),(16,[]),(6,[(1,1,3)]),(4,[(0,0,1),(1,3,5)]),(6,[(0,0,1),(1,2,5)]),(22,[]),(0,[(1,1,4)]),(6,[(1,1,2)]),(6,[(0,0,1),(1,3,5)]),(3,[(0,0,1)]),(0,[(1,0,4)]),(0,[(2,2,4)]),(0,[(2,4,0)]),(29,[(1,1,2)]),(3,[(2,0,1)]),(0,[(2,1,0)]),(6,[(0,0,4),(1,1,5)]),(3,[(1,1,4)]),(3,[(1,3,4)]),(15,[(2,1,0)]),(27,[(2,2,1)]),(6,[(0,0,1),(1,1,3)]),(6,[(0,1,4),(1,3,5)]),(4,[(0,0,4),(2,1,0)]),(6,[(0,0,2)]),(6,[(2,1,2),(2,4,5)]),(6,[(2,0,4)]),(3,[(1,1,3)]),(4,[(0,0,1),(1,1,3)]),(6,[(2,1,2),(1,3,5)]),(6,[(0,0,1),(0,0,4),(2,3,6)]),(15,[(0,0,1)]),(4,[(2,4,2),(2,1,0)]),(4,[(0,2,4),(2,1,0)]),(4,[(2,0,1),(1,1,3)]),(6,[(1,1,2),(0,0,5)]),(6,[(0,0,4),(2,3,5)]),(4,[(2,1,0),(1,3,5)]),(6,[(1,1,3),(0,0,4),(0,0,1)]),(8,[(2,2,3)]),(2,[(2,3,0)]),(4,[(0,2,4),(1,0,1)]),(6,[(2,4,1),(2,0,2)]),(6,[(1,1,3),(2,0,5)]),(6,[(1,1,3),(2,0,2)]),(6,[(1,1,3),(2,0,1)]),(4,[(2,1,0),(2,0,3)]),(4,[(2,0,3),(1,1,5)]),(6,[(2,0,3),(1,1,5)]),(4,[(1,0,1),(2,5,3)]),(0,[(2,1,4),(1,2,4)]),(4,[(0,2,4),(0,0,4),(2,1,0)]),(11,[(2,1,0)]),(8,[(1,0,1)]),(6,[(1,1,3),(0,0,5),(2,0,2)]),(6,[(0,0,4),(1,3,5),(2,0,2)]),(4,[(2,1,0),(0,0,4),(1,3,6)]),(2,[(0,3,4)]),(4,[(0,2,4),(2,1,0),(0,0,4),(1,3,7)]),(15,[(1,0,3),(2,4,2)]),(0,[(1,0,1),(2,3,0)]),(0,[(1,3,4),(2,5,0)]),(4,[(2,1,3),(2,4,5)]),(3,[(1,0,4)]),(6,[(1,1,2),(0,0,4)]),(6,[(2,0,2),(1,1,5)]),(4,[(0,0,1),(2,4,5)]),(6,[(1,1,2),(2,0,5)]),(0,[(2,1,4),(1,3,4)]),(6,[(0,0,1),(0,0,4),(1,1,6)]),(0,[(1,2,4),(2,3,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,6,8,9,10,12,13,14,15,16,17,18,20,21,22,24,25,26,28,29,30,31,33,34,38,40,41,42,44,46,48,49,50,56,57,58],[0,1,3,4,5,7,11,19,23,27,32,35,36,37,39,43,45,47,51,52,53,54,55,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 136 136 (Nat.pow 2 28 - 1) 36 28 (Nat.pow 2 28) (mkRep 28 36) (Nat.pow 2 1008 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,4,3,6,7,5,14,10,11,8,13,16,9,12],[19,15,23,20,18,17,21,22,28,26,30,25,27,24,29,32],[31,33,40,35,41,38,37,34,39,68,57,64,36,49,59,47],[54,51,53,46,50,43,66,58,67,65,42,60,136,137,138,48],[45,55,56,52,61,143,184,442,513,72,139,176,182,142,140,141],[173,338,62,144,145,178,177,150,153,195,163,175,180,172,63,281],[339,555,146,147,148,194,151,154,156,196,164,165,174,197,183,158],[315,70,75,489,152,157,171,155,181,186,198,170,161,162,159,190],[149,69,310,200,214,460,470,87,88,295,312,319,346,450,427,179],[193,191,192,168,169,185,167,187,188,160,320,324,350,403,309,204],[215,210,497,223,242,243,294,252,80,406,261,270,273,278,277,396],[321,469,322,323,355,408,407,392,576,478,494,556,435,434,695,660],[189,166,231,385,255,251,439,220,221,411,592,391,409,202,293,292],[291,405,424,216,471,217,222,232,229,245,83,441,253,254,258,259],[260,263,272,455,483,279,282,86,326,316,314,343,317,318,443,444],[445,328,467,495,524,597,344,329,351,331,335,333,347,352,370,369],[376,375,382,379,378,381,380,384,383,438,393]]
def stop_d_4 : List (List Nat) := [[w24,w6,w83,w3,w56],[w71,w6,w1,w3,w56],[w71,w6,w1,w8,w66],[0x5544ffffffcc,w6,w1,w3,w12],[0xf0f0a0a08080808,w6,w3,w12,w8],[w6,0xf0f0a0a080808080,w3,w12,w8],[w6,w1,w3,w12,0xffffaaee00ff00cc],[w6,w1,w12,w131,w14]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0x22]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w24,w18,w0,w83,w3,w9],[w24,w6,w0,w83,w3,w9],[w24,w6,w1,w3,w9,w56],[w24,w2,w0,w83,w3,w56],[0x4444ffffcccc,w6,w1,w3,w12],[w71,w6,w0,w1,w3,w9],[w71,w6,w0,w1,w5,w66],[w71,w6,w1,w3,w5,w150],[w71,w6,w1,w3,w12,w8],[w71,w2,w0,w1,w3,w56],[w71,w2,w0,w1,w8,w66],[w149,w6,w1,w12,w8],[w149,w92,w0,w1,w12,w8],[0x5544ffffffcc,w2,w0,w1,w3,w12],[w17,w6,w1,w12,w14],[w68,w6,w1,w3,w12],[w19,w151,w2,w0,w3,w9],[w22,w151,w2,w0,w3,w9],[0xc4c0c4c0ccc0ccc,w2,w7,w23,w5],[0xf0f0a0a08080808,w6,w0,w3,w5,w12],[w151,w18,w0,w1,w3,w9],[w151,w6,w0,w1,w3,w9],[0xf0f0a0affff8888,w34,w0,w1,w3,w59],[0xf0f0a0affff8888,w2,w0,w1,w3,w59],[0xf0f0a0affffaa00,w2,w0,w1,w3,w87],[0xf0f0e0effffcccc,w2,w0,w1,w3,w9],[0xf0f0f0affffff00,w2,w0,w1,w3,w9],[w58,w6,w1,w9,w8,w4],[w58,w6,w1,w9,w56,w4],[w86,w6,w1,w3,w12,w8],[w78,w6,w0,w1,w12,w66],[w78,w6,w1,w3,w12,w150],[w152,w6,w0,w1,w3,w12],[w152,w6,w0,w1,0xff77ff22ff77ff00,w4],[0x7777666677774444,w6,w1,w3,w9,w4],[w6,w0,0xf0f0a0a080808080,w3,w5,w12],[w6,w0,w1,w219,0xffffffaaff77ff00,w4],[w6,w83,w1,w3,w56,w4],[w6,w7,w1,w3,w9,w8],[w6,w7,w1,w3,w9,w56],[w6,w1,w82,w3,w12,w8],[w6,w1,w3,w5,w12,w131],[w6,w1,w3,w64,w12],[w6,w1,w3,w148,w12],[w6,w1,w3,w12,0xffffaaaa88888888,w8],[w6,w1,w3,w12,w8,w178],[w6,w1,w3,w12,w56],[w6,w1,w3,w12,w73],[w6,w1,w3,w12,w73,w4],[w6,w1,w3,w219,w56,w4],[w6,w1,w12,w8,w66],[w2,w0,w179,w12,w14],[w2,w0,w179,w12,w106],[w2,w0,w7,0xf3a2f3a2f300f300,w5],[w2,w0,w30,w12,w14],[w2,w0,w1,w3,w12,0xffffaaee00ff00cc],[w2,w0,w1,0xff33ff22ff33ff00,w12],[w2,w0,w1,w12,w131,w14],[w2,w0,w1,w131,w14,w4],[w2,w7,w176,w11,w5],[w2,w30,0xf2f2f2f2f222f222,w11,w5,w4],[w2,w30,w216,w11,w5,w4],[w1,w70,w3,w16,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 170 [0x10ffb10f680df10f,0xf20ffcfc331e233,0x30f20f20f30f20f3,0xf5fcfc860df2e522,0xe30c231e2a0f2f0,0xc70df5232221f2,0x2fc5bb0e131fbbbb,0x641fe70df22620e6,0x2a0fd70dffc10ffc,0x2520e5232520e50e,0xe70df323531f41f3,0x1e322fc0e220ffc2,0xf232f0f225522525,0xcfc0e230ffc2780d,0xcb216621e1660e2f,0xcb20ecb620ecb266,0x1fab66211331b1b2,0xb00aba0f1ebb6622,0x1b1]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 63 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w24,w28,w15,w2,w1,w3,w8],[w24,0xf0f0a0a0f0f0000,w2,w0,w3,w9],[w24,w18,w0,w1,w3,w9],[w24,w76,w2,w0,w1,w23],[w24,w6,w0,w1,w3,w9],[w24,w2,w0,w83,w3,w9],[w24,w2,w0,w1,w3,w209],[w24,w2,w0,w1,w3,w12,w8],[w24,w2,w0,w1,w3,w9,w8],[w24,w2,w0,w1,w3,w9,w56],[w24,w2,w0,w1,w204,w5],[w24,w2,w0,w1,0xff22ff22ff00ff00,w5],[w24,w2,w0,w1,w23,w5,w8],[w24,w2,w0,w1,w23,w9],[w24,w2,w0,w1,0xffeeffeeff00ff00,w5],[w24,w2,w0,w1,w5,w66],[0xffffaaaa,w2,w0,w1,w3,w32],[0xffffaaaa,w2,w0,w1,w50,w5],[0xffffaeae,w2,w0,w1,w3,w32],[0x44440000cccc,w6,w1,w3,w9,w4],[0x4444cccccccc,w6,w1,w3,w5,w12],[0x4444ffffcccc,w2,w0,w1,w3,w12],[w71,w6,w0,w1,w3,w5,w12],[w71,w2,w0,w1,w3,w5,w150],[w71,w2,w0,w1,w3,w12,w8],[w71,w2,w0,w1,w3,w9],[w71,w2,w0,w1,w5,w66],[w149,w6,w0,w1,w5,w12],[w149,w2,w0,w1,w12,w8],[0x7070f0f0f0f0,w2,w0,w1,w3,w13,w4],[0x777700000000,w2,w0,w7,w1,w3,w13],[w20,w0,w1,0xf4f4f4f444444444,w3,w5,w4],[w20,w0,w1,w70,w3,w5,w4],[w21,w6,w1,w3,w9,w4],[w21,w2,w1,w70,w3,w5,w4],[w26,w129,w2,w0,w1,w3,w4],[w26,w6,w10,w1,w3,w8,w4],[w74,w6,w10,w1,w3,w5,w4],[w74,w2,w0,w30,w5,w4],[w28,w19,w2,w0,w7,w3,w8],[w28,w15,w2,w7,w1,w3,w8],[w28,w6,w2,w7,w1,w3,w8],[w28,w104,w2,w0,w7,w3,w5],[w28,w2,w0,w7,w1,w3,w13],[w25,w57,w1,w11,w5,w4],[w25,w2,w0,w1,w44,w5,w14],[w17,w6,w1,w3,w5,w12],[w17,w6,w1,w3,w9,w4],[w17,w6,w1,w16,w14,w4],[w17,w57,w2,w1,w5,w14,w4],[w17,w2,w0,w49,w14,w4],[w17,w2,w0,w1,w12,w14],[w17,w2,w0,w1,w12,w14,w4],[w17,w2,w1,w70,w3,w5,w4],[w39,w130,w2,w0,w1,w5,w4],[w39,w2,w0,w1,w12,w14],[0xff00aa00ff0000,w2,w0,w1,w3,w12],[w68,w6,w1,w3,w16,w4],[w68,w2,w0,w49,w3,w4],[w68,w2,w0,w1,w3,w12],[w68,w2,w0,w1,w3,w12,w4],[w47,w2,w113,w0,w7,w3,w5],[w47,w2,w0,w7,w1,w3,w13],[0xa0a0a0a08080808,w34,w0,w7,w3,w5],[w19,w34,w0,w7,w3,w5],[w19,w2,w0,w94,w3,w8,w4],[w19,w2,w0,w83,w3,w9,w4],[w19,w2,w0,w7,w3,w5,w9],[w19,w2,w0,w7,w3,w9],[w19,w2,w0,w7,w23,w5],[w96,w0,w1,w3,w16,w8,w4],[0xace0ace0ace0ace,w2,w0,w1,w5,w14,w4],[0xaff0ace0aff0ace,w2,w0,w1,w3,w5,w4],[0xc0c0808ffffaaaa,w2,w0,w1,w3,w5],[w22,0xf0f0a0affffaaaa,w2,w0,w3,w5,w4],[w22,w34,w0,w7,w3,w5],[w22,w2,w0,w83,w3,w9,w4],[w22,w2,w0,w7,w3,w5,w9],[w22,w2,w0,w7,w3,w9],[w22,w2,w0,w7,w23,w5],[w22,w2,w7,w11,w5,w31],[0xc0c0c0c0ccc0ccc,w2,w30,w11,w5,w4],[0xc0c0c0cffffaeae,w2,w0,w1,w3,w5],[0xc4c0c4c0ccc0ccc,w2,w1,w23,w5,w4],[w211,w2,w0,w1,w5,w14,w4],[w211,w2,w1,w11,w5,w4],[0xf040f040f040f04,w2,w0,w7,w35,w5,w4],[0xf0a0f0a0f000f00,w2,w0,w7,w23,w5],[0xf0f0202ffff2222,w2,w0,w1,w3,w5,w4],[w217,w34,w0,w3,w5,w4],[w217,w34,w0,w3,w59,w4],[w217,w2,w0,w3,w59,w4],[0xf0f0a0a0f0f0a00,w2,w0,w3,w87,w4],[w77,w62,w0,w3,w5,w4],[w77,w34,w0,w3,w5,w4],[w77,w2,w0,w3,w63,w4],[w77,w2,w0,w40,w5,w4],[0xf0f0a0a0f0f0e0e,w2,w0,w3,w63,w4],[0xf0f0a0a0fff0aaa,w2,w0,w3,w5,w4],[0xf0f0a0a3f3f2a2a,w2,w0,w3,w5,w4],[w151,w2,w0,w1,w3,w9],[0xf0f0e0e0c0c0c0c,w2,w0,w3,w5,w12],[0xf0f0e0e0f0f0c0c,w2,w0,w3,w9,w4],[0xf0f0f0a0f000f00,w2,w0,w3,w5,w12],[0xf0f0f0a0f000f00,w2,w0,w5,w12,w66],[0xf0f0f0a0f0f0f00,w2,w0,w3,w9,w4],[w37,w6,w1,w3,w16,w8,w4],[w37,w2,w0,w214,w35,w5,w4],[0xf0f0f0f08080808,w2,w0,w3,w13,w4],[w98,w2,w0,w3,w5,w12],[w98,w2,w0,w3,w13,w4],[w98,w2,w0,w35,w5,w4],[w84,w2,w0,w3,w5,w12],[w84,w2,w0,w3,w13,w4],[0xf0f0f0f0f0f0808,w2,w0,w3,w13,w4],[w15,w2,w94,w1,w3,w8,w4],[w15,w2,w7,w1,w11,w5,w31],[w15,w2,w30,w1,w11,w5,w4],[w15,w2,w30,w11,w5,w4],[w15,w2,w1,w3,w109,w8,w4],[w15,w2,w1,w213,w5,w4],[w15,w2,w1,0xffccffccff44ff44,w5,w4],[w144,w2,w0,w7,w1,w5,w31],[0x3333222233330000,w2,w0,w1,w3,w12],[w161,w2,w0,w1,w3,w12],[w27,w2,w0,w7,w1,w3,w13],[w159,w2,w0,w7,w1,w3,w16],[w18,w58,w0,w1,w5,w9,w4],[w18,w58,w0,w1,w9,w4],[w18,w10,w90,w1,w3,w5,w4],[w18,w2,w30,w206,w3,w5,w4],[w18,w0,w83,w1,w3,w9,w4],[w18,w0,w7,w1,w3,w5,w9],[w18,w0,w7,w1,w3,w9],[w18,w0,w1,w3,w59,w4],[w18,w0,w1,w3,w87,w4],[w18,w0,w1,w23,w9,w4],[w65,w6,w1,w3,w9,w4],[w65,w2,w90,w1,w3,w5,w4],[0x44445454ccccfcfc,w2,w0,w1,w3,w5,w4],[w58,w129,w2,w0,w1,w5,w4],[w58,w6,w10,w1,w5,w8,w4],[w58,w6,w0,w1,w5,w9,w4],[w58,w6,w0,w1,w9,w4],[w58,w2,w0,w1,w5,w148,w4],[w58,w2,w0,w1,w5,w56,w4],[w58,w2,w0,w1,w9,w8,w4],[w58,w2,w0,w1,w9,w56,w4],[w130,w76,w2,w0,w1,w3,w4],[w130,w2,w0,w1,w3,w9,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 63) (nx := stop_x_5) (decHints stop_P 616 [0xf1e08b303003ebb,0x1b1b3e0ed3030701,0xf20f1e1020f030f,0xe07cbcb0ebbf0f1,0x50df0e36b6b3bbbb,0x701f0f3030ffb11,0xb07bbbb00bb70707,0x2e5220e04e2003ec,0x61e7c3e5633245f2,0x1f9c9c1e731f773e,0xf1a0f541f21fa0f8,0x8b0e191f72f81f91,0xb0ebb91f580df41f,0xbb72f370df21f3ec,0xdf4e562e50ecbbb,0xcf50dff50df82ff5,0x92f5582f1e5221e7,0xe06e20e09c9cab55,0x42441e2332fc0220,0x2a1f22e5154e010e,0xe2c1f220e322b1f2,0x1e22e01e20e03250,0xe2633c1f31e26e5,0x420e4220e10e21e4,0x28b2e255f1550e24,0x2f1c221e5622c1f3,0xecb0e50e2030e1a,0xcb668b8b1e6cb5e6,0x1133b2f35e50e31e,0xb2f32665f1e642e2,0xe013e03b325250e2,0xb10e1b016e03b3b0,0x2e2c000e2c2e06b7,0xb39c130e2c2e093f,0x3b3b0e012e01406,0xe0abfb12cb1b1b1e,0x1f2e2c1e01c2e2c2,0x71e2c58f2e2c2e0d,0x73400e1f3e30e40e,0x7c2f70e05e30e40e,0x63770e50e03bbbb7,0x612e018e02ecb2e0,0x20e00e22e020e06,0x3f1e10e425e0221e,0xbbd1fbb93fbbd2fa,0xfb4e63efb11c70df,0xb4e62ecb0e25e00e,0x2ecb2e62ecb20ec,0xb4e61e10e0fc225e,0xecb4e61e13e00ef,0xe6e2f33752b2b1e0,0x8b8b6675f3e61e04,0xc58b8b3e62ebb0e6,0x3e057005666e51c1,0x7b00310f37b6277b,0xb70dfd2f7b33005e,0x22002e22e0b70df,0x223e022000e22e,0xffcf1f037c3e01e2,0xf2f2e00e1b570f1,0xb7b0f1f504077c0e,0x9c9c0cb7b0f2f757,0x1b0207]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w130,w2,w0,w1,w23,w5,w4],[0x55550404ffff0c0c,w2,w0,w1,w3,w4],[w129,w2,w0,w1,w3,w9,w4],[w129,w2,w0,w1,w23,w5,w4],[0x55555544ffffffcc,w2,w0,w1,w3,w5,w4],[w121,w0,w1,w44,w3,w5],[w121,w0,w1,w3,w32,w4],[w121,w0,w1,w50,w5,w4],[0x6666666666666666,w0,w7,w1,w3,w5,w4],[0x7070707000000000,w2,w0,w1,w3,w13,w4],[w86,w6,w0,w1,w3,w5,w12],[w86,w6,w1,w3,w16,w8,w4],[w78,w2,w0,w1,w70,w3,w4],[w152,w6,w0,w1,w3,w9,w4],[w152,w6,w0,w1,w3,w4],[w152,w2,w0,w1,w3,w4],[w212,w6,w1,w3,w8,w4],[w212,w0,w1,w3,w13,w4],[0x7777770077777700,w2,w0,w1,w3,w13,w4],[0x7777774477777744,w6,w2,w1,w3,w5,w4],[w85,w2,w0,w7,w1,w3,w13],[0x7777777777770000,w0,w1,w3,w16,w4],[w6,w115,w2,w1,w3,w8,w4],[w6,w110,w0,w1,w5,w14,w4],[w6,w110,w1,w11,w5,w4],[w6,w10,w0,w117,w3,w5],[w6,w10,w7,w1,w3,w5,w8],[w6,w10,w1,w3,w91,w5,w4],[w6,w10,w1,w3,w5,w56,w4],[w6,w10,w1,w3,w5,w73,w4],[w6,w10,w1,w3,w9,w8,w4],[w6,w10,w1,w3,w9,w56,w4],[w6,w10,w1,w23,w5,w8,w4],[w6,w89,w1,w11,w5,w4],[w6,w2,w0,w1,w3,w5,0xffffff0f00000000],[w6,w2,w7,w1,w11,w5,w31],[w6,w2,w30,w1,w11,w5,w4],[w6,w2,w30,w11,w5,w4],[w6,w2,w1,w3,w109,w8,w4],[w6,w0,w83,w1,w3,w9,w4],[w6,w0,w7,w1,w3,w5,w9],[w6,w0,w7,w1,w3,w9],[w6,w0,w7,w1,w3,w16,w41],[w6,w0,w1,w82,w3,w5,w12],[w6,w0,w1,w3,w5,w12,0xffffaaaa88888888],[w6,w0,w1,w3,w5,w12,w178],[w6,w0,w1,w3,w13,w12],[w6,w0,w1,w3,w12,w9],[w6,w0,w1,w3,w12,w8],[w6,w0,w1,w3,w12,w14],[w6,w0,w1,w3,w12,w14,w4],[w6,w0,w1,w3,w219,w4],[w6,w0,w1,w3,w9,w4],[w6,w0,w1,w3,w59,w4],[w6,w0,w1,w3,w87,w4],[w6,w0,w1,w23,w9,w4],[w6,w0,w1,w5,w12,w66],[w6,w81,w1,w3,w9,w4],[w6,w7,w1,w3,w16,w8,w4],[w6,w1,w82,w3,w16,w8,w4],[w6,w1,w3,w11,w5,w12],[w6,w1,w3,w11,w5,w12,w4],[w6,w1,w3,w11,w9,w4],[w6,w1,w3,w5,w12,w150],[w6,w1,w3,w64,w16,w4],[w6,w1,w3,w12,w8],[w6,w1,w3,w12,w8,w4],[w6,w1,w3,w9,w8,w4],[w6,w1,w3,w9,w56,w4],[w6,w1,w3,w16,w73,w4],[w205,w0,w1,w3,w9,w4],[w205,w0,w1,w3,w16,w4],[0x888888aa888888aa,w0,w1,w3,w16,w4],[0x888888f8888888f8,w2,w0,w1,w3,w5,w4],[w203,w0,w1,w3,w59,w4],[0x8888f8f888888888,w2,w0,w1,w3,w5,w4],[w115,w2,w0,w1,w3,w13,w4],[w115,w2,w0,w1,w3,w8,w4],[w115,w2,w0,w1,w3,w14,w4],[w115,w2,w1,w3,w8,w4],[0x88f888f888888888,w2,w0,w1,w3,w5,w4],[w93,w0,w1,w3,w5,w12],[w93,w0,w1,w3,w9,w4],[w42,w2,w0,w7,w3,w9],[w42,w2,w0,w7,w23,w5],[w104,w0,w7,w120,w3,w5,w4],[w208,w0,w1,w120,w3,w5,w4],[w57,w2,w0,w94,w3,w5,w4],[w57,w2,w0,w95,w3,w5,w4],[w57,w0,w1,w3,w5,w12],[w57,w0,w1,w3,w9,w4],[w57,w0,w1,w23,w5,w4],[w62,w0,w1,w43,w3,w5],[w62,w0,w1,w43,w3,w5,w4],[w62,w0,w1,w3,w5,w12],[w62,w0,w1,w3,w5,w12,w4],[w62,w0,w1,w3,w9,w4],[w92,w0,w1,w3,w12,w8],[w92,w0,w1,w3,w9,w4],[w119,w0,w1,w35,w5,w4],[w34,w2,w0,w218,w3,w59,w4],[w34,w2,w0,w1,w3,w12,w59],[w34,w0,w218,w3,w59,w4],[w34,w0,w7,w1,w3,w59],[w34,w0,w1,w44,w3,w5],[w34,w0,w1,w99,w3,w5],[w34,w0,w1,w43,w3,w5],[w34,w0,w1,w3,w5,w12],[w34,w0,w1,w3,0xffff0a0affff0808,w4],[w34,w0,w1,w3,w32,w4],[w34,w0,w1,w3,w13,w4],[w34,w0,w1,w3,w12,w59],[w34,w0,w1,0xff0aff0aff08ff08,w5,w4],[w34,w0,w1,w50,w5,w4],[w34,w0,w1,w35,w5,w4],[0xaaaaaaaaaaaa8888,w0,w1,w3,w13,w4],[w2,0xaaaafafa0000f0f0,w0,w1,w3,w8,w4],[w2,0xaaeeaaee00cc00cc,w0,w1,w5,w14,w4],[w2,0xaaffaaee00ff00cc,w0,w1,w3,w5,w4],[w2,0xaeaeaeae0c0c0c0c,w0,w7,w3,w5],[w2,0xbbbbbbbb88888888,w0,w7,w1,w3,w5],[w2,w45,w0,w7,w3,w9],[w2,w45,w0,w7,w23,w5],[w2,w113,w7,w69,w3,w5,w4],[w2,0xc8c8c8c888888888,w1,w69,w3,w5,w4],[w2,w0,0xcceeccee00aa00aa,w1,w5,w14,w4],[w2,w0,0xf000f070f000f070,w1,w3,w13,w4],[w2,w0,w139,w43,w3,w5],[w2,w0,w214,w7,w35,w5,w4],[w2,w0,0xf0a0f0a0f000f000,w7,w23,w5],[w2,w0,0xf0f08080f0f08080,w1,w3,w147,w4],[w2,w0,0xf0f0a080f0f0a080,w1,w3,w116,w4],[w2,w0,w83,w1,w3,w56,w4],[w2,w0,w218,w3,w59,w4],[w2,w0,0xf0f0a0a0f0f0a000,w3,w87,w4],[w2,w0,w49,0xf3f3b3b300000000,w3,w5],[w2,w0,w49,w44,w3,w5],[w2,w0,w49,w3,w64,w4],[w2,w0,w49,w3,w32,w4],[w2,w0,w49,w3,0xffff4c4cffff4c4c,w4],[w2,w0,w49,w3,w102,w4],[w2,w0,w49,w3,w73,w4],[w2,w0,w49,w50,w5,w4],[w2,w0,w49,0xff0cff4cff0cff4c,w5,w4],[w2,w0,w49,w40,w5,w4],[w2,w0,0xf0f0e0e0c0c0c0c0,w3,w5,w12],[w2,w0,0xf0f0e0e0f0f0c0c0,w3,w9,w4],[w2,w0,w95,w1,w3,w13,w4],[w2,w0,0xf0f0f080f0f0f080,w1,w3,w13,w4],[w2,w0,w179,w3,w5,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 63) (nx := stop_x_5) (decHints stop_P 776 [0x3f0e06b31121b02,0x960df61b602103f,0x1b95f0960df6685f,0x221e03ebb1e1b01b,0x22401e20e52551e3,0x70df30ebb1e60526,0x31b1b9e022022026,0x2760df2fc22313f3,0xc2fc3f2f23c32f1f,0x2b00310e24e0220f,0x6fc4e3223323f23,0x3013f20f37c51f,0x3002f1b1b3e07c7c,0x1f0bb1b1ba3f7c3,0x365c3fb3f26312f1,0x33c3c33223322d3f,0xe685f62236560e56,0xc41f7c6611f667c0,0x3638b332233667c7,0xe5360e51e63632e6,0x6655233f2556c1f7,0x3e00e3b0f30c6355,0xd1b22f0e0a5f1b1b,0xe066001e21e0ede,0x661e21e066004e6,0x62266001e21e0660,0xc227c0e6e3f6668f,0x1e055667c0e621f7,0xdffc3f3f66001e2,0x3f2553e24e501fd7,0xc2b0f320c250e23,0x1e23223e1b221b00,0x2e6a0f7c7b7bb5f6,0x336611f627c6227c,0x3f301f0e3a1f36e5,0xb8b3fc512f552230,0x3fc81fd3ffc52258,0xf0e282f5e3f25322,0x1f3211f23b2f2233,0x3b0f0efc33fc5e33,0x313f3e322efc2325,0x960df1e2eded32e2,0x30f02f0e251f204f,0x522e51e211ffc2e2,0x1e02233fb0f235e2,0xe466000e60660022,0x20660e0111e05502,0xecb4e65e2440020,0x1b1b0e11e0661e0,0x1b1b0e3b1e0bb0e1,0x4e2c4e6023b3b0,0x25e5001e1b661e1b,0xeded30e23e070725,0x3e030e292f2330e2,0x100661e166113322,0xe1011000e1001e61,0xe11b1b2e010143f0,0xc0e6116616337e01,0x61166338e00e10e1,0xe03ce02e1c0e6116,0xe05efb2e06b40223,0xe0bb1ecb0e100e13,0xe0663223e033ecb1,0xb4ecb2dc2f1b01b0,0x3e6f0f09c51fbbb,0x1e211001e61e2110,0x3e2112210e25e511,0xe420e53e2112211,0xe520e50e20e52422,0x1663ecb10e610e60,0x20e11e621e166221,0xecb0e2c5f2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w2,w0,w179,w5,w12,w66],[w2,w0,0xf0f0f0a0f0f0f000,w3,w9,w4],[w2,w0,w7,w1,w3,w11,w9],[w2,w0,w7,w1,w3,w210,w4],[w2,w0,w7,w1,w3,0xffff0808ffff8888,w4],[w2,w0,w7,w1,w3,w60,w41],[w2,w0,w7,w1,w3,w13,w4],[w2,w0,w7,w1,w3,w13,w114],[w2,w0,w7,w1,w3,w13,w48],[w2,w0,w7,w1,w3,w13,w31],[w2,w0,w7,w1,w3,w13,w41],[w2,w0,w7,w1,w3,w13,0xffffffffffff8888],[w2,w0,w7,w1,w3,0xffffa8a8ffff8888,w4],[w2,w0,w7,w1,w3,w116,w4],[w2,w0,w7,w1,w3,w9,w8],[w2,w0,w7,w1,w3,w9,w56],[w2,w0,w7,w1,w3,w9,w106],[w2,w0,w7,w1,w3,w59],[w2,w0,w7,w1,w3,w87],[w2,w0,w7,w1,w35,w5,w48],[w2,w0,w7,w1,w35,w5,w41],[w2,w0,w7,w1,w23,w5,w8],[w2,w0,w7,0xf2f2f2f2a2a2a2a2,w3,w5,w4],[w2,w0,w7,0xf3f3a2a2f3f3a2a2,w3,w5,w4],[w2,w0,w7,0xf3f3f3f3c0c0c0c0,w3,w5],[w2,w0,w7,w176,w3,w5],[w2,w0,w7,0xf4f4f4f4c4c4c4c4,w3,w5,w4],[w2,w0,w7,0xf5c4f5c4f5c4f5c4,w3,w5,w4],[w2,w0,0xf0f0f0f000007070,w1,w3,w13,w4],[w2,w0,0xf0f0f0f000b000b0,w1,w35,w5,w4],[w2,w0,w117,w1,w3,w13,w4],[w2,w0,w117,w70,w3,w5,w4],[w2,w0,w117,w82,w3,w5,w4],[w2,w0,w117,w3,w13,w4],[w2,w0,w75,w44,w3,w5],[w2,w0,w75,w3,w32,w4],[w2,w0,w75,w3,0xffff0c0cffff4c4c,w4],[w2,w0,w75,w50,w5,w4],[w2,w0,w75,0xff0cff0cff4cff4c,w5,w4],[w2,w0,w53,w1,w3,w13,w4],[w2,w0,w53,w1,w35,w5,w4],[w2,w0,w53,w44,w3,w5],[w2,w0,w53,w43,w3,w5],[w2,w0,w53,w3,w5,w12],[w2,w0,w53,w3,w32,w4],[w2,w0,w53,w3,w13,w4],[w2,w0,w53,w50,w5,w4],[w2,w0,w53,w35,w5,w4],[w2,w0,w30,w1,w3,w13,w4],[w2,w0,w30,0xf2f2f2f2f222f222,w3,w5,w4],[w2,w0,w30,w44,w3,w5],[w2,w0,w30,0xf4f4f4f4f444f444,w3,w5,w4],[w2,w0,w30,w216,w3,w5,w4],[w2,w0,w30,w43,w3,w5],[w2,w0,w30,w3,w5,w12],[w2,w0,w30,w3,w32,w4],[w2,w0,w30,w3,0xffff0c0cffff0ccc,w4],[w2,w0,w30,w3,w13,w4],[w2,w0,w30,w16,w14,w4],[w2,w0,w88,w1,w3,w13,w4],[w2,w0,w88,w1,w35,w5,w4],[w2,w0,w88,w3,w32,w4],[w2,w0,0xf0f0f0f0f0f08080,w1,w3,w13,w4],[w2,w0,0xf0f0f0f0f0f08080,w3,w13,w4],[w2,w0,w1,0xf0f0f7f700000000,w3,w13],[w2,w0,w1,0xf0f0f8f800008888,w3,w5,w4],[w2,w0,w1,0xf0f8f0f800880088,w3,w5,w4],[w2,w0,w1,0xf0fbf0fb00000000,w35,w5],[w2,w0,w1,w207,w11,w5,w4],[w2,w0,w1,0xf3a2f3a2f300f300,w5,w4],[w2,w0,w1,0xf3f3a2a2f3f30000,w3,w4],[w2,w0,w1,0xf4f4f444f4f4f444,w3,w5,w4],[w2,w0,w1,0xf4f4f4f4f444f444,w3,w5,w4],[w2,w0,w1,0xf4f4f4f4f4f44444,w3,w5,w4],[w2,w0,w1,0xf8f8f888f8f8f888,w3,w5,w4],[w2,w0,w1,w215,w3,w5,w114],[w2,w0,w1,w215,w3,w13,w4],[w2,w0,w1,w70,w3,w5,w4],[w2,w0,w1,w70,w3,w13,w4],[w2,w0,w1,w216,w3,w5,w4],[w2,w0,w1,0xf8f8f8f8f8f88888,w3,w5,w4],[w2,w0,w1,w43,0xfafafefe0000cccc,w3,w5],[w2,w0,w1,w43,0xfafefafe00cc00cc,w3,w5],[w2,w0,w1,w43,w3,w63],[w2,w0,w1,w43,w3,0xffff0404ffffcccc],[w2,w0,w1,0xfafafefe0000cccc,w3,w5,w4],[w2,w0,w1,0xfafefafe00cc00cc,w3,w5,w4],[w2,w0,w1,w80,w3,w13,w4],[w2,w0,w1,w3,w165,w13,w4],[w2,w0,w1,w3,w5,w12,w131],[w2,w0,w1,w3,w5,0xffffaaaa0c0c0808],[w2,w0,w1,w3,w5,w131,w4],[w2,w0,w1,w3,w5,0xffffaeae0c0c0c0c],[w2,w0,w1,w3,w5,0xfffff8f888888888,w4],[w2,w0,w1,w3,w63,w12],[w2,w0,w1,w3,w64,w12],[w2,w0,w1,w3,w64,w12,w4],[w2,w0,w1,w3,w32,w12],[w2,w0,w1,w3,w32,0xffffaeae00000000],[w2,w0,w1,w3,0xffff0f0cffffffcc,w4],[w2,w0,w1,w3,w109,w13,w4],[w2,w0,w1,w3,w148,w12],[w2,w0,w1,w3,0xffff888800000000,w147,w4],[w2,w0,w1,w3,w13,0xffff8f8f00000000,w4],[w2,w0,w1,w3,w13,w164,w4],[w2,w0,w1,w3,w13,0xfffff8f800000000,w4],[w2,w0,w1,w3,w13,w160,w4],[w2,w0,w1,w3,w13,0xffffff8800000000,w4],[w2,w0,w1,w3,w13,0xffffffff0f0f0808],[w2,w0,w1,w3,0xffff8a8affff8888,w4],[w2,w0,w1,w3,0xffffa8a8ffff8888,w4],[w2,w0,w1,w3,0xffffaa22ffffaa00,w4],[w2,w0,w1,w3,0xffffaa8800000000,w116,w4],[w2,w0,w1,w3,0xffffaa88ffffaa00,w4],[w2,w0,w1,w3,0xffffaa88ffffffcc,w4],[w2,w0,w1,w3,w12,w59],[w2,w0,w1,w3,w12,w87],[w2,w0,w1,w3,w12,w189],[w2,w0,w1,w3,w12,w8,w178],[w2,w0,w1,w3,w12,w8,w67],[w2,w0,w1,w3,w12,w56],[w2,w0,w1,w3,w12,w106],[w2,w0,w1,w3,w12,w73],[w2,w0,w1,w3,w12,w73,w4],[w2,w0,w1,w3,0xffffaaaa0f0f0a0a,w8,w4],[w2,w0,w1,w3,0xffffaaaaf0f0a0a0,w8,w4],[w2,w0,w1,w3,0xffffaeaeffff0c0c,w4],[w2,w0,w1,w3,0xffffaf8cffffaf8c,w4],[w2,w0,w1,w50,w5,w12],[w2,w0,w1,w50,w9,w4],[w2,w0,w1,0xff0fff08ff0fff08,w13,w4],[w2,w0,w1,0xff0fff0aff0fff00,w9,w4],[w2,w0,w1,0xff33ff22ff33ff00,w9,w4],[w2,w0,w1,w35,w5,0xffffffff0f040f04],[w2,w0,w1,w35,0xffff0000ffffff44,w4],[w2,w0,w1,w35,0xffff0f04ffff0f04,w4],[w2,w0,w1,0xff55ff04ff55ff04,w32,w4],[w2,w0,w1,w23,w32,w4],[w2,w0,w1,w23,0xffff0f0affff0f00,w4],[w2,w0,w1,w23,w13,w4],[w2,w0,w1,w23,w87,w4],[w2,w0,w1,w40,0xffff0f0cffff0f00,w4],[w2,w0,w1,w40,0xffffaa88ffffaa00,w4],[w2,w0,w1,w32,0xffffff0cff00ff00,w4],[w2,w0,w1,w13,0xffffff88ff00ff00,w4],[w2,w0,w1,w12,w8,w66],[w2,w0,w1,w12,w14,w66],[w2,w0,w1,w12,w14,w31],[w2,w0,w1,w12,w66,w106],[w2,w0,w1,0xffffaaaaff00aa00,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 63) (nx := stop_x_5) (decHints stop_P 468 [0x24ecb1e620ecb266,0x221166cbcb22d5f2,0x26e011c1b7b1b1b,0x2f016b7b013f02,0xfcbcb0114f9c9c7b,0x11000e10e0bbbb24,0xe10e010134f0e10,0xb1e0101e5f0e10e0,0xe1f3b0e73e071003,0x600369e072e30e3b,0x2be2f36633ecb12e,0x33223b0e223f1e31,0xb0e244f2211e6211,0x22e40e21e1be30ec,0xe1b33e01144f11e,0xe02bbbb1e07758f7,0x5255fb1f3e022310,0x3e5a2f4e2c11e512,0xa1f321256e615e2c,0x3e51237250e210e2,0xf324472523e57252,0x32257250e212e245,0xe20022002200223,0x1e62e1c0e2113e65,0xe521e521ecb0e211,0xc3e611f623d3f120,0x26677229c0e291f9,0xb2cbcb222ecb1e62,0xe5221e533f52aba,0x52b0f54f22552252,0x22002200223231,0x21e0221e072523e5,0x5f3ebb20e6221e02,0x5e0220e30e0bbbb7,0xf62002200223e022,0xc9c0e272f9c3e6e3,0x1ecb0e60e2660e29,0x31e20e1c22ecbc5f,0x21144f1e10e60e23,0x1e622662255abab2,0x4e1c20ecbd5f1ecb,0x5e21121e16233]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w2,w0,0xf0f0f5f5c0c0c4c4,w3,w5,w4],[w2,w0,0xf0f0f5f5f000f500,w3,w5,w4],[w2,w0,0xfafafafa0a0a0a0a,w69,w3,w5,w4],[w2,w0,w120,0xfcfcfcfc0c0c0c0c,w3,w5,w4],[w2,w170,w1,w3,w32,w4],[w2,w90,w1,w35,w5,w4],[w2,w126,w29,w11,w5,w4],[w2,w30,w206,w11,w5,w4],[w2,w30,w29,w11,w5,w4],[w2,w1,w176,w11,w5,w4],[w2,w1,w70,w3,w11,w5,w4],[w2,w1,w70,w3,w5,w8,w4],[w2,w1,0xfcecfcecfcccfccc,w23,w5,w4],[w2,w1,w69,w35,w5,w4],[w0,w1,w70,w3,w5,w16,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 63) (nx := stop_x_5) (decHints stop_P 44 [0x555e02b3fbfb0e62,0x33001e61e73e61e7,0xc55331e3be1f3b3b,0xf1e6001b1b66f3f0,0x1f3]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ stop_d_6_3)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 stop_l_6_3)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 465 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w52,w19,w2,w0,w7,w3,w5],[w52,w22,w2,w0,w7,w3,w5],[w52,w15,w2,w1,w3,w5,w8,w4],[w52,w85,w2,w0,w1,w3,w5],[w52,w2,w0,w128,w1,w3,w5],[w52,w2,w0,w1,w44,w3,w5],[w52,w2,w0,w1,w99,w3,w5],[w52,w2,w0,w1,w80,w3,w5],[w52,w2,w0,w1,w3,w5,w60,w4],[w52,w2,w0,w1,w3,w5,w103],[w52,w2,w0,w1,w3,w5,w122],[w52,w2,w0,w1,w3,w32,w4],[w52,w2,w0,w1,w3,w13,w4],[w52,w2,w0,w1,w50,w5,w4],[w72,w77,w2,w0,w3,w5,w4],[w72,w2,w0,w1,w43,w3,w5],[w72,w2,w0,w1,w3,w5,w12],[w24,0x333300000000,w2,w0,w1,w3,w5],[w24,w133,w2,w0,w1,w3,w5],[w24,w28,w15,w2,w0,w1,w3,w5],[w24,w28,w2,w0,w33,w1,w3,w5],[w24,w28,w2,w0,w1,w3,w8],[w24,0x2222222200000000,w2,w0,w1,w3,w5],[w24,w15,w2,w1,w3,w5,w8,w4],[w24,w132,w2,w0,w1,w3,w5,w4],[w24,w27,w2,w0,w1,w3,w5,w16],[w24,w18,w10,w0,w1,w3,w5],[w24,w76,w10,w2,w0,w1,w3],[w24,w85,w2,w0,w1,w3,w5],[w24,w6,w10,w0,w1,w3,w5],[w24,w97,w2,w0,w1,w3,w5],[w24,w10,w2,w0,w1,w3,w5,w8],[w24,w10,w2,w0,w1,w3,w9],[w24,w10,w2,w0,w1,w23,w5],[w24,w2,w173,w0,w1,w3,w5],[w24,w2,w0,w175,w1,w3,w5],[w24,w2,w0,w81,w1,w3,w5],[w24,w2,w0,w1,w3,w5,w60,w4],[w24,w2,w0,w1,w3,w5,w103],[w24,w2,w0,w1,w3,w5,w136],[w24,w2,w0,w1,w3,w5,w12],[w24,w2,w0,w1,w3,w5,w9],[w24,w2,w0,w1,w3,w13,w4],[w24,w2,w0,w1,w3,w9],[w24,w2,w0,w1,w3,w16,w8,w4],[w24,w2,w0,w1,w35,w5,w4],[w24,w2,w0,w1,w23,w5],[0xf2f2f2f2,w15,w2,w0,w1,w3,w5],[0xfafafafa,w21,w2,w0,w1,w3,w5],[0xfafafafa,w2,w0,w1,w3,w5,w8],[0xff44ff44,w2,w0,w1,w35,w5,w4],[0xffff0c0c,w2,w0,w1,w3,w32,w4],[0xffff2222,w2,w0,w1,w3,w5,w60,w4],[0xffff8888,w2,w0,w1,w3,w13,w4],[0xffffaaaa,w22,w2,w0,w1,w3,w5],[0xffffaaaa,w2,w0,w1,w29,w3,w5],[0xffffcccc,w28,w2,w0,w1,w3,w8],[0xaaaaaaaaaa,w2,w0,w1,w3,w5,w4],[0xcc000000cc,w15,w2,w1,w3,w5,w4],[0xf0000000f0,w6,w2,w0,w1,w3,w5,w4],[0xff00000000,w6,w2,w0,w1,w3,w5,w4],[0xa0a0000aaaa,w2,w0,w1,w3,w5,w4],[0xa0aaaaaaaaa,w2,w0,w1,w3,w5,w4],[w138,w6,w0,w1,w3,w13,w4],[w138,w2,w0,w7,w1,w3,w5,w4],[w138,w2,w0,w1,w3,w13,w4],[0x22220000aaaa,w2,w0,w1,w3,w5,w4],[0x2222aaaaaaaa,w2,w0,w1,w3,w5,w4],[0x2a2a00002a2a,w2,w0,w1,w3,w5,w4],[0x44440000cccc,w2,w0,w1,w3,w9,w4],[0x4444cccccccc,w2,w0,w1,w3,w5,w12],[0x50500000f0f0,w2,w0,w1,w3,w9,w4],[w71,w2,w0,w1,w3,w5,w12],[w149,w2,w0,w1,w5,w12],[0x707000007070,w6,w2,w0,w1,w3,w5,w4],[0x707000007070,w6,w2,w0,w1,w3,w13,w4],[0x707000007070,w2,w0,w1,w3,w13,w4],[0x777700000000,w2,w0,w1,w3,w13,w4],[0x888800008888,w2,w0,w7,w1,w3,w5,w4],[0x88880000aaaa,w2,w0,w1,w3,w5,w4],[0x8888aaaaaaaa,w2,w0,w1,w3,w5,w4],[0x8a8a00008a8a,w2,w0,w1,w3,w5,w4],[0xa2a20000a2a2,w2,w0,w1,w3,w5,w4],[0xa2a20000a2a2,w2,w0,w1,w3,w32,w4],[0xa8a80000a8a8,w2,w0,w1,w3,w5,w4],[0xaa220000aa22,w2,w0,w1,w3,w5,w4],[0xaa880000aa88,w2,w0,w1,w3,w5,w4],[w133,w18,w0,w1,w3,w5,w4],[w133,w6,w0,w1,w3,w5,w4],[0xaaaa00000a0a,w2,w0,w1,w3,w5,w4],[0xaaaa00002222,w2,w0,w1,w3,w5,w4],[0xaaaa00002222,w2,w0,w1,w3,w63,w4],[0xaaaa00008888,w34,w0,w1,w3,w5,w4],[0xaaaa00008888,w2,w0,w1,w3,w5,w4],[0xaaaa0000a0a0,w2,w0,w1,w3,w5,w4],[0xaaaa0000aa00,w2,w0,w1,w3,w5,w4],[w20,w17,w6,w1,w3,w5,w4],[w20,w96,w0,w1,w3,w5,w4],[w20,w98,w2,w0,w3,w5,w4],[w20,w84,w2,w0,w3,w5,w4],[w20,w27,w2,w0,w7,w1,w3,w5],[w20,w18,w0,w7,w1,w3,w5,w4],[w20,w6,w0,w7,w1,w3,w5,w4],[w20,w6,w0,w1,w3,w13,w4],[w20,w6,w1,w3,w11,w5,w4],[w20,w97,w0,w1,w3,w5,w4],[w20,w93,w0,w1,w3,w5,w4],[w20,w57,w0,w1,w3,w5,w4],[w20,w62,w0,w1,w3,w5,w4],[w20,w34,w0,w1,w3,w5,w4],[w20,w2,0xcccc4c4ccccc4c4c,w1,w3,w5,w4],[w20,w2,w0,w53,w3,w5,w4],[w20,w2,w0,w30,w3,w5,w4],[w20,w2,w0,w1,w44,w3,w5],[w20,w2,w0,w1,w80,w3,w5,w4],[w20,w2,w0,w1,w3,w188,w5,w4],[w20,w2,w0,w1,w3,w5,w123],[w20,w2,w0,w1,w3,w191,w4],[w20,w2,w0,w1,w3,w63,w4],[w20,w2,w0,w1,w3,w112,w4],[w20,w2,w0,w1,w3,w105,w4],[w20,w2,w0,w1,w3,w32,w4],[w20,w2,w0,w1,w3,w60,w4],[w20,w2,w0,w1,w3,w13,w4],[w20,w2,w0,w1,w3,w171,w4],[w20,w2,w0,w1,w3,w9,w4],[w20,w2,w0,w1,w204,w5,w4],[w20,w2,w0,w1,w50,w5,w4],[w20,w2,w0,w1,w23,w5,w4],[w20,w2,w0,w1,w40,w5,w4],[w20,w2,0xccccececccccecec,w1,w3,w5,w4],[w21,w194,w2,w0,w3,w5,w4],[w21,w98,w2,w0,w3,w5,w4],[w21,w84,w2,w0,w3,w5,w4],[w21,w15,w2,w7,w1,w3,w5,w4],[w21,w201,w2,w1,w3,w5,w4],[w21,w144,w2,w1,w3,w5,w4],[w21,w27,w2,w0,w7,w1,w3,w5],[w21,0x3333333322222222,w2,w1,w3,w5,w4],[w21,w38,w6,w1,w3,w5,w4],[w21,w121,w0,w1,w3,w5,w4],[w21,w6,w10,w1,w3,w5,w4],[w21,w6,w2,w7,w1,w3,w5,w4],[w21,w34,w0,w1,w3,w5,w4],[w21,w2,w0,w7,w1,w3,w5,w103],[w21,w2,w0,w7,w1,w3,w8,w4],[w21,w2,w0,w75,w3,w5,w4],[w21,w2,w0,w53,w3,w5,w4],[w21,w2,w0,w30,w3,w5,w4],[w21,w2,w0,w1,0xf0f0fcfc00000000,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1620 [0x10e01e11b1b16e0,0x11e0111e02e11e1b,0xb3b0e012e0111b1b,0x6b16b26b21b1b003,0xe52e0112e1b004e7,0xe11e1b338e00e11,0x5e11b1b74e0111e0,0x20e0113e01e684e0,0xe21eab4e0187bb2,0x3111e22e6b0e11e0,0x30e105e34228e01e,0x3300305e35228e03,0x3300305e35228e0,0x8b11278f20e5228e,0x2df23e588e0101e1,0x1e14e51e08b11270,0x8b112212df20e522,0xe10013311e85e561,0xf1b2e03e10118831,0x10f1e01c10e1b72,0xe7443310f3e32e10,0xfbb0e1b82f1b5e00,0x110f16b200bbbb21,0xfb13873fb1181655,0x3330f37e00e300e7,0xb4e01c00e10e00e1,0x1ecb34e00e1bf0f1,0x300e7000ebb303e3,0x1b3331f3be00e10e,0xb3e31b1b6e04e31b,0xe3ebeb81f92f0e6,0x4f1b8e0bbbb702e7,0x7bbbb00111c0e1b5,0xb0e1b7e0bbbb702e,0x4e700f0f0ebb54fb,0xe00ebb3000e11ebb,0xc1fcb6e06b700e71,0x114e02e7bbbbcbcb,0x1fb2210ebbdbd4e0,0x71eab0e11e01872b,0x7e73e10eab3306e,0x2c661fb2210ebb33,0xeb1a0f003382e14e,0xcbcbb2f2ecb0e1eb,0x1e11e1c1e100e1c1,0x81f1e101c0338b8b,0xeabbbbb4e1ebeb10,0x3e35227c0f6e703,0x15e730c0c3301e30,0xe031f05c5e1c188,0x111c1c1e1b2e030f,0xbbbb091f00e1c1e0,0xc1b20f01041f1010,0x1a0f313032df20e1,0x1e3088f034b4b230,0xd3304e74e352237b,0x6e05e0b87e0b3bdb,0xe0bbbb0370df1e1b,0xbbbb092f01bbdbd1,0x7ab1bbd2ebb1b1b0,0x6b555e6b0e51e08e,0x6b5e16e21e08e76b,0x1df006e53e22e1ce,0x8b332a32df21e51d,0x221e16e7321e37e7,0x70e2877123e71e34,0x1e352230d1df006e,0x133ad0df311325e7,0xb532d1f23314e51e,0x5133110e393f3313,0xe613e61127271e15,0xaeab8e0114e22e16,0x2761df0e02e24e0,0x1202ab012f5f305,0xe14e4ae00e13e28e,0xb01e24e30e0db003,0xe22e08b3e012b106,0xe04e73e28e025e73,0xe28e05e712244228,0x1c1c14e2ce00e13,0x5220022e0c3f0087,0x912df23e51fbfb4e,0xfb55d2f55658b152,0xe62e21e85582e5fb,0xe68111c1c14e2111,0x661fb2211e211203,0xe70f43f82e14e2c,0xcb24f6ecb34f1e5f,0x2fe40f8814f81cb,0x5aec40df0e5f1f58,0xf2f560dfbbbbfbfb,0xe87ebb1e80e560df,0x3e21a61df21264f1,0x11b12df334e231e6,0x4e230020e35e2022,0xf1df032e2368f0e3,0x113e28e081c0f105,0xae06e34422ae00e7,0xe21e0115e00e13e2,0x90e0e42df2e04e73,0x112e025e73e22e0,0xe73e28e07113e24e,0x4e07110ec2e28e04,0x6e010022003e7cc2,0xe033001e23e761f3,0xe13e2ae00e13e28,0x2e68e025e73e2ce0,0x1c2e28e00e16e71c,0x13e28e00e10e01e1,0x1e11c1e2882de00e,0xe1220e01e23e38e0,0x13e68e012e00e104,0x2e13e28e012e02e,0x5f01060b5f2e022e,0xb1e26e34e0db0e08,0x21e1b221e0c222e1,0x1006e32e01002232,0x10013e71e62e02e,0x1001b1b13e72e65e,0x6e04e123e72e23e0,0x73e28e00e15e73e6,0x15e70e64e44e725e,0x30e10e24e41e70e2,0x1e78e00e41e20e13,0x6b011e01e6b1e1b,0x11e1b9e0506b0088,0xe13e21e00e12e02e,0x2e16e28e02e13e01,0x24e714e22e022e0,0xe00e22e00e13e25e,0x6e796e25e0e42df2,0xb2e024e713e23e02,0x25e026e716e25e08,0xe28e00e22e00e13e,0x220025e78b10016,0x73e2ae025e73e28e,0xae025e73e28e025e,0x5e73e28e025e73e2,0xe68e025e73e28e02,0xe13e28e012e02e13,0x24e55e24e0522e02,0xe51e20e14e50155e,0x2e12e232000e3224,0x931df3e025e74e2,0x200295f20e06e30,0xe13e6ae004f1330,0xe10019c002e16e0,0x2e24e36e42e2069c,0x2e3664e34e44e711,0x4225b5b0e22e12e2,0x1182e15e31124e3]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w21,w2,w0,w1,0xf0f0fcfc0000cccc,w3,w5,w4],[w21,w2,w0,w1,w43,w3,w5],[w21,w2,w0,w1,w43,w3,w5,w4],[w21,w2,w0,w1,w80,w3,w5,w4],[w21,w2,w0,w1,w3,w197,w5,w4],[w21,w2,w0,w1,w3,w9,w4],[w21,w2,w0,w1,w23,w5,w4],[w21,w2,w200,w1,w3,w5,w4],[w21,w2,w190,w1,w3,w5,w4],[w21,w2,w1,w69,w3,w5,w4],[0xcccc0000eeee,w2,w0,w1,w3,w5,w4],[0xcccc0000fcfc,w2,w0,w1,w3,w5,w4],[0xccccaaaaeeee,w2,w0,w1,w3,w5,w4],[0xccccf0f0fcfc,w2,w0,w1,w3,w5,w4],[0xccee0000ccee,w2,w0,w1,w3,w5,w4],[0xccfc0000ccfc,w2,w0,w1,w3,w5,w4],[0xcece0000cece,w2,w0,w1,w3,w5,w4],[0xdcdc0000dcdc,w2,w0,w1,w3,w5,w4],[0xdddd0000cccc,w2,w0,w1,w3,w5,w4],[0xecec0000ecec,w2,w0,w1,w3,w5,w4],[0xeeee0000cccc,w2,w0,w1,w3,w5,w4],[0xeeee0000eeee,w6,w0,w1,w3,w5,w4],[0xeeee0000eeee,w2,w0,w7,w1,w3,w5,w4],[0xf0f000000000,w6,w2,w0,w1,w3,w5,w4],[0xf0f000000000,w2,w0,w1,w3,w8,w4],[w26,w25,w2,w0,w1,w14,w4],[w26,w17,w2,w0,w1,w14,w4],[w26,w68,w2,w0,w1,w3,w4],[w26,0xf0f0c0c0f0f0c0c,w2,w0,w3,w8,w4],[w26,w15,w2,w1,w3,w8,w4],[w26,w111,w2,w0,w1,w3,w5,w4],[w26,w18,w10,w0,w1,w3,w5,w4],[w26,w65,w2,w0,w1,w3,w5,w4],[w26,w38,w6,w0,w1,w3,w5,w4],[w26,w6,w10,w0,w1,w3,w5,w4],[w26,w6,w2,w0,w1,w3,w13,w4],[w26,w6,w2,w0,w1,w3,w8,w4],[w26,w6,w2,w0,w1,w3,w14,w4],[w26,w6,w2,w1,w3,w8,w4],[w26,w97,w2,w0,w1,w3,w5,w4],[w26,w124,w2,w0,w1,w3,w5,w4],[w26,0x8888a8a88888a8a8,w2,w0,w1,w3,w5,w4],[w26,0x8888c8c88888c8c8,w2,w0,w1,w3,w5,w4],[w26,w10,w2,w0,w1,w3,w8,w4],[w26,w2,w135,w1,w3,w8,w4],[w26,w2,w36,w0,w1,w3,w8,w4],[w26,w2,w0,w168,w3,w8,w4],[w26,w2,w0,w1,w3,w64,w4],[w26,w2,w0,w1,w3,w146,w4],[w26,w2,w0,w1,w3,w13,w4],[w26,w2,w0,w1,w3,w9,w4],[w26,w2,w0,w1,w3,w122,w8,w4],[w26,w2,w0,w1,w3,w102,w4],[w26,w2,w0,w1,w3,w73,w4],[w26,w2,w0,w1,w35,w5,w4],[w26,w2,w0,w1,w23,w5,w4],[w26,w2,w0,w1,w40,w5,w4],[w26,w2,w90,w1,w3,w8,w4],[0xf3f300000000,w2,w0,w1,w3,w32,w4],[0xf8f80000f8f8,w6,w2,w0,w1,w3,w5,w4],[0xfafa0000fafa,w2,w0,w1,w3,w8,w4],[0xfafa0000fafa,w2,w0,w1,w3,w14,w4],[0xfcfc0000cccc,w2,w0,w1,w3,w5,w4],[w141,w6,w2,w0,w1,w3,w5,w4],[w141,w10,w2,w0,w1,w3,w5,w4],[w141,w2,w36,w0,w1,w3,w5,w4],[w141,w2,w0,w1,w3,w14,w4],[0xff220000ff22,w2,w0,w1,w3,w5,w4],[0xff330000ff00,w2,w0,w1,w3,w5,w4],[0xff440000ff44,w2,w0,w1,w3,w5,w4],[0xff440000ff44,w2,w0,w1,w35,w5,w4],[0xff550000ff00,w2,w0,w1,w3,w5,w4],[0xff880000ff88,w2,w0,w1,w3,w5,w4],[0xffaa0000ff00,w2,w0,w1,w3,w5,w4],[0xffaa0000ff00,w2,w0,w1,w23,w5,w4],[0xffaa0000ffaa,w2,w0,w1,w5,w4,w31],[0xffcc0000ff00,w2,w0,w1,w3,w5,w4],[0xffcc0000ff00,w2,w0,w1,w40,w5,w4],[w74,w25,w2,w0,w1,w5,w4],[w74,w17,w2,w0,w1,w5,w4],[w74,w39,w2,w0,w1,w5,w4],[w74,w19,w2,w0,w1,w3,w5,w4],[w74,w37,w2,w0,w1,w3,w5,w4],[w74,w15,w2,w1,w3,w5,w4],[w74,w6,w2,w1,w3,w5,w4],[w74,w10,w2,w0,w1,w3,w5,w4],[w74,w2,w0,w1,w5,w4,w31],[w153,w6,w2,w0,w1,w3,w5,w4],[w153,w2,w0,w1,w3,w8,w4],[w28,w25,w2,w0,w1,w14,w4],[w28,w17,w2,w0,w1,w14,w4],[w28,w68,w2,w0,w1,w3,w4],[w28,w19,w2,w0,w7,w3,w5],[w28,w19,w2,w0,w1,w3,w8,w4],[w28,w22,w2,w0,w7,w3,w5],[w28,w15,w2,w0,w7,w1,w3,w5],[w28,w15,w2,w1,w3,w8,w4],[w28,w6,w2,w0,w7,w1,w3,w5],[w28,w6,w2,w0,w1,w3,w14,w4],[w28,w6,w2,w1,w3,w8,w4],[w28,w104,w2,w0,w1,w3,w5,w4],[w28,w57,w2,w0,w1,w3,w5,w4],[w28,w2,w0,w7,w1,w3,w8],[w28,w2,w0,w1,w3,w64,w4],[w28,w2,w0,w1,w3,w32,w4],[w28,w2,w0,w1,w3,w146,w4],[w28,w2,w0,w1,w3,w13,w4],[w28,w2,w0,w1,w3,w122,w8],[w28,w2,w0,w1,w3,w73,w4],[w28,w2,w0,w1,w50,w5,w4],[w28,w2,w0,w1,w35,w5,w4],[0xffff0000aaaa,w2,w0,w1,w3,w8,w4],[0xffff0000f0f0,w2,w0,w1,w3,w8,w4],[0xffff0000ff00,w2,w0,w1,w3,w8,w4],[0xa000aaaaaaaaa,w2,w0,w1,w3,w5,w4],[0x22002200220022,w2,w0,w7,w1,w3,w5,w4],[0x220022aaaaaaaa,w2,w0,w1,w3,w5,w4],[0x88008800880088,w2,w0,w7,w1,w3,w5,w4],[0x880088aaaaaaaa,w2,w0,w1,w3,w5,w4],[w25,w19,w2,w0,w1,w5,w14,w4],[w25,w22,w2,w0,w1,w5,w14,w4],[w25,w22,w2,w1,w11,w5,w4],[w25,w37,w2,w0,w1,w5,w14,w4],[w25,w15,w2,w1,w11,w5,w4],[w25,w161,w2,w0,w1,w5,w4],[w25,w27,w2,w0,w7,w1,w3,w5],[w25,w6,w2,w0,w1,w5,w14,w4],[w25,w6,w2,w1,w11,w5,w4],[w25,w57,w0,w1,w3,w5,w4],[w25,w10,w2,w0,w1,w5,w14,w4],[w25,w2,w36,w0,w1,w5,w14,w4],[w25,w2,w0,w7,w1,w11,w5,w4],[w25,w2,w0,w7,0xf0faf0faf0faf0fa,w3,w5,w4],[w25,w2,w0,w1,0xf0faf0fa00000000,w3,w5],[w25,w2,w0,w1,0xf0faf0fa00000000,w3,w5,w4],[w25,w2,w0,w1,w44,w3,w5],[w25,w2,w0,w1,w80,w3,w5,w4],[w25,w2,w0,w1,w3,w5,w122,w4],[w25,w2,w0,w1,w3,w32,w4],[w25,w2,w0,w1,w3,w13,w4],[w25,w2,w0,w1,w3,w9,w4],[w25,w2,w1,w29,w11,w5,w4],[0xaaccee00aaccee,w2,w0,w1,w3,w5,w4],[0xaaf0fa00aaf0fa,w2,w0,w1,w3,w5,w4],[w17,w19,w2,w0,w1,w5,w14,w4],[w17,w22,w2,w7,w3,w5,w4],[w17,w22,w2,w1,w5,w14,w4],[w17,w77,w2,w0,w3,w5,w4],[w17,w37,w2,w0,w1,w5,w14,w4],[w17,w15,w2,w7,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1712 [0xcbcb0502df8e00e1,0x11880902df0208e2,0x83b1bbdbd0182e18,0x701c1c10886e29e0,0x8e0220022e795f0e,0x4e55e25e025e73e2,0xe61e17b7b222e722,0xe73e2ae00e310012,0xbae05e38e42e2006,0x16e78e46e73e08ea,0x28e42e26e73e2ae0,0x4e73e2ae0120e10e,0x22120e10e24e46e5,0x23e58114e21006e5,0xe025e70e29e44e07,0xe0a6e36e06e73e2a,0x2961df00600106b0,0x21190e21e33e2120,0x620e3b1e47e20e12,0x1e46e20e40e22e16,0x220e10e21e40e23b,0x40df444e21e420e4,0x23242e2002e40dfe,0x6b1e25521125e32e,0xdf05506e2698f20e,0x1df020d027b30901,0xf022f617c3212021,0x22b61df21002a61d,0x422402c61df628b0,0x2e2d61df431df0e2,0xf228b8b6606f20e3,0x20d007b7b02e222,0x21220d0d020d0212,0x91df2120d0d020d0,0x6222fb3f2429c022,0x20e00e20e10e2116,0x4e405e20e1226e14,0x202210e2e40df292,0x10e27b290e21e35e,0x3297e231e65e2022,0xe65e202211812df3,0x111c1c11886e2111,0x2423301e211203e6,0xe22e10e80e21e30e,0x1e2e40df22b21e45,0x42df63e240e27eeb,0xe27b334e23290e6f,0x23ecb1e65e200e60,0x1e64e24ebb23b772,0x200e623b33223ecb,0x2021ae212211663e,0x123e2c0e34e2100,0x21103e264f21164f,0xe212e2004e6b291e,0x2113e41e62e8b245,0x22120e10e28e42e,0x4281020d02120021,0x45e210e212422e12,0x2e2115e41e622cb2,0x2e28e0c225e1b1e6,0xe51ecb2e36ecb011,0x110e21e8b2211006,0xe3d006e533e26e58,0x6e533e26e57b3322,0x720e528113e21100,0x21e0c11225e1b6e5,0x11001e62e2321e1b,0x1b21e0c112e28822,0x1b001e62e21b224e,0xb224e1b23e0c221e,0x4422444e0c2e6221,0x112e2992211006e5,0x6e533e23e5abab,0x23e5cbcb33221ecb,0x25523222e61e233e,0x2e30e4222e62251e,0x330e52e23e40e362,0x1104210023d040e2,0x51e24e524e5ab420,0x31e25251f26e525e,0x2251f424281023d0,0x20e40e31e21e32e6,0xe212020d0332213f,0x5e4229c291e21103,0xe23e1324e42e2122,0xe40e22e44e21e460,0x2e41e36220e10e21,0x4430e21123e32e2,0x112b2b0e7b1000e1,0x2e102f1e2c331e14,0x2f9c119c0df2144,0x31141133100330e1,0x4433440e310e3a1f,0x201f1fb0e0441133,0x3e36b0e2a8f1e255,0xf3100811e210f01f,0xe242335521b1f145,0x3e323e323c3e2130,0x10a1f02101e23b1f,0xb1f5e1571df06002,0x134e130e102f101f,0x12e233200e244344,0x12e212e244122332,0xe212e24e17e22e12,0x37b12233212e3200,0xe230020e32e212e2,0x5e212e2345f1e317,0x3e240e21122321e1,0x2442ab44331e2421,0x20e32e210e230e,0x2e232e2440e34e23,0xb322334e230020e3,0x11e20e12e232e237,0xe12e210e2111e20e,0x10e23e1220e11e20,0xe1220e11e20e12e2,0xe70224e48e010e21,0x21122ae012b10500,0x106f1df00e702212,0x11228e0811b8f12b,0x21e1330030e096e3,0x424212c8f8b1d424,0x554e0d8f00d3f0b,0x28e0421e1774e53e,0xe63e20b22e01e74b,0x2553e23355443342,0x1e301fb550060e42,0xe01e7928e0254242,0x4000e200e23e0220,0x612f0e61e71e66e0,0x12e8f8b42421e11e,0x10070607b40542,0xd6e50500e5058e07,0x1e78e05050114052,0x5012b5d3f4e50505,0x3e28e0423050e050,0x3e73e28e0224e511,0xe7113e28e022022,0x8f3e01e20e0222e0,0xe012f003b3b62e0f,0x4e75e2ae01e50060,0x21e51129e40e54e2,0x46b366312fc0df0e,0xe07e2c2e740e32e,0xe2b6b6b2e31339e4,0xe0344330e4553343,0xe22e00e2c113e28,0x2b053321e1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w17,w15,w2,w1,w5,w14,w4],[w17,w201,w2,w1,w3,w5,w4],[w17,w132,w2,w1,w3,w5,w4],[w17,w27,w2,w0,w7,w1,w3,w5],[w17,w38,w6,w1,w3,w5,w4],[w17,w6,w10,w1,w3,w5,w4],[w17,w6,w2,w7,w1,w3,w5,w4],[w17,w6,w2,w1,w5,w14,w4],[w17,w6,w1,w3,w5,w16,w4],[w17,w104,w2,w1,w3,w5,w4],[w17,w57,w2,w1,w3,w5,w4],[w17,w10,w2,w0,w1,w5,w14,w4],[w17,w2,w0,w49,w3,w5,w4],[w17,w2,w0,w7,w1,w3,w187,w5],[w17,w2,w0,w7,w1,w11,w5,w4],[w17,w2,w0,w7,w155,w3,w5,w4],[w17,w2,w0,w1,0xf0fcf0fc00000000,w3,w5,w4],[w17,w2,w0,w1,w207,w3,w5,w4],[w17,w2,w0,w1,w43,w3,w5],[w17,w2,w0,w1,w43,w3,w5,w4],[w17,w2,w0,w1,w80,w3,w5,w4],[w17,w2,w0,w1,w3,w5,w12],[w17,w2,w0,w1,w3,w5,w12,w4],[w17,w2,w0,w1,w3,w9,w4],[w17,w2,w0,w1,w16,w14,w4],[w17,w2,w90,w1,w3,w5,w4],[w17,w2,w200,w1,w3,w5,w4],[w17,w2,w190,w1,w3,w5,w4],[w17,w2,w172,w1,w3,w5,w4],[w17,w2,w1,w69,w3,w5,w4],[w17,w2,w1,w29,w5,w14,w4],[0xccf0fc00ccf0fc,w2,w0,w1,w3,w5,w4],[w180,w2,w0,w7,w1,w3,w5,w4],[0xf000f000000000,w6,w2,w0,w1,w3,w5,w4],[w39,w15,w2,w1,w11,w5,w4],[w39,w18,w10,w0,w1,w3,w5,w4],[w39,w65,w2,w0,w1,w3,w5,w4],[w39,w38,w6,w0,w1,w3,w5,w4],[w39,w6,w2,w0,w1,w11,w5,w4],[w39,w6,w2,w0,w1,w5,w14,w4],[w39,w6,w2,w1,w11,w5,w4],[w39,w124,w2,w0,w1,w3,w5,w4],[w39,w10,w2,w0,w1,w11,w5,w4],[w39,w2,w36,w0,w1,w11,w5,w4],[w39,w2,w0,w1,w3,w5,w12],[w39,w2,w0,w1,w3,w13,w4],[w39,w2,w0,w1,w3,w9,w4],[w39,w2,w0,w1,w16,w14,w4],[0xff000c00ff000c,w2,w0,w1,w3,w32,w4],[0xff008800ff0088,w2,w0,w1,w3,w13,w4],[0xff00aa00ff0000,w2,w0,w1,w3,w9,w4],[0xff00aa00ff00aa,w37,w2,w0,w1,w3,w5,w4],[w68,w19,w2,w0,w1,w3,w5,w4],[w68,w37,w2,w0,w1,w3,w5,w4],[w68,w15,w2,w1,w3,w5,w4],[w68,w6,w2,w1,w3,w5,w4],[w68,w10,w2,w0,w1,w3,w5,w4],[w68,w2,w0,w1,w3,w16,w4],[w47,w19,w2,w0,w7,w3,w5],[w47,w22,w2,w0,w7,w3,w5],[w47,w77,w2,w0,w3,w5,w4],[w47,w15,w2,w0,w7,w1,w3,w5],[w47,w6,w2,w0,w7,w1,w3,w5],[w47,w2,w113,w0,w1,w3,w5,w4],[w47,w2,w145,w0,w1,w3,w5,w4],[w47,w2,w0,w1,w3,w32,w4],[w47,w2,w0,w1,w3,w13,w4],[0x202020222222222,w2,w0,w7,w1,w3,w5,w4],[0x2020202aaaaaaaa,w2,w0,w1,w3,w5,w4],[0x4040404cccccccc,w2,w0,w1,w43,w3,w5],[0x808080888888888,w2,w0,w7,w1,w3,w5,w4],[0x8080808aaaaaaaa,w2,w0,w1,w44,w3,w5],[0x8080808aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xa0a0a0a08080808,w34,w0,w1,w3,w5,w4],[w19,w27,w2,w0,w7,w3,w5],[w19,w125,w2,w0,w3,w5,w4],[w19,w86,w2,w0,w3,w5,w4],[w19,w6,w2,w1,w3,w5,w8,w4],[w19,w62,w0,w1,w3,w5,w4],[w19,w10,w2,w0,w7,w3,w5],[w19,w34,w0,w1,w3,w5,w4],[w19,w2,w0,w174,w3,w5,w4],[w19,w2,w0,w126,w3,w5,w4],[w19,w2,w0,w94,w3,w5,w4],[w19,w2,w0,w167,w3,w5,w4],[w19,w2,w0,w168,w3,w5,w4],[w19,w2,w0,w95,w3,w5,w4],[w19,w2,w0,w7,w69,w3,w5,w4],[w19,w2,w0,w7,w3,w11,w5,w4],[w19,w2,w0,w7,w3,w5,w8,w4],[w19,w2,w0,w7,w3,w5,w48],[w19,w2,w0,w7,w3,w5,w31],[w19,w2,w0,w7,w3,w5,w41],[w19,w2,w0,w184,w3,w5,w4],[w19,w2,w0,w192,w3,w5,w4],[w19,w2,w0,w53,w3,w5,w4],[w19,w2,w0,w30,w3,w5,w4],[w19,w2,w0,w88,w3,w5,w4],[w19,w2,w0,w1,w3,w91,w5,w4],[w19,w2,w0,w1,w3,w5,w112,w4],[w19,w2,w0,w1,w3,w5,w64,w4],[w19,w2,w0,w1,w3,w5,w60,w4],[w19,w2,w0,w1,w3,w5,w13,w4],[w19,w2,w0,w1,w3,w5,w9,w4],[w19,w2,w0,w1,w3,w5,w102,w4],[w19,w2,w0,w1,w3,w63,w4],[w19,w2,w0,w1,w3,w13,w4],[w19,w2,w0,w1,w3,w9,w4],[w19,w2,w0,w1,w23,w5,w4],[w19,w2,w0,w1,w40,w5,w4],[0xa0a0a0a0a0aaaaa,w2,w0,w1,w3,w5,w4],[0xa0a0a0a0aaa0aaa,w2,w0,w30,w3,w5,w4],[0xa0a0a0a0aaa0aaa,w2,w0,w1,w3,w5,w4],[0xa0a0a0a2a2a2a2a,w2,w0,w53,w3,w5,w4],[0xa0a0a0a2a2a2a2a,w2,w0,w1,w3,w5,w4],[0xa0a0a0a8a8a8a8a,w2,w0,w1,w3,w5,w4],[w96,w2,w0,w1,w69,w3,w5,w4],[w96,w2,w0,w1,w3,w11,w5,w4],[w96,w2,w0,w1,w3,w5,w8,w4],[w96,w2,w0,w1,w3,w5,w4],[w96,w0,w1,w3,w5,w16,w4],[0xa0a0a0acececece,w2,w0,w1,w3,w5,w4],[0xa0a0aaa0a0a0aaa,w2,w0,w1,w3,w5,w4],[0xa0a2a2a0a0a2a2a,w2,w0,w1,w3,w5,w4],[0xa0a8a8a0a0a8a8a,w2,w0,w1,w3,w5,w4],[0xa0aaaaa0a0a0a0a,w2,w0,w1,w3,w5,w4],[0xa0acece0a0acece,w2,w0,w1,w3,w5,w4],[0xa2a0a2a0a2a0a2a,w2,w0,w1,w3,w5,w4],[0xa8a0a8a0a8a0a8a,w2,w0,w1,w3,w5,w4],[0xace0ace0ace0ace,w2,w0,w1,w3,w5,w4],[w22,w27,w2,w0,w7,w3,w5],[w22,w121,w0,w1,w3,w5,w4],[w22,w10,w2,w0,w7,w3,w5],[w22,w34,w0,w1,w3,w5,w4],[w22,w2,w0,0xcfcfcfcf00000000,w3,w5,w4],[w22,w2,w0,w49,w3,w5,w4],[w22,w2,w0,w7,w120,w3,w5,w4],[w22,w2,w0,w7,w69,w3,w5,w4],[w22,w2,w0,w7,w3,w46,w5,w4],[w22,w2,w0,w7,w3,w11,w5,w4],[w22,w2,w0,w7,w3,w5,w16,w4],[w22,w2,w0,w7,w3,w5,w48],[w22,w2,w0,w7,w3,w5,w31],[w22,w2,w0,w7,w3,w5,w41],[w22,w2,w0,w192,w3,w5,w4],[w22,w2,w0,w75,w3,w5,w4],[w22,w2,w0,w53,w3,w5,w4],[w22,w2,w0,w30,w3,w5,w4],[w22,w2,w0,w88,w3,w5,w4],[w22,w2,w0,w1,w3,w5,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1886 [0x26b0e26b23e66e6b,0xe23e51e2002e24e0,0xe301fb3b1e200331,0xb4e03e3000e33e23,0x200233f20e07e31,0x235e203058f41e30,0x322b0f0e22e32b2b,0xe216f22e5330e20e,0x1f3232e2b0f25e54,0x6b6b776e1b0e0331,0x1ba5f70668e1b2e0,0x42e26b342321226f,0x1210e27a1df2e22e,0x2e3f23e50e4223b1,0xf1df3303b3bfb002,0xfb3b1003063b4408,0xf1df104381e3b030,0x1df002b2b6e04438,0x2e07e280602df0d9,0x1880a02df012b0e2,0xb552e24381411081,0xb0e2312df2e21fbf,0x2211f3282d02df28,0xdf7250e2c5f25e56,0x811880f02df01412,0x113e28e07042d5f3,0xe20022e07733f0e7,0xb0f32118b5e20e44,0x2e2e3f2423e563e2,0x43e20e42e2c5fd5f,0xe60e23e42e24e03e,0x110e44e01e203e73,0xb4e6117b7b0e42e0,0x5f3e6112e60e4003,0xe2642e62e434466a,0x502e23b3b112ce42,0x2e61df0060012b10,0xe1b77225e1b12050,0x2570df570df4e22,0x21b1b421b1b021b,0x12336f321b425d3e,0x5274f0e2001e2642,0x1b221b222e1b330e,0x22b21242021b02e2,0x23b022b1b4244f20,0xe60ecb3e2111e62e,0x20ecb0e265f0e215,0x1b332e20e1b1e62e,0x3e2111e64e22e1b2,0xe54e211203e60e1,0x3e22e42e266113e2,0x21001e32e21165f1,0x2330e20e4223112e,0x32e2c91df001e32e,0x62e2332e2330e20e,0xb20e68112e21001e,0x1102275fcb0e23eb,0xb32020d0df042100,0xb1e21e5321001106,0xb4e20e326b0e24e6,0xe20e36b6b55f5e6,0xb3324202491df033,0x2e255f32113e6006,0x1fe2f0e2a2f240e5,0xb1e42e2c3e0c022e,0xb2b0e3b2e42b23f2,0x10c0c442e2c3b002,0x20e2b03e2c43e2c1,0xb12b0e04e2c7e62e,0xf023b01f3f2b1083,0x1001e62e2023b023,0xe62e21221e42e20e,0xcf3f52e20e0c001,0x1224422ae012b52e,0x802df23e588e03e7,0xdf31d0f82e08b102,0x31e1b339e08118b1,0x4228e033000e302e,0xe03300301e396e34,0x3b0e1be81df1b7,0x109f106e1a81df1,0xc6e7117c0df1e12e,0xe7b77b7071101e2,0x1144e01e10014e0,0x1006b3c132321e10,0xf0e01e70220224e0,0x2c6e077770df770d,0xdf1b000e2b1e01e,0x1b46fbc0df0e1bdc,0x4e04e16b3e2c000e,0x2e0109f105e11e1b,0xe10014e01184f1e1,0x665e11e011223e01,0x42e19c0df22111e2,0x63e11e0110e44e04,0x3e2663e122111e26,0x3c42df19f1e12211,0x742b017b7b7ec1df,0x6b337b777b7fc1df,0xc71733117b102f0e,0x71184f1012b2b0e0,0xe2c330e13b3b0e17,0x141e16e72b2b1043,0x442e178e0c17332e,0x44e01e103e0c4e01,0x2e16e44e71e10011,0x221e16e44e72e122,0x22111e422335e177,0x3203e425225521e1,0x200112200e6b3223,0x3e12201e6b122332,0x24b7bc0df018b8b8,0x15226e00e6b32201,0x205226e01e10e06e,0x26e0776b6b04e732,0x1c1c1001221b1b2,0x29f111b1b3e087,0x1b226e07fb7746f7,0x8700e0b0bbbb221b,0xf70870df870df1e0,0x32205226e077dc0d,0x4e48e0776b6b04e7,0xe1222e16e44e73e1,0x2e16e49e03e1772,0x6e44e73e1001e10e,0xe16e49e02e1772e1,0x7e14e48e01e10e02,0x1b517b07b0207b6,0x322016637b05220e,0x37e14e49e01ec0df,0xb2e1ec0df0e10113,0xe01187b7b1100e47,0x18eab9e05e14422a,0x111e01e14e48e01e,0x8eab8e03e14e48e0,0x224422ae03e3b1e0,0x9e05e14e48e05e71,0x110e41e02e16e4,0xe71220ae2b3e03e1,0xbfc0df776b6b1e05,0x4e70b2e2c2e70e12,0x3314e51e2c33fb30,0x349f3313b53239f2,0x3b10e359f333e10e,0xb2e2c4e069f001e,0xdf0e2c56f1e2c5e0,0x1e2c002c2c94f5d0,0x3b0e1bf81df1b7e0,0x1df106e1b81df100,0xd0df1e11b1b5e068,0xdf0e514e51ce0113,0xe1279f25440e5ca1,0xf44113e56a1df155,0x4ac1df3d42df371d,0xeeb1e3b110fbfb1,0x63b441b1b70c0c34,0xbc1df34fb332c3b3,0xe312e71fb766f11,0xd0df10a4f1e33b3b,0x3b3b0e1333b3b113,0x1df3e3440e312e71,0x1e1314489f42e7dc,0x5e7440e312e70e14,0x446e01440e13144,0x14e500e40e00e10e,0x9f331e429d1df233,0xe500b4f333e10e39,0x42e1df43314e7111,0x33e10e30e1df332e,0x71e12e42e7dd1df3,0xf331e45b5b23314e,0xe1df333e10e3be1d,0xe312e70e11e40e36,0xe3111e376f33440,0x432df1e2c4e500e4,0x2512df25140f0e2c,0xefb012dffb558b15,0x7e2c1e512e580]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w22,w2,w0,w1,w3,w5,w9,w4],[w22,w2,w0,w1,w3,w9,w4],[w22,w2,w0,w1,w23,w5,w4],[w22,w2,w170,w1,w3,w5,w4],[w22,w2,w81,w1,w3,w5,w4],[w22,w2,w7,w3,w11,w5,w4],[w22,w2,w1,w11,w5,w4,w31],[0xc0c0c0c0ccc0ccc,w2,w0,w30,w3,w5,w4],[0xc0c0c0c4c4c4c4c,w2,w0,w75,w3,w5,w4],[0xc0c0c0caeaeaeae,w2,w0,w1,w3,w5,w4],[w108,w2,w0,w7,w1,w3,w177,w4],[w108,w2,w0,w1,w69,w3,w5,w4],[w108,w2,w33,w1,w3,w5,w4],[w108,w2,w1,w3,w11,w5,w4],[w108,w2,w1,w3,w5,w8,w4],[0xc0c4c4c0c0c4c4c,w2,w0,w49,w3,w5,w4],[w211,w2,w0,w1,w3,w5,w4],[0xe0e0e0eeeeeeeee,w2,w0,w1,w3,w5,w4],[0xf040f040f040f04,w2,w0,w1,w35,w5,w4],[0xf0a0f0a0f000f00,w2,w0,w1,w23,w5,w4],[0xf0a0f0affaaffaa,w2,w0,w1,w3,w5,w4],[0xf0c0f0c0f000f00,w2,w0,w1,w40,w5,w4],[0xf0c0f0c0f0c0f0c,w2,w0,w7,w3,w11,w5,w4],[0xf0c0f0cffccffcc,w2,w0,w1,w3,w5,w4],[0xf0f02020f0f0202,w2,w0,w1,w3,w5,w60,w4],[0xf0f08080f0f0808,w2,w0,w1,w3,w13,w4],[0xf0f0a0a0f0f0000,w2,w0,w1,w3,w9,w4],[w77,w27,w2,w0,w3,w5,w4],[w77,w2,w36,w0,w3,w5,w4],[w77,w2,w0,w3,w11,w5,w4],[w77,w2,w0,w3,w5,w4,w48],[w77,w2,w0,w3,w5,w4,w31],[0xf0f0a0affffaaaa,w2,w0,w1,w3,w5,w4],[0xf0f0c0cffffcccc,w2,w0,w1,w3,w5,w4],[w37,w142,w2,w0,w3,w5,w4],[w37,w127,w2,w0,w3,w5,w4],[w37,w6,w2,w1,w3,w5,w8,w4],[w37,w6,w0,w1,w3,w5,w16,w4],[w37,w2,w0,w1,w3,w91,w5,w4],[w37,w2,w0,w1,w3,w35,w5,w4],[w37,w2,w0,w1,w3,w5,w112,w4],[w37,w2,w0,w1,w3,w5,w64,w4],[w37,w2,w0,w1,w3,w5,w60,w4],[w37,w2,w0,w1,w3,w5,w146,w4],[w37,w2,w0,w1,w3,w5,w13,w4],[w37,w2,w0,w1,w3,w13,w4],[w37,w2,w0,w1,w3,w16,w8,w4],[w37,w2,w0,w1,w3,w16,w14,w4],[w37,w2,w0,w1,w35,w5,w4],[0xf0f0f0f08080808,w6,w2,w0,w3,w5,w4],[w194,w2,w0,w3,w5,w8,w4],[w98,w18,w2,w0,w3,w5,w4],[w98,w6,w2,w0,w3,w5,w4],[w98,w2,w0,w3,w5,w16,w4],[w84,w15,w2,w0,w3,w5,w4],[w84,w18,w2,w0,w3,w5,w4],[w84,w6,w2,w0,w3,w5,w4],[w84,w2,w0,w33,w3,w5,w4],[w84,w2,w0,w3,w5,w16,w4],[w84,w2,w0,w3,w5,w8,w4],[w15,0x22ee22ee22ee22ee,w2,w1,w3,w5,w4],[w15,w18,w0,w7,w1,w3,w5,w4],[w15,w65,w2,w1,w3,w5,w4],[w15,w127,w2,w1,w3,w5,w4],[w15,w6,w0,w7,w1,w3,w5,w4],[w15,w42,w2,w1,w3,w5,w8,w4],[w15,w10,w2,w1,w3,w5,w8,w4],[w15,w2,w113,w1,w3,w5,w4],[w15,w2,w143,w1,w3,w5,w4],[w15,w2,0xcccccccc44444444,w1,w3,w5,w4],[w15,w2,w0,w174,w7,w3,w5,w4],[w15,w2,w0,w94,w1,w3,w5,w4],[w15,w2,w0,0xf0f02020f0f02020,w1,w3,w5,w4],[w15,w2,w0,w95,w1,w3,w5,w4],[w15,w2,w0,w7,w1,w3,w5,w4],[w15,w2,w0,w7,w1,w3,w5,w31],[w15,w2,w0,w7,w1,w3,w5,w41],[w15,w2,w0,w7,0xf2f2f2f2f2f2f2f2,w3,w5,w4],[w15,w2,w0,0xf0f0f0f020202020,w1,w3,w5,w4],[w15,w2,w0,w30,w1,w3,w5,w4],[w15,w2,w0,w30,w3,w5,w4],[w15,w2,w0,w88,w1,w3,w5,w4],[w15,w2,w0,w1,0xf2f2f2f200000000,w3,w5],[w15,w2,w0,w1,0xf2f2f2f200000000,w3,w5,w4],[w15,w2,w0,w1,w44,w3,w5],[w15,w2,w0,w1,w3,w165,w5,w4],[w15,w2,w0,w1,w3,w5,w109,w4],[w15,w2,w0,w1,w3,w5,0xffff222200000000,w4],[w15,w2,w0,w1,w3,w5,w164,w4],[w15,w2,w0,w1,w3,w5,w160,w4],[w15,w2,w0,w1,w3,w5,w123],[w15,w2,w0,w1,w3,w63,w4],[w15,w2,w0,w1,w3,w32,w4],[w15,w2,w0,w1,w3,w13,w4],[w15,w2,w0,w1,w3,w9,w4],[w15,w2,w0,w1,w50,w5,w4],[w15,w2,w0,w1,w23,w5,w4],[w15,w2,w0,w1,w40,w5,w4],[w15,w2,w7,w1,w3,w11,w5,w4],[w15,w2,w7,w1,w3,w5,w8,w4],[w15,w2,w1,w3,w91,w5,w4],[w15,w2,w1,w3,w5,w64,w4],[w15,w2,w1,w11,w5,w4,w31],[0x222222222222aaaa,w2,w0,w1,w3,w5,w4],[0x2222222222aa22aa,w2,w0,w1,w3,w5,w4],[0x222222222a2a2a2a,w2,w0,w1,w3,w5,w4],[0x22222222a2a2a2a2,w2,w0,w1,w3,w5,w4],[w111,w166,w2,w0,w1,w5,w4],[w111,w2,w0,w1,w3,w5,w14,w4],[w111,w2,w0,w1,w3,w5,w4],[w111,w2,w0,w1,w40,w5,w4],[0x22222222eeeeeeee,w2,w0,w1,w3,w5,w4],[0x22222222f2f2f2f2,w2,w0,w1,w3,w5,w4],[0x222222aa222222aa,w2,w0,w1,w3,w5,w4],[0x22222a2a22222a2a,w2,w0,w1,w3,w5,w4],[0x2222a2a22222a2a2,w2,w0,w1,w3,w5,w4],[0x2222aaaa22222222,w2,w0,w1,w3,w5,w4],[0x2222f2f22222f2f2,w2,w0,w1,w3,w5,w4],[0x222a222a222a222a,w2,w0,w1,w3,w5,w4],[0x22a222a222a222a2,w2,w0,w1,w3,w5,w4],[0x2a2a2a2a0a0a0a0a,w2,w0,w1,w3,w5,w4],[0x2a2a2a2a22222222,w2,w0,w1,w3,w5,w4],[w142,w2,w0,w7,w3,w5,w4],[w142,w2,w0,w1,w3,w5,w4],[0x2a2a2a2aaaaaaaaa,w2,w0,w1,w3,w5,w4],[0x2e2e2e2e2e2e2e2e,w2,w0,w1,w3,w5,w4],[w51,w38,w6,w0,w1,w3,w5,w4],[w51,w2,w0,w1,w3,w5,w12],[w51,w2,w0,w1,w3,w13,w4],[w51,w2,w0,w1,w3,w9,w4],[w51,w2,w0,w1,w35,w5,w4],[w51,w2,w0,w1,w23,w5,w4],[w51,w2,w0,w1,w40,w5,w4],[w137,w27,w2,w0,w1,w3,w5],[w137,w2,w0,w1,w40,w5,w4],[w137,w2,w0,w55,w3,w5,w4],[0x30ba30ba30ba30ba,w2,w0,w1,w3,w5,w4],[0x3232323222222222,w2,w0,w7,w1,w3,w5,w4],[0x32323232fafafafa,w2,w0,w1,w3,w5,w4],[w166,w2,w0,w185,w1,w5,w4],[w166,w2,w0,w1,w5,w102,w4],[0x3322332233003300,w2,w0,w1,w23,w5,w4],[w144,w2,w0,w7,w1,w3,w5,w4],[w144,w2,w0,w1,w5,w4,w31],[0x33223322ffaaffaa,w2,w0,w1,w3,w5,w4],[0x3333222233330000,w2,w0,w1,w3,w9,w4],[w132,w2,w0,w7,w1,w3,w5,w4],[0x33332222ffffaaaa,w2,w0,w1,w3,w5,w4],[w161,w2,w0,w1,w3,w16,w4],[w27,0x33333333f0f0f0f0,w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1838 [0x181bb220122abab2,0x32df27e0575d0df0,0x2232df2001c1b025,0x1c1c10bbaf1dfbb0,0xb4d0df1b1b3e0870,0x27e07fb7794f71b1,0x1b1b9f1df1b05b5b,0xb006dab02d32df2,0x56f70e1b1e08700e,0xb6e02e42df26e077,0xe2c1e087ae0771b1,0x2e2b0e43e2c0c0c3,0xf3433b3b0e41b1b7,0xe3b0e7442c3b4389,0x89f3400352df5e30,0x23314e73e51e3b33,0xe3ce1df331e45b5b,0x312e76e1df333e10,0x3314e53e11e4a9f4,0xd1df331e42ad1df2,0x3100b4f333e10e38,0x4e14422be00e413,0xe9c11316111e091,0xe0118118161319c1,0xe4ce51e1b5000e59,0x1e13e6b3b5443301,0x4e52e30e40e13e6b,0x25440e5da1df0e51,0x5a1df155e129a1df,0x2be0443e12e512e5,0x5d8f56e71220e402,0x224422ae05c8f775,0xb32df20e58e03e71,0xb03932df3008b302,0x9e0b9f24e07f1df7,0x6dab02e32df20e1b,0xcb22e08800e0b00,0x600220cbcb86fcb0,0x58e00e3b1109e406,0xc4f302142df20e,0xcbcb22e08800b0b3,0x46e50e2d1e63b0e4,0x3b00e42712df255e,0xe02210e40e58850e,0xf2e3ec502632df29,0x24e04f1df0e3022d,0xc1b02732df29e033,0x3e08801c1c100111,0xbbb20fbb0e022e1b,0x1008e60223efb0b,0x2202b402c9f29e01,0x9f3e25e2b0116601,0x50e25525e54b1e2d,0x42df14e250df1211,0x104b12116e0df10a,0x42df27e2b007e60e,0x3e13e20e15e64e2b,0xb6e44b07b0e10660,0xb166f10e7b0e12e7,0xe46e6b0e41e14417,0x16e6b8333e199335,0x4e03e1001140e0ae,0x1321e13b3b001e3b,0x225527c96f13696f,0xdf1225522001ab1,0x212204201160df16,0x233212206b212233,0x229e011223322012,0x1b1b1e0c0f032205,0x9c0196f1e130e033,0x2205228e01cb05e1,0x31e0a6f002e7b03,0x10e34f0df32e1b8e,0xb3e1331b1b1e35e7,0xdf69e03e12e2ce6,0x1e3007e33b3b067f,0xe36f0df32e1b8e0,0xe1331b1b1e35e71,0xe1011331e12e32f,0x68e02e1e9f161ce6,0x5b5b29e01e24e75e,0x8e02022007e33b22,0x711029f0df204422,0x104e2ce01e21e35e,0x331e11e32f20e121,0xe18f0df121be64e2,0x6608e53e19e65e2a,0x553e0222e55e0b6f,0x2202001df20e01e1,0x2136b6b26b210177,0x5e06b6b26b2360df,0x62204b4b7e5771e2,0x2b2202101df26e76,0x51050a8f611053e0,0x5006611050eb065,0x6f0042d12b0012b1,0x11e010af1f9f0c,0x2b11050e05510507,0x175e1df2e71af12b,0x502e622af25e76e6,0x6b2e5056e01f9f10,0x505011506b6b557e,0xb555e6b0e51e76e0,0x98f5110e040506b6,0x70dfa70df5511503,0x64050e010500560a,0xe710500e56e0600e,0x75e66e0776b6b555,0x5e75e66e0701e24e,0x2e65e75e66e01e20,0xe24e75e64e061f00,0x205e75e66e066001,0xe01e24e75e66e01e,0xb1b5771e24e75e68,0x6b166bc6f0c522b2,0xe6b2253e28e501f2,0x6620e2b3326b4e28,0x71af7c6f0e24e73b,0x5e68e0553e2772af,0x5115e68e0220e511,0xe712244228e0664e,0x553e712244228e05,0xe53303052e07e577,0x228e042201224502,0xe6b228e05e712244,0x24422ae02e7b4e72,0xe012212e500ee712,0x8eab8e0776e51770,0x1e14e48e01e200,0x4e75e61e0115e022,0xe522008eab8e01e2,0xe511612002e50015,0x23e74e48e00e5223,0xe0664e5115e68e02,0x28e0111e01e14e48,0xc113311004e1442,0xe48e00e40e12e74e,0x14e48e0111e01e14,0x24422ae01e11e01e,0x14b4b21180f7e712,0x5e611661f61dfd6f,0xecb2e612e60ecb,0xc0e0332e0306e65e,0x6e61e0071df00ccc,0x306e65e0665e00e1,0x1e3b06e65e0554e0,0x3e3552e0306e69e0,0x2ecb7e0111e01011,0x3b33553e01e3b022,0x5e4be0810117e03b,0xb12b005144003e3b,0xb002211e59e050ee,0x1e06e77e50e011e7,0xbae6b3eab5330305,0x6224e1b220220aeb,0xb51771e1b204e0c6,0xe23af561b1b12b11,0xb5e52e73af225e73,0x6e7b2210e0243e1,0x122461df065c5c26,0x1c0e6832df0e6100,0xb200ebb0e61ebb00,0xb16511bbbb4af3eb,0x2212e50015e51812,0xdf04402e51150e60,0x110e58b8b4422661,0xafab5560e52e48e5,0xe04e1abab5]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w27,w6,w2,w0,w7,w1,w3,w5],[w27,w42,w2,w0,w7,w3,w5],[w27,w2,w45,w0,w7,w3,w5],[w27,w2,w0,w49,w3,w5,w4],[w27,w2,w0,w184,w1,w3,w5],[w27,w2,w0,w1,w3,w32,w4],[w27,w2,w0,w1,w3,w13,w4],[w27,w2,w0,w1,w50,w5,w4],[w27,w2,w0,w1,w35,w5,w4],[0x3333333333003300,w2,w0,w7,w1,w3,w5],[w159,w2,w0,w7,w1,w3,w5],[w159,w2,w0,w1,w3,w16,w4],[0x33333333cccccccc,w2,w0,w1,w3,w5],[0x3333f3f30000f0f0,w2,w0,w1,w3,w5,w4],[0x33bb33bb00aa00aa,w2,w0,w1,w3,w5,w4],[0x3b3b3b3b0a0a0a0a,w2,w0,w1,w3,w5,w4],[0x3c3c3c3c3c3c3c3c,w2,w0,w3,w5,w4],[0x3f2a3f2a3f2a3f2a,w2,w0,w1,w3,w5,w4],[0x3f3f2a2a3f3f2a2a,w2,w0,w1,w3,w5,w4],[w18,w58,w10,w0,w1,w5,w4],[w18,w76,w10,w0,w1,w3,w4],[w18,w110,w0,w1,w3,w5,w4],[w18,w10,w0,w7,w1,w3,w5],[w18,w10,w0,w1,w3,w23,w5,w4],[w18,w10,w0,w1,w3,w11,w5,w4],[w18,w10,w0,w1,w3,w5,w9,w4],[w18,w10,w0,w1,w3,w5,w14,w4],[w18,w10,w0,w1,w3,w9,w4],[w18,w10,w0,w1,w23,w5,w4],[w18,w119,w0,w1,w3,w5,w4],[w18,w34,w0,w1,w3,w5,w4],[w18,w163,w0,w1,w3,w5,w4],[w18,w89,w0,w1,w3,w5,w4],[w18,w134,w0,w1,w3,w5,w4],[w18,w2,w0,w95,w1,w3,w5,w4],[w18,w2,w0,w7,w1,w3,w5,w48],[w18,w2,w0,w7,w1,w3,w5,w31],[w18,w2,w0,w7,w1,w3,w5,w41],[w18,w2,w0,w53,w1,w3,w5,w4],[w18,w2,w0,w53,w3,w5,w4],[w18,w2,w0,w30,w1,w3,w5,w4],[w18,w2,w0,w30,w3,w5,w4],[w18,w2,w0,w88,w1,w3,w5,w4],[w18,w2,w90,w1,w3,w5,w4],[w18,w2,w1,w69,w3,w5,w4],[w18,w0,w128,w1,w3,w5,w4],[w18,w0,w1,w3,w5,w60,w4],[w18,w0,w1,w3,w5,w9,w4],[w18,w0,w1,w3,w9,w4],[w65,w58,w2,w0,w1,w5,w4],[w65,w76,w2,w0,w1,w3,w4],[w65,w6,w10,w1,w3,w5,w4],[w65,w2,w0,w1,w3,w23,w5,w4],[w65,w2,w0,w1,w3,w5,w9,w4],[w65,w2,w0,w1,w3,w5,w14,w4],[w65,w2,w0,w1,w3,w9,w4],[w65,w2,w0,w1,w23,w5,w4],[w65,w2,w1,w29,w3,w5,w4],[0x44444444f4f4f4f4,w2,w0,w1,w3,w5,w4],[0x4444f4f44444f4f4,w2,w0,w1,w3,w5,w4],[w127,w2,w0,w7,w3,w5,w4],[w127,w2,w1,w3,w11,w5,w4],[0x4c4c4c4ccccccccc,w2,w1,w3,w5,w4],[w101,w2,w0,w1,w40,w5,w4],[w125,w2,w0,w1,w3,w9,w4],[w125,w2,w0,w1,w23,w5,w4],[w125,w2,w0,w29,w3,w5,w4],[0x5050dcdc5050dcdc,w2,w0,w1,w3,w5,w4],[0x50dc50dc50dc50dc,w2,w0,w1,w3,w5,w4],[0x54545454fcfcfcfc,w2,w0,w1,w3,w5,w4],[w58,w76,w2,w0,w1,w4],[w58,w6,w10,w0,w1,w5,w4],[w58,w10,w2,w0,w1,w5,w8,w4],[w58,w2,w0,w81,w1,w5,w4],[w58,w2,w0,w1,w5,w9,w4],[w58,w2,w0,w1,w9,w4],[0x5544554455005500,w2,w0,w1,w40,w5,w4],[0x5544554455445544,w10,w0,w1,w3,w11,w5,w4],[w130,w10,w2,w0,w1,w3,w5,w4],[w130,w2,w0,w1,w3,w5,w4],[0x5555000055ff0000,w89,w2,w0,w1,w3,w4],[0x5555000077770000,w34,w2,w0,w1,w3,w4],[0x5555000077770000,w34,w0,w1,w3,w4],[w76,w6,w10,w0,w1,w3,w4],[w76,w10,w2,w0,w1,w3,w11,w4],[w76,w2,w0,w81,w1,w3,w4],[w76,w2,w0,w1,w169,w3,w4],[w76,w2,w0,w1,w3,w23,w4],[w76,w2,w0,w1,w23,w4],[0x5555040455550404,w2,w0,w1,w3,w32,w4],[w129,w10,w2,w0,w1,w3,w5,w4],[w129,w2,w0,w1,w3,w5,w4],[w38,w86,w6,w0,w1,w3,w5,w4],[w38,w78,w6,w0,w1,w3,w4],[w38,w6,w0,w1,w82,w3,w5,w4],[w38,w6,w0,w1,w29,w3,w5,w4],[w38,w6,w0,w1,w3,w61,w5,w4],[w38,w6,w0,w1,w3,w5,w54,w4],[w38,w6,w0,w1,w3,w5,w14,w4],[w38,w6,w0,w1,w3,w13,w4],[w38,w6,w1,w3,w11,w5,w4],[w38,w6,w1,w3,w5,w8,w4],[w38,w93,w0,w1,w3,w5,w4],[w38,w57,w0,w1,w3,w5,w4],[w38,w62,w0,w1,w3,w5,w4],[w38,w92,w0,w1,w3,w5,w4],[w38,w2,w0,w90,w1,w3,w5,w4],[w38,w2,w0,w1,w3,w32,w4],[w38,w2,w0,w1,w50,w5,w4],[0x5555dddd0000cccc,w2,w0,w1,w3,w5,w4],[0x5555f5f50000f0f0,w2,w0,w1,w3,w5,w4],[0x5577000055770000,w62,w2,w0,w1,w3,w4],[0x55dd55dd00cc00cc,w2,w0,w1,w3,w5,w4],[0x5d5d5d5d0c0c0c0c,w2,w0,w1,w3,w5,w4],[0x5f4c5f4c5f4c5f4c,w2,w0,w1,w3,w5,w4],[0x5f5f4c4c5f5f4c4c,w2,w0,w1,w3,w5,w4],[0x6666666666666666,w0,w1,w3,w5,w4],[0x7070707000000000,w6,w2,w0,w1,w3,w5,w4],[w86,w6,w2,w1,w3,w5,w8,w4],[w86,w6,w0,w1,w3,w5,w16,w4],[w86,w2,w0,w1,w3,w5,w13,w4],[w86,w2,w0,w1,w3,w13,w4],[0x70707070f0f0f0f0,w2,w0,w3,w5,w4],[0x7373737350505050,w2,w0,w1,w3,w5,w4],[0x7474747474747474,w2,w0,w1,w3,w5,w4],[0x7575757530303030,w2,w0,w1,w3,w5,w4],[0x7744774477447744,w6,w2,w1,w3,w5,w4],[w78,w85,w2,w0,w1,w3,w4],[w78,w6,w10,w0,w1,w3,w4],[w78,w6,w2,w0,w7,w1,w3,w4],[w78,w6,w2,w1,w3,w11,w4],[w78,w2,w0,w1,w82,w3,w4],[w78,w2,w0,w1,w3,w107,w4],[w212,w6,w0,w1,w3,w5,w4],[0x7777770077777700,w6,w2,w0,w1,w3,w5,w4],[w85,w6,w10,w0,w1,w3,w5],[w85,w6,w2,w0,w7,w1,w3,w5],[w85,w2,w0,w1,w3,w11,w5,w4],[w85,w2,w0,w1,w3,w5,w14,w4],[w85,w2,w0,w1,w3,w13,w4],[0x7777777744444444,w2,w0,w1,w3,w5,w4],[0x7777777770707070,w2,w0,w1,w3,w5,w4],[0x7777777777007700,w2,w0,w1,w3,w5,w4],[0x7777777777770000,w2,w0,w1,w3,w5,w4],[0x8888888800000000,w2,w0,w1,w3,w5,w14,w4],[w6,w115,w2,w0,w1,w3,w5,w4],[w6,w42,w2,w1,w3,w5,w8,w4],[w6,w110,w0,w1,w3,w5,w4],[w6,w10,w2,w1,w3,w5,w8,w4],[w6,w10,w0,w7,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1913 [0x706e71f6f3100e6f,0x2e3b0e10e71ebb,0xe71ebb300e3a4f33,0x62e12e7b0e3b0e10,0x9e711660e12e616e,0xfbfb6e36e2c3e701,0xf6f2e36e630063e7,0xbfb6e36e2c3e70e3,0x7b4e76e630063e7f,0x70e13ecb1e100553,0xe131e1004e2c0e1,0x1e1601df72e550df,0x2561df03303b2e13,0x1df66111e311661e,0x31e0b10018e76760,0x8e91e6b00e55e02e,0x1e15e70e62e10101,0x15e511330e16e6,0x2c5e7331e55e32e5,0x60106045e06e36e,0x1010500e53e011eb,0x1e16111e45e33e51,0x5116e57e0c9e45e5,0xe0111e51e16e44b0,0x1df6af3e0d4f773,0x60df860df0050e08,0xe01e3cc03113e08,0x20220e05b5b26e03,0xdf6e03e7b1e02202,0xe37b7b00d01dfc01,0xb2d4f470df470df3,0x21e8b3006af221b1,0x27af22e0ae737b8b,0x2230801df970df0,0x7af20d4f009e77b0,0x8fbd4e077b002002,0x6091df67e08e3bd8,0x207f20e07e33b3b0,0xe305e37e030e0200,0x1df25e75b5b22e00,0xe33e022001e322f0,0xdf0220020e0cc223,0xaf1eb45b12b10bf1,0x142d12b0e0e6f3b8,0xb148c1df1f9f00cb,0x1ebeb11ebeb007bb,0x1ebeb2e73a4cd1df,0x776e30e4369af633,0x2b110cf1df03a1e3,0x1df330e20a45b12b,0x344225b5b0e2137e,0xf02e3a01df2e326e,0x40f1df1f9f10df1d,0x5e2f42df2211a0e2,0x67ba7b11662901df,0xb62e7b667b6752df,0xe2be500be3aa7b7,0x233c01df02202fe3,0xc00e8b3228b1e33e,0x6222e000fecc61fc,0x1df022970df1e32e,0xf30d01df7b020b0,0xb30ecc2327b1e203,0x40811df1e08e58b8,0x8e6b70e01e50e70,0xe031e04e343d3d1e,0x317f30e05e31b1b1,0x221b1b2203300303,0xb331221122020e1b,0xe0cc2e04220e357b,0xe711bbbb2201b225,0xebb0e01e717f0,0xbbbb2201b228e078,0xe1b5e0701b0e02e7,0xe3442231006e7883,0x116e210020112e26,0x3e3b0e3111e71e28,0xe40e130e13e42e7,0x2e40e01e40e52e1b,0x19e402fe94e33b3b,0x1ce0206e25e00afe,0x10016e01c6ebb022,0x6ebb1e1b7e018008,0x3b800880e1b6e00b,0x1e16e29e011447e0,0x9e0220e0116e2ae0,0x2fe4011202211e1b,0xe1b4e81e01e76e01,0xaf27f0e0ae73b3b3,0xf50df0e037f50e0a,0xf042f04baf2f50df,0xf79c9c7b037f411d,0xe0778e03b3e03e71,0xab78000e704042f1,0xeab07bab6af27f5e,0xebb042fbbbb0baf3,0x1c0eab1e81c1c00f,0x801df0e0aaf002fe,0xdf2e02e7b1c1c2e0,0x82ebb0e7bbbb0b11,0x1e21c1c0e80e1c0e,0xe21ecb0029020e0b,0xe21b1b5221e7b331,0x11df5e11df7b7b02,0x551006e51bc11dfd,0x1b1e581221222e54,0xe21c227744f5001b,0xe01e10e26d27e01,0x6e07e11c012e01e2,0xc11004eab5e05e0c,0x2e04eab6e002fe11,0xe361f03006e19eab,0x43d21e1bce70e12,0xf8b1b1bc11df3d3d,0x776e013e03e150d,0x4e100711043d3d1e,0xe18812e1b0e1be0,0x1b1b3d3d5e1b6eab,0x1fe6d003fecb3d3d,0xb3d3d2e04e0c6e00,0x8f0f1e81e1b0e701,0x2902cdcd31e22e,0xe32b0e2c32df0e21,0xf120302320e50e25,0x33021df411df121d,0xe313342231007e6b,0x34e6b36bb3f3e6b6,0x32e70e25d6f558e,0xe0c0e20e52e23e30,0x20e30e231e255221,0x11332e23e30e23c2,0x2e71e30011441177,0x7220c0c1e3001e60,0x5e71e3224e73e20e,0x6e21004e52727662,0x71e23e2c004e54e7,0xe24e76e21006e54e,0x3e20e16e21e10e72,0x3e70e26e05e2ec,0x4e76e21006e52022,0xe71222e51006e522,0x1006e5773e500110,0x40e51e3b3e499551,0x2330e16e6b3e3b04,0x11e6b31e14e45b5b,0x1e7030500e56e00e,0x30b6f06030605ce9,0x31d0f1e363351e60,0xdf1921df12301e4f,0x2210223821df921,0xe4f02231e1b8e01,0xe002fe11e3552e03,0x9e09e19e91e14e42,0x211e1b9e07e11e1b,0xe0d6f0660e011802,0x222e91e25e11e3bb,0xe7be31b551b1b8e5,0xe30ebb006e0c0015,0x70e14e300151df01,0xa21df0c0f1e1bce,0xecaf1b5220bb1311,0x1b1b551b2e56e1b1,0x34e1bbe09e64f330,0x7e940df011bb1e1b,0xe50c115334e1bae5,0xf30e533f21df4e36,0xf2e322335533e21d,0xe0330e01e354031d,0x1df331e01331b1b9,0x4421e5225322bb23,0x7e4f5e738332242,0x3231df1e04e32253,0xe322410018ea3355,0x5e31e1b9e037be,0x1ecb224e36ecb5e7,0xe310e322410015e7,0xb1ebb1e3331df375,0x61df224220124212,0x2321431df64f64fa,0xe0223e011006b3c3,0x6f220274f2770664,0x3c3232d50df211b3,0xe7c1e011006b1e,0xb1b1e0741dfdafce,0x1b1b1e30f4f1]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w6,w10,w0,w1,w3,w11,w5,w4],[w6,w10,w0,w1,w3,w5,w9,w4],[w6,w10,w0,w1,w3,w5,w14,w4],[w6,w10,w0,w1,w3,w5,w4],[w6,w10,w0,w1,w3,w5,w114],[w6,w10,w0,w1,w3,w13,w4],[w6,w10,w0,w1,w3,w9,w4],[w6,w10,w0,w1,w23,w5,w4],[w6,w10,w81,w1,w3,w5,w4],[w6,w10,w1,w3,w11,w5,w4],[w6,w10,w1,w3,w5,w8,w4],[w6,w119,w0,w1,w3,w5,w4],[w6,w34,w0,w1,w3,w5,w4],[w6,w163,w0,w1,w3,w5,w4],[w6,w89,w0,w1,w3,w5,w4],[w6,w134,w0,w1,w3,w5,w4],[w6,w2,w0,w95,w1,w3,w5,w4],[w6,w2,w0,w7,w1,w3,w5,w4],[w6,w2,w0,w7,w1,w3,w5,w114],[w6,w2,w0,w7,w1,w3,w5,w48],[w6,w2,w0,w7,w1,w3,w5,w31],[w6,w2,w0,w7,w1,w3,w5,w41],[w6,w2,w0,w7,w1,w3,w13,w4],[w6,w2,w0,w117,w1,w3,w5,w4],[w6,w2,w0,w117,w3,w5,w4],[w6,w2,w0,w53,w1,w3,w5,w4],[w6,w2,w0,w53,w3,w5,w4],[w6,w2,w0,w30,w1,w3,w5,w4],[w6,w2,w0,w30,w3,w5,w4],[w6,w2,w0,w88,w1,w3,w5,w4],[w6,w2,w0,w1,w215,w3,w5,w4],[w6,w2,w0,w1,w70,w3,w5,w4],[w6,w2,w0,w1,w80,w3,w5,w4],[w6,w2,w0,w1,w3,0xff00fff0ff00fff0,w5,w4],[w6,w2,w0,w1,w3,w165,w5,w4],[w6,w2,w0,w1,w3,0xfff0fff0ff00ff00,w5,w4],[w6,w2,w0,w1,w3,w5,w105,w4],[w6,w2,w0,w1,w3,w5,w109,w4],[w6,w2,w0,w1,w3,w5,w162,w4],[w6,w2,w0,w1,w3,w5,w171,w4],[w6,w2,w0,w1,w3,w5,w9,w4],[w6,w2,w0,w1,w3,w5,w164,w4],[w6,w2,w0,w1,w3,w5,w182,w4],[w6,w2,w0,w1,w3,w5,w160,w4],[w6,w2,w0,w1,w3,w5,w147,w4],[w6,w2,w0,w1,w3,w13,w14,w4],[w6,w2,w0,w1,w3,w13,w147,w4],[w6,w2,w0,w1,w3,w9,w4],[w6,w2,w0,w1,w23,w5,w4],[w6,w2,w193,w1,w3,w5,w4],[w6,w2,w118,w1,w3,w5,w4],[w6,w2,w158,w1,w3,w5,w4],[w6,w2,w172,w1,w3,w5,w4],[w6,w2,w81,w1,w3,w5,w4],[w6,w2,w7,w1,w3,w11,w5,w4],[w6,w2,w7,w1,w3,w5,w8,w4],[w6,w2,w1,w82,w3,w5,w8,w4],[w6,w2,w1,w3,w91,w5,w4],[w6,w2,w1,w3,w11,w13,w4],[w6,w2,w1,w3,w5,w64,w4],[w6,w2,w1,w3,w5,w73,w4],[w6,w2,w1,w3,w13,w8,w4],[w6,w2,w1,w11,w5,w4,w31],[w6,w0,w128,w1,w3,w5,w4],[w6,w0,0xdddddddd88888888,w1,w3,w5,w4],[w6,w0,w175,w1,w3,w5,w4],[w6,w0,w33,w7,w1,w3,w5,w4],[w6,w0,w7,w1,w3,w5,w16,w4],[w6,w0,w1,w82,w3,w5,w16,w4],[w6,w0,w1,w3,w5,w60,w4],[w6,w0,w1,w3,w5,0xffff555500000000,w4],[w6,w0,w1,w3,w5,0xffff5555ffff0000,w4],[w6,w0,w1,w3,w5,w12],[w6,w0,w1,w3,w5,w12,w4],[w6,w0,w1,w3,w5,w9,w4],[w6,w0,w1,w3,w13,w16,w4],[w6,w0,w1,w3,w9,w4],[w6,w0,w1,w3,w16,w8,w4],[w6,w0,w1,w3,w16,w14,w4],[w6,w0,w1,w3,w16,w4,w41],[w6,w1,w3,w11,w5,w16,w4],[w6,w1,w3,w16,w8,w4],[w205,w2,w0,w1,w3,w5,w4],[0x8888888888aa88aa,w2,w0,w1,w3,w5,w4],[0x888888888a8a8a8a,w2,w0,w1,w3,w5,w4],[0x88888888a8a8a8a8,w2,w0,w1,w3,w5,w4],[w97,w2,w0,w7,w1,w3,w5],[w97,w2,w0,w1,w3,w5,w14,w4],[w97,w2,w0,w1,w3,w5,w4],[w97,w0,w1,w3,w5,w16,w4],[w124,w2,w0,w1,w3,w5,w14,w4],[w124,w2,w1,w3,w11,w5,w4],[w124,w2,w1,w3,w5,w8,w4],[0x88888888f8f8f8f8,w2,w0,w1,w3,w5,w4],[0x888888aa888888aa,w2,w0,w1,w3,w5,w4],[0x88888a8a88888a8a,w2,w0,w1,w3,w5,w4],[0x8888a8a88888a8a8,w2,w0,w1,w3,w5,w4],[w203,w2,w0,w1,w3,w5,w4],[w203,w0,w1,w3,w5,w4],[w115,w2,w0,w1,w3,w5,w4],[0x888a888a888a888a,w2,w0,w1,w3,w5,w4],[0x88a888a888a888a8,w2,w0,w1,w3,w5,w4],[0x8a8a8a8a0a0a0a0a,w2,w0,w1,w3,w5,w4],[0x8a8a8a8a88888888,w2,w0,w1,w3,w5,w4],[w93,w10,w0,w1,w3,w5,w4],[w93,w2,w0,w1,w3,w5,0xffff8a8affff8a8a,w4],[w93,w2,w0,w1,w3,w5,w4],[w93,w0,w1,w3,w5,w16,w4],[0x8a8a8a8aaaaaaaaa,w2,w0,w1,w3,w5,w4],[w199,w2,w1,w3,w11,w5,w4],[w199,w2,w1,w3,w5,w8,w4],[w42,w10,w2,w0,w7,w3,w5],[w42,w2,w0,w1,w3,w5,w60,w4],[w42,w2,w0,w1,w3,w5,w13,w4],[w42,w2,w0,w1,w3,w13,w4],[w42,w2,w0,w1,w3,w9,w4],[w42,w2,w0,w1,w213,w5,w4],[w42,w2,w0,w1,w23,w5,w4],[w42,w2,w0,w1,w40,w5,w4],[0xa0a0ececa0a0ecec,w2,w0,w1,w3,w5,w4],[0xa0eca0eca0eca0ec,w2,w0,w1,w3,w5,w4],[0xa2a2a2a222222222,w2,w0,w7,w1,w3,w5,w4],[0xa2a2a2a222222222,w2,w0,w1,w3,w5,w4],[w104,w2,w0,w7,w3,w5,w4],[w104,w2,w0,w1,w3,w5,w14,w4],[w104,w2,w1,w3,w11,w5,w4],[w208,w2,w0,w7,w1,w3,w5,w4],[w208,w2,w0,w1,w3,w5,w4],[w57,w10,w0,w1,w3,w5,w4],[w57,w2,w0,w1,w3,w5,0xffffa8a8ffffa8a8,w4],[w57,w2,w0,w1,w3,w5,w14,w4],[w57,w2,w1,w3,w11,w5,w4],[w57,w0,w1,w3,w46,w5,w4],[w57,w0,w1,w3,w5,w16,w4],[0xa8a8a8a8fcfcfcfc,w2,w0,w1,w3,w5,w4],[0xaa00aa22aa00aa22,w2,w0,w1,w3,w5,w4],[0xaa00aa88aa00aa88,w2,w0,w1,w3,w5,w4],[0xaa00aaaaaa00aa00,w2,w0,w1,w3,w5,w4],[w110,w2,w0,w1,w11,w5,w4],[w110,w2,w0,w1,w5,w14,w4],[0xaa0aaa0aaaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaa22aa22aa00aa00,w2,w0,w1,w3,w5,w4],[w140,w2,w0,w7,w1,w3,w5,w4],[w140,w2,w0,w1,w11,w5,w4],[w140,w2,w0,w1,w5,w14,w4],[0xaa22aa22aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaa2aaa2aaa2aaa2a,w2,w0,w1,w3,w5,w4],[0xaa88aa88aa00aa00,w2,w0,w1,w3,w5,w4],[0xaa88aa88aa00aa00,w2,w0,w1,w40,w5,w4],[w62,w10,w0,w1,w3,w11,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 2236 [0x27f63610066d4f6,0x611eed0faf0eaf30,0xe7110037ced353f3,0x331b1b303361f3d,0xdf30331b1bde7330,0xe32e047f001e3731,0x1b1b303352f34e02,0xbfbe71c0e0330033,0x1df1b2e0717f0e70,0x1b7031baaf0e1b55,0xb0b0077c0e01bf1b,0x551df61b1b00be70,0x7c0e02bf1b1b7006,0x1b1b70060bf6ce07,0xd4f2e1b77c0e0faf,0x21b1b2c51df26e1b,0xdf51f53f3302e1b,0x37f2bf5e3760df76,0xe3faf33161df3eaf,0xe353f3f4f22f3220,0xc4e011000e3eded2,0x6e01e31b1b4e36e0,0x36e710e347f32e1b,0x11e0331b1b1e352f,0x1b1b1e31e0116e01,0x7221e011000e3033,0x205f22e3451df39e,0xe06e311003300220,0x33001e21e361f32,0x11b1df12b10ef1df,0x811c0f3110d0f00a,0xbf3100813bf310e0,0x145bf42d31007b14,0x11eb1df31057f0cb,0xe4f0202df006bfbb,0xd0f00231df3bf133,0x12d1df134d1df110,0xf32e0c3177bf2e70,0x1df30335e710e367,0x1ebeb0330c0c3373,0xb2e71bd1df1ebeb1,0x31e1df32e0c31ebe,0xdf00e3a1e35e710e,0xdf45b12b2b110302,0x78e1df2e777f44e1,0xdf330e435b5b2331,0x7f22e35e710e3de1,0xf3110402df02e328,0x2df13d0f0e318b,0x1337b00bbff1dfbb,0x811030a21df202df,0x1242200811b02df,0x244208149bf4bdbd,0x480df22012321242,0x81101812df00e230,0x1226bb2201206f7c,0x20122050e2301221,0xf571e20e36602bb2,0x8110112df11c12d,0xbd01e12df6122112,0xdf20e30a7c814bd,0x1df2201330e25494,0xdf940df3300e2503,0xe1b226e00e25031,0x7bbd21dfbb01c1c2,0x303661e1b2e0cc5e,0xb226e07cc001e273,0x76dab02f32df20e1,0x5e01e270661b006e,0x208e5001e2330011,0xe1b3e01e2667e01e,0xe76e01e266001e12,0x452df001e2706603,0x3abf57f0c521b2b5,0xf64fb1f23f4fbbf1,0xf2ae523951df670d,0x6e1b2233e252931d,0x31e20e1b21b4e252,0xe33e6b16f5e6b22,0x1dfcaf23366334e2,0xf253f1e297f2e213,0xaf2231e2caf2d50d,0xe33e2db24e8b232c,0x72232b2b20e32e20,0x757f7705f1e7224e,0xe5333e27787f777f,0x2fe3557e7003e39,0xdf0b6f3300303300,0xf7c6bf36bbf13852,0x6a26e5cbf951df64,0xe3005e30c0c6e38e,0x34b4b32e70e31e23,0xdf31e53821df3cbf,0x7c3a41df3ed33c41,0xe611f615f0e6363,0x631eeddbfede41df,0x6356656d2f3d51df,0xbf637c43febf7c36,0xf1f5651df65ed66f,0xcf7e3eded30cf636,0xe31e7c0e32cf0e31,0xe7c3051df7c337c0,0xe30e7c61f7c66330,0xf330225e355eded1,0x33223395f33161d,0x3ed1e33e633daf06,0x1df5313322334b36,0x3539e63c3c20e5f2,0xb2e0cccc033c41df,0x1dfb21df652f61e1,0xf6c51df61e02e3c2,0x36c3f6261df0e633,0xc061b541df1e1b1e,0xc1e6031f30741df7,0x5226ed330cf7c1e0,0xe51e38e63638b30e,0x5446e51e3e41df34,0x655297f20e5b0f1e,0x355fbf051df1e55e,0xe2331df330e63223,0x60e366336bf66331,0x237e26e5336661f6,0x15f1cf20c4e297f2,0x23921df3951df322,0x38b8b33ce21df552,0xbf32233e3c52251e,0x5f2297f3e296f33b,0xbf2cf3c3c2e23255,0x344228e01e32e3cd,0x3e3561df303e312e,0x2ae022ae34422ae0,0xae34422ae0ae3442,0x1b1b02e7b1e01b1b,0x1b1b330e07b2e07b,0x228e038642201233,0x37b4e64e300ae344,0x4220121e383632e6,0x2231e2ae51b1b2e2,0xe71e32e27e8b2e25,0xc004e3442231006,0xe711001e5228e00c,0xab044661df404004,0x2e06e1044228e02e,0x224e0112e01e10e4,0x1e6005e711022044,0x1c2044228e01e270,0xe1b8e0aeab6e05e1,0x5feab8e1861df11,0x4100101100220ee1,0x81180e64f21e1b22,0x61df2b61df226622,0x8e00dc61df0e0d2d,0xe3b00e4004e74e4,0x663e712244228e0,0x10e02e16e49e0227,0x122df2044228e01e,0x8e78e11b2e04e12,0xe1011071df10441e,0xe14e49e00e101002,0xe6111e3110e42e01,0x1f61df1615e61e11,0xe42e01e14e48e01,0x40e21125e56e1b11,0xe21e11e22e11e20e,0xe1b000b0b16e0111,0x3cf1b009b9b10e00,0x2e10e0114cf10e1b,0xb32233220010d220,0xe7032205226e01e6,0xb226e0776b6b0e01,0x10013e02ebb221b1,0x45226e0bbbb114cf,0x227e00e40e03e72e,0xebb3e02ebb221b1b,0x205226e0bbbb3cf1,0xae01ebb0e01e7032,0x5e74e4ae016e74e4,0x50012b2051100e4,0xe712244221e0116e,0xcac1df1e36b6b555,0xc0e7371df3314e0,0x224a1f0c0c70070e,0x1e5043e1b6b42201,0x17700e0c1b551e1b,0x8110c1df3110d0f1,0x24e0113e070471df,0xe71102222df20442,0xe0a1b1b701e6005,0x71df1b3e0aa6e711,0x3e2c0065cf60e1b9,0x1224080f6601007,0xb0671dfa5f1e6422,0x1b1e612f3e1b56e1,0x63e1b7701b1b0c0c,0xd1e361b66770e00e,0xb674e62b605e60d0,0x42242006e7666cff,0xe00c0c0e71001224,0xe02202e23e716e28,0x2e211010e2ec3e28,0xe05e11c2e28829e0,0xe0226e0220e01e20,0x332e20e022e074f0,0x1236f10e210e20e1,0xe14e28e025e40e21,0x2aa29e0111e21e01,0xe24e710e2322df2e,0x28e0711020220e01,0xe42e20e01e290e02,0xe24e6b10e210e22,0x20223e74e28e026b,0xe21e01e14e28e0,0x522df2e29929e022,0x8e02203e211010e2,0x20c4f0e2242df1e2,0x1e24b1b0e203e20]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w62,w10,w0,w1,w3,w5,w4],[w62,w2,w0,w7,w1,w3,w5,w4],[w62,w2,w0,w1,w3,w116,w4],[w62,w0,w1,w55,w3,w5,w4],[w62,w0,w1,w3,w5,w16,w4],[0xaa88aa88aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaa88aa88ffccffcc,w2,w0,w1,w3,w5,w4],[0xaa8aaa8aaa8aaa8a,w2,w0,w1,w3,w5,w4],[0xaa8aaa8aaa8aaa8a,w0,w1,w3,w5,w4],[0xaaaa000aaaaa000a,w2,w0,w1,w3,w5,w4],[0xaaaa0022aaaa0022,w2,w0,w1,w3,w5,w4],[0xaaaa0088aaaa0088,w2,w0,w1,w3,w5,w4],[0xaaaa0202aaaa0202,w2,w0,w1,w3,w5,w4],[0xaaaa0808aaaa0808,w2,w0,w1,w3,w5,w4],[0xaaaa0808aaaa0808,w2,w0,w1,w3,w32,w4],[0xaaaa0a0aaaaa0000,w2,w0,w1,w3,w5,w4],[0xaaaa0a0aaaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaaaa2222aaaa0000,w2,w0,w1,w3,w5,w4],[w186,w2,w0,w7,w1,w3,w5,w4],[0xaaaa2222aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaaaa2a2aaaaa2a2a,w2,w0,w1,w3,w5,w4],[0xaaaa8888aaaa0000,w2,w0,w1,w3,w5,w4],[w92,w10,w0,w1,w3,w5,w4],[w92,w2,w0,w7,w1,w3,w5,w4],[w92,w2,w0,w1,w3,w13,w4],[w92,w0,w1,w3,w16,w8,w4],[0xaaaa8888aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaaaa8888ffffcccc,w2,w0,w1,w3,w5,w4],[0xaaaa8a8aaaaa8a8a,w2,w0,w1,w3,w5,w4],[0xaaaaaa0aaaaaaa0a,w2,w0,w1,w3,w5,w4],[0xaaaaaa22aaaaaa22,w2,w0,w1,w3,w5,w4],[0xaaaaaa88aaaaaa88,w2,w0,w1,w3,w5,w4],[w10,w2,0xaaaaaaaaf0f0f0f0,w0,w1,w3,w5],[w10,w2,w45,w0,w7,w3,w5],[w10,w2,w0,w90,w1,w3,w5,w4],[w10,w2,w0,w7,w1,w3,w11,w5],[w10,w2,w0,w7,w1,w3,w5,w8],[w10,w2,w0,w1,w3,w91,w5,w4],[w10,w2,w0,w1,w3,0xff44ff44ffccffcc,w5,w4],[w10,w2,w0,w1,w3,w11,w9,w4],[w10,w2,w0,w1,w3,0xffeeffeeffccffcc,w5,w4],[w10,w2,w0,w1,w3,w5,w112,w4],[w10,w2,w0,w1,w3,w5,w64,w4],[w10,w2,w0,w1,w3,w5,w105,w4],[w10,w2,w0,w1,w3,w5,w32,w4],[w10,w2,w0,w1,w3,w5,w60,w4],[w10,w2,w0,w1,w3,w5,w148,w4],[w10,w2,w0,w1,w3,w5,w13,w4],[w10,w2,w0,w1,w3,w5,w56,w4],[w10,w2,w0,w1,w3,w5,w106,w4],[w10,w2,w0,w1,w3,w5,w73,w4],[w10,w2,w0,w1,w3,w32,w4],[w10,w2,w0,w1,w3,w13,w4],[w10,w2,w0,w1,w3,w9,w8,w4],[w10,w2,w0,w1,w3,w9,w56,w4],[w10,w2,w0,w1,w3,w9,w14,w4],[w10,w2,w0,w1,w3,w9,w106,w4],[w10,w2,w0,w1,w50,w5,w4],[w10,w2,w0,w1,w23,w11,w5,w4],[w10,w2,w0,w1,w23,0xffeeffeeffccffcc,w5,w4],[w10,w2,w0,w1,w23,w5,w8,w4],[w10,w2,w0,w1,w23,w5,w14,w4],[w10,w2,w0,w1,w23,w5,w106,w4],[w10,w0,0xeeeeeeee44444444,w1,w3,w5,w4],[w119,w2,w0,w1,w3,w5,0xffffaaaaffff0a0a,w4],[w119,w2,w0,w1,w3,w5,w8,w4],[w34,w2,w0,w7,w1,w3,w5],[w34,w2,w0,w1,w3,w5,w59,w4],[w34,w2,w0,w1,w3,w59,w4],[w34,w0,w7,w1,w3,w5],[w34,w0,w1,0xfafafafaf8f8f8f8,w3,w5,w4],[w34,w0,w1,w55,w3,w5,w4],[w34,w0,w1,w3,w5,w59,w4],[w34,w0,w1,w3,w5,w16,w4],[w34,w0,w1,w3,w59,w4],[w163,w2,w0,w1,w3,w5,w8,w4],[w89,w2,w0,w7,w1,w3,w5],[w89,w2,w0,w1,w3,w87,w4],[w89,w2,w0,w1,w23,w5,w4],[w89,w2,w0,w1,w11,w5,w4],[w89,w2,w0,w1,w5,w14,w4],[w134,w2,w0,w7,w1,w3,w5],[w134,w2,w0,w1,w3,w9,w4],[w2,0xaaaaeeee0000cccc,w0,w1,w3,w5,w4],[w2,0xaaaafafa0000f0f0,w0,w1,w3,w5,w4],[w2,0xaabbaabb00000000,w0,w1,w3,w11,w5,w4],[w2,0xaaeeaaee00cc00cc,w0,w1,w3,w5,w4],[w2,0xaeaeaeae0c0c0c0c,w0,w1,w3,w5,w4],[w2,0xaf8caf8caf8caf8c,w0,w1,w3,w5,w4],[w2,0xafaf8c8cafaf8c8c,w0,w1,w3,w5,w4],[w2,0xb3b3b3b3a0a0a0a0,w0,w1,w3,w5,w4],[w2,0xb8b8b8b8b8b8b8b8,w0,w1,w3,w5,w4],[w2,0xbabababa30303030,w0,w1,w3,w5,w4],[w2,w173,w0,w1,w3,w11,w5,w4],[w2,w173,w0,w1,w3,w5,w14,w4],[w2,0xbbbbbbbb88888888,w0,w1,w3,w5,w4],[w2,0xbbbbbbbbb0b0b0b0,w0,w1,w3,w5,w4],[w2,0xbbbbbbbbbb00bb00,w0,w1,w3,w5,w4],[w2,0xbbbbbbbbbbbb0000,w0,w1,w3,w5,w4],[w2,w45,w0,w1,w3,w5,w12],[w2,w45,w0,w1,w3,w9,w4],[w2,w45,w0,w1,w23,w5,w4],[w2,w45,w0,w80,w3,w5,w4],[w2,0xc0eac0eac0eac0ea,w0,w1,w3,w5,w4],[w2,w113,w0,w7,w3,w5,w4],[w2,w113,w0,w1,w3,w5,w14,w4],[w2,0xc8c8c8c888888888,w0,w7,w1,w3,w5,w4],[w2,w145,w0,w1,w3,w5,w14,w4],[w2,w145,w1,w3,w11,w5,w4],[w2,w145,w1,w3,w5,w8,w4],[w2,0xc8c8c8c8fafafafa,w0,w1,w3,w5,w4],[w2,0xcc0ccc0ccc0ccc0c,w0,w1,w5,w14,w4],[w2,w143,w0,w7,w1,w3,w5,w4],[w2,w143,w0,w1,w5,w14,w4],[w2,0xcc88cc88cc00cc00,w0,w1,w23,w5,w4],[w2,w198,w0,w7,w1,w3,w5,w4],[w2,w198,w1,w3,w5,w8,w4],[w2,0xcc88cc88ffaaffaa,w0,w1,w3,w5,w4],[w2,w135,w33,w1,w3,w5,w4],[w2,w135,w1,w3,w11,w5,w4],[w2,w195,w0,w7,w1,w3,w5,w4],[w2,w195,w1,w29,w3,w5,w4],[w2,0xcccc4c4ccccc4c4c,w1,w3,w5,w4],[w2,0xcccc8888cccc0000,w0,w1,w3,w9,w4],[w2,w154,w0,w7,w1,w3,w5,w4],[w2,w154,w1,w3,w11,w5,w4],[w2,0xcccc8888ffffaaaa,w0,w1,w3,w5,w4],[w2,w36,w0,w49,w3,w5,w4],[w2,w36,w0,w1,w3,w5,w105,w4],[w2,w36,w0,w1,w3,w5,0xffffffccffffff00,w4],[w2,w36,w0,w1,w40,w5,w14,w4],[w2,w36,w0,w1,w40,w5,0xffffffccffffff00,w4],[w2,0xcccccccc88888888,w1,w3,w5,w8,w4],[w2,0xcccccccccc00cc00,w0,w1,w5,w14,w4],[w2,w0,w193,w7,w1,w3,w5],[w2,w0,w170,w7,w1,w3,w5,w4],[w2,w0,0xccccfcfc0000f0f0,w1,w3,w5,w4],[w2,w0,0xcceeccee00aa00aa,w1,w3,w5,w4],[w2,w0,w118,w7,w1,w3,w5,w4],[w2,w0,0xcececece0a0a0a0a,w1,w3,w5,w4],[w2,w0,0xcf8acf8acf8acf8a,w1,w3,w5,w4],[w2,w0,0xcfcf8a8acfcf8a8a,w1,w3,w5,w4],[w2,w0,0xd5d5d5d5c0c0c0c0,w1,w3,w5,w4],[w2,w0,0xdcdcdcdc50505050,w1,w3,w5,w4],[w2,w0,w128,w1,w3,w5,w14,w4],[w2,w0,0xddddddddd0d0d0d0,w1,w3,w5,w4],[w2,w0,0xdddddddddd00dd00,w1,w3,w5,w4],[w2,w0,0xdddddddddddd0000,w1,w3,w5,w4],[w2,w0,0xe2e2e2e2e2e2e2e2,w1,w3,w5,w4],[w2,w0,0xeaeaeaeac0c0c0c0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1856 [0xf200220e08e71100,0x2063f63f0020027c,0x7028111c1df7110,0x201e2003e712e29e,0xe5229cf8cf1e28e0,0x274e2d9f205e5112,0xe74e28e022bcfacf,0x2006e500201e2003,0x211010e2622df5e,0xe01e18e46e74e28e,0x6fe19ea5e14e26,0xe28e00e21104e28e,0x3993e28e00e21104,0xe21104e28e01e23e,0x1e23e3993e28e00,0xe28e01e21e32e28e,0x14e2ae01e23e1883,0x24e722aa3e28e07e,0xe74e2ae02020e00e,0xe01e14e28e020223,0xe23e3993e28e0221,0x2002ccf2be711001,0x81c0f3110203300,0xb32201e23e32e29e,0x1e3dcf36e64e2dbd,0x6e7007e34e28e0,0x8e0331e23e3995e2,0xe0110e22e01e14e2,0x8e01e21e01e14e28,0xc3e28e01e23e74e2,0xe1203e2003e70e2e,0x7f3b0115e0117e03,0xe00e1b7f103b3ba,0x11df60e3b0e100e1,0x1df1646311df6602,0xb1becf0e2d24b090,0xf9c1df2010b1b7b1,0xe6b7b0f4febeb25,0x2931df4252255201,0xc24b1b1b3d252255,0x7b1b1b4d11df2201,0x424b1b1b3d2571f2,0x322332421872eab2,0x218702e12420e6b3,0x2521e6b322012244,0x2811df218712206b,0x20ec20e6b1e32233,0x42f21e6b33122332,0x9c0130faf3150df2,0xbcb01abab2ab219c,0x3f221df22042421c,0x2df29e01863f4b05,0x2232df2002b402d3,0x6b6b005e7f11df30,0xec502f32df29e0,0x33030e02213001c2,0xf2201baf26b6b0e0,0x9c9c7b7b0eaf021d,0x21df150dfb11df27,0x279c9c0cb7b01bf0,0x27cbcbabab220eab,0xe07cbcb0cbabab1c,0x2df2002b505b5b29,0xb005e7e50df30253,0xb3d2e11df22046b6,0x2e11df71f7b7b1b1,0xf2206d247b1b1b3d,0x479c9c7b02bf121d,0x7cbcbabab22abab2,0xe7cbcb0cbab3d2ab,0x21fb011008b8b00e,0xb001e11e01e32201,0x2e0115c1df10e1b2,0xe11e1b0084f004e1,0x3e1660e10e00e101,0xe71eab228e0173f0,0xf71101661e1b1e06,0x2e07381df0e0281d,0xf11e1b017c0df4e1,0x3b013d0df8e1581d,0x1bde06e3b02fe10e,0xde02e1c7f101e11e,0x32e1c7f101e11e1b,0xdf67e14e63e10113,0xcf161e16e60e11e0,0xe13e62e160e32e1f,0xf1616e6116e0df63,0x7f0e052f02e1fc,0xe0771100e10e1b2e,0x1df1010171104e61,0x581df12e0df01048,0x21e1cd81df8e1c11,0xb001e11e01e32201,0x116c1df1000e802,0xe10e01e3b000e10,0xe712e2d7f29e0110,0xe01e200220e01e24,0xe76d6d0e2d7f1e28,0x1e28e0222e01e23,0x21e02fd22e005f0e,0xe210e20e1331e200,0x1e1abab212e23312,0x10e1b1e11e022112,0xe101e1000e10e088,0xe01e24e72e29e02,0x71102204422ee022,0xcb1e106601e1003e,0xb3b2e1291df6e13e,0x2202fe00e5225523,0x6f3e021101220e40,0x5b200fe06b6b71f2,0x102232df200e405b,0x769f70e0200e1001,0x332df3e2ce06b6b7,0x3e201fe0211010e2,0x11e3b1e15e75e199,0x3e00e80f0663e0be,0xa0e011802210224,0xe5225329e11e3bae,0x36ea3cbcb3224420,0x3e6f8e322410015e,0xe20e304e32ecb9e0,0xe35e240e20011e33,0x11e35e23322cbcb3,0x22116e57ebb6e200,0xb18b112922df20e5,0xe04ecb1550e150ec,0x11e02ebb2201b228,0x26e0bbbb11b7f100,0x7f72e02ebb2201b2,0x4e4ae00e6100be7a,0x9f1e3477ec1dfde7,0x4222e323f3000e31,0xa91df813110d0f00,0x221e2b6e24220e30,0x22ae6b223224e2b,0x442231006e7331e2,0x14e6bfbfb0e315e3,0x44110e31e140e30e,0xe6b06817b3110601,0x330e62e340e30e16,0x60e0221e702e68e0,0x20e35e2813110606,0x1b4e35e1b6e7332e,0x23e423e47e27e01b,0x3e03068110600e42,0xe95e14e26e022e1b,0x100e622ae006fe19,0xf31106066002e61,0x1e26e51b1b3e281c,0x311e37e6006e7223,0xdf0e50e14e537b2e,0x2aa1df25440e5ea1,0x2420e5110e5150e1,0x2204abab200d2201,0x1e12e26e33e21eab,0x2e30e40e30e14e6b,0x1e100e15e00e0b11,0x67706102e13b3b00,0xe3b5e12020e07110,0x20e402202fe07e11,0x1050065e8f511012,0x10122442201fe071,0xe42e62e0776b6b71,0x1e16e44bee061109,0x59e06e12e50e18e5,0xbe0422424424e12e,0x6e600ce54e7222e5,0xe76e600ae6b661e7,0x12244222e0559e01,0x8e1442201fe03e7]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w2,w0,0xececececa0a0a0a0,w1,w3,w5,w4],[w2,w0,0xeeee0e0eeeee0e0e,w1,w3,w5,w4],[w2,w0,w175,w1,w3,w5,w14,w4],[w2,w0,0xeeeeeeee0e0e0e0e,w1,w3,w5,w4],[w2,w0,0xeeeeeeee22222222,w1,w3,w5,w4],[w2,w0,w185,w1,w40,w5,w4],[w2,w0,w81,w7,w1,w3,w5],[w2,w0,w81,w1,w3,w9,w4],[w2,w0,w81,w1,w23,w5,w4],[w2,w0,0xeeeeeeeee0e0e0e0,w1,w3,w5,w4],[w2,w0,0xeeeeeeeeee00ee00,w1,w3,w5,w4],[w2,w0,0xeeeeeeeeeeee0000,w1,w3,w5,w4],[w2,w0,w33,w94,w1,w3,w5,w4],[w2,w0,w33,w95,w1,w3,w5,w4],[w2,w0,w33,w7,w1,w3,w5,w31],[w2,w0,w33,w7,w1,w3,w5,w41],[w2,w0,w33,w30,w1,w3,w5,w4],[w2,w0,w33,w30,w3,w5,w4],[w2,w0,w33,w88,w1,w3,w5,w4],[w2,w0,w33,w1,w44,w3,w5],[w2,w0,w33,w1,w3,w5,w123],[w2,w0,w33,w1,w3,w63,w4],[w2,w0,w33,w1,w3,w32,w4],[w2,w0,w33,w1,w50,w5,w4],[w2,w0,w33,w1,w40,w5,w4],[w2,w0,w139,w1,w11,w5,w4],[w2,w0,w139,w55,w3,w5,w4],[w2,w0,w214,w1,w35,w5,w4],[w2,w0,w126,w1,w11,w5,w4],[w2,w0,w126,w29,w3,w5,w4],[w2,w0,0xf070f070f070f070,w3,w5,w4],[w2,w0,0xf0a0f0a0f000f000,w1,w23,w5,w4],[w2,w0,0xf0c0f0c0f000f000,w1,w40,w5,w4],[w2,w0,w94,w1,w3,w8,w4],[w2,w0,w94,w29,w3,w5,w4],[w2,w0,0xf0f02020f0f02020,w1,w3,w5,w60,w4],[w2,w0,w167,w1,w3,w8,w4],[w2,w0,0xf0f03030f0f0f0f0,w3,w5,w4],[w2,w0,0xf0f08080f0f08080,w1,w3,w13,w4],[w2,w0,w83,w1,w3,w9,w4],[w2,w0,w49,w1,w3,w8,w4],[w2,w0,w49,0xfcfcececfcfcecec,w3,w5,w4],[w2,w0,w49,w29,w3,w5,w4],[w2,w0,w49,w3,w11,w5,w4],[w2,w0,w49,w3,w8,w4],[w2,w0,w49,w3,w14,w4],[w2,w0,w95,w29,w3,w5,w4],[w2,w0,0xf0f0f030f0f0f030,w3,w5,w4],[w2,w0,w7,w1,0xf2f2f2f222222222,w3,w5,w4],[w2,w0,w7,w1,w70,w3,w5,w4],[w2,w0,w7,w1,w3,w202,w5,w4],[w2,w0,w7,w1,w3,w183,w5],[w2,w0,w7,w1,w3,w35,w5,w4],[w2,w0,w7,w1,w3,w107,w5,w4],[w2,w0,w7,w1,w3,w23,w5],[w2,w0,w7,w1,w3,w5,w60,w4],[w2,w0,w7,w1,w3,w5,w136],[w2,w0,w7,w1,w3,w5,w146,w4],[w2,w0,w7,w1,w3,w5,w13,w4],[w2,w0,w7,w1,w3,w5,w9],[w2,w0,w7,w1,w3,w177,w4],[w2,w0,w7,w1,w3,w13,w4],[w2,w0,w7,w1,w3,w9],[w2,w0,w7,w1,w3,w16,w8,w4],[w2,w0,w7,w1,w3,w16,w41],[w2,w0,w7,w1,w35,w5,w4],[w2,w0,w7,w1,w23,w5],[w2,w0,w7,w1,w46,w5,w31],[w2,w0,w7,w1,w11,w5,w31],[w2,w0,w7,0xfafafafa0a0a0a0a,w3,w5,w4],[w2,w0,w7,0xfcfcfcfc0c0c0c0c,w3,w5,w4],[w2,w0,w75,0xfcfcfcfcecececec,w3,w5,w4],[w2,w0,w75,w29,w3,w5,w4],[w2,w0,w75,w3,w5,w8,w4],[w2,w0,w53,0xfafafafaeaeaeaea,w3,w5,w4],[w2,w0,w53,w55,w3,w5,w4],[w2,w0,w53,w3,w5,w16,w4],[w2,w0,w30,w1,w11,w5,w4],[w2,w0,w30,0xfafafafafaaafaaa,w3,w5,w4],[w2,w0,w30,w55,w3,w5,w4],[w2,w0,w30,w206,w3,w5,w4],[w2,w0,w30,w29,w3,w5,w4],[w2,w0,w30,w3,w5,w16,w4],[w2,w0,w30,w3,w5,w8,w4],[w2,w0,w30,w11,w5,w4],[w2,w0,w30,w5,w14,w4],[w2,w0,w1,0xf0f0f3f300000000,w3,w5,w8],[w2,w0,w1,0xf0f0fcfc0000cccc,w3,w5,w4],[w2,w0,w1,0xf0f0fcfcf0f0fcfc,w3,w91,w5,w4],[w2,w0,w1,0xf0f3f0f300000000,w3,w11,w5],[w2,w0,w1,0xf0f3f0f300000000,w3,w11,w5,w4],[w2,w0,w1,0xf0faf0fa00aa00aa,w3,w5,w4],[w2,w0,w1,w207,w3,w5,w4],[w2,w0,w1,w155,w3,w5,w64,w4],[w2,w0,w1,0xf2f2f2f222222222,w3,w5,w4],[w2,w0,w1,0xf3a2f3a2f3a2f3a2,w3,w5,w4],[w2,w0,w1,0xf3f3a2a2f3f3a2a2,w3,w5,w4],[w2,w0,w1,w44,0xfbfbfbfbaaaaaaaa,w3,w5],[w2,w0,w1,w44,w3,w46,w5],[w2,w0,w1,w44,w3,w11,w5],[w2,w0,w1,w44,w3,w11,w5,w4],[w2,w0,w1,w44,w3,0xfff3fff3ff00ff00,w5],[w2,w0,w1,w44,w3,w5,w16],[w2,w0,w1,w44,w3,w5,w8],[w2,w0,w1,w44,w3,w5,0xfffff3f3ffff0000],[w2,w0,w1,w44,w3,w5,w14],[w2,w0,w1,w44,w3,w5,w14,w4],[w2,w0,w1,w44,w3,w5,w100],[w2,w0,w1,w44,w3,w5,w48],[w2,w0,w1,w44,w3,w5,w31],[w2,w0,w1,w44,w3,w5,w41],[w2,w0,w1,0xf3f3f3f3a2a2a2a2,w3,w5,w4],[w2,w0,w1,0xf3f3f3f3c0c0c0c0,w3,w5,w4],[w2,w0,w1,w176,w3,w5,w4],[w2,w0,w1,0xf3f3f3f3f3f30000,w3,w5,w4],[w2,w0,w1,0xf4f4f4f444444444,w3,w5,w4],[w2,w0,w1,0xf5c4f5c4f5c4f5c4,w3,w5,w4],[w2,w0,w1,0xf5f5c4c4f5f5c4c4,w3,w5,w4],[w2,w0,w1,w99,w3,w11,w5,w4],[w2,w0,w1,w99,w3,w5,w8,w4],[w2,w0,w1,w99,w3,w5,w14,w4],[w2,w0,w1,w99,w3,w5,w48],[w2,w0,w1,w99,w3,w5,w31],[w2,w0,w1,w99,w3,w5,w41],[w2,w0,w1,0xf5f5f5f5c4c4c4c4,w3,w5,w4],[w2,w0,w1,0xf5f5f5f5f500f500,w3,w5,w4],[w2,w0,w1,0xf5f5f5f5f5f50000,w3,w5,w4],[w2,w0,w1,w70,w3,w5,w4],[w2,w0,w1,w82,w3,w5,w13,w4],[w2,w0,w1,w82,w3,w5,w4,w114],[w2,w0,w1,w82,w3,w13,w4],[w2,w0,w1,0xfa32fa32fa32fa32,w3,w5,w4],[w2,w0,w1,0xfac8fac8fac8fac8,w3,w5,w4],[w2,w0,w1,0xfafa3232fafa3232,w3,w5,w4],[w2,w0,w1,0xfafac8c8fafac8c8,w3,w5,w4],[w2,w0,w1,w43,0xfefefefecccccccc,w3,w5],[w2,w0,w1,w43,w3,w11,w5],[w2,w0,w1,w43,w3,w11,w5,w4],[w2,w0,w1,w43,w3,0xfffafffaff00ff00,w5],[w2,w0,w1,w43,w3,w5,w8],[w2,w0,w1,w43,w3,w5,w8,w4],[w2,w0,w1,w43,w3,w5,0xfffffafaffff0000],[w2,w0,w1,w43,w3,w5,w14],[w2,w0,w1,w43,w3,w5,w14,w4],[w2,w0,w1,w43,w3,w5,w48],[w2,w0,w1,w43,w3,w5,w31],[w2,w0,w1,w43,w3,w5,w41],[w2,w0,w1,0xfafafafa32323232,w3,w5,w4],[w2,w0,w1,w120,w69,w3,w5,w4],[w2,w0,w1,0xfafafafac8c8c8c8,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 2429 [0xe08e1442203e17e0,0xb422441e21104e2c,0xe71224422ee07cbc,0x21101224422ee03,0x20204e21e04e722e,0x881e0882e0113e0,0x71f770eb2d2d2b1e,0x1e01c1e00bf0071f,0xe6221e01ebb2e0cc,0xe00b3e0660021102,0xe702e6221e01ecb6,0x2fe08ebb4422ee00,0x220021103e28820,0x20220021104e2ee,0xb7b712b11020fb11,0x2110200600710e07,0xe76e2721e765e727,0xe75e0711020221,0xe5ae010502e5011e,0x104e2ae03e710500,0x21104e22e026e021,0x4e2ae020204e2ae0,0x1e41e0997e02020,0x1e2ae04400e40440,0x505d6e51e1d91df1,0x7b33532230023e59,0x55ba6fe91df0220,0x1e40e0f8f0097e,0xe4f8f44e044040e5,0x5e14e26e01e12000,0xf1b64e1b08fe1be9,0x5b1bbd0df1b0652d,0xebb0223ebb223e1b,0xb4e51ebbf91df1,0xb0226ebb0023e595,0x19c0df122a8f31eb,0x6571df444e3113e3,0x8e022044110e616e,0xe26e01e300e101e1,0xce6b06fe1be95e14,0xf2e301e30e1b2232,0xb01df541df30a1d,0xd0df1106129f1102,0xe1b221ebb2a1df4,0x22cbcb118b0e1811,0x5e3c10ecb41f2e1,0x244220e103e15610,0x6113e80f441e16b2,0x80f441e16e61e17e,0xe2441e16e615e61e,0xe51e23e44e51e45,0xfe3c1e3b10e235f2,0x61150e11e5156104,0x235f221e16b222e4,0xe1d2116b2114a2f2,0x435f0e4e3f5e404f,0x1df7e3b102fe3b0e,0xe26e0112e614e667,0x12b006fe19e95e14,0xb221520131337c08,0x7b7b771b1b2d2b11,0xb6e3b1eeb30e3b00,0x556cb2d3b2d882bc,0x60df260df5225522,0xc5225521e2d2b12,0x1b1b3b5e1b0e2d0e,0xb7e3bebeb1b2d2d,0xec20df1b002b5e1b,0x80af0e0df2216b22,0xeeb30e1007b7b711,0x36812d2d00ab2e11,0x233223817b322123,0xaf8145feb1df0e32,0xb1bc0df0e1c01dfd,0x1025f15d0df1e107,0xbbbb0e18b5e1ebeb,0xe07110200bec20df,0x223e49c9c1311060,0x209c142e13440e13,0xf4bf336060e07720,0xc003223522533f6,0xdff3f5bf0330330c,0xf0e0741df068ffb1,0x6f004cf02e80d01d,0xe80e17b1e1b004,0x1b0ecf0094f00b7f,0x80e1cbbbb03c1df0,0x11c0101c1ce0df5e,0xbfbb1b4c1df1b010,0xf16b21156ec0df2b,0x71e15e7b6bf19cc0,0x4117b7b0e1601df1,0x68e7b11817b417b4,0xaf33697b0752df7b,0x3223522537b7b8,0x2d2d0330b9fe91df,0xcf00e82e07b8c1df,0x7b1e1b00dc0df003,0x6f00a7f00e8bbbb0,0x9c1df01b2d2d005,0x1df1b5e80b0bbbbb,0xb2d2ebb86f0e1bf9,0xf7b71e3b04477bb1,0x41e2d40e1b447b3a,0xb77c6f57f3b0881b,0xb4489f431e4007b7,0x3b41e2d3b3b452e3,0xbc42df7b7b0e713b,0x1d42df11ae2c1337,0x1efb1440e311fb77,0x80f110e2c3e3b0e1,0x15e430e40e13113e,0x430e411003e80f1e,0x14e37e4ee6b1e15e,0x1eb5e42eeb30e171,0x42eeb30e104e1e7f,0x611332e1e7f1eb5e,0x6be0df64e14e6116,0x77f2e1fd1df1616e,0x63940402724001af,0x2243304e43252df4,0x3e211443b332e45b,0x83f17e2442622311,0x24e2c262231e24e1,0x7a01df64e183f12e,0x1e6152df3e611272,0x10027273e16e60e1,0xe16e6166252df661,0x24e15e62e21e1333,0x1216e2f7f22ae0df,0x6e3115e22e1ae1df,0x5e30e4225b0e24e1,0x76e272772af7287f,0x32e4a9f3152df62e,0x223b332e45b2244e,0x622e32e5b13f5b5b,0x9e11e20e1f7f3e12,0x100fe46eab0e5b44,0x4e32eeb6e37e6b2e,0x1002027710e3ebeb,0xe53e15e41145e133,0x53b1b1b5e5022121,0x1e583b552d2e2b5e,0x2d2e3b23b3bbb5eb,0x59e400fe583b3b55,0xe320201e40e0188,0x41e3bae48f1df101,0x1e6bde51e421e31e,0x188512211e50101,0x241e0c02019e50e,0x100fe53e0c12210e,0xe532fbc1df502015,0xe511518850e02112,0x3033b4f313e35e70,0x1017e51e31e5002b,0xb5e511b51003e7b0,0x15332e2b5e53b1b1,0x2e3b23b415eb1e38,0xdf30e3b9e7811533,0x881e30e2b30336e1,0x556a1df519e6b7e3,0xdf5353858772b50,0xeb6e35e6b003e51d,0xb7e70e3ebeb4e32e,0x55d3f2b0ebb33aeb,0x2b11eb0eb1e6b050,0xe15153830ecb333e,0xecb0e32242442550,0xb1e1b4f115e58110,0x81df1e71e11e5002,0x13b3b2e1759f1e76,0x2b1e1dd1df1e1331,0xf1e19e71e11e3b00,0x3b3e30e2b1e16e1d,0x3b1e35e17e71e13b,0x1e50e33e1be5111e,0x33e19e71e19331e1,0xe91e11e3b11a4f11,0x35e3b352df3bae74,0x323244311dc1df11,0x17e71e3b112e2b4e,0x5e192e31e11e3b3e,0xe37b7bb5f7b2020,0xb122442240101101,0xbfc1dfae2b5e51e7,0xe6b77811512212e2,0xb74e344220e32208,0xb13680e722552567,0x422b1819c3223212,0x9f1081cb1422424,0xb3b1002b5eeb0011,0x11e70e2b3e15e713,0xb2e73e13e710e3b1,0x3e10e705e17710eb,0xe19e75e11e3b1e17,0xe70be11e3b1e123,0xe77b7b5e11e3b1e1,0x7c085f852df2020,0x58f452df1010e37c,0xc301017bf104fabf,0xe3011812244222e0,0x4d1df3002230220,0x1bae011d0f1ff1df,0x2df02231e1b1e33e,0x4e21185e2ee03000,0xe2de021151e2be2b,0xe20222e35e201185,0xebc7feb0e73f1e35,0x4eeb08073f73f2eb,0x15225002b1eebe7f,0x2b4b1e29cf5e2122,0x1e5225525e2b221e,0x525225524b8cf0e2,0x4ecb22cbcb7e2115,0x255220e2b1ecb83f,0x6b26b02212ee6b5e,0xb3223212e26b6b22,0xdebb2206e2116b26,0xe2b11eb220e6bce2,0xec20df220ecb2b23,0x10ecb11422424426,0x4b1211c7f107121,0x2b1eebe7f3eeb0,0xb2203b6e21e11e3b,0xe22e2b1ecb83f2ec,0xe5de02e29ebb220d,0x2471df1e18101e11,0x8002d0f116a91df1,0x171e14eeb05e1711,0x1e250df1e11e3b1,0xe]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w2,w0,w1,w169,w3,w9,w4],[w2,w0,w1,w169,w23,w5,w4],[w2,w0,w1,0xfafafafafa00fa00,w3,w5,w4],[w2,w0,w1,0xfafafafafafa0000,w3,w5,w4],[w2,w0,w1,w55,w3,w63,w4],[w2,w0,w1,w55,w40,w5,w4],[w2,w0,w1,0xfc54fc54fc54fc54,w3,w5,w4],[w2,w0,w1,0xfca8fca8fca8fca8,w3,w5,w4],[w2,w0,w1,0xfcfca8a8fcfca8a8,w3,w5,w4],[w2,w0,w1,w80,w3,w5,w14,w4],[w2,w0,w1,w80,w3,w5,w31],[w2,w0,w1,w80,w3,w5,w41],[w2,w0,w1,0xfcfcfcfc30303030,w3,w5,w4],[w2,w0,w1,0xfcfcfcfc54545454,w3,w5,w4],[w2,w0,w1,0xfcfcfcfca8a8a8a8,w3,w5,w4],[w2,w0,w1,0xfcfcfcfcf0f0f0f0,w40,w5,w4],[w2,w0,w1,0xfcfcfcfcfc00fc00,w3,w5,w4],[w2,w0,w1,0xfcfcfcfcfcfc0000,w3,w5,w4],[w2,w0,w1,w29,w3,w5,w12],[w2,w0,w1,w29,w3,w63,w4],[w2,w0,w1,w29,w3,w13,w4],[w2,w0,w1,w29,w3,w9,w4],[w2,w0,w1,w29,w35,w5,w4],[w2,w0,w1,w29,w23,w5,w4],[w2,w0,w1,w29,w40,w5,w4],[w2,w0,w1,w3,w91,w5,w103,w4],[w2,w0,w1,w3,0xff33aa22ff33aa22,w5,w4],[w2,w0,w1,w3,0xff55cc44ff55cc44,w5,w4],[w2,w0,w1,w3,w196,w5,w8,w4],[w2,w0,w1,w3,0xff77ff7700000000,w5],[w2,w0,w1,w3,w107,w13,w4],[w2,w0,w1,w3,0xffaa0f0affaa0f0a,w5,w4],[w2,w0,w1,w3,0xffaa3322ffaa3322,w5,w4],[w2,w0,w1,w3,0xffaacc88ffaacc88,w5,w4],[w2,w0,w1,w3,w197,w5,w8,w4],[w2,w0,w1,w3,w23,w9,w4],[w2,w0,w1,w3,w46,w32,w4],[w2,w0,w1,w3,0xffcc0f0cffcc0f0c,w5,w4],[w2,w0,w1,w3,0xffccaa88ffccaa88,w5,w4],[w2,w0,w1,w3,w11,w5,w103,w4],[w2,w0,w1,w3,w11,w5,w12],[w2,w0,w1,w3,w11,w5,w12,w4],[w2,w0,w1,w3,w11,w32,w4],[w2,w0,w1,w3,w11,0xffff0f0cffff0f0c,w4],[w2,w0,w1,w3,w11,w13,w4],[w2,w0,w1,w3,w11,w116,w4],[w2,w0,w1,w3,w11,w9,w4],[w2,w0,w1,w3,w61,w5,w12],[w2,w0,w1,w3,w61,w13,w4],[w2,w0,w1,w3,w61,w9,w4],[w2,w0,w1,w3,w5,0xffff0022ffff0022,w4],[w2,w0,w1,w3,w5,0xffff0033ffff0000,w4],[w2,w0,w1,w3,w5,w210,w4],[w2,w0,w1,w3,w5,0xffff00aaffff0000,w4],[w2,w0,w1,w3,w5,0xffff00ccffff0000,w4],[w2,w0,w1,w3,w5,0xffff00eeffff00ee,w4],[w2,w0,w1,w3,w5,0xffff0a0affffaaaa,w4],[w2,w0,w1,w3,w5,w177,w4],[w2,w0,w1,w3,w5,0xffff222200000000,w60,w4],[w2,w0,w1,w3,w5,w209,w4],[w2,w0,w1,w3,w5,w60,w4,w67],[w2,w0,w1,w3,w5,0xffff2222ffffaaaa,w4],[w2,w0,w1,w3,w5,0xffff2a2affff2a2a,w4],[w2,w0,w1,w3,w5,0xffff3232ffff3232,w4],[w2,w0,w1,w3,w5,0xffff3322ffff3322,w4],[w2,w0,w1,w3,w5,0xffff3333aaaa2222,w4],[w2,w0,w1,w3,w5,0xffff3333f0f03030,w4],[w2,w0,w1,w3,w5,0xffff3333ff003300,w4],[w2,w0,w1,w3,w5,0xffff3333ffff2222,w4],[w2,w0,w1,w3,w5,0xffff3333ffff3030,w4],[w2,w0,w1,w3,w5,0xffff3333ffff3300,w4],[w2,w0,w1,w3,w5,w148,w4],[w2,w0,w1,w3,w5,0xffff4c4cffff4c4c,w4],[w2,w0,w1,w3,w5,0xffff7777ffff0000,w4],[w2,w0,w1,w3,w5,0xffff8888ffff0000,w4],[w2,w0,w1,w3,w5,0xffff8888ffffaaaa,w4],[w2,w0,w1,w3,w5,0xffff8888ffffcccc,w4],[w2,w0,w1,w3,w5,0xffff8a8affff8a8a,w4],[w2,w0,w1,w3,w5,0xffff8c8cffff8c8c,w4],[w2,w0,w1,w3,w5,0xffffa2a2ffffa2a2,w4],[w2,w0,w1,w3,w5,0xffffa8a8ffffa8a8,w4],[w2,w0,w1,w3,w5,0xffffaa0affffaa0a,w4],[w2,w0,w1,w3,w5,0xffffaa22ffffaa22,w4],[w2,w0,w1,w3,w5,w116,w4],[w2,w0,w1,w3,w5,w12,w150],[w2,w0,w1,w3,w5,w12,w178],[w2,w0,w1,w3,w5,w12,w66],[w2,w0,w1,w3,w5,w12,w48],[w2,w0,w1,w3,w5,w12,w67],[w2,w0,w1,w3,w5,w12,w31],[w2,w0,w1,w3,w5,0xffffaaaa0f0f0a0a,w4],[w2,w0,w1,w3,w5,0xffffaaaa33332222,w4],[w2,w0,w1,w3,w5,0xffffaaaacccc8888,w4],[w2,w0,w1,w3,w5,0xffffaaaaf0f0a0a0,w4],[w2,w0,w1,w3,w5,0xffffaaaaff00aa00,w4],[w2,w0,w1,w3,w5,0xffffaaaaffff0a0a,w4],[w2,w0,w1,w3,w5,0xffffaaaaffff2222,w4],[w2,w0,w1,w3,w5,w59,w4],[w2,w0,w1,w3,w5,0xffffaaaaffffa0a0,w4],[w2,w0,w1,w3,w5,w87,w4],[w2,w0,w1,w3,w5,w16,w123],[w2,w0,w1,w3,w5,0xffffbbbbffff0000,w4],[w2,w0,w1,w3,w5,0xffffc4c4ffffc4c4,w4],[w2,w0,w1,w3,w5,0xffffc8c8ffffc8c8,w4],[w2,w0,w1,w3,w5,0xffffcc0cffffcc0c,w4],[w2,w0,w1,w3,w5,0xffffcc44ffffcc44,w4],[w2,w0,w1,w3,w5,0xffffcc88ffffcc88,w4],[w2,w0,w1,w3,w5,0xffffcccc0f0f0c0c,w4],[w2,w0,w1,w3,w5,0xffffcccc55554444,w4],[w2,w0,w1,w3,w5,0xffffccccaaaa8888,w4],[w2,w0,w1,w3,w5,0xffffccccf0f0c0c0,w4],[w2,w0,w1,w3,w5,0xffffccccff00cc00,w4],[w2,w0,w1,w3,w5,0xffffccccffff0c0c,w4],[w2,w0,w1,w3,w5,0xffffccccffff4444,w4],[w2,w0,w1,w3,w5,0xffffccccffff8888,w4],[w2,w0,w1,w3,w5,0xffffccccffffc0c0,w4],[w2,w0,w1,w3,w5,0xffffccccffffcc00,w4],[w2,w0,w1,w3,w5,w8,w123],[w2,w0,w1,w3,w5,w8,0xffffffff0f0f0c0c],[w2,w0,w1,w3,w5,0xffffddddffff0000,w4],[w2,w0,w1,w3,w5,0xffffeeeeffff0000,w4],[w2,w0,w1,w3,w5,0xfffff3f3ffff0000,w4],[w2,w0,w1,w3,w5,0xfffff5f5ffff0000,w4],[w2,w0,w1,w3,w5,0xfffffafaffff0000,w4],[w2,w0,w1,w3,w5,0xfffffcfcffff0000,w4],[w2,w0,w1,w3,w5,0xffffff0f00000000],[w2,w0,w1,w3,w5,0xffffff3300000000],[w2,w0,w1,w3,w5,0xffffff33ffff0000,w4],[w2,w0,w1,w3,w5,0xffffff55ffff0000,w4],[w2,w0,w1,w3,w5,0xffffffaaffff0000,w4],[w2,w0,w1,w3,w5,0xffffffccffff0000,w4],[w2,w0,w1,w3,w191,w8,w4],[w2,w0,w1,w3,w63,w16,w4],[w2,w0,w1,w3,w63,0xffffaaaaffffeeee,w4],[w2,w0,w1,w3,w63,w8,w4],[w2,w0,w1,w3,0xffff0000fffff0f0,w8,w4],[w2,w0,w1,w3,w210,w4],[w2,w0,w1,w3,0xffff00aaffff0000,w4],[w2,w0,w1,w3,w112,w8,w4],[w2,w0,w1,w3,w64,w16,w4],[w2,w0,w1,w3,w105,w8,w4],[w2,w0,w1,w3,w105,w14,w4],[w2,w0,w1,w3,w105,w4,w41],[w2,w0,w1,w3,0xffff0c0c00000000,w32,w4],[w2,w0,w1,w3,w32,w16,w4],[w2,w0,w1,w3,w32,0xffffaeaeffffaeae,w4],[w2,w0,w1,w3,w32,w8,w4],[w2,w0,w1,w3,w32,w14,w4],[w2,w0,w1,w3,w32,0xffffff0cffffff0c,w4],[w2,w0,w1,w3,w32,w4,w100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 2159 [0xb0224ebb5e0115e0,0xbe0bb801c10883eb,0xb700e800228ecb,0x21124e3b262205e2,0xebb2209e22e2b16e,0xf16e29e05e8b5e25,0x886e29e02e1702d,0x502218e1b7e00b30,0x9e1b010202066011,0x617e620201e0c122,0x2b10e61186e60201,0x3b1e6142242442,0x2e6112e2b3e12e61,0xe00e616ebb131001,0x6e0112e05e11e3bd,0x31e1020205e11e1b,0x9e05e11e3b38e3b3,0x1e80224ecb04ecb,0x3e16e63e17e6202,0x1e15e61e12e61202,0x54b62666cf680f66,0x8e2c2214e2c6e61,0xb7e01e18e60e3b7e,0x2e036b02df7e61e1,0x67e1b3e0cc1e05cf,0x69e06601c100882e,0xf0e0307b7e60e02e,0x7e1b3e0fd1e0971d,0xe2c8e00b700882e6,0x521143321efb1e69,0xae521189e20221be,0x211e36e24b0e2022,0x2e20200e26e03223,0xe35e5b0226ecbde9,0x50e233225e1bae51,0xb9e22e1b2202e232,0xc1e2525e1b7e51e3,0x4e35e1b2e33e21e0,0xe65e2660e6b32232,0x2e824e1c0e2ae1b5,0x11b1e2523e1b7e52,0x222b2b229e48e521,0x2ec26e5228e51e3b,0x255211433221150e,0x64b1e5bcf3e515f5,0xf20e522e522127e5,0x1c225258b0e2e22d,0x22df52424bacf1cf,0x5e21c2211525251f,0x224e2b20e5221e2b,0x21e2b6e21150e233,0xe255224e2b20e52,0x2524e51b1b6e2525,0x250e2330e20e0225,0x252524e51b1b6e23,0x25250e2550e20e02,0x27cf1e266c51df62,0x1b1b0e201b1bcc1e,0x221c1cecf022121c,0x61e266221e1c1e27,0x6e03ecb0e2aecb3e,0x9e0329bf3e2000e2,0x1c1c100882e26e1b,0x11876e202219e522,0x6e84e24ebb3e65e2,0xe37e20221022ee6b,0xe86e28ebb5e65e25,0x3e35e202212ae6b5,0x5e21185e202217e5,0x216e24b22e162201,0x2526e3de4ee6b3e1,0xebb5e65e23322127,0xe5200cb015e86e28,0xe7b6e22b2022121b,0x16e24b22e1be5213,0x19e501183e2be02e,0x9e521182252e2022,0x9eabde01e15e21e1,0x17e51e17e25e17e7,0xe13e2de01e13e21e,0xe6b3e13e23e19e71,0x35e23e33e202212c,0x211e33e24e3de43e,0xee6b3e32e20ebb02,0x4e25e37e20221022,0x13e36e237b0223e3,0x37e20221022ee6b2,0xb23e16622014e25e,0xe3de4ee6b2e16e24,0x8277e2022121be56,0xe32f2e65e211228,0x266211877e202212,0x17e2b3e16622014e,0x22121be52e18121,0xe2112288276e22b2,0xe2022102263f5e66,0xf673f211827263f7,0x266fcf673f66d51d,0x4f81e680e6fb64b6,0xdf6fb66fa1df613,0x8f62182e680e6de,0xe740dfebf5528b66,0xfecb56bbbba22df2,0xb7e65e2661121200,0xbfe0df1ecb18f5ec,0xb26d0e2642df2cbc,0xf22cbcb1e240f0ec,0x73f335528b22d22d,0x1e13e64b1211fcf1,0x1c0e6e9f1e1fd1df,0x40df335528b2e14e,0xfecb115162f1e7,0x14e64e233cbcb0e1,0x28f0df1e1ae1df1e,0x2e23e1c2e2742df2,0x70f70f1e1335528b,0xb4efb160601032df,0xe11e70f4e1ae2c4,0x8151109eab1e1de5,0x63e15e64e11e31e1,0x160e10e1c6e6112b,0x1132df1e1331e18,0xbcb2e19ecb3e1606,0x3e14e64e2331e18c,0x82e2942df22112b2,0x1e18120e10e1c5e2,0xb23e16622014e233,0xe1be51e181216e24,0x3e2331e181216e21,0x2b27e162201226e1,0x31e18121e16e20e1,0x21e12ebb22014e23,0xe2331e181216e211,0x6e20e12b27e15e65,0x3e1be6b1e18121e1,0x2df151106eab2b5,0x20ebb02219e72e1e,0x212ce6b2e8b2e33e,0x2212ae6b3e33e202,0xe39e4ae6b3e33e20,0x3e33e202212ce6b4,0xb3e35e202212ae6b,0x3ceab5b3444e1ae6,0xeab5b3234e16e7b3,0xe6b1e15e28e14e29,0xe13e32e29eab2e16,0x4ae6b1e14e280e22,0x13e22e1ce6b4e37e,0xb3e13e22e1ae6b3e,0xae6b3e13e22e1ae6,0x4e1ce6b3e13e22e1,0x34e1ce6b4e31eab3,0xe202219e74e31eab,0xbb220e03e2333e73,0x3e22e8b2ebb3e27e,0x21e19120e14e27e1,0x23e12e23ebb2203e,0x20e13e27ebb2203e,0xe13e27e13e22e8b1,0x5e45e19e4262f5f3,0x920204e26e00afe1,0xe22ecb0222ecbde,0xebb02211e33e25e8,0x3e2012292e33e20,0x3e23e72e23ebb22,0xe8b6ebb3e27ebb22,0xe81e25ebb2203e22,0x3111e20e14e33e26,0x5e278f23e1be6b6e,0x1e1212df121221e1,0x6e29e0df23e1be6b,0x1ce6b2e1212df121,0xe44e31e23e13e22e,0xe920204e26e02e36,0x2030b8f02231e1bd,0x4e26e01e323251e,0xb0e702e6222e0202,0xe5be1c0e82ebb1e1,0x729c9c0091e21128,0x1df242e56e216f32,0x412df2122995e27a,0x20e10e205e2312df,0x2119c9c0092e202e,0xe22e42e20e11e63e,0x2e211cbcb2242211,0xb2b220e1224e10e6,0xdf323010ae6b0e12,0xb4e30e2c22b34342,0x296e202279f21be6,0x3f122512dffb212e,0xb202279f21be6b29,0x122612dffb276e22,0x3e202211ce6b2c2f,0xb1e28e43e65e23e3,0xb3e66e2110e2c5e2,0x2110e2c2231e28e2,0x22b2b1e199f117e7,0x4e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w2,w0,w1,w3,w32,w4,w48],[w2,w0,w1,w3,w32,w4,w31],[w2,w0,w1,w3,w32,w4,w41],[w2,w0,w1,w3,w32,w4,0xffffffffffff0c0c],[w2,w0,w1,w3,w177,w4],[w2,w0,w1,w3,w109,w8,w4],[w2,w0,w1,w3,w162,w16,w4],[w2,w0,w1,w3,w162,w8,w4],[w2,w0,w1,w3,w209,w4],[w2,w0,w1,w3,w60,w14,w4],[w2,w0,w1,w3,w60,w4,w41],[w2,w0,w1,w3,w103,w8,w4],[w2,w0,w1,w3,w136,w16,w4],[w2,w0,w1,w3,0xffff8080ffff8080,w4],[w2,w0,w1,w3,0xffff888800000000,w13,w4],[w2,w0,w1,w3,0xffff8888ffff0000,w4],[w2,w0,w1,w3,w13,w8,w4],[w2,w0,w1,w3,w13,w54,w4],[w2,w0,w1,w3,w13,0xfffff8f8fffff8f8,w4],[w2,w0,w1,w3,w13,w14,w4],[w2,w0,w1,w3,w13,w147,w4],[w2,w0,w1,w3,w13,w4],[w2,w0,w1,w3,w13,w4,w114],[w2,w0,w1,w3,w13,w4,w48],[w2,w0,w1,w3,w13,w4,w67],[w2,w0,w1,w3,w13,w4,w31],[w2,w0,w1,w3,w13,w4,w41],[w2,w0,w1,w3,w13,w4,0xffffffffffff8888],[w2,w0,w1,w3,0xffff8888ffffcccc,w4],[w2,w0,w1,w3,0xffff8c8cffff8c8c,w4],[w2,w0,w1,w3,0xffffa0a0ffff0000,w4],[w2,w0,w1,w3,w171,w8,w4],[w2,w0,w1,w3,w116,w4],[w2,w0,w1,w3,w12,w9],[w2,w0,w1,w3,w12,w8],[w2,w0,w1,w3,w12,w8,w4],[w2,w0,w1,w3,w12,w14],[w2,w0,w1,w3,w12,w14,w4],[w2,w0,w1,w3,w9,w8,w4],[w2,w0,w1,w3,w9,w56,w4],[w2,w0,w1,w3,w9,w54,w4],[w2,w0,w1,w3,w9,0xfffffafafffff0f0,w4],[w2,w0,w1,w3,w9,w14,w4],[w2,w0,w1,w3,w9,w106,w4],[w2,w0,w1,w3,w9,w4],[w2,w0,w1,w3,w59,w4],[w2,w0,w1,w3,w87,w4],[w2,w0,w1,w3,w16,w189,w4],[w2,w0,w1,w3,w16,w102,w4],[w2,w0,w1,w3,w16,w8,w4,w67],[w2,w0,w1,w3,w16,w182,w4],[w2,w0,w1,w3,w16,w73,w4],[w2,w0,w1,w204,w5,w4],[w2,w0,w1,0xff00ffccff00ff00,w5,w4],[w2,w0,w1,w50,w5,w16,w4],[w2,w0,w1,w50,w5,w8,w4],[w2,w0,w1,w50,w5,w4,w100],[w2,w0,w1,w50,w5,w4,w48],[w2,w0,w1,w50,w5,w4,w41],[w2,w0,w1,0xff0fff0cff0fff0c,w5,w8,w4],[w2,w0,w1,0xff22ff22ff00ff00,w5,w4],[w2,w0,w1,0xff44ff4400000000,w35,w5,w4],[w2,w0,w1,w35,w5,w8,w4],[w2,w0,w1,w35,w5,w54,w4],[w2,w0,w1,w35,w5,w4,w48],[w2,w0,w1,w35,w5,w4,w67],[w2,w0,w1,w35,w5,w4,w41],[w2,w0,w1,w213,w5,w4],[w2,w0,w1,0xff55ff44ff55ff44,w5,w8,w4],[w2,w0,w1,0xff88ff88ff00ff00,w5,w4],[w2,w0,w1,0xffa0ffa0ff00ff00,w5,w4],[w2,w0,w1,w23,w5,w9,w4],[w2,w0,w1,w23,w5,w8,w4],[w2,w0,w1,w23,w5,w54,w4],[w2,w0,w1,w23,w5,w4],[w2,w0,w1,w23,w9,w4],[w2,w0,w1,0xffc0ffc0ff00ff00,w5,w4],[w2,w0,w1,w40,w5,w16,w4],[w2,w0,w1,w40,w5,w102,w4],[w2,w0,w1,w40,w5,w8,w4],[w2,w0,w1,w40,w5,w54,w4],[w2,w0,w1,w40,w5,w4],[w2,w0,w1,0xffccffccff0cff0c,w5,w4],[w2,w0,w1,0xffccffccff44ff44,w5,w4],[w2,w0,w1,0xffeeffeeff00ff00,w5,w4],[w2,w0,w1,w5,w12,w66],[w2,w0,w1,w5,w8,0xffffffccff00ff00,w4],[w2,w0,w1,w5,w66,w4],[w2,w0,w1,w5,0xffffffccff00ff00,w4],[w2,w0,w1,w16,w14,w4,w31],[w2,0xccccececccccecec,w1,w3,w5,w4],[w2,0xececececcccccccc,w1,w3,w5,w4],[w2,w1,w29,w11,w5,w4,w31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 465) (nx := stop_x_6) (decHints stop_P 1946 [0xe349f1211b81df10,0x2b2b1e10e1df1e13,0xe1df1e19e73e3211,0x13e20e10e22b1e1b,0x1e176f1e11e33e21,0xe2111e29220e12e2,0xb2b1e176f1e11e33,0x1104e26e04e31e22,0x1e21e10222e4de92,0xc2298f06f1e32114,0xee40df1132e10019,0x1202e64e26622331,0xe20e120e1882e20e,0x3e191e21127e103,0xdea20204e22e02ea,0x2821f0e82ebb1e1b,0x554e2112ae55e81e,0x70af6e72cbcb2242,0x18e72aa220e7227,0x224e73e35539c110,0x2122aa0e2777b2e6,0x19e95e14e26e00e7,0x323003f0ce6b06fe,0x3a12df2ec35442df,0xbde920204e26e06e,0xe6b5e80e26ebb1e1,0x26e03e33e202232c,0xc12df1e213e2000e,0x2df3e2000e27e032,0x112ec3e65e2032d1,0x242334e20221b1df,0x6e232e12dfcbcb1e,0x228f20a1df2ec3e6,0xdf2a12df2234e202,0xbde902fe3c232f12,0x1e2030c0f02231e1,0x7e747f3e71e32325,0x7767f72d1df73bf,0x5e32320e54f0df3,0x4bf3e33c323347f3,0x30331e1df3bd1df3,0xe38e07e66f0df,0xdf75bf9e73e31e1b,0xdf2077de1df74e1,0x5e2333e20e30e29f,0x338bf3eb1df1e33c,0x1e2331e292e32e20,0xf3223c3c1e2191df,0x3f1df32f1df3fb1d,0xc4e32e2af0df2033,0x2230225de902fe3,0xc1e323251e20309c,0xe10222e4de902fe3,0xe26e01e321141e21,0x13e20afe15e45e14,0x2e21e13c3c1e1221,0x20204e26e01e1011,0x1e1b0e702e6222e0,0x701c1df021b1a1df,0x272422df25251e20,0xfb6cb02fecc0cfcc,0x4af6608f661e82e6,0x22ebb814f0e82ecb,0xb75f22d22df221e8,0x3cdbfe41df3c50e8,0xe65651e3cdcf00fe,0x9c52258b8b665652,0x6b226b9ce5fa22df,0xdf0e2f2f5542df25,0xb208f26be1f22e22,0x331e3c2cf33ca3f6,0x9c11656511001e3c,0xff22df0e9ca0f62f,0xb2239c9c32529ce2,0xe5fbf521c16b126,0xe40f6656501fe1d,0x22df0e656540fc5f,0xf65f0e40f55af66e,0x2df2abab222ecb40,0x2df2ab8b1e40f564,0x6e1d051df1cab2d2,0xb565abf22dfd5fab,0xabab742df3eabaec,0xab224cbcb440f40f,0xf3e2161df3221c2e,0x222e10e20cc1e2cc,0x5c2e293e281f25f0,0x1df6221c1228220e,0xcc1e21c0e20e626,0x1df2162a1df660e2,0x3c1dfee0df20220b,0x880e208f9c4e291f,0x22e10e28e021c122,0x9e01c0e1814e212e,0x1c100886e21e00e2,0xf0222e13e65e2660,0x2e242213e20ec20d,0x65e2663e1c220e5c,0x5b1df20ecbbbbb3e,0x1c4c1df1f0df2022,0x22dfcb20e1c1e21e,0x1f01c1c122880e2d,0x2e6222e0eecc0e06,0x1c0e810223ecb110,0xe052f08b8b0e88e,0x110e1c1e22e007f,0x171102e6222e0211,0xe0df0223a1df1022,0x2df8e1c115c1df13,0xf0e0451df01e1c72,0xe021104e22e0f01d,0x1df3ecb1102e6222,0x6c1df14e0df0224a,0xb1e1c822df8e1c11,0xdf10e212e21e19e6,0xa1df219e6b1e1922,0x1310e2880e293e2a,0x14e2662132df62f0,0x7f522e10e212e21e,0xe235f24256e64e59,0xdff22df0e2ec2554,0x204e26e010e2e22,0xe1b0e702e6222e02,0x81e2872f0e82ebb1,0xbde920204e26e05e,0x5e80e22ecb0222ec,0xb2022ca1df24be6b,0x322432dffb276e22,0x3e202232ce6b2d1f,0x229d1df247e73e3,0x81df30e04e22b2b2,0xf1e3b3e339f3233f,0x4e62b2b1e3b2e1d,0xe32e23e3b1e33e20,0x3e33e202232ce6b4,0xe1bdea20204e26e0,0x81e2882f0e82ebb1,0x23220e30bd0ae55e,0xe202232ce6b2330e,0xb3e2000e28e03e35,0xb1e7091df1e70307,0xf3cd1df38af4e364,0xe07e67f0df30339a,0x5e23e32005000e3a,0x330f1df38c1df1e3,0x1df0e904e32e20,0x24de920204e22e09,0x323251e20302e402,0x34e2332232ce6b1e,0xbde920204e26e03e,0x6e05e80e26ebb1e1,0x660afe15e45e14e2,0xebb7e28ebb5e65e2,0xe206e2720e8226d1,0x9c1df0223b26d660,0x6e02720e9c3e292f,0xb700884e21e00e2,0x6222e020204e27e0,0xe82ebb1e1b0e702e,0x1df05e0b1e20b0b0,0x204e22e07af0e055,0x1b0e702e6222e020,0x1e2854f0e82ebb1e,0x95e14e26e026d5e8,0xdf23bbe6b06fe19e,0x8276e2c9f2022ea1,0x2232ae6b20b3228,0x202232ce6b3e35e2,0x3e2000e26e03e35e,0xe920204e26e01ebb,0xb1e21e3b0222ecbd,0xde920204e26e05e0,0xe0b1e20302e40224,0xe22e09101df0e905,0x2230225de920204,0xe26e05e0b1e21e3b,0xe702e6222e020204,0x28c1f1e80222ecb0,0xfefd651dffd5e81e,0x6542df0e6fb6cb02,0xe82ebb1e61e86d6,0xf0ecb4b1dfcb824f,0x42df221e82cb0f0d,0x2ce6b40f886d6d28,0x1e30e20e321e3223,0xe86e6fb6cb02fefd,0x8b2f1e82e5b2ebb1,0xcb26235b5b5e81e2,0x36e63631e86e2fb2,0xe81e30e27e2c222e,0xe121e10e62e21e31,0x1742df10e211f7f1,0x6e0113e2942df221,0xe006fe19ea5e14e2,0x706fe19ea5e14e46,0x252df60e46633007,0x44be6]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1443 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xaaaa,w20,w2,w0,w1,w3,w5,w4],[w52,w20,w2,w0,w1,w3,w5,w4],[w52,w21,w2,w0,w1,w3,w5,w4],[w52,w19,w2,w0,w1,w3,w5,w4],[w52,w22,w2,w0,w1,w3,w5,w4],[w52,w15,w2,w0,w1,w3,w5,w4],[w52,w6,w2,w0,w1,w3,w5,w4],[w52,w2,w0,w7,w1,w3,w5],[w52,w2,w0,w1,w29,w3,w5,w4],[w52,w2,w0,w1,w3,w5,w8,w4],[w72,w20,w2,w0,w1,w3,w5,w4],[w72,w19,w2,w0,w1,w3,w5,w4],[w72,w15,w2,w0,w1,w3,w5,w4],[w72,w27,w2,w0,w1,w3,w5],[w72,w2,w0,w33,w1,w3,w5,w4],[w72,w2,w0,w1,w55,w3,w5,w4],[w72,w2,w0,w1,w29,w3,w5,w4],[w72,w2,w0,w1,w3,w5,w16,w4],[w72,w2,w0,w1,w3,w5,w8,w4],[w24,w20,w2,w0,w1,w3,w5,w4],[w24,w21,w2,w0,w1,w3,w5,w4],[w24,w28,w2,w0,w1,w3,w5],[w24,w15,w2,w0,w1,w3,w5,w4],[w24,w27,w2,w0,w1,w3,w5],[w24,w18,w2,w0,w1,w3,w5,w4],[w24,w6,w2,w0,w1,w3,w5,w4],[w24,w10,w2,w0,w1,w3,w5],[w24,w2,w0,w33,w1,w3,w5,w4],[w24,w2,w0,w1,w3,w5,w16,w4],[w24,w2,w0,w1,w3,w5,w8,w4],[0xfafafafa,w2,w0,w1,w3,w5],[0xffffaaaa,w2,w0,w1,w3,w5],[0xffffcccc,w2,w0,w1,w3,w5,w8,w4],[0xaa000000aa,w20,w2,w0,w1,w3,w5,w4],[0xaa000000aa,w2,w0,w1,w3,w5,w4],[0xcc000000cc,w2,w0,w1,w3,w5,w4],[0xf0000000f0,w2,w0,w1,w3,w5,w4],[0xff00000000,w2,w0,w1,w3,w5,w4],[0xa0a00000a0a,w20,w2,w0,w1,w3,w5,w4],[w138,w20,w2,w0,w1,w3,w5,w4],[w138,w2,w0,w1,w3,w5,w4],[0x303000003030,w2,w0,w1,w3,w5,w4],[0x333300000000,w2,w0,w1,w3,w5,w4],[0x888800008888,w20,w2,w0,w1,w3,w5,w4],[0x888800008888,w2,w0,w1,w3,w5,w4],[0xa0a00000a0a0,w20,w2,w0,w1,w3,w5,w4],[0xa0a00000a0a0,w2,w0,w1,w3,w5,w4],[w133,w20,w2,w0,w1,w3,w5,w4],[w133,w2,w0,w1,w3,w5,w4],[w20,w25,w2,w0,w1,w3,w5,w4],[w20,w17,w2,w0,w1,w3,w5,w4],[w20,w39,w2,w0,w1,w3,w5,w4],[w20,w47,w2,w0,w1,w3,w5,w4],[w20,w19,w2,w0,w1,w3,w5,w4],[w20,w22,w2,w0,w1,w3,w5,w4],[w20,w37,w2,w0,w1,w3,w5,w4],[w20,w15,w2,w0,w1,w3,w5,w4],[w20,w51,w2,w0,w1,w3,w5,w4],[w20,w27,w2,w0,w1,w3,w5,w4],[w20,w18,w0,w1,w3,w5,w4],[w20,w6,w2,w0,w1,w3,w5,w4],[w20,w6,w0,w1,w3,w5,w4],[w20,w42,w2,w0,w1,w3,w5,w4],[w20,w10,w2,w0,w1,w3,w5,w4],[w20,w2,w45,w0,w1,w3,w5,w4],[w20,w2,w36,w0,w1,w3,w5,w4],[w20,w2,w0,w7,w1,w3,w5,w4],[w20,w2,w0,w1,w29,w3,w5,w4],[w20,w2,w0,w1,w3,w11,w5,w4],[w20,w2,w0,w1,w3,w61,w5,w4],[w20,w2,w0,w1,w3,w5,w4,w48],[w20,w2,w0,w1,w3,w5,w4,w67],[w20,w2,w0,w1,w3,w5,w4,w31],[0xc0c00000c0c0,w2,w0,w1,w3,w5,w4],[0xcccc00000000,w2,w0,w1,w3,w5,w4],[w21,w25,w2,w0,w1,w3,w5,w4],[w21,w39,w2,w0,w1,w3,w5,w4],[w21,w47,w2,w0,w1,w3,w5,w4],[w21,w19,w2,w0,w1,w3,w5,w4],[w21,w37,w2,w0,w1,w3,w5,w4],[w21,w15,w2,w0,w1,w3,w5,w4],[w21,w15,w2,w1,w3,w5,w4],[w21,w51,w2,w0,w1,w3,w5,w4],[w21,w27,w2,w0,w1,w3,w5,w4],[w21,w101,w2,w0,w1,w3,w5,w4],[w21,w38,w2,w0,w1,w3,w5,w4],[w21,w6,w2,w1,w3,w5,w4],[w21,w42,w2,w0,w1,w3,w5,w4],[w21,w186,w2,w0,w1,w3,w5,w4],[w21,w10,w2,w0,w1,w3,w5,w4],[w21,w2,0xaaaaeeeeaaaaeeee,w0,w1,w3,w5,w4],[w21,w2,w0,w33,w1,w3,w5,w4],[w21,w2,w0,w167,w1,w3,w5,w4],[w21,w2,w0,w7,w1,w3,w5,w4],[w21,w2,w0,w1,0xf0f0fcfcf0f0fcfc,w3,w5,w4],[w21,w2,w0,w1,w55,w3,w5,w4],[w21,w2,w0,w1,w29,w3,w5,w4],[w21,w2,w0,w1,w3,w91,w5,w4],[w21,w2,w0,w1,w3,w46,w5,w4],[w21,w2,w0,w1,w3,w11,w5,w4],[w21,w2,w0,w1,w3,w61,w5,w4],[w21,w2,w0,w1,w3,w5,w103,w4],[w21,w2,w0,w1,w3,w5,w4,0xffffffff0000cccc],[w21,w2,w0,w1,w3,w5,w4,w100],[w21,w2,w0,w1,w3,w5,w4,w48],[w21,w2,w0,w1,w3,w5,w4,w67],[w21,w2,w0,w1,w3,w5,w4,w31],[w21,w2,w0,w1,w3,w8,w4],[0xeeee0000eeee,w2,w0,w1,w3,w5,w4],[0xf0f000000000,w2,w0,w1,w3,w5,w4],[w26,w25,w2,w0,w1,w3,w5,w4],[w26,w17,w2,w0,w1,w3,w5,w4],[w26,w15,w2,w0,w1,w3,w5,w4],[w26,w27,w2,w0,w1,w3,w5,w4],[w26,w18,w2,w0,w1,w3,w5,w4],[w26,w38,w2,w0,w1,w3,w5,w4],[w26,w6,w2,w0,w1,w3,w5,w4],[w26,0xaaaa0a0aaaaa0a0a,w2,w0,w1,w3,w5,w4],[w26,w10,w2,w0,w1,w3,w5,w4],[w26,w2,0xaaaafafaaaaafafa,w0,w1,w3,w5,w4],[w26,w2,w135,w0,w1,w3,w5,w4],[w26,w2,w36,w0,w1,w3,w5,w4],[w26,w2,w0,w90,w1,w3,w5,w4],[w26,w2,w0,w33,w1,w3,w5,w4],[w26,w2,w0,w1,w3,w46,w5,w4],[w26,w2,w0,w1,w3,w11,w5,w4],[w26,w2,w0,w1,w3,w8,w4],[w26,w2,w0,w1,w3,w14,w4],[0xfafa0000fafa,w2,w0,w1,w3,w5,w4],[w141,w2,w0,w1,w3,w5,w4],[0xffaa0000ffaa,w2,w0,w1,w3,w5,w4],[w74,w2,w0,w1,w3,w11,w5,w4],[w74,w2,w0,w1,w3,w5,w4],[w153,w2,w0,w1,w3,w5,w4],[w28,w25,w2,w0,w1,w3,w5,w4],[w28,w17,w2,w0,w1,w3,w5,w4],[w28,w19,w2,w0,w1,w3,w5,w4],[w28,w22,w2,w0,w1,w3,w5,w4],[w28,w15,w2,w0,w1,w3,w5,w4],[w28,w18,w2,w0,w1,w3,w5,w4],[w28,w6,w2,w0,w1,w3,w5,w4],[w28,w2,w0,w33,w1,w3,w5,w4],[w28,w2,w0,w7,w1,w3,w5],[w28,w2,w0,w1,w55,w3,w5,w4],[w28,w2,w0,w1,w29,w3,w5,w4],[w28,w2,w0,w1,w3,w46,w5,w4],[w28,w2,w0,w1,w3,w11,w5,w4],[w28,w2,w0,w1,w3,w61,w5,w4],[w28,w2,w0,w1,w3,w8,w4],[w28,w2,w0,w1,w3,w14,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1443) (nx := stop_x_7) (decHints stop_P 6323 [0x1af2e26e05c00800,0x1e11c2e21e05e72,0x1e8b06e12e08b1,0xe11af1144228e08,0x103e11e1b6e02e8b,0x1df06e100e14e08b,0x6eab8e0901100a2,0x91f10112e30eab8e,0x10062f05e12e32e0,0x12df002b2b6e0801,0x1e1b4e04e11e1b02,0x1e10e0121f105e1,0x352df05e110f2e1,0xdf002b2b6e090110,0x1b7e02e11e1b0442,0x182f1003b0e1b54f,0xb0e01101141f106e,0x100113b3b20f1e3,0xaa2e0a0010038f0,0xb661e1b2e0f82df0,0x11b81f1e1b6e00e6,0xb1b5e731f700e100,0x1006b6b0e030f1,0x3df00900100ec3df,0xe090e07a3df0e097,0x32e1b5e03e31e1b2,0xf300e10010e392f,0x331b1b301e31e0f,0x3b0294df00811330,0x4e14b12e01e103fe,0x120f8e11e1b0110f,0xe06e3b04fe10e3b0,0xb0545df01e1a0119,0xb1e00e14e02e11e1,0x5c5e1a0f101e17e1,0xb5df1144221e12e3,0xf31e1a21e1db0e1b,0xb03c3c30f0e34a5d,0xeab34e15e320e304,0x31b50dfb50df1101,0x1e18b03e10e372f3,0xf1144228e02e0df0,0xe0c1e06e78b0e12a,0xf02e100e12e02e11,0x2b6e02b01100d22d,0xf12e3b0112df002b,0x3b006e7dc0e1d12d,0x2df002e13e06e10e,0x65a2df62e58e09b,0x500e51e04e76c6b,0xdfa9372e6b555e71,0xea7e94e2df9e9ce2,0xe91e6b00e52e005f,0xdf5e00e62e101018,0xb4df20e5222e06a4,0x772e07e78b8b027,0x9e0511010500e51e,0x20535df01e14b011,0x18b112c35df20e52,0x101e11e50118e01e,0xb0445df9e02e1b2f,0x1e0f0e1b45df12e3,0xb01101e13b3b9e01,0xe5221e14e55e11e3,0x21e18b112cb5df20,0xe6b15395df51e14b,0x511003e5c1f54e1e,0x1e11e6b223e193f1,0xdb0e1eb5df114422,0xe31e15e6b1150f31,0x71e14e31eab32e16,0x45e701e0df01e18b,0x1c2f10174e45e77e,0x40e10e710012e72e,0x1133b21df31e10e,0x49b9b16e77e46e79,0x3e7313f33112e34e,0x2f07fe10e40e12e3,0x3110e48e1d1f5e1c,0x4a3f04fe43c3fd2f,0x7177ab2df77101ee,0xb667566748f6e7a7,0x1f1e0c412b2b4e76,0x4e710e743f7010c5,0xc0c7702e734f0c0c,0x6e0bfd2df0b3c3f0,0xf0e743f75e0b8819,0xe0b12b82b30e1768,0xb1e733d1f302f313,0xb11714f11e0b1fbf,0x1e3b11e30e0b30ee,0x13df331010e0b1e1,0x2df033e70f33133a,0x74e352237b1e30df,0xbdd3fbd3312b2b1e,0x3304f33113e30e43,0xf3303e324f303377,0xf331013450df450d,0xb4b5309331333d3d,0x83df1e30183df034,0xe9b2e73e31e0c37,0x10e3a1f32e0c3113,0x331e7f2f33110e3,0x3303e30c0c3303f3,0xb0bc24df0b730c0c,0xe0b82e0b000e70f0,0x43f022f000e18b6,0xb95f1b002b02b0e,0xb1f85fbb01e0b11f,0x3f0f1fbbc2fbb45f,0xf1e1b2e024f0e00,0xb5f00e0b1e01107,0x21a7717e7aec20df,0x752257b75a4df771,0xdbd412b2bce76b22,0xe7b3f701770f44b,0xd2f71f71f7700e71,0x4b2be4566170f221,0x13311295df70f1e1,0xf70f3112f3e70f1,0x9b70f3e114f1e5f7,0xf11c1c1176e41e1,0x3d44df223e101f17,0x1db0e4fb5df5e42e,0xe33a5df31e1a21e,0xb5f3770f3312f34f,0x3a3f2e34e46e17e3,0xb02fe0bd1f33110e,0xa5f11e0b0e9b1de4,0x5fe0b14e9b11b0f,0x1e0b144f65f1de4b,0x1e11e3b10eb50df1,0x144221e16e6b0e0b,0x22831db0e1eb5df1,0xe31eab32e101fe6b,0xe03e4a1210e375f2,0xb22e07e7298f0e26,0xa09044026e71d3e8,0x215b5b02b01090a0,0x871015b5b07d1e5b,0x20201d221d2e26e0,0x6e40e702e6222e0,0xdf9904b9909eab04,0xf10e909b9b4e9a24,0x10e904d1e5b21d4d,0xe906b5df893100b,0xe920204e22e09a2f,0x4b0e19eab0306e4d,0x90e1a0e1924df0e1,0x1f5b5df2e10b1ae4,0xfe15e45e19e4262e,0x9abab88abab8820a,0x1880eab119880eab,0xb21262e2f2eab21e,0xb6e6fb611e0b6e2f,0x4e03e100fe0b4aea,0xe8b08e72001df2e2,0xb009000e25e74e21,0x8b5e723af2e24e0d,0xa026e73c2e22e01e,0xb2401aa02b2ea0db,0x7101aa06ca24aa05,0xc223c2e22e02ea08,0x1e6c1e1bdea20203,0xe6c1e0c1e207084f,0x11824df0e14b0e11,0x19e41ea2e1ce40ea,0x24baa206fe19ea5e,0x1aa22b3ea624dfaa,0x883ada24aa25b242,0xea1e86e2fb21aa23,0x1f0e81e1abab221d,0x4e06c00a009eab8d,0x90e08b4e724af2e2,0x906c9025e73e22e0,0x9905b24019902b2e,0x1019903e5dfdb924,0xbde920204e26e083,0x1e203094f02231e1,0xdc002b001e32325,0x6f0df0e0a01df0e,0x48b07e725af2e20e,0x1dc110e25e70e25e,0x84df91e1826dfa1e,0x5e14e26e02e1ee46,0x1df27e012fe15e4,0x5e72f6f2200f0e26,0x2e087008b13e21e0,0x9880a0900e122002,0xf5b824018802b011,0xf5c820b40e80206d,0xe00e0df0887af5d,0x2e021104e22e086f,0x81e13ecb1102e622,0x28b5e81e28c2f0e,0xb5b29e01004e00f0,0x1e21e08e70e8b225,0xe22e03e78b0e298f,0xd8f008b009002203,0x21e07e73e28e0900,0xe022e7c9f0e7113e,0x12b228b220e10e22,0x21e10e24e41e622e,0xe21e60e15e41e61e,0x8221eab228224e40,0x114e212b2b1e60e2,0x1e21e1001e602e0c,0xdc001220e4221e64,0x8b002b2b4e05e11e,0x4422008e74b1e1b0,0x6e78b102001df20,0x900776b6b0e12e1b,0xe0900ad0df008b00,0xe1b2e090e0d42df2,0xf4026af20e08e751,0x8b102101df20000,0x2e79f0df701c6f10,0xe1800771b1b0e011,0xe02e11e1b8e08003,0x1e010114e04e1228,0x2e01009001e6c001,0xb2e73e62e08b00aa,0xb0e63af1e6224e0d,0x8b000e12e68e78,0xe13e66e00e100a9f,0xe41e096f004b4b02,0x7a70e00e12e00e16,0xfb4e7a7756f308b7,0x34b4b1e7114e61fb,0x76e61000e11f0df0,0x8b07ce0df101013e,0x86f0e8b1e23e0a3e,0x22e002fe8bdb3e8b,0x3022f60df1e32e62,0xdf1e2030de0df022,0x1edb001e3232f60,0xe090e08b2e0100a0,0x44221e06e751e1b2,0x4b3e78b1024af20,0x1e4b2e1b2e04b0e,0x10a00edb001e2733,0x1e62e08b0a0a8b00,0x3df7330e0df04b4b,0x311e1b2e04b4b7cb,0xe02e3dbdb33fe0df,0xdb0e6c9f60f0df61,0xdf06031e1b1e31e,0x11e31e0c1e6030ee,0xe02e12b08b8b000e,0x45e03e104e49b9b4,0x6e01e18b0e45af3e,0xb6e05e11e5c002e1,0x8700b0b107b7b1e1,0xf402801df29e0,0x12e00e8b102f6f20,0xb002e16b6b0e0110,0xe46e010046f008,0xe15e41e0115e03e1,0x8b0091e0111e00,0xe506b5e0990029f,0x2901df22e01e1ae7,0x4f113e7122000f40,0xe1484df84f394df9,0xe44e123f108b16b0,0xee0df2e18107b7b1,0xe0df104b121de0df,0x1060e017b7b17119,0x115e40e1ce0df171,0xf00aa2e00e41e144,0xa00a00c8f3e0584d,0x6f1e0fb114e68b00,0xe1b3e010e04b1e0a,0xe2010af0df02215,0x2b9f2e2442b2b1e6,0x3b3b0e28b22a22a2,0xe2660f0df663f63f,0x1b1e24b1e24f0df1,0x221200f440e201b,0x8e0212a8f1e2720e,0x24002b008b0042e2,0x9e42e026e0cb110e,0xe14e60e14e7011,0x12e78b773e1d9f1,0x1e13e74b1211e9f1,0xeabae0df1e17f0df,0xdf002e11e1b8e07,0x12e08b001e1006e,0x11e70e27eab2e16e,0xe23b225b5b0e20e,0xb221e12278f220e1,0xdf1e12e73e24e78,0x9eab11be0df1e18f,0x911024df0e14b0e1,0xe14e26e02e1ce40e,0x904b99006fe1be95,0xe909b9b4e9f14df9,0x6df5b92407c4df10,0x9350f920b40e9030,0xfe921104e26e08,0x9008eab6e10221,0x29e05b00900ca1df,0xe07e70e20b225b5b,0xb220e16e65e73e21,0xe22e12e20e19222,0x1e21e10e24225b5b,0x4e60e20e15e41e6,0x2e28221eab2292e2,0x2e28114e212b2b11,0x61e241e21e1001e6,0x32df009001220e46,0x2b2b6e02b009002,0xb040612df0802df0,0x6e71224422008e7e,0x3e1900776b6b11e0,0xe1040072df8e0800,0xe0116e04e1228e02,0x5e73e68e08b0011,0x225e090e5115e61e,0x8b8b00e700ea20e5,0x2ea2df23e00e8b00,0x2e0991e70aa22a2f,0x1e01e70152210522,0xf1e6c022520204e2,0x1e6c25251e207007,0xe01e13e68e0e0f00,0x4e71e16e00e16e44,0x610016e74e61fbfb,0xe1317f2e33e76e,0x28e00e1900323df0,0x490e039f1e01e13e,0xdf2290e26e00e18e,0x1fbfb26e8b922d43,0x290e7b6f5e74e2,0x12e2311df3206e21,0xe8b4e94b99002521,0xe3db2e9fa3df5e90,0x22e01e31ce96c901,0x1df20237f01edb2e,0x3027f0223022531,0xf000e11e323251e2,0xb9b6e00e1900de3d,0xe15e45e03e104e49,0xe09004b002e16e00,0xe014e73e21e01e90,0x293e74e22e06c6c0,0xf54df00900203e,0x1b0134df8e08009,0x29e08700b0b1005c,0x259f2008d40249f,0x110e037f0022db1,0xe01e9006b6b0011e,0x295e73c2e24e06c0,0xe22e06c6c009902e,0x3e22e06c5e024e74,0x2e020e06c3e092e7,0x1e12b5e021104e2,0x1e16c4df100e4990,0x4f0e1001e19e4ee0,0x1df2e1e14df7b7b9,0x2f8e49109f4df1e1,0xf27f81811df2e144,0xe4f160e071102007,0x17f0e142f1311910,0xe41e144115e40e1,0xaf4df01e11e95e0,0x5001ee0fb110eb04,0x1df0221022430225,0x1e8b009ae010d1,0x7e07b113e20725df,0x20020e0f01df1e09,0xf122f11df021df6e,0x9e0fb114e61ae0b0,0x16121df5e60e04e6,0x92242af4df442e20,0x5dfabab0e240e21e,0xe20e0221252ee515,0x1b443e21150e2330,0x221e8b2292e2441b,0xe27b3b3b0e2855df,0x120e57af55229205,0x2221df1e2520e022,0x42e2442b2b443e21,0x65e2f55df3b3b0e2,0x23320e02212527e5,0xb0042e28e021150e,0xe0cb110e24009002,0x31fbfb4e7011be4a,0x39d5df33ab3155df,0x4e37e79910193013,0x5523243811df0101,0xe30eab30e14e75e3,0xe14e38e783311e91,0xe14e22e12e2beab3,0xe2975df223e19220,0x11df332292025e70,0xe2b01df1e1baf112,0x30e14e60e14e7005,0x11df1e7aaf1e7ad3,0x1b11df1e16e30e14,0x2b6e07eabc01df1e,0xe195e30eab00e12b,0xe12e36e0a75df003,0x5b0e22e12e27eab3,0xf223e195e33b225b,0x1df1e16e36e2b75d,0x9eab11d01df1e1c1,0xa3e96c4df8e93c00,0xaa1e99d5df1e900b,0x225cea20204e22e0,0x251e203042f02230,0x100ea096e8b1e323,0x8b240102b8b8b010,0x8b101782e8b25b8b,0x2e005fe8b331df1e,0xdf0e70aa0a0e622,0x70431df1e8b02227,0x1e8b272270df1e20,0xe1c14df0e14b0e1,0x426236f1de490e1a,0x3b0e474f3e45e19e,0x22da1df221220cfe,0x3b5e41e62e25b221,0x3b114e20e41e622e,0x31df0e202e61e23b,0x9221227bf2211e27,0x6e490e6dc1df63e2,0xcf2e22e42e23b33,0xe60e4223b11210e2,0xf66100e2f4f0e204,0x600550a66166fb2d,0xb60a2df774e66b1e,0xcb116e612b2b122d,0xe601e653f2e6266,0xb1aa1e1de2df31e1,0xe13e6111e6777b7,0x616e63e1541df226,0x13df22122664e12e,0x3dfa222e8b22122b,0x27b334e232902ab0,0x1df0e212b2b2db0e,0xe2e41df22440e245,0x1bf0e60e2cb11210,0xf21e10e2008b8b22,0xdf22e8b21122e43d,0x622e13e20e152a43,0xe205f16e21e1daf6,0x3df0d100e22e1211,0x900d166f29d3df17,0x793df5330aa00550,0xb93df3336f005e1f,0xf4422412b2b12266,0xb11cb0edb2fbf257,0xf2205ff5f662662c,0x7f300dbdb206f277,0xd110e20e14b22db8,0x20d2e14e28b11020,0xe1222e125e19e426,0x8011cbcb064dfcb1,0xe101e24df004b4b0,0x18110b0b1e11e3b0,0xcbcb41e12bf66cb1,0xfbbbb440ecb551df,0xbff5f2210ebb051d,0x13b3b4e1cbf21121,0x16e4520d2dc0e25e,0x121e19e42626bf6e,0xe60e1a610550222e,0xe42e2620d0e17e40,0xdf66226e19b9b666,0xe1055044111e6a41,0x9011cbcb494dfcb1,0xcb2e11e3b0e10aa9,0x1dfcbcb43e12eaf2,0xb61fbbbb440ecb65,0x2ebb1e1ebf6610eb,0x62e10d0d10d13b3b,0x741df220e16e490e,0x660bf6622110e262,0xe2448e19b9b666e4,0x22122284df020ea3,0xe26b23a4df221e8b,0x211e6220e627b774,0x5e200e211cb6e22b,0x5df221e8b26e41e6,0x43e61e22e3b0e275,0xa3e21e3b2e41e26e,0x22a27e4384df520e,0x20e3b0e2d55df221,0x1e28e41e6221e45e,0x21e3b10e252f2244,0xf660bf69223c23c2,0xb292e2dbdb19a41d,0x74f29bac5df9b222,0x6206f77f3d5df0e1,0x12cbf6e2eb21253f,0x1ebf112e6ebeb612,0xdf22b2c41df2e461,0x221e1fafc50dfc50,0xdf2114931df2252f,0xb08fe41d0e212151,0xf5e426287f3b2e40,0x3bf4f9e3b2e4731d,0x17e4ee3b0e452f44,0xba0e8b96e8b2e40e,0xb8b8b2423e9b10e8,0x6fe8b1e182e8b25,0x8b6615f3e69b9b61,0x221cf22be9b6116b,0x4b2c8f21e121148b,0xe11ea92814df24b2,0x2425b25b2423e9b1,0x2d51df80d1e182aa,0x1216f5e29b9b2126,0xbfa12a3e69b9b612,0xf222cf22be9b61ad,0x8b96e8b1e12114e0,0xe42b0e8b10e8ba0e,0xab80e8b2120e5b21,0x6e61b1b408fe8b1e,0x1b1b41b6e466b66b,0xf4961df248b225b2,0x2b2b6e5242400f00,0x63f3b3b0e212e244,0x1df0e522427e566e,0x25251ea20e5255d6,0x614df24b24b2b9f2,0x42b22b3d1e41ea92,0xab82aa2120e5b21e,0x454cf553cf583d1e,0x61df0e8d22f61df2,0x42ab2371df1e28dc,0x48dd61df0e8d4456,0xdf0e8d46565a42a2,0x71dfabab2e48de61,0x8d471df3e8dabab0,0xdf4424b44224240e,0x4fe49442a0e4514,0xe4262571df3b40e1,0xb412671df219e3b9,0x2282212282210fe3,0xe628eab001e62e21,0x20b0b114e21fbfb1,0x72e26cf22440e61e,0x32e2122822122922,0xfb332e26eab0020e,0x310e2581df2e21fb,0xcf22443221e3622e,0xe18fb1e180232e25,0xb2b1e1fb1004b100,0xe10e2c14702df112,0xb5e1442242236632,0xcf2e18cf12218fbf,0x31e1902111e2c119,0xc141e12e35100e18,0x11281df2230e10e2,0x10b432b81df23313,0x8333e10e3681df33,0x1bcf11332c2c1331,0x852151a02111e2c1,0x2df001e600550101,0xfbfb122336b4e619,0x7cf2e62238116e61,0x292272e6c3facf66,0xe286f2212282212,0x334e230021e38b8b,0x247f0e21fbfb3322,0xe310e209f0e20b0e,0x190232e237b4e323,0x30e0df0310183213,0xf3530336f2e34b53,0x231fbfb12263e3e2,0x21e310e3c7f33442,0x3dcf3388f33224e3,0x12282e62e22e3ccf,0xe2ea4df002122a22,0xfb211e61e238b8b4,0x8172e2d2f2e7b6e2,0xe4de19b3e82e11e,0xe12e7bacf7bdcf11,0xdf4e4bcfde419cf1,0x3e1212e210fe4481,0xe14e20e1801e182,0x6e211211262231e2,0x610061012e22e181,0x614c4df112b2b01e,0x1df14e60e1a01e18,0x14e2c15e61126238,0x62e212e62e18161e,0x225b5b22441b1b1e,0x26eab8221228220b,0xb2e244fb2213e61e,0x2442b2b1e62e2aea,0x21228220b225b5b2,0x62c65e240e2122a2,0x32e244fb22120b5e,0x26eab0e2a81df223,0x801e143e22e1212e,0xe101fe43e61e24e1,0x112119223c23c226,0x2e23c4df0e174f29,0xdb10beb5df122119,0xcf2127cf6288f3db,0x2e613612119c6e28,0xf13221ab2211e311,0x81df221a3f11481d,0xfcf31eab971df22a,0x1dabab0e2175f113,0xb0b02feab4112122,0xb222c21262ccf440,0x11e0b1e20b6cf0e0,0xf240b5cf1e0b12c6,0xeab4e417eab2a81d,0x3f]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[0xffff0000aaaa,w2,w0,w1,w3,w5,w4],[0xffff0000cccc,w2,w0,w1,w3,w5,w4],[0xffff0000f0f0,w2,w0,w1,w3,w5,w4],[0xffff0000ff00,w2,w0,w1,w3,w5,w4],[0x22002200220022,w2,w0,w1,w3,w5,w4],[0x30003000300030,w2,w0,w1,w3,w5,w4],[0x33003300000000,w2,w0,w1,w3,w5,w4],[0x88008800880088,w2,w0,w1,w3,w5,w4],[0xa000a000a000a0,w2,w0,w1,w3,w5,w4],[0xaa00aa00000000,w2,w0,w1,w3,w5,w4],[w25,w19,w2,w0,w1,w3,w5,w4],[w25,w22,w2,w0,w1,w3,w5,w4],[w25,w37,w2,w0,w1,w3,w5,w4],[w25,w15,w2,w0,w1,w3,w5,w4],[w25,w51,w2,w0,w1,w3,w5,w4],[w25,w27,w2,w0,w1,w3,w5,w4],[w25,w6,w2,w0,w1,w3,w5,w4],[w25,w42,w2,w0,w1,w3,w5,w4],[w25,w10,w2,w0,w1,w3,w5,w4],[w25,w2,w45,w0,w1,w3,w5,w4],[w25,w2,w143,w0,w1,w3,w5,w4],[w25,w2,w36,w0,w1,w3,w5,w4],[w25,w2,w0,w118,w1,w3,w5,w4],[w25,w2,w0,w126,w1,w3,w5,w4],[w25,w2,w0,w7,w1,w3,w5,w4],[w25,w2,w0,w1,0xf0faf0faf0faf0fa,w3,w5,w4],[w25,w2,w0,w1,w29,w3,w5,w4],[w25,w2,w0,w1,w3,w196,w5,w4],[w25,w2,w0,w1,w3,w5,w112,w4],[w25,w2,w0,w1,w3,w5,w8,w4],[w25,w2,w0,w1,w3,w5,w54,w4],[w25,w2,w0,w1,w11,w5,w4],[w25,w2,w0,w1,w5,w14,w4],[0xc000c000c000c0,w2,w0,w1,w3,w5,w4],[0xcc00cc00000000,w2,w0,w1,w3,w5,w4],[w17,w19,w2,w0,w1,w3,w5,w4],[w17,w22,w2,w1,w3,w5,w4],[w17,w37,w2,w0,w1,w3,w5,w4],[w17,w15,w2,w0,w1,w3,w5,w4],[w17,w15,w2,w1,w3,w5,w4],[w17,w51,w2,w0,w1,w3,w5,w4],[w17,w27,w2,w0,w1,w3,w5,w4],[w17,w101,w2,w0,w1,w3,w5,w4],[w17,w38,w2,w0,w1,w3,w5,w4],[w17,w6,w2,w1,w3,w5,w4],[w17,w42,w2,w0,w1,w3,w5,w4],[w17,w140,w2,w0,w1,w3,w5,w4],[w17,w10,w2,w0,w1,w3,w5,w4],[w17,w2,0xaaeeaaeeaaeeaaee,w0,w1,w3,w5,w4],[w17,w2,w0,w33,w1,w3,w5,w4],[w17,w2,w0,w139,w1,w3,w5,w4],[w17,w2,w0,w7,w1,w3,w5,w4],[w17,w2,w0,w1,w155,w3,w5,w4],[w17,w2,w0,w1,w55,w3,w5,w4],[w17,w2,w0,w1,w29,w3,w5,w4],[w17,w2,w0,w1,w3,w187,w5,w4],[w17,w2,w0,w1,w3,w5,w64,w4],[w17,w2,w0,w1,w3,w5,w16,w4],[w17,w2,w0,w1,w3,w5,w8,w4],[w17,w2,w0,w1,w3,w5,w54,w4],[w17,w2,w0,w1,w11,w5,w4],[w17,w2,w0,w1,w5,w14,w4],[w17,w2,w1,w29,w3,w5,w4],[w180,w2,w0,w1,w3,w5,w4],[0xf000f000000000,w2,w0,w1,w3,w5,w4],[w39,w15,w2,w0,w1,w3,w5,w4],[w39,w27,w2,w0,w1,w3,w5,w4],[w39,w18,w2,w0,w1,w3,w5,w4],[w39,w38,w2,w0,w1,w3,w5,w4],[w39,w6,w2,w0,w1,w3,w5,w4],[w39,w10,w2,w0,w1,w3,w5,w4],[w39,w2,w36,w0,w1,w3,w5,w4],[w39,w2,w0,w33,w1,w3,w5,w4],[w39,w2,w0,w1,w3,w5,w16,w4],[w39,w2,w0,w1,w3,w5,w8,w4],[w39,w2,w0,w1,w11,w5,w4],[w39,w2,w0,w1,w5,w14,w4],[0xfa00fa00fa00fa,w2,w0,w1,w3,w5,w4],[0xfc00fc00fc00fc,w2,w0,w1,w3,w5,w4],[0xff00aa00ff00aa,w2,w0,w1,w3,w5,w4],[w68,w2,w0,w1,w3,w5,w8,w4],[w68,w2,w0,w1,w3,w5,w4],[0xff00f000ff00f0,w2,w0,w1,w3,w5,w4],[w47,w19,w2,w0,w1,w3,w5,w4],[w47,w22,w2,w0,w1,w3,w5,w4],[w47,w15,w2,w0,w1,w3,w5,w4],[w47,w18,w2,w0,w1,w3,w5,w4],[w47,w6,w2,w0,w1,w3,w5,w4],[w47,w2,w0,w33,w1,w3,w5,w4],[w47,w2,w0,w7,w1,w3,w5],[w47,w2,w0,w1,w55,w3,w5,w4],[w47,w2,w0,w1,w29,w3,w5,w4],[w47,w2,w0,w1,w3,w5,w16,w4],[w47,w2,w0,w1,w3,w5,w8,w4],[w47,w2,w0,w1,w3,w5,w54,w4],[w19,w15,w2,w0,w1,w3,w5,w4],[w19,w27,w2,w0,w1,w3,w5,w4],[w19,w6,w2,w0,w1,w3,w5,w4],[w19,w10,w2,w0,w1,w3,w5,w4],[w19,w2,w36,w0,w1,w3,w5,w4],[w19,w2,w0,w7,w3,w5,w4],[w19,w2,w0,w1,w3,w11,w5,w4],[w19,w2,w0,w1,w3,w5,w8,w4],[w19,w2,w0,w1,w3,w5,w14,w4],[w19,w2,w0,w1,w3,w5,w4,w48],[w19,w2,w0,w1,w3,w5,w4,w31],[w19,w2,w0,w1,w3,w5,w4,w41],[w96,w2,w0,w7,w1,w3,w5,w4],[w96,w2,w0,w1,w3,w5,w4],[w22,w15,w2,w0,w1,w3,w5,w4],[w22,w51,w2,w0,w3,w5,w4],[w22,w27,w2,w0,w1,w3,w5,w4],[w22,w38,w2,w0,w1,w3,w5,w4],[w22,w10,w2,w0,w1,w3,w5,w4],[w22,w2,w0,w33,w1,w3,w5,w4],[w22,w2,w0,w7,w3,w5,w4],[w22,w2,w0,w1,w3,w46,w5,w4],[w22,w2,w0,w1,w3,w11,w5,w4],[w22,w2,w0,w1,w3,w5,w16,w4],[w22,w2,w0,w1,w3,w5,w8,w4],[w22,w2,w0,w1,w3,w5,w14,w4],[w22,w2,w0,w1,w3,w5,w4,w100],[w22,w2,w0,w1,w3,w5,w4,w48],[w22,w2,w0,w1,w3,w5,w4,w31],[w22,w2,w0,w1,w3,w5,w4,w41],[w22,w2,w1,w3,w11,w5,w4],[w108,w2,w0,w7,w1,w3,w5,w4],[w108,w2,w0,w1,w3,w5,w4],[0xf0c0f0c0f0c0f0c,w2,w0,w1,w3,w11,w5,w4],[w77,w2,w0,w3,w5,w4],[0xf0f0c0c0f0f0c0c,w2,w0,w1,w3,w5,w8,w4],[w37,w15,w2,w0,w1,w3,w5,w4],[w37,w18,w2,w0,w1,w3,w5,w4],[w37,w6,w2,w0,w1,w3,w5,w4],[w37,w42,w2,w0,w3,w5,w4],[w37,w2,w45,w0,w3,w5,w4],[w37,w2,w0,w33,w1,w3,w5,w4],[w37,w2,w0,w1,w3,w46,w5,w4],[w37,w2,w0,w1,w3,w11,w5,w4],[w37,w2,w0,w1,w3,w5,w16,w4],[w37,w2,w0,w1,w3,w5,w8,w4],[w37,w2,w0,w1,w3,w5,w14,w4],[w194,w2,w0,w3,w5,w4],[w98,w2,w0,w3,w5,w4],[w84,w2,w0,w3,w5,w4],[0x2020202020202020,w2,w0,w1,w3,w5,w4],[0x2222222200000000,w2,w0,w1,w3,w5,w4],[w15,w18,w0,w1,w3,w5,w4],[w15,w6,w2,w0,w1,w3,w5,w4],[w15,w6,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1443) (nx := stop_x_7) (decHints stop_P 6991 [0xfe0b8e1a0e196e8b,0xdf3e61e104fe4b00,0x2d9f20ffeab66d81,0xb8e1a0e190e14b11,0x15e21e1262300fe0,0x2be0b05fe1a3e65e,0xe190e14b1126e0df,0x1262300fe0b8e1a0,0xe81df3e65e15e21e,0x278f2be0b05fe166,0xb8e1a0e190e14b11,0x15e21e1262300fe0,0x3fe166f81df3e65e,0x2b2ea0bca0be0b0,0xe5ba65df2e5b21aa,0x4e26e085101aa010,0xc60df1e1bdea2020,0x251e2070191df022,0xb4b1e1272c60df25,0x11414df314df1e14,0x19e41ea2e1ce40ea,0x24baa206fe19ea7e,0x1aa22b3ea114dfaa,0x810e5bb65df2e5b2,0xe0b6e2fb23b1ea0e,0xe8bbbb222e3bdea1,0x9b9b4e9ac90de0b0,0xf3e5b20c4df10e90,0xdb11e5b0c5dfc65d,0x55df893100b10e90,0xfe920204e26e05,0x2203026f02231e1b,0x12b111e33ebc5b5b,0x6e02e1ee490e1a0e,0x12e40e5b205e14e2,0x880a0903b3b00cfe,0xf5b5b218802b0109,0x5dfd65df1e5b816d,0x26e0887db11e5b1c,0xb2e6222e020204e,0xb00be0b0e82ebb5e,0x2b2b4e05e40b002,0x712df1b1b0602df0,0x405b5b20e08e711b,0x4b41e04e742200b,0x1b69f778b8b0e70,0xb005b00a52df0090,0xe08e7105056e00e2,0x79f2000b405b5b20,0x1df700e0b007d402,0x55b7f5001e50e75a,0x1001008005e6f77,0x1002b2b4e00e2b0,0xb11011b272df1b1b,0x2e00e42244228e03,0xc003ba7f3e3b1e04,0xaa2e04009001ea,0xe05e73e62e0e82df,0xe742200b405b5b22,0x10066225519f0e58,0xe01005b002d2df00,0xb3b114e61009b9b6,0xe41e0406e44e03,0x77ee2df77a70441e,0x5e61fbfb4e7a775b,0x440043e78770b0b1,0x67e8f73e60e705e6,0xe0400a000b009006,0x5052e090e08a3df2,0xb405b5b22e06e730,0xe77d4029a1df2000,0xd91df0e500551e06,0xb001005c91df2255,0x9b9b4e03e2b000,0x5b5b20e08e72e401,0x43e03e72e40b40,0xb1b6e0be0b4400e4,0xb0b10011b534df1,0xb405b5b29e0870,0xe0227d402aa1df20,0xb1bf91df2e01e0b4,0x374df0011e08b8,0xe58e72e46e01005b,0x2e40b405b5b20e01,0xa1e044772e01e7,0xe73e61e05b5b0e09,0xb404b4b22e01e59,0x6605b5b21e704220,0x5b00594df0091e0,0xe58e7105055e0990,0x2200b405b5b22e01,0xe5b1e050a1df5e74,0xe59e73e62e090e01,0xb404b4b24e05b5b2,0x2b5e0660e7042200,0x1100e41e5b0e0100,0xf1e44e3b7e402fe5,0x74df191df694df26,0x45b40df4df450e4c,0xb0e49b9b42a1df1e,0x3b11018800e417b7,0xe047b7b4772023b,0xe8f3b41a1df74406,0x3e44e3b44224e3b,0x40505010e01e5b5e,0x2a1df1e201fe5050,0xdf4a1df002241e50,0xb6e055b00b7003a1,0x5b00fb4df002b2,0x13e60e35df001e2b,0x4b1e0e91df00fb1,0x65e1b35f1b4e040e,0x54e7660766a1df1e,0x2e0b875575712e57,0x1e55b1e504000fe5,0xe52520e50e20e722,0xfe525210e21e5b21,0xb5b2e25b22022401,0x61e2723d71e20b25,0x22c5df2e21ebeb1e,0x22a22a225b22db0e,0xae2455df112355df,0x25b2e2022427d4e6,0x727a1df27d0e20b2,0x1e2b0014e28e02,0xe43e05e22c2c1101,0x93e5b00b0b0040b,0x24b5e5beb4df1e5b,0xf55d91df551e0b2e,0xe25b4b2e5b2e0519,0xb0b7f035f0020201,0xd02250e7062200e0,0x5b220701a1df0223,0x2723d2e5bc61df5b,0xe5bd74df1e5b2442,0xe5b21211e5b21212,0x2c91df5b1e0b24b2,0x1d221d0e269f2426,0xb2f91df44b2e5b2,0x1df0e5b4e6e6f642,0xe7d460b0b0a1dfa9,0xf0b0b2e47d731df0,0x246cf1e7d40e0ba7,0x1804df0e14b0e124,0x4e26e02e1ce40e91,0x4b99008fe1be97e1,0x9902b3e9704df990,0x5df210f16df0b921,0x4e26e00b931992e6,0xb0222e3bde92020,0x900532df00900de,0x10812df02b8e02b0,0x44221e02b0e095e7,0x776b6b43e06e7322,0xce90b99002bea1df,0xe2b995bfae92b951,0xf5e45533030500bf,0xb1df0e2b030fa1d,0x1001009001e34e2b,0x3b01002b2b6e0800,0x8e03b11010372df0,0x2b2b5e00e4224422,0x60f003b28f4e3b00,0x75e61e05e73e68e0,0x7062200ea26e092e,0xb00682df60f0660e,0xa2df22aa22e04b04,0x2b00991e722a2f2f,0x70522045224002b0,0x1e1b20204e21e01e,0x1df2207018f0226b,0x2b002726b3eac24b,0x2e03b3b1102e48e0,0xb330e47e0308e42b,0x46e74e61fbfb4e73,0xe61e366305e64400,0x3df001000e3b8f31,0x9b9b6e010090042,0xdf1e03b3b114e210,0x29e0208e490e0ec1,0x822922053df2292e,0xb15e21fbfb552e2,0xe5fc1df51e28720b,0x1df3205e24400290,0x225520e2c32e28b,0x2bc7e94b4e90b990,0x2b00ac5e921b3df2,0x4bf2e22e07e947e9,0xb1df2020af02c9f2,0x2030c0f02231e1b8,0x1001e33ebc23bf2,0x48e0100900ee3df0,0xe490e70d1df6e72e,0xb004401e45e03e78,0xdf21e01e90e09004,0xcac0e044e72e2504,0xe01e293e74e22e0a,0x264df009000e22,0x634df00b8e08009,0xb405b5b22e08e71,0x229d302bc1df200,0x1b3e0330e00af0,0x1e9006b6b0bfb1df,0x294e73e24e0ac0e0,0xe22e0acac009902e,0xac5e00e22e020204,0x22e0ac8e73e22e0,0x2b5e00e20204e22e,0xe4bb4df4990e0100,0xe9002b8e03b1101,0x402e3b09e41e90e0,0x4404df7b7b26f440,0x940ef4df45c1df2e,0xe49b9b43c1df1e4,0xb1c1df2e3b2e425f,0xe077202018fc0f83,0x430e49401d1df460,0xb8f3b4425f4fa1df,0x3e44e3b44224e3b,0xdf5b5b010e01e95e,0x9e0fb3b3b045bff4,0x32e2b1e01e2b00e9,0xf0223022403c1df3,0x2b6e02b5b0304c1d,0x2b00900cb4df002b,0xb113e20525df001e,0xe05b1df1e099e07,0x226c1df8af6e2002,0xb114e649e00e20b3,0xe601ea2e099e0f,0x68c1df5e60063b3b,0xb33bfbfb4e76603,0x2c4e7990e393e31e,0xdf0304002e0b330e,0xe25e320e32e0b1c1,0x1e91e243ff4df332,0xe61e364e22e310e2,0x2a2e25b220223234,0x2f32f442e26e30b2,0x28b0e23c5df2e213,0x255df229224b2292,0xe565e24bf327b112,0xc1df24ecf552296,0xe2a4f221b1df2022,0x3229c1dfac1df276,0x45e21ebeb333e20b,0x3234e61e364e22e3,0x8e06e31ea221e322,0x1101001e2b0014e2,0x30be42e028e0bb,0xbb4df5e9504df1e9,0x330e0b32e20b0b99,0x20204e22e0aa0e9,0x25f0223aea1e9aa0,0x32ead61dfaa22030,0x5b5b604df1e5b21e,0x11e5b21210e5b0e4,0x3312132db2e5b212,0x1df2424b1df623bf,0xf1e29d22a4f0e2ea,0xf32d1df63232fb1d,0x2e34a2e5b3e60b1d,0x8f332e49df4f0e9d,0x245cf1e9d30b0b22,0xea44010e012e023,0x1df2e02c3b3b1e60,0xb3b046603e2b00eb,0x2d1df0cfe2b2c2c3,0x905e4b63b3b44e2b,0x5b5b02b010400ea0,0x10e5bf65df2e5b21,0x6fe4b851015b5b0,0xe706220a0e5b22e0,0x4d1df0228b02250,0x28b3e60f5b5b2207,0x1204df0e14b0e127,0x6267f1de490e1a0e,0xcfe3b5e45e19e42,0x1b1b1522b1b1b102,0x2e60e1b1e600550a,0x1b1226e1b21e1b77,0xe6b4f0e60e1bcb11,0xaa1e12b31e10e603,0x13e6111e6777b7b1,0x616e63e11b221b0e,0x22122110e3b1e12e,0x24b4b0e29221222b,0x34e2520aa25f2df2,0xe211b1b21b0e27b3,0xcb111e244225b5b0,0x5d5d2299f0e60e2,0x2821e12b21e10e20,0x622e14e20e522c2e,0x1df16e21e1dd1df6,0x100e22e3b211e29d,0x91b1b11b22b1b1b,0x73df1b1b4b4b1b1b,0xbe1f1b31e1b0aa03,0x4e1b21e1b31b67f1,0x1df21b441b1b5b5b,0x662cb111b111b21e,0xbad1df9d1df1b662,0x1e1b221b1bcd1df1,0xe12b1b1e11bbd1df,0xe1011b00e1b0801,0x1e18d1df661b7e10,0x21b10e3b5b5b0e1b,0x99f1b220e122e1df,0x1e14e1be7f2111b,0x9901e12bcb1e1055,0x21b21b5e100e10aa,0xe3b5b5bcbcb43e1,0xcb1e3bfd1df661e1,0x22a2212e62e2112e,0x627b774e2522b221,0xcb6e21b211e6220e,0x28e41e65e200e211,0x4e2661e12b21e14b,0xe29af222b25e46e6,0x62e22e10e1df1216,0x1e12b21e1a28e41e,0xe4225b29e46e66e2,0xb004df1e5b23e120,0x9b4e5b20b0b494e5,0xdfad1df3b1e0b2e2,0x6e22b242b4f62cd1,0x22e41e2b423b2e7f,0x3e5b63b3bfd1df42,0xb5b220e3b2e45b2b,0xe124242e5be61df5,0xe1b74df2e1104df2,0x62bd1df3e19b400f,0x9e11e20e19af3e12,0x2e1ae4ee140e5b44,0xbe2ba2b2b5925e4b,0x5b5b215b5b2b2b21,0xb3e2b04fe4b85121,0x2b63b3b51e62b0e5,0xb224243e2b5b5bde,0x92b2b5b5b2b2b5b5,0xb5b2b2b21be2b1ea,0x21b81b1215b5b215,0x21b21b0e26e1b21b,0x3b2c1e6a0e5b3e2b,0x43e2b5b5bde2b63b,0x295a2a5925e4b242,0xd2e5b215b5b22b51,0xe4b851215b5b22e7,0x90f0e5b24456404f,0xdfabab6e465651e6,0x3e90f5b5babab7e1,0xe21ebeb1e33e2424,0x1e32232de6b2e345,0x24b5b5b25e31ea22,0xea0e5bdf3df5b5b,0x5b215b5b22b5b1e4,0x831215b5b22e9d2e,0x242ae1df62be1df3,0xd22de1df4e28e1df,0xb244363232ce1df9,0xdf0e9d2e45e3a0e5,0xb5b2383f3349d931,0x1971df1e9d33e4d5,0x2b112b2b112b2b0e,0x1b21bce1ae2b112b,0x2e40e5b445e19e42,0xb82b1e3b80210fe1,0xe3bfb3b00e0c00e3,0x1df662b2e4fb3b14,0x2e3b12211e3b223f,0xb2b2b3b122180c0c,0xb1e3b9023e3bf7f3,0xe3baa005500e3b82,0x10c222b441fb3b14,0x2b10e3b5b5b2e2b1,0x2e3bab12b25f1df2,0xb8bf1e3b1661882b,0xb668523b66a023e3,0x60e0c001e6005503,0x612b2b120c0c652e,0xc76f2e61e0c116e,0x29228223b229222e,0x20e450df0020aa2e,0xe212b2b20c0e252e,0x7b112e23b225b5b0,0x2e450df0e7b0e61e,0x3b80c1e060df902,0xc0067f0aa005509,0x2b123e0ce2f0c30e,0xc26f1df23e0c12b,0x1e0c662662e0cab1,0xe62e22e0c2f1df22,0x23b22a223b2282,0x6220e6252e20e71f,0xe71f2e7b6e22b216,0xb0b0b3e82e3b2e82,0x6f7b2f1df4400fe3,0xfee4f7f0e412e7b7,0x2023b2e214fe48b,0xe3b221e2b2282210,0x24f1df1e21242e20,0x6e3b882e25e2b62,0x2b8621001e60063b,0x2620c41e612e3b3e,0x612215e2b3e63b3b,0x12ab1e62e26e3b88,0x228228b0e21c221e,0x4e2660eab228223b,0xf1df22b223b212e6,0x280e7b0e216e2440,0x1e12ab1e63e23b12,0xeab22a223b2282e2,0x220ee40df3e65e20,0x23eab2213e20e42b,0xe11e2b229e11e62e,0x4e1be42210e21120,0x5c2df00a00240e14,0x2df00aa2e0100900,0x7e76b661e1b0e0d8,0xe1b0502df002b2b0,0xb1b08e711b912df1,0xf77a70776b6b0eb1,0x2c4e7a772b77fe2d,0x78770b0b0e71663e,0x1013e7fb76e2c3e,0xffbfbb60dfb60df1,0x3df00900fbfbef1d,0x9a3df2e0100a000e,0xa93df1e1b0e090e0,0x2df002b2b07e731b,0x12dfa12df2e1b000,0xb1b008e7dc11b1be,0x6b6b0d0f1b1b7004,0xb4e05e10b0080077,0xb10011b734df1e1,0xdf002b2b6e08700b,0xe1b022df1b00ff1,0xf12dfb12df002b,0x8b8b3e0c04e7dc1,0x91e08b8b77302df7,0x99002b00794df00,0xe712cc84df1e2c3e,0xb0e2c122df2c6e08,0x6b6b3e710c12df02,0x9b474df2e9b0e177,0xe9b442e9b7e4df9b,0x174b7b2e70e9b113,0x2df7177b1e0c44b,0x417b02df7710f773,0xf7717d02df4479bf,0x8b2e4ef1df77e02d,0xdf11e40e2b18b0e1,0x12df11f7f3b1f02,0xe2b60e2b449cf11,0xb2b2b5b5b2b2b1e5,0x52b2b20a22b2b500,0xf3b3b2b4224615df,0xb0e042241b1b815d,0x4beb4bebeb202dfe,0xdfd60df7eeb1e2b,0xfeb17702b2b9bfd6,0xeb11fb11fbebf61d,0xc24c5df2eb44224e,0xba20aebeb2b300ed,0x15df11eb715dfebe,0xb03c3c120eebd0f9,0xeb0edc0e10104b04,0x2df2b1eeb902df1e,0x8e1dfebeb4ebd0,0x62b11fb11fb8cfdc,0xb5b2b2b422574df6,0x3e425c5df22b1e45,0x12b442b2b205b22b,0x1d69f41221a15df1,0xeb4ea1df4404b01d,0xe4a02df1e4dc2e40,0x2c0e42e11e2b42b1,0xe11e3b14e7fb112c,0x73e12b77b15df776,0x2df1010e7e15df7,0x2df1e13e74b77114,0xb2b1e1312df1e1e0,0xb27724e73e13b112,0x15df776e10e3b5b5,0x15df772e12b2b77c,0xf02df1e19e710e7f,0xb112b1e1412df1e1,0xf23e0c24e73e13e3,0x7d15df775e126c5d,0xe7025df773e12b7,0xf1e1012df1e17e71,0x13b112b2b1e1512d,0x7b7f1df7baf1df7e,0x106e49b171e14b0e,0xe171e10e7b4e188,0x17110822df0e1810,0xa0901e17e3b7e488,0x40114b04b01190a0,0x75df7b1e45b05b1b,0xe0871e1801123f00,0x8f7b1e1b010e012,0x2e087118019e0df0,0x10a22df440922df,0x88111e41e16e4711,0xdf57e07c2df000e1,0x6a2df600ac0e59a2,0xe74a2df7006c6b06,0xe51e02e7e92df0,0x776b6b5508e7105,0x2fea07fe90f2dfa9,0x500e501eaa32df0,0x6111e45e33e51101,0xc7e2df1e2c4e74e1,0xe35e2df3310b0e2,0x14e78330b0b0e3ad,0xe2c17e3a341a030a,0xfbfb632dffbfb101,0x855955153df55920,0xe2cc43df1e2c4e5,0x78b152b43df2510b,0x51004e58770b0b0e,0x775517e71e6b2e,0xe0800900364df009,0xb0e1b544df1b7,0x5c100f34df834df,0x42df2e08700b0b10,0xbc42df1b3e090e0e,0x42dfa42df002b0e1,0xf70e1b08e7cd100b,0x4df5e06b6b77832d,0xf5029b4df21e00a,0x8b8b028b4df2006,0x75b4df0e76b4df70,0x500e53e0aa0e508e,0xb1f3df1e9b33e710,0xe9b8e4df9b9b19b9,0x9b3110b16e9b0b44,0xe32df417c32df2e7,0x77832df717d7f447,0xf3a13ad32df7720f,0x4fa1df3f42dff32d,0x632df33142df2e34,0x42df11e40e2b15e4,0x11342df118bf3b12,0x555b5b1e1b4e5bcf,0xdf559204b559500b,0x8b452c55df255105,0xe5405df7b50e0b55,0x32df01010e51e1b6,0x111b11b51770e1be,0x40b555b5b1e2b5e5,0x55dd452265df251e,0x5505df605df50e0b,0x545a1e490e52ea9e,0x3ebf32df4eeb3b3b,0xe564e5a11515a2e,0xdf25190f0e5406df,0x4b559508b1528c5,0x95df155205df5592,0x518e6b805df7b51c,0xf2b5055b32df515e,0xffb577003e532fd7,0x64e6b544f151942d,0x3314d432506df233,0xe30e1db0e3ac5df,0x6b3905df0e3da5df,0xaa0e32eeb7e3a17e,0x2b112f3df222b6e3,0xc5df22b1e45b5b2e,0xe49205b22b3e42b,0xc05df2b0b0b12b2b,0x405055e6f2bb05df,0xa40b1df43441664,0xc2c0e42e11e2b7e4,0x6df23314e5fb112,0xe3dc5df3313b5326,0xe1933d05df333e10,0x13e516e7115df333,0x112b2b1e1542df1e,0x706df63314e73e15,0xe3ec5df3313b3b36,0x5df33e05df333e10,0x2df1e7932df1e721,0xf115e33b3b10e773,0xb1e1642df1e1142d,0x3314e73e13b112b2,0xc5df3313b435b5b2,0x33f05df333e10e3f,0x316e7315df333e19,0xdf111e33b3bf8f3b,0x2b1e1742df1e1242,0x23314e73e13e3b11,0x5df3313b432806df,0x3015df333e10e30d,0x16e7415df333e193,0xe1342df111e33b3b,0xb112b2b1e1842df1,0xe2b3f3df2e2b5e13,0xbb7f01fe2b1e40b8,0x551b51b41b541e52,0xe493e2bf42dfde2b,0x45a42b2b3bf8f3b2,0x1df2c3b3b4a3b3b5,0xf7b7bfe3df7b7baf,0xdf3e49b131e1a1ab,0x82e11e4ed4df4452,0x10e07110507b7b0e,0x1e8112e433e1abf1,0x9904b99017e3b7e4,0x5401990a3e90f3df,0xf175df930e49905b,0xe10e90db11e92d5d,0x652df009b9b930,0x5511010500e52e09,0x1e95752df5010e01,0x41e16e487e9852df,0xea2b3e50e188111e,0x51e40b555b5b0e54,0xe0b55dd452365df2,0xb6e5bf4dfcf4df50,0xa22e2b0e5b6e50e2,0x5a555b02b2b062df,0xe4b02fe9ba3b3b54,0xc2b1b1df762df2bd,0xc1f862df662df1ed,0x962df2b1edc562df,0x26e6b1edc0f1df2b,0x3314d432906df233,0xe30e1db0e3ac5df,0x6b38f4df0e3ea5df,0x1ea201faf2eb01fe,0x100a006e3aa0e3,0x6b661e1b8e01008,0x1b01002b2b4e048f,0xe0811011b472df1e,0x90072e1b0eb1b1b5,0x5228e0100800100,0x2b2b1e01e7b0322,0xa72df172df0010,0x7b11010572df03b4,0xdf007b007b0e01e,0x90030e0160df16,0xdf1e1b8e01008001,0x13e0783df031bc93,0x672df2e1b002b0e0,0x8110111b1b772df,0xb1b007c00f62df3e,0xb4e132e1b0e62df1,0xd62df2e12b3e1ce9,0xe11e1b2e08e3b2e1,0x19e9b0dfe10e3b04,0x10e3b2e01c62df2e,0x2fe100fe3b0e2b7e,0xe0100a0010087e00,0xe07b7b06b2205220,0x7b4407b002b0e01a,0x70e071f71f811010,0xb5b5b3e3b662e1b,0xb2b2b20120e2b00e,0xb3b5e1b0e42243b3,0xb01012e1b7b7b1b1,0xb7b13b3b03b3b2e2,0x5eeb3b222b1e3b11,0x22b2b500e0b5b5b2,0xb0e4224152b2b201,0xbebeb002b2b3b1b1,0x3b3e0b02e2b3b3b7,0x13b3b03b3b2e2b5e,0xe7b1e3beb071dfeb,0xd5df1e12240e1612,0x1821e187b08b0e14,0x1e1011e7bf62df2e,0xeb7b7b01872df32f,0x72df12e32f3e1ab1,0x11007e1df7b7b419,0xeeb122eb2e187b7b,0xdb0e15d5df1e1224,0xe62df2e1a21e1830,0xebeb01872dfeb1eb,0xe12eeb1e1011317b,0xfebeb411ec50df31,0x612b1222b3e10083,0xe43b112e40e140e1,0x2b2b2e12b2b21e14,0xb4407b01972dfa7f,0xb110e40eb028f2b2,0xb2e14ceab2e2b6e3,0xdf11e0bde4b02fe9,0xe9bde0b1b01dfc72,0xbd72dfaae72df04f,0xb1ae0dff72df11e0,0xbde0bac01dfa15e0,0xf382df282df04fe9,0xdf11e0b182df082d,0xdf15e0b1be0df482,0xf11de0b1d01df582,0xe102fe40ea110e3d,0xfe19ea5e14e46e02,0xa02b3eaec3dfa006,0xea0a06df5baa401a,0x5df375dfaa100b40,0x2ea0887db11ea6d,0xbdea2e7b661e1b2e,0xe6843f0e82ebb1e1,0x9ea9453df9a05e81,0xe9ad03df5eae03df,0x782df0603060512f,0xb001e363351e6030,0x4b3e730500e52e04,0x6b067a2df62e52e0,0xe52e01e4b3e76c,0x4b06b6b0e5330305,0xea6bb3df2e62e03e,0xe9aa08fe9a5b3df4,0xdf06031e1b3e9aa1,0x1e363351e6030a82]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w15,w42,w2,w0,w1,w3,w5,w4],[w15,w10,w2,w0,w1,w3,w5,w4],[w15,w2,w45,w0,w1,w3,w5,w4],[w15,w2,w36,w0,w1,w3,w5,w4],[w15,w2,w0,w174,w1,w3,w5,w4],[w15,w2,w0,w128,w1,w3,w5,w4],[w15,w2,w0,w7,w1,w3,w5,w4],[w15,w2,w0,w1,0xf2f2f2f2f2f2f2f2,w3,w5,w4],[w15,w2,w0,w1,w3,w202,w5,w4],[w15,w2,w0,w1,w3,w61,w5,w4],[w15,w2,w0,w1,w3,w5,w60,w4],[w15,w2,w0,w1,w3,w5,w54,w4],[w15,w2,w0,w1,w3,w5,w14,w4],[w15,w2,w0,w1,w3,w5,w4],[w15,w2,w0,w1,w3,w5,w4,0xffffffff22222222],[w15,w2,w0,w1,w3,w5,w4,w67],[w15,w2,w0,w1,w3,w5,w4,w31],[w15,w2,w0,w1,w3,w5,w4,w41],[w15,w2,w1,w3,w11,w5,w4],[w15,w2,w1,w3,w5,w8,w4],[w111,w2,w36,w0,w1,w3,w5,w4],[w111,w2,w0,w1,w3,w5,w4],[w142,w2,w45,w0,w1,w3,w5,w4],[w142,w2,w0,w1,w3,w5,w4],[0x3030303000000000,w2,w0,w1,w3,w5,w4],[w51,w18,w2,w0,w1,w3,w5,w4],[w51,w38,w2,w0,w1,w3,w5,w4],[w51,w6,w2,w0,w1,w3,w5,w4],[w51,w93,w2,w0,w1,w3,w5,w4],[w51,w10,w2,w0,w1,w3,w5,w4],[w51,w2,0xbabababababababa,w0,w1,w3,w5,w4],[w51,w2,w45,w0,w3,w5,w4],[w51,w2,w36,w0,w1,w3,w5,w4],[w51,w2,w0,w1,w3,w46,w5,w4],[w51,w2,w0,w1,w3,w5,w16,w4],[w51,w2,w0,w1,w3,w5,w4],[w137,w2,w36,w0,w1,w3,w5,w4],[w137,w2,w0,w1,w3,w5,w4],[w201,w2,w0,w1,w3,w5,w4],[w166,w2,w36,w0,w1,w5,w4],[w144,w2,w0,w1,w3,w5,w4],[0x3330333033303330,w2,w0,w1,w3,w5,w4],[w132,w2,w0,w1,w3,w5,w4],[0x3333303033333030,w2,w0,w1,w3,w5,w4],[w161,w2,w0,w1,w3,w5,w4],[w27,w18,w2,w0,w1,w3,w5,w4],[w27,w101,w2,w0,w1,w3,w5,w4],[w27,w6,w2,w0,w1,w3,w5,w4],[w27,w97,w2,w0,w1,w3,w5,w4],[w27,w42,w2,w0,w1,w3,w5,w4],[w27,w2,0xbbbbbbbbaaaaaaaa,w0,w1,w3,w5,w4],[w27,w2,w45,w0,w1,w3,w5,w4],[w27,w2,0xc0c0c0c0f0f0f0f0,w0,w1,w3,w5,w4],[w27,w2,w36,w0,w1,w3,w5],[w27,w2,w0,w7,w1,w3,w5],[w27,w2,w0,w1,0xf3f3f3f3f0f0f0f0,w3,w5,w4],[w27,w2,w0,w1,w55,w3,w5,w4],[w27,w2,w0,w1,w3,w183,w5,w4],[w27,w2,w0,w1,w3,w46,w5,w4],[w27,w2,w0,w1,w3,w61,w5,w4],[w27,w2,w0,w1,w3,w5,w136,w4],[w27,w2,w0,w1,w3,w5,w16,w4],[w27,w2,w0,w1,w3,w5,w54,w4],[w27,w2,w0,w1,w3,w5,w14,w4],[w27,w2,w0,w1,w3,w5,w4],[0x3333333322222222,w2,w0,w1,w3,w5,w4],[0x3333333330303030,w2,w0,w1,w3,w5,w4],[0x3333333333003300,w2,w0,w1,w3,w5,w4],[w159,w2,w0,w1,w3,w5,w4],[0x3f3f3f3f00000000,w2,w0,w1,w3,w5,w4],[w18,w10,w0,w1,w3,w5,w4],[w18,w2,w0,w7,w1,w3,w5,w4],[w18,w2,w0,w1,w29,w3,w5,w4],[w18,w2,w0,w1,w3,w11,w5,w4],[w18,w2,w0,w1,w3,w61,w5,w4],[w18,w2,w0,w1,w3,w5,w8,w4],[w18,w2,w0,w1,w3,w5,w54,w4],[w18,w2,w0,w1,w3,w5,w14,w4],[w18,w2,w0,w1,w3,w5,w4,w48],[w18,w2,w0,w1,w3,w5,w4,w67],[w18,w2,w0,w1,w3,w5,w4,w31],[w18,w2,w0,w1,w3,w5,w4,w41],[w65,w10,w2,w0,w1,w3,w5,w4],[w65,w2,w0,w1,w3,w5,w4],[w127,w42,w2,w0,w1,w3,w5,w4],[w127,w2,w0,w1,w3,w5,w4],[w101,w2,w36,w0,w1,w3,w5,w4],[w101,w2,w0,w1,w3,w11,w5,w4],[w101,w2,w0,w1,w3,w5,w8,w4],[w125,w10,w2,w0,w1,w3,w5,w4],[w125,w2,w0,w1,w3,w5,w4],[w58,w10,w2,w0,w1,w5,w4],[0x5544554455445544,w2,w0,w1,w3,w11,w5,w4],[w76,w10,w2,w0,w1,w3,w4],[0x5555444455554444,w2,w0,w1,w3,w5,w8,w4],[w38,w6,w0,w1,w3,w5,w4],[w38,w2,w45,w0,w1,w3,w5,w4],[w38,w2,w0,w1,w29,w3,w5,w4],[w38,w2,w0,w1,w3,w11,w5,w4],[w38,w2,w0,w1,w3,w61,w5,w4],[w38,w2,w0,w1,w3,w5,w8,w4],[w38,w2,w0,w1,w3,w5,w54,w4],[w38,w2,w0,w1,w3,w5,w14,w4],[w121,w0,w1,w3,w5,w4],[0x5f5f5f5f00000000,w2,w0,w1,w3,w5,w4],[w86,w6,w2,w0,w1,w3,w5,w4],[w86,w2,w0,w1,w3,w5,w4],[w78,w6,w2,w0,w1,w3,w4],[w85,w6,w2,w0,w1,w3,w5,w4],[w85,w2,w0,w1,w3,w5,w4],[0x8080808080808080,w2,w0,w1,w3,w5,w4],[0x8888888800000000,w2,w0,w1,w3,w5,w4],[w6,w42,w2,w0,w1,w3,w5,w4],[w6,w10,w2,w0,w1,w3,w5,w4],[w6,w10,w0,w1,w3,w5,w4],[w6,w2,w0,w7,w1,w3,w5,w4],[w6,w2,w0,w1,w82,w3,w5,w4],[w6,w2,w0,w1,w29,w3,w5,w4],[w6,w2,w0,w1,w3,w107,w5,w4],[w6,w2,w0,w1,w3,w11,w5,w4],[w6,w2,w0,w1,w3,w61,w5,w4],[w6,w2,w0,w1,w3,w5,w13,w4],[w6,w2,w0,w1,w3,w5,w8,w4],[w6,w2,w0,w1,w3,w5,w54,w4],[w6,w2,w0,w1,w3,w5,w14,w4],[w6,w2,w0,w1,w3,w5,w4],[w6,w2,w0,w1,w3,w5,w4,w114],[w6,w2,w0,w1,w3,w5,w4,w48],[w6,w2,w0,w1,w3,w5,w4,w67],[w6,w2,w0,w1,w3,w5,w4,w31],[w6,w2,w0,w1,w3,w5,w4,w41],[w6,w2,w0,w1,w3,w13,w4],[w6,w2,w1,w3,w11,w5,w4],[w6,w2,w1,w3,w5,w8,w4],[w6,w0,w33,w1,w3,w5,w4],[w6,w0,w1,w3,w5,w16,w4],[w97,w2,w0,w1,w3,w5,w4],[w124,w2,w0,w1,w3,w5,w4],[w93,w2,w0,w1,w3,w5,w4],[w199,w2,w0,w1,w3,w5,w4],[0xa0a0a0a000000000,w2,w0,w1,w3,w5,w4],[w42,w10,w2,w0,w1,w3,w5,w4],[w42,w2,w36,w0,w1,w3,w5,w4],[w42,w2,w0,w172,w1,w3,w5,w4],[w42,w2,w0,w7,w3,w5,w4],[w42,w2,w0,w1,w3,w11,w5,w4],[w42,w2,w0,w1,w3,w5,w8,w4],[w42,w2,w0,w1,w3,w5,w4],[0xa0a0a0a0aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xa0a0a0a0f0f0f0f0,w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1443) (nx := stop_x_7) (decHints stop_P 7297 [0x4e0100a009b00100,0xe3df1e1b01009b9b,0x982df00aa6e711b6,0xe06e76b661e1b0e0,0x76b6b0b82df1b1b0,0x9001000b00a007,0x34df1e1b4e0973df,0xe08700b0b10011b9,0xf1b3e0882df00aa2,0x2df600ac0e1baa2d,0xf1b1b7e76c6b068a,0xdf1e06b6b0e0c82d,0xce710500e54e00a4,0x50e01e71e6b1e500,0x6a4df1e0776b6b5,0x52e0ce710500e54e,0x71e6b0ac0e5ba2df,0x2b3e00e70e6b55,0x11010500e5aa0e01,0x502e500e6b01fe5,0xb3df550092df0505,0x72e6b2e575711e55,0x2e6bbe50ea0e7a,0xdfa82df02e6b2e0c,0x2d4df51107b7b783,0xe15a7f1df0005df,0x11092df0e9b792df,0x4df44191df4d4df4,0xdf81101880484f9d,0x5050782df7b7ba82,0xfca2df776060e077,0x77ebeb07fda2df18,0xc0c006b666b5665,0x92df76f592df0770,0x5010e01ea3e0acf6,0x6b01fe505050500e,0xe6b1e50792df006b,0x76b6bc92dfd92df2,0xe51ea3e1b1e5033f,0x2e5a6e53e0c2e640,0xe63e1b22acac2aa,0xe1b226e01e0c1e65,0x244001ef40df0040,0xe1b5e65e0cb11012,0xdf55076f92df1e65,0xe52ea3e565655bb3,0x2aa2e5a2be565610,0x76e6050292df6c6c,0x16e66e05771a2df,0xbb1101001ef40df0,0xe6000e62e01e25e0,0xb122db60762a2df3,0x544665b5b0e612b2,0xb2544041527d5df2,0x6c94df116445a205,0xf1e65050566ac626,0xac6a2f20a2e64b1d,0xc4e6066392df66c6,0x906763a2df66c0ea,0xc0100ef40df2ea09,0x5101aa03e6c104ea,0xa52e000fe4b1ea08,0xe706c6c0ea0acaca,0xc07048f1e6c1e1b0,0x12e5752e71e6c5ea,0x6b9e580e52ea1e6b,0xb1e506b6b892df5e,0xb475df1e1b8e01e6,0xdf00100100a3e711,0x73e0eb1b1b5e0d94,0x4e76006b1e1b000e,0x3b665b5b0e612b2b,0x77110177a3e71221,0x620b2df28e7e94df,0xdf7992df7592df4e,0x70e6082df7077a92,0xf9ff9f2e7553e60e,0x3e710e68d5df4e61,0xe7f94df77110177a,0xdf7692df0e701e27,0x77660e72e6077b92,0xea47ea2b1b1bbca5,0x9f0eac2e1b5ea0b5,0xe0c1e2a4b2ea2ac1,0xdf1eaacb4f0eac2,0xb0c1bca2df1b22e6,0x50b2df251e2aac21,0xdf2ea4cfaa22acac,0xa1ceadbaa20c2e60,0x2eb2b82df1ea4b5e,0xfa4b2ea23c223c4e,0x22360df230f2c82d,0xdf1ea6c53f1e6ceb,0xea3e2eb34febda2,0x360df2360dfae1df,0x1ea7cf2e6ca6c22,0xe710500e56e04b1e,0x52e01e500e90e093,0x6b55b2df0e58b2df,0x90a0a01e902e71e,0xb05b540102b02b01,0x529f0575df510455,0x90e090851015a01,0x80e78050500e52e,0x1e1b0e71e6b1e52e,0xb2df507080eaf06b,0xb1e0877887756b56,0xe010e04e14e46e04,0x902e11e00e15e46,0x114b04b01190a0a,0x675df51e45b05b54,0x90851e1801146f0,0x500e5010e01190e,0x1e6b1e51e0551101,0xdf0e14c2df6e4711,0x4b4e13b111e41c62,0xfe40ea112e3df0e1,0x1bea5e19e41ea101,0x255e0c53df0006fe,0x2df68e030a022302,0xcb1101660e406cc,0xf71e11e0d6f0661e,0x4b4b211821e1d53d,0x5220e1fb1643df71,0xe11e3b1e106607e1,0xe11ed6f8c2df001,0xa055e0764df0015,0x6044667e030a0a03,0xe0cb1101106ac2df,0xa0a1e08c2df0661,0x40e0110e00e14b0e,0xe01e14e46e02e16e,0x4df01e1001e10e42,0x4b4b0e080110086,0x7e101011e0ed3df0,0x2df6000e19b9b4e0,0xe1bc2df100e406dc,0xe05e14e0110e0101,0x2e16e41e00e3df0,0x3e15e45e0110e42e,0xe000fe11e9b4e100,0x9e107fe93e14e42,0xe101011e0445df3e,0x10e406ec2df69e05,0xb2240110e00e100e,0xf1b01214b27e40e1,0x52e402e3b2e4894d,0xe413b3b02e40e604,0xd6f14b4b2111e3b0,0xe14b2ae46611e3df,0x11660e16994df61,0xe69b63e13e6152e1,0xe14b5e19c2df1616,0x2fe40ea110e3df0,0x6e496e14e46e02e1,0x1013e02b3e00afe1,0x3b0e900117e05e10,0xdf101e11e3b0d2df,0xe14b4e1011001fc2,0x1e90e1a0e1cd3df0,0x1d2df3e02e101fe4,0xf2e16e495e16e400,0x108e4b0afe1fc2d,0xea4aa55b0452e9b,0xea10ea10ea775df,0xa501e9b0004fe4b8,0xeaf01df2ea5b1dfa,0xb66b65651e69e9b2,0xe9f16df90b1e5066,0xdf95d2df9909e0b1,0xe0b03052e03e95b2,0x2df34049902b0403,0x1e32e00b9349936d,0xea8e4b9ebb92e0b,0x5df0ea5eac10ea2b,0x4b80ea10ea10ea87,0xa7af2ea5b5ea06fe,0xd2df1b666b1e1b2e,0xdf650e61b1b0c1b8,0x4066b66bacac59d2,0xe9b44ad3df4404b4,0x46e03b0e4101fe46,0x4b08fe45eade3b4e,0x10ea2b0ea1e4ba6e,0xea5e6c4aa55b545,0xea00fe4b3ea80ea1,0x651ea6c6c2eaecf5,0xe5febcd2df1e6c56,0xe11e6c65651e6eb,0x6e9b115d3df0e14b,0xe14e46e02e101fe4,0xe44b0e40cfe17e47,0xdb7e41ea444d3df0,0x91df5e41ea03feab,0x1eab0e4ed2df0e4a,0xeab00fe4deaba6e4,0xa232a03c63df337,0xb1e75e3225300a33,0xb368e2df6331fbf,0xe137b5e3777e30b,0x2200e1a06b53df03,0x7b1001e11e3b3e10,0x76e11e3b10e7667b,0x3a03b64df332e101,0x5e3a35300a330a53,0x3313b6631fbfb1e7,0x1e35e7ad0e36e2df,0x34b0e30e2df4e3a,0x5e3a31b3002ea33a,0xfe33b6631fbfb3e7,0x77664df130e13800,0xe11e3b1e13e70e1a,0xe174e11e3b116e71,0x33ea111e2df4e100,0x2253a3a33ec3df0e,0x3b1fb313e33e64e3,0x7215df3e738ae363,0x4e31e3b1a030e10e,0xe192e11e3b113e7,0x112e2df0e14eeb19,0xb3b3aa133e12b3e7,0x2e11e3b115e74e33,0x70118114e30b0e19,0xe56e0de83e0b1e,0x4fe9fc2df4e91e6b,0xdf2e81e60602ecb0,0xb4e89b0e81188cc3,0xd4df2e85d4df3e82,0xe7bebeb0e2df0e8a,0xef1dffbfb1e2df12,0xdf7b17be8f7b3b1,0x2df18891e87b7bce,0xeb3b1632dffbfb2e,0xb1eb17feb1ebb8f,0xe10b0e3b0b14e80e,0x11ea14e70e550df2,0xb2e8be72e32ecb1e,0x22030b33882e34ec,0xdf03a7b61000e10,0x227ba74df7b31ed4,0xeeb0e17170012244,0xb187b7b16616e2c4,0x1ea3ecb3e780b7b7,0x34ecb1de73e340e3,0x66441b1b662e7b9e,0xdf23a660e0b5b5b,0xb2e6184df1b31ed4,0x3b3b4e63b3b660e0,0xe610e70b0b7bfb66,0xb03ae3b02201e0b0,0x667001220e43a662,0x881e69e3b3e63b3b,0xa3e616313e71e0b1,0xebb33100fe71e11e,0xb34b4b2663e32e61,0x32f32f117bfc3df7,0x668b0e6ad5df4e61,0x84df631ed40df23a,0x116e61166173356a,0x562df6fb663e2df6,0xb16188676e614f7b,0xb0317e63e1022060,0xe611661000e1a662,0x610b0e1813e67e13,0x612b2b0e1dc3df22,0x665b237eab5b5b0e,0x6abab660b0b6443a,0x60e3b0e15e6abab6,0xeab550df550dfab6,0xf0ea4b0ea1e0b18b,0xe0b10ea2b3eaec3d,0xb1e70e932ead3115,0xa2e716611e0b1fbf,0xb0e81e11e3b11ee,0xb10ea2b3118e4bbe,0xb1aa3c75df3115e0,0xb0b5ea04fe4b5e0,0xe0b12ea211dfaa31,0xaa04baa08e0b6e12,0x5e0b2e9b3eaac3df,0x5e0b1aa3d75df011,0x7711016600e0b6e0,0x2e12e0b19ea1e9b0,0xea4b0ea9e0b2e9b,0xb10ea2b3ea9c3df,0xb1aa3e75df3115e,0x611e0b12c2c2e75e,0x13e30b0b4ea2e716,0x119e2df2e12e0b0e,0xc3df0ea4b0eabe0b,0x115e0b10ea2b3ea8,0xb1ebeb2e7938ead3,0xe7ad16be2df611e0,0xf2e17e0badad8ea2,0x811881de0b11ae2d,0x100fe3b880e19118,0x39e11e3b0e12e77e,0xafe10e82e10e3b,0x973df4b4bb44df4b,0x3e0a0a033101de4b,0xdfd4f0cf2df7f2df,0xdfbf2df9f2df03f2,0x2df386f0013dff03,0x8f2df2e04b4b74f,0x3099f0d4f5e3d4f,0x24f306f2df7b01bf,0xb337b3d4faf2df30,0xdf0e7b38b338b7b7,0x15df7b7b17b7b783,0x9b7b117b7b97b7b5,0xdf6d4df7b4117b0e,0xbbd4df0e47b7b3e4,0xe7b87b7b110e7b17,0xbde0df4e7b782df0,0xf7ba0e7b6f2df7b7,0x303df33a97b0c03d,0xf003223522537b7b,0x3df0330260df260d,0xdf7e07b503df7b40,0x2b406e45df600764,0xf0665e0fb1101660,0x2250e0aa00a3e080,0xbc50e20307b02230,0xb225b5b22442b2b2,0x64df3b3b2e2bc220,0x25e5a28f2df28e59,0x23250e23320e0225,0x4004225b5b27e0,0xcb111e244009002b,0x2000e22e020225e0,0xeb2db30e20307b3e,0x4d0e2c06df0e21eb,0x23e3db0e290e2922,0x327e31ea2e23c223,0x6df27e03e33e2022,0x2b0012e2440e2d0,0x3e21e0bb11010090,0x7b3e2000e22e020,0xe212b2b2db0e203,0x5b2242e244225b5b,0xe2a64df112422922,0x2af2df3e21d1e260,0x3df28b25da220e3,0x27b28b2234e20222,0x6df6331ebeb2e723,0xb64df7e33b3b36e0,0x33ef2df301e37733,0xdf3303df4e3a4b32,0x2df3033703df3603,0xdfbd7e03e32325d7,0x10097e33b40bdf06,0x1e31e0c64df00100,0x32e04b1e0ff2df00,0x330e23e32005000e,0x3b225b5b0e212b2b,0x64df2212212297e3,0x3df1e7220e70e2d,0xf3403df3e34b1e70,0xdf2033903df3803d,0xe2333e20e30e2182,0x6df0e21f9ff9f330,0x2212297e33b0e201,0xcc2230e2e64df221,0x34b1e7103df1e722,0x33a03df3503df1e,0xb0e0100a004e32e2,0x4df01b0234df5e04,0x2e0880e095e710a3,0x3df500813df413df,0x713df513df0011,0x7313df0e70213df3,0xa0106b6b0070e03e,0x19902b2e900b990,0xf75df31049905b54,0xe90831019901993,0x30500e52e09882df,0x58ce90913df01e70,0x30802bf0308d1df0,0xe38833535613df30,0x5e4ae3df49e0a000,0xe19e40e010e02e1,0x990a9903e11e45e0,0xb95401990a02e19b,0x3110b40e90116df5,0x30e19901993085df,0xe52e09982df0e908,0x10e015511010500,0x31e1014e95d13df5,0xd62df0e1c13df6e4,0x111e01e13b111e41,0x2e09901100b94df0,0xe19b9bae04e12e5,0xe10e402f13df200,0x3df52aa51e201e10,0x220b225b5b1e453e,0xe2464df22122a221,0x1e42e2442e20e3b2,0xe21e3b2e4226e422,0xdb5e44e3df320ea1,0xdf21e1a22e13c0e2,0x4ae6b12e20e12564,0x1017e02b003e107e,0x116e00b11883e10,0x40e1b123df1b0e80,0x2e0101e1023df104,0xb0e14b4e1811e011,0xe104fe490e1a0e10,0x5e41ff1df0e12e02,0xe15e40e1223df3e1,0xe0b816df80b0b0cf,0xdf0e8923df88005f,0x884048802b0e8113,0xdf41e8b23dfa23df,0xf0e0723df0887623,0xbabab07b2e03f2d,0xbbbb0823df2e082e,0xe80e0b0e82ebb0e7,0xbc520e0b1e20b0b0,0xb225b5b22442b2b2,0x64df3b3b2e2bc220,0xe25b1e2eb2a50e21,0x5e5a2d23df221ea0,0x5250e25520e52252,0x4fe5caf5df85c82,0xdf0e8533df8800e1,0x10e8633df0e8213,0xe8833df733df81b4,0x333df0887623df41,0x10e1b2e04f2df0e0,0x433df2e0870e18b,0x8f1f0e83ecb1101b,0xbeb2db32aa31e22e,0x24d0e2216df0e21e,0x23e3db0e290e2db2,0x26e31ea2e23c22a3,0xdf4b53e32e233223,0xb3dfae4ba4b4b6b3,0xf30e4b973df2e4bd,0xf31e53c33df3e33d,0x13133d33df33343d,0xf538c2df3f33df33,0x3df3558b1df5443d,0x43df52e3311df354,0x5f143df359d1df0,0x535243df37c337c3,0x94df552e11e30c33,0xe50e11e500e1855a,0x4e1552211ce70e12,0x8fb2100106604e15,0xfbcf3dffb7a02a07,0xff33df001664466,0x2fbfb743dffb80f8,0x5e2c0e151512e80f,0x52aa51e21efb1221,0x5b22442b2b51d3df,0x2a22a228220b225b,0x3df520b2e2214df2,0x24b1e5843df3e544,0x522124e52c2c3b0e,0x60e21e0b0e25520e,0x4228222b228e3b06,0x2515e2043df01e24,0xa1e21e3b0e27e3b2,0x21ebeb22d3df320e,0x8b8b0e23c0e2db3e,0xc2724df28b8b22a2,0x943df3e2543df325,0x22124e6b11e8b1e2,0xe2116b26b2e26b6b,0x22b2217e21e10661,0xe2143df00118b8b2,0xe21e12e25e122115,0xe212b2b20d3df660,0x21d222eab225b5b0,0x2428b8b225b2240e,0x20e6b19e2243df0b,0xeeab220e3b2abab2,0xba732dfa102fe4b,0xe15e0ba411dfa11e,0x191188118818e0b6,0x2e77e100fe3b880e,0x3e10e82e11e3b0e1,0x7e02b0010fe11e3b,0x553df066f031e1b,0xdf2e1b990e014e03,0x10111b1b953df853,0x3df00753df3e0cb1,0x550653df1b1b00c3,0x10e3df0e14b0e130,0xe101fe41e90e1a0e,0x5e41002df0e12e02,0xdb30efe3b6e495e1,0x6c9008fedb3e5df9,0x54010e9363df2e90,0x31019904995463df,0xe52e02e98b0f53df,0x5d33df533063df00,0xe1b3e95263df51e0,0x30c335031b163df1,0x3df2e34b533a0313,0xe74e30c0c3530355,0xdf32e0ccbcbfbfb1,0xe3933f53df0e3b63,0x33763df30331e790,0x7553863df1e30c0c,0x310e8ec3df887188,0xb0e810e82b0e8988,0x883185df31340e85,0xcbcbfbfb1e70e931,0x38f0f1e8377b1e0c,0xcb3963dfcbcbfbfb,0x81ebb3ecb90e82e3,0x83cba63df38f2f0e,0xc2df112e8380df1e,0xe4bd5dfbe40e9115,0x95e14e46e05e1db2,0xb4e938f9008fe19e,0x540a53df10e909b9,0xb40e90316df5b9,0x1e9dd5df285df931,0x30500e56e0893db1,0xf6ebb1e1bce91e70,0x9b001005e835073d,0x1009b9b4e0100900,0xb8e3df7e3df2e1b0,0xe7aa3df6e7111b1,0x31bd93df1e1b0e09,0xb7004b1b1b0e06e7,0x776b6b0273df1b1,0xb6e0a001000b0090,0xb1b044dfb34df2e1,0xe08700b0b1005c11,0xf1b3e090e0ba3df2,0x93df00bc0e1b6a3d,0x4b4e7db3005a3dfe,0xb1e70304b1e1b2e0,0xb6b0e0473df1b1b4,0xa0100b0b283df006,0x3df31e1b2e04b4b0,0xa73df33063df33b7,0xe73df03763df3101,0xdf1b2e0313df0a0a,0xdf1b723df1b1bd73,0x3df0c3dfc73df773,0x7333df30e0df1b2c,0x73df673df2e04b4b,0xf3083df301b0af0f,0xc0f5f031e1b2e337,0x3df3003f30573df7,0xed33ed31e0c31b87,0x1107b7b48fa82df3,0x125df3d4df593df,0x11311553df9af1df,0x6f7d4df419b9b32b,0x4dfcd4dfc83df442,0x3df844163df94ffd,0xdf7b88863df0e188,0x7750507ba82df8b3,0x3df7c0ee0df9b3df,0xca3df33a0a07c057,0x983df27fda3dfc0f,0x67f993df5330e2df,0xc0c00336f0a3df35,0xf2f1dfa83df03300,0xe01e93e0dcfb83d,0x425df225df2e1b01,0x5df0363df64f1b1b,0xf00ab3df7e0fb032,0xea3df1b1b3e0e33d,0x1df031e1b30550e0,0x3df8e030493df095,0x106c45df62e1b0c5,0xdf0665e0fb110e0f,0x1b0e0a1b1b3e0f33,0x693df0d51df031e,0x40e51e92e1b2e503,0xf940df52655df255,0x2e0c7e52e0c463d,0xe1b229920bc20e92,0xc335352a3df0e35,0x5920294042b2b2e5,0xd452465df2555d0e,0xa0e52963df3b3b5d,0xa1b1b55673df65e5,0xf5a5a5a221e52e9a,0x35a0e30e0a05ad1d,0x40e1b226e0a335,0x5df2044001ea40df,0x665e0cb110410286,0xe1b221e022043df0,0x30893df0571df035,0x3df6b225df1e6b30,0x1edb34e9ec226b85,0x301c3df351e321e3,0xe3a304b3533fe0df,0x1e9333b3df330220,0xf03057f039920db2,0xa3df3353a3df3066,0x231ebeb1e6b9e352,0x3db0e3ed5df33442,0x3df3522ea21e38b3,0x23a3a1e33ea0e33c,0xa0377f5e390e3aa2,0x2044226e06e3aa30,0xdf001001102fd5df,0x1e0bb1101001ea40,0x2e01e2143df2e066,0xf93df0db1e1b1e03,0x44312b2b12266030,0x5df23a3df445b232,0x22a3df4400edb21e,0x73df44663df9205b,0xdfbc2662a63df110,0x5050564c3df65c91,0xbf2323243df873df,0xca9202b3df2a0223,0x683df87fdbbd1dfb,0xfdb552e35350e1f0,0xaa0e2f331a3dfcc,0xebc0100ea40df2e9,0x3edb3e5dfdb93104,0xe90e4b083101990,0x33973df0dbdb9e4b,0xedb301ebc52e04b5,0xdfdbdb031e1b1e31,0x2e71e35ebc030783,0x5df32e0c317325df,0xe780e32e9010e34e,0xdf3033a73df30331,0x5e30c0c4b7733283,0x83df3d83df3883df,0xc330e5b72df3033e,0xe0c31ebeb2e73e30,0xdf3e310e35e5df32,0x283df301e31e7c63,0x3983df6e3a4b7733,0xf3033093df3f83df,0xb4e03e30c335e72d,0xe5df32e1b01002b2,0x10010093e310e36,0xdf001e31e0d63df0,0x3e31b1b4b1e0383,0xb2e73e31e1b000e3,0x13b435b5b23312b2,0x393e310e37e5df33,0x33e7e63df3311013,0x34b7733483df301e,0x3a83df4e324b3df2,0xf3033293df3193df,0x2e73e33e0c33282d,0xdf33442231f9ff9f,0x1013393e310e38e5,0xdf370e32f63df331,0x733583df301e35c3,0xf3b83df1e31e24b7,0x5e30c335033393d,0xe9425df3e97a2df9,0xe9655df0e9953df0,0xe5df990dbdb93ec0,0x2e93c9b63df0e94,0xdf01c3df500e52e,0x43df533b73df037c,0xf1e950b3df51e053,0xdf031e1b4e93b3d,0xa3df3030c83df03d,0xb5aa51e30c335354,0x5922491b1b2b52b1,0xb3df255de53df54,0x1b22e0c263dfcaf2,0x2bcbcd91df0ebc0e,0xdf26c3df224b224b,0xf21b2f73df1b20f0,0xbccd1df0ebc5443d,0xca3df1b22caf5225,0xdf251e29921b0c1b,0x22b3df22bcbc54b3,0xa20c2caf252523cf,0x23653df3ea3df30e,0x323b3df213d50df2,0x73df1e38b8b30edb,0xc3dfdb3c4e2d0f22,0xdf4b20ea4b22edb7,0x543df232083df473,0xedb3d50df22d50df,0x3da3df3223db06f0,0x22b3df2e23e62df3,0x92232d50dfbe1df2,0x1e901e388f1edb39,0xe9aea02fe9453dfa,0x7b3dfaa331df9ea3,0x8b3df060306051ea,0xb4b2e363351e6030,0xe53753df3ab3df34,0xf50edb331c3df311,0xdf0e6362e34b563d,0xb3c3df0e64bf66c3,0x3a3e4b2edb7c3dfd,0xdf3e4b366356651e,0xc3df63f62df339b3,0x4bdb66332e5db664,0x4b4bdbdb35c3df33,0xa02e4beb3dffb3df,0xb02b010900ea090a,0x41b5b05b1b40102,0x3901356f3385df31,0xe1b3e00ea0083101,0x31f0df0fc3df7b1,0xb5e31b0a2e087338,0xc3df80541df031e1,0x31bdc3df3068f30c,0x2b0108e4b1e31e0c,0x31049905b5401990,0xb11e9ae5df485df9,0x4fe4b83101990d,0xd3df1e951d3df52e,0xf030dd1df0585e92,0x5350d3df303080da,0xea0900e10e38833,0x40110ea40df01190,0xffd3df1e45b05b1b,0x71e18011a9f0585d,0xb4010e01000ea008,0x6f01e3dfd6f440e1,0x643df711ed3df019,0x4711010a440a1e07,0xb1e13b111e41e16e,0x5b5401990a0118e4,0x5df685df930e4990,0x830e1990db11e9be,0xdf5010e01104fe4b,0x44e94e3df1e953e3,0xf3e13b111e41e16e,0xf91e1926dfa1e162,0x2e4416df44e1e13d,0x1db2e1ce5df2e10b,0xe15e45e14e46e00e,0x1b6e0801e10b00ef,0xb6e08110b0b3e11e,0xbbe3df1b000e19b9,0x1e19e3df10440e1,0x15e3df1e10114e01,0x1002a4df0111e01e,0xe04e11e3b3e09901,0x71e11e3bce3df3bd,0x490e01e11e01e13e,0xe15e43e18e47e78e,0xb1e1c13df2e19b7,0x1ae44b12e704fe3b,0xdf2e15e45e15e3df,0xa442b5e404fe11e2,0x20b4055d13df540e,0xdf54120a22e45b20,0x421b1b0e3b2e4253,0x9e401e44b04b001e,0x11e3b0e417703b3b,0xe4de5df6e43661eb,0x53df31e1a21e1db0,0x12b82df273df1e13,0x10114b04b03c3c0e,0x119b6b5e1950df2e,0xe1a0e14b5e102e4,0x2e9b2e02e104fe49,0xe1810fe19e4ae4b,0xe0ae101fe3b90e1a,0xe3b0ae11e1b01e13,0xe1a0e12e4b13fe10,0x6fe4b2e104fe490,0xefe19e4]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w104,w2,w0,w1,w3,w5,w4],[w57,w2,w0,w1,w3,w5,w4],[w110,w2,w0,w1,w3,w5,w4],[w140,w2,w0,w1,w3,w5,w4],[w62,w2,w0,w1,w3,w11,w5,w4],[w62,w2,w0,w1,w3,w5,w4],[0xaaa0aaa0aaa0aaa0,w2,w0,w1,w3,w5,w4],[0xaaaa0000aaaaaaaa,w2,w0,w1,w3,w5,w4],[0xaaaa0a0aaaaa0a0a,w2,w0,w1,w3,w5,w4],[w186,w2,w0,w1,w3,w5,w4],[w92,w2,w0,w1,w3,w5,w8,w4],[w92,w2,w0,w1,w3,w5,w4],[0xaaaaa0a0aaaaa0a0,w2,w0,w1,w3,w5,w4],[0xaaaaaa00aaaaaa00,w2,w0,w1,w3,w5,w4],[w10,w2,w45,w0,w1,w3,w5,w4],[w10,w2,w0,w81,w1,w3,w5,w4],[w10,w2,w0,w7,w1,w3,w5],[w10,w2,w0,w1,w169,w3,w5,w4],[w10,w2,w0,w1,w29,w3,w5,w4],[w10,w2,w0,w1,w3,w23,w5,w4],[w10,w2,w0,w1,w3,w11,w5,w4],[w10,w2,w0,w1,w3,w61,w5,w4],[w10,w2,w0,w1,w3,w5,w9,w4],[w10,w2,w0,w1,w3,w5,w8,w4],[w10,w2,w0,w1,w3,w5,w54,w4],[w10,w2,w0,w1,w3,w5,w14,w4],[w10,w2,w0,w1,w3,w5,w4],[w10,w2,w0,w1,w3,w9,w4],[w10,w2,w0,w1,w23,w5,w4],[w119,w2,w0,w1,w3,w5,w4],[0xaaaaaaaa22222222,w2,w0,w1,w3,w5,w4],[w34,w2,w0,w1,w3,w5,w4],[w34,w0,w1,w3,w5,w4],[w163,w2,w0,w1,w3,w5,w4],[w89,w2,w0,w1,w3,w5,w4],[w134,w2,w0,w1,w3,w5,w4],[w2,0xafafafaf00000000,w0,w1,w3,w5,w4],[w2,0xb0b0b0b0b0b0b0b0,w0,w1,w3,w5,w4],[w2,w173,w0,w1,w3,w5,w4],[w2,0xc0c0c0c000000000,w0,w1,w3,w5,w4],[w2,w45,w0,0xeaeaeaeaeaeaeaea,w1,w3,w5,w4],[w2,w45,w0,w33,w1,w3,w5,w4],[w2,w45,w0,w7,w3,w5,w4],[w2,w45,w0,w1,w3,w46,w5,w4],[w2,w45,w0,w1,w3,w11,w5,w4],[w2,w45,w0,w1,w3,w5,w16,w4],[w2,w45,w0,w1,w3,w5,w8,w4],[w2,w45,w0,w1,w3,w5,w4],[w2,w45,w0,w29,w3,w5,w4],[w2,0xc0c0c0c0cccccccc,w0,w1,w3,w5,w4],[w2,0xc0c0c0c0f0f0f0f0,w0,w1,w3,w5,w4],[w2,w113,w0,w1,w3,w5,w4],[w2,w145,w0,w1,w3,w5,w4],[w2,0xcc0ccc0ccc0ccc0c,w0,w1,w3,w5,w4],[w2,w143,w0,w1,w3,w5,w4],[w2,w198,w0,w1,w3,w5,w4],[w2,0xccc0ccc0ccc0ccc0,w0,w1,w3,w5,w4],[w2,0xcccc0000cccccccc,w0,w1,w3,w5,w4],[w2,w135,w0,w1,w3,w5,w4],[w2,w195,w0,w1,w3,w5,w4],[w2,w154,w0,w1,w3,w5,w4],[w2,0xccccc0c0ccccc0c0,w0,w1,w3,w5,w4],[w2,0xcccccc00cccccc00,w0,w1,w3,w5,w4],[w2,w36,w0,w185,w1,w3,w5,w4],[w2,w36,w0,w33,w1,w3,w5,w4],[w2,w36,w0,w1,w55,w3,w5,w4],[w2,w36,w0,w1,0xfcfcfcfcf0f0f0f0,w3,w5,w4],[w2,w36,w0,w1,w29,w3,w5,w4],[w2,w36,w0,w1,w3,w46,w5,w4],[w2,w36,w0,w1,w3,w40,w5,w4],[w2,w36,w0,w1,w3,w11,w5,w4],[w2,w36,w0,w1,w3,w61,w5,w4],[w2,w36,w0,w1,w3,w5,w16,w4],[w2,w36,w0,w1,w3,w5,w102,w4],[w2,w36,w0,w1,w3,w5,w8,w4],[w2,w36,w0,w1,w3,w5,w54,w4],[w2,w36,w0,w1,w3,w5,w14,w4],[w2,w36,w0,w1,w3,w5,w4],[w2,w36,w0,w1,w3,w5,w48],[w2,w36,w0,w1,w40,w5,w4],[w2,0xcccccccc0c0c0c0c,w0,w1,w3,w5,w4],[w2,0xcccccccc44444444,w0,w1,w3,w5,w4],[w2,0xcccccccc88888888,w0,w1,w3,w5,w4],[w2,0xccccccccc0c0c0c0,w0,w1,w3,w5,w4],[w2,0xcccccccccc00cc00,w0,w1,w3,w5,w4],[w2,0xcccccccccccc0000,w0,w1,w3,w5,w4],[w2,w0,w193,w1,w3,w5,w4],[w2,w0,0xccccccccfcfcfcfc,w1,w3,w5,w4],[w2,w0,w170,w1,w3,w5,w4],[w2,w0,w90,w1,w3,w5,w4],[w2,w0,0xccccffffcccccccc,w1,w3,w5,w4],[w2,w0,w118,w1,w3,w5,w4],[w2,w0,0xccfcccfcccfcccfc,w1,w3,w5,w4],[w2,w0,w158,w1,w3,w5,w4],[w2,w0,0xcfcfcfcf00000000,w1,w3,w5,w4],[w2,w0,0xcfcfcfcfcccccccc,w1,w3,w5,w4],[w2,w0,w174,w1,w3,w5,w4],[w2,w0,w200,w1,w3,w5,w4],[w2,w0,w128,w1,w3,w5,w4],[w2,w0,w190,w1,w3,w5,w4],[w2,w0,0xe0e0e0e0e0e0e0e0,w1,w3,w5,w4],[w2,w0,w172,w1,w3,w5,w4],[w2,w0,w175,w1,w3,w5,w4],[w2,w0,w81,w1,w3,w5,w4],[w2,w0,w33,w7,w1,w3,w5,w4],[w2,w0,w33,w1,w3,w61,w5,w4],[w2,w0,w33,w1,w3,w5,w54,w4],[w2,w0,w33,w1,w3,w5,w14,w4],[w2,w0,w33,w1,w3,w5,w4,w67],[w2,w0,w33,w1,w3,w5,w4,w31],[w2,w0,w33,w1,w3,w5,w4,w41],[w2,w0,w139,w1,w3,w5,w4],[w2,w0,w126,w1,w3,w5,w4],[w2,w0,0xf0a0f0a0f0a0f0a0,w1,w3,w5,w4],[w2,w0,0xf0c0f0c0f0c0f0c0,w1,w3,w11,w5,w4],[w2,w0,0xf0c0f0c0f0c0f0c0,w1,w3,w5,w4],[w2,w0,w94,w1,w3,w5,w4],[w2,w0,w167,w1,w3,w5,w4],[w2,w0,0xf0f05050f0f05050,w1,w3,w5,w4],[w2,w0,w49,w1,w3,w5,w4],[w2,w0,w49,w3,w5,w4],[w2,w0,w168,w1,w3,w5,w8,w4],[w2,w0,w168,w1,w3,w5,w4],[w2,w0,w95,w1,w3,w5,w4],[w2,w0,w7,w1,w120,w3,w5,w4],[w2,w0,w7,w1,w69,w3,w5,w4],[w2,w0,w7,w1,w3,w46,w5,w4],[w2,w0,w7,w1,w3,w11,w5,w4],[w2,w0,w7,w1,w3,w5,w16,w4],[w2,w0,w7,w1,w3,w5,w8,w4],[w2,w0,w7,w1,w3,w5,w4],[w2,w0,w7,w1,w3,w5,w48],[w2,w0,w7,w1,w3,w5,w31],[w2,w0,w7,w1,w3,w5,w41],[w2,w0,w184,w1,w3,w5,w4],[w2,w0,w192,w1,w3,w5,w4],[w2,w0,w75,w1,w3,w5,w4],[w2,w0,w75,w3,w5,w4],[w2,w0,w53,w1,w3,w5,w4],[w2,w0,w53,w3,w5,w4],[w2,w0,w30,w1,w3,w5,w4],[w2,w0,w30,w3,w5,w4],[w2,w0,w88,w1,w3,w5,w4],[w2,w0,w1,w44,w3,w5],[w2,w0,w1,w44,w3,w5,w4],[w2,w0,w1,w99,w3,w5,w4],[w2,w0,w1,w43,w3,w5],[w2,w0,w1,w43,w3,w5,w4],[w2,w0,w1,w55,w3,w11,w5,w4],[w2,w0,w1,w55,w3,w5,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1443) (nx := stop_x_7) (decHints stop_P 7123 [0xe9b01090a0a01e90,0xdf510455b05b5402,0x158015ad0df0785,0x1e9b0090e090851,0xf51e01e7050500e5,0xe71e6b555bf53f3d,0xf51e9b1f3df6e9b0,0x776b0c7756b52f3d,0x900ea090aa0281df,0x5b05b1b402e9b010,0x885df7f3df1041b,0x780460df460dfc8f,0xe9b0e00ea0087101,0xe91df1baf3df1b01,0xa6f0bf3df80f1b1b,0x43df0e76f3df080f,0xb1df09f3dfa1e077,0xb9e9b0e70a0a01be,0xe0c460df1b8f3df1,0xe1381df77460df1,0x1fe2b92b2b0a090,0x12b2b010e2b985df,0x2df0e0373df0820e,0xe021101e28e2b05f,0x12202b42004df22,0x2104df26e12e2c11,0xa0a01e901e13e2b,0x4eac0102b02b0109,0x8012d8f2a85df210,0x22e090e090821012,0xf22e020202e20e5b,0x76b6b220ac52504d,0x404df0226b1e1b0e,0xb3eac2604df22070,0xe252423ebc1e2726,0xf0e24b0e290e20b0,0x51e2525dd0e2565d,0xdf0e24e5b1e2eb2a,0x22524e51b1b2b04,0xaa025250e25520e,0x102b02b010902ebc,0x5dfe04df2104ebc0,0x43df2b9f2ee5dfb8,0xea0082101280db1f,0x202df0f04df0e00,0xf2014df0e20e5b20,0xdf202c04df024f0d,0xe70a2255222e0843,0xd04df02263f1e1b0,0x27263f25251e2070,0x9fe49440a4402b40,0xe3bbe43e03b21010,0xe18110afe3b42209,0x3feab8e190e1a0,0x102feab2e0ceab6e,0xb01190a0a09004fe,0x425b05b2400edc04,0xe0821e1802edc20e,0x1101edc3e210e012,0x4711012244222e02,0x1e3b0e22e12edc2e,0x1090a0a01e901e1,0x25b05b240102b02b,0x821012802e6c2104,0x1e6c2e22e090e090,0xb6b2255222e02020,0x14df1e6c1e1b0e76,0x21e6c25251e2070e,0xdf5e232122edb30e,0xa323e31e3c0e2ed5,0x7e31ea1e2524df22,0xb0aa03e33e202232,0x102b02b010902ed,0x24df210425b05b24,0x12802edb3e5dfdb4,0xc2e23e00ea008210,0xdf202224df02edb3,0xe1b5e31b222e0943,0x1e2030324df02231,0x1a0e12b111e31e0c,0xe43e02e109fe490e,0x5b400cfe15e45e1b,0xb0b03fe49440a440,0x46eab1d4e46e0aea,0x4df002e10afeab9e,0x4df3b7e00e18001a,0xe1074df1001e3b17,0x2e04e11e3b00ce71,0x1e81e01e1d24df1,0x1f06aa4df63e090e,0x69a4df600923df7,0xdf0e70533df150df,0x3e74b1e00b1e7e73,0x1b0434df1e0770e0,0x7800711010c34df0,0x4b3e808a4df000e1,0xf8d4df3e802b3e80,0xe4dfdd4df4e84e4d,0x2df0e0573df01e80,0x5e3df02e84b806f,0x107b1e1b00302df0,0x32df00d24df00e81,0x34df01b0f24df008,0xb18b5e80e0b1100,0xec20df2e10b010,0x35df1b001e11e85e,0x835dfbb002b0e1b9,0x6e0bbbb633df0ebb,0xb011e1b00887e011,0x2e0bb800b10881eb,0x2b2b0e0913df00aa,0xa00a00800223df00,0xf45df1b00523df00,0x6d45df6002b0e1b,0x6f3df1e0fb0e0f1,0x17e1b4e01104b1e,0xffb00b100880016f,0xb413df660e1b180d,0xf21b1b2e0b2e83e1,0x22733dfab1b2b55d,0xf1ecb6e1b7f2df1b,0xb0434df1b1b0644d,0x77bbbb1b944dfbe1,0xb2e811bd34df10b,0xf442b2b456653b3b,0x8500e0b5b5b2644d,0x5e23dfa20a2434df,0x65df2334df4f23df,0xdf1b22dd4433df26,0x8f2df1bf73df673,0xb04bc04dfb04df0e,0x1b23b3b24bd23df4,0x101e7f1e0b01b01b,0xdf17700b0bf24df0,0x63f1e0b1371dfe34,0x2e3b05b5b29e063f,0x5df2044008002b00,0x3e0114e022410296,0xb10088003b07e3b,0x513df668113bcb0b,0xfab82516df22ebb1,0x221e5c12e810a23d,0x5c07b09f2df773df,0xb0144df02112110e,0x4df9ebb0c34dfbbb,0xb1bd34dfbbbb1b34,0x1e8b2e80e5c882eb,0x4df41ebeb1366311,0xd4823df2616df284,0x5c24f5df2144df14,0xfa20a2c34df8300e,0x73df22b33df3a33d,0xc3c3c82df083df34,0x4b34b04b224df303,0x1cbf5c0e10102112,0x4df1bb5f034df010,0xc1e5c00ce1df1be3,0x29e080b16b1886b9,0xf5df200e402716df,0x20e18002b003e126,0xe1005e13e0114e02,0x6073df1100b0e184,0x4df412b2b1613df6,0x44df10e0b5b5b294,0x34df3eab28f5df23,0xdf220eab8205babd,0xdf91df0baf2df873,0xdf0b21eab04b01d1,0xb1abab0e34df0fb1,0xc20dfc20df0100e3,0xb180eab5c5c9eab,0x119880a0900e11e,0x6df0b81b4018802b,0xf5df5c88113e0b81,0x4b973df1e4b3e5ca,0xc00e0b2e087102fe,0xe0b0e82e15e0b0e5,0xa4df8801c802e5c8,0x35df0e8713df0e89,0x55df1e8023df0e88,0xb23df1c1e8916dfb,0xe0c73df08871e5c,0xc07b1e1b2e0bf2df,0xb0334df2e02e80ec,0xb0e7bbbb0244df01,0x1b885f0e82ebb1e1,0x5c4e8bbbb1b444df,0xe8aa4df8800b0b08,0xe8935df0e8813df0,0xe800b0b88123df0,0xf6d1e8916df516df,0xe0d73df0887833d,0xd07b1e1b2e0cf2df,0xb0744df2e02e80ef,0xb0e7bbbb0844df01,0x1b895f0e82ebb1e1,0x6d4e8bbbb1ba44df,0xb01190a0a0900e18,0x44df115e0b114b04,0xb111e0df0795dfc,0xdf2df0e0183df05e,0x70f02e0b010e010,0xf00e0b1e0771e101,0xe0b2e15e0b10d44d,0xb01190a0a0900e1e,0x5df5115e0b112b02,0x905e0b112e0df089,0x1010500e52e090e0,0x111e6b1e51e0551e,0x900e18e0b6e12e0b,0x112b02b011900ea0,0x54dff44df115e0b,0xf1d9f0bf5df995df,0x83df05e0bdb1133d,0xdf010ef2df00ea02,0x15e0b10402df0354,0xb11e9f0554df73f1,0xb10a00e0b2e05e0,0xbe0b11e44df2e15e,0x4df1ef2dfaa283df,0x4df11e0b1df1df25,0x3df14e0df654df45,0xba932dfa11e0b23,0xf2e15e0baaafa11e,0x900e1be0b11154d,0x5e0b2e9b01190a0a,0x6e0dfbba95dfbb11,0xe0383df05e0b1bb,0x1e1b01e9b00ff2df,0x1e0771e1010740df,0x5e0b10754df00e0b,0x900e100fe0b9b2e1,0x112b02b01190a0a0,0xb816df0ba54df240,0xb95df954df2112e0,0x1033df278f2cf5df,0xf0e0483df05e0bdb,0xe22e0bfd22e0003d,0x2b54df22e021e101,0xf2e15e0b12200b0b,0xbc54df1e0b11854d,0x1190a0a0900e18e0,0xf2115e0b112b02b0,0x28e5caf5df5ce54d,0x103df0e0583df00b,0x21e13e5ccc2e22e0,0x15e0b12201b222e0,0xe5c8e0b11d54df2e,0x3b880e1900efe4b2,0x2fe10e3b0be100fe,0xe90e1a0e10cfe4b1,0xfe16e496e101fe41,0x988313930cfe4b0e,0xe85b0e810e82b0e8,0x931883d95df31340,0x3964dfcbcbfbfb0e,0xebb3ecb90e82e3cb,0xcba64df3804f0e81,0x2df04b0e138b5e83,0xe93e14e46e0106c,0xe10b2e4a16df42e1,0x7e010e009fe1be9c,0xe45e75e40e05c2df,0x20e07c2dfbe03e1c,0x55e03e76b6b22552,0xc2df1e13e710500e,0xe1d24df18e42e714,0x4a06fe3b0b1e19b3,0x402fe12e2df2e1ae,0x551204b26e4ae54e,0x450e3b442251f2df,0x7703b3b2e40e500e,0x1e42bbe51e3b0e41,0xe3b2e42b0e592029,0xe33b3b47eeb2e450,0xf5e4ce6b1e3b0e41,0x14b21e18b0e4df5d,0xe150e152f2df51e,0x104e4119b53e13e5,0x4ce6b2e1f64df151,0x31e1cd31190e194e,0x14e32e44e12e32e1,0x46e0105c2df04b0e,0x3e102fe40e93e14e,0x5ae008fe1ae92e9b,0xfa1e95511010500e,0x74df04feabe90f2d,0x4b4e16112e41ea2,0x7e10e56e0103c2df,0xae901fe18e3b6e9b,0x7112c2df14b0afe1,0xfe4910ea4e18e42e,0x100cfe18e4a4e104,0x82df2e905c2df0a0,0x1e7030500e52e09d,0x31049905b5407e9b,0x31019901993e95df,0xdf6e9b9e91e9b008,0x535574df31e9b474,0xffe4b1e33f1df33,0x49905b5402e9b010,0x19901993f95df310,0x74df501e9b008310,0xe9b4e9974df1e958,0xf1df33535774df39,0x1c2df04b9901e34,0x11010500e52e02e9,0x4e2b09b8e2b1e155,0xe199010e2b0a5df,0x32e2b95010e01183,0x14e2bb74dfbe2b5e,0x2df2e900b0a0401e,0xe7030500e52e09e8,0x4b954019902b2e91,0x31a5df31040e904b,0x952e083101990199,0xf060306055e32e5d,0xd6d74df63030c74d,0xb0100ffe4b1e33e5,0x5df3104ebc019902,0xe08310199019932a,0x93084df3550e5b52,0xf74df06031e1b3e,0xf04b4401e35ebc03,0xb1e709e42e900c2d,0x45e3ee3b01fe47e9,0xeb2df04b0e106fe,0xab5e11e9aeab6e01,0x11fe14e9ee10b7e,0xdf0e90db2df04b99,0x10500e52e00e9284,0x401990a01e155110,0x9b9b930e49905b5,0xe011830e199010e9,0xecd2e95384df5010,0x6111e41e16e41e32,0x902b1e90efe8b1e1,0x18e8b49905b54019,0xb5e90584df008310,0xdf060306051e31e8,0x1e363351e6030484,0x19902b0100ffe4b,0xdfdb931049905b54,0x831019902edb3e5,0x2edb2e95984df52e,0x884df060306051e3,0xe11e363351e6030,0x4e46e010cb2df04b,0x48e101fe46e9b3e1,0x2df04b4400afe17e,0x2e91e709e42e90bb,0xeabde48310106fe4,0xf3e72e90e09000af,0xf5027a4df22e0738,0xe07e76b6b2255d2d,0xfbe0511010500e51,0x502ab4df23e09b2d,0x1e05e76b6b22060f,0x2bce0511010500e5,0x4b009001d2df002b,0x5df2004d2df00900,0xe07b012202b402d3,0x80e6b011e50e0112,0x1e11e9ce00b1008,0xb02b0ecb745dfcb0,0xecb07ebb3e03eb,0x55df6001de03ebb,0xa2e0aa016602b406,0xf012c2c050e01100,0x441b1bae51efb0db,0xb559500b555b5b55,0x54225ad2df559204,0xe010153b3b1e506,0xbce51e0b6b6b5177,0x5ab2252e0b2e92ec,0xe84dfbecb5e50b0b,0xb15d84df11e0b3cb,0x5b55442b2bce51e0,0x5e5aa542243e0b5b,0xe0105fd1df553b3b,0xb2de01e0b15a0e30,0x9002b002e3b05b5,0xcb1e03b3b0122440,0x2fce6b1e3b03b09e,0xe5b16df0e5132f3,0x8b152ef5df25190f,0xd2df559204b55950,0xb84df515114e565d,0x77003e5662df5055,0xebbae6b50b151885,0x6d2dfab32c16df22,0xf3ebbae31e11e910,0xebebce6b6e35d84d,0x104d432d16df2331,0x3ebfae31e192029,0x16df2de06e3aa301,0x9002b003e10e402e,0x1007ebb1e01100e1,0xb26b2df2073df4e,0x2b0e15050550a1df,0xab5b5b2e84df412b,0xab9205babd84df7e,0x1161eab0a0e3660e,0x4b990eeab100e3b,0x500e52e02e9038f,0x9902b0111e0b1101,0x3e0bf16df0b95401,0xe1be9aa32e50f311,0xe08e0b6e10101930,0xe0116e0b10500e5a,0x1ceace2df0b9e910,0x4df990ee0b2e1010,0xe52e03e98b2df97a,0x45df2e91e7030500,0xb0b990d2df0e97,0x893c4f0e9c16df99,0xf4ebb02ecb2e8be9,0xf04b9905e835f84d,0x500e52e02e904b2d,0x990a0111e0b11010,0x3e0b026df0b95401,0x6e0b19938a5df311,0xe32e0b010e0110b9,0x990ee0b6e492e0b3,0x9f82df2e9038f0a,0x116e0b10500e52e,0x26df0b954019902b,0x9939a5df3113e0b1,0x12e0b0e1be95e0b1,0x5e0b09fe4b8e0b6e,0x3115e0b19902b011,0x2e05e0b1993aa5df,0x11e93094df302e0b,0x9908e0b6e12e0b0e,0x52e02e903b2df04b,0x111e0b11010500e,0xba5df3115e0b2e9b,0xe91e9b005e0b1993,0xee0b2e12e0b0e17,0xe02e902b2df04b99,0x11e0b11010500e52,0xdf0b954019902b01,0x3ca5df3112e0bf16,0x2e0b952e05e0b199,0xdf66e12e0b0e13e3,0xdf04b9907e0b6194,0x500e52e02e901b2,0x9902b0111e0b1101,0xb38e50f3115e0b1,0xb1e12e50f31e52e0,0x7a3df08e0b6e12e0,0xe092eaec3df0ea00,0x1e0b11016600e0b2,0xb112baa01331dea,0xb0ea821dfaa3115e,0xe0b11294df2e18e0,0x14b1ea7bc3df2e7b,0xe0b16611e0b1fbfb,0xe13e30b0b5ea114,0x3115e0b1190ea133,0xe18e0b0ea921dfaa,0xb8b8b4ea8b08e0b6,0xad42df3ea08fe8bd,0x2baa011e708b8b6e,0xea88e8b5b0ea4010,0x1e8b060070dfa710,0x70df1e6070394df,0xab03df2ea1e8b677,0x1ebeb14b2ea6d3df,0xf11e24df16644664,0xadc1df5ea2e1a43d,0x90ea12eae0fe0f2e,0xf0ea1e45b0ea4411,0xe16e4aa1e18a0ee0,0x3df2ea1e16111e41,0x4b14b2ea8d3dfa7d,0xeabee1beaaeab1e1,0xea008a3df0ee10ef,0x500e52e0902e60f0,0x17ea5b7ea1e7050,0x5103e60f40102baa,0x5101580eac21dfaa,0x4df060170df0605a,0x7170df5e60f07069,0xb4b2eabd3df2ea67,0xb2e12c111b1666e1,0xdf0ea1de2b6ea7e2,0x4fe2b1e180ead21,0xdf0ea009a3df01e1,0x602b662e092ea0e3,0x1aea5e9b1e70d6f6,0x10ea5b0ea402e9b0,0x10ea80eae21df0ea,0xdf6772b1e69e9ba7,0x81e1882e0677280,0xe1a2e196e10e3b2e,0x86e10e3b01a32df1,0xdf2e012fe1be3b1e,0xe3b2e04b1e10dd3,0x9bae16ea115ea6e1,0x112e017fe16e3b0e,0x2df2e105c2df04b,0x4a1e190a4e15e415,0xe4b15fe100fe3b8e,0x1dfaa5010e0110ff,0x9aa013ea39f2eaec,0xaa00e405baa04411,0xe4a01e180eaf21df,0xdf51e16111e41e16,0x51595d03df0e55b3,0x1e6b2e57570b538f,0xa5a515a1e831f1e8,0x2b3e8a71e6b2e5a5,0x71548855b5451885,0x2ecb0ea1885fa5df,0xa5e86b5c94df5ebb,0xa04fe4b3ea1e4b3e,0x8aab6f2eafc1df5e,0xaa540ea2b0ea12ea,0xea031df0ea15455b,0x666b5665a710ea80,0x76b67751e687786b,0xe190a0e10cfe4b67,0x17fe100fe3b8e4a1,0xea09b0ea00aa3df0,0x711016644662e091,0xd1df0ea010e01e17,0x19aa017715ea1aa0,0xdf0ea1e45b0ea401,0x16e4a71e180ea131,0xb3df01e16111e41e,0x10a09009fe4b0e07,0xa70a0a0a0a2e0a0,0xf5b884018802b2e8,0xdf8100b40e80226d,0xb02ecb0ea10e80b5,0xa4df8b8b3f0e80eb,0xdf088b4e8bbbbcb4,0x91ea00ba0b4eaba3,0x73f66073f662e0a,0xa87eae42df3ea1e7,0xb0ea40102baa012e,0xea231df0ea10ea5,0xdf06071fa710ea8,0x22f708a4df806015,0xf7b67781e71f1e60,0x67b7b48f9e7b8b3d,0xb777b652df7b0a7b,0x2df7b0a7b2110ebe,0x9b7b7b11717b7bb5,0x7b17b4d1df7b419b,0x78110180e7b431df,0xdf006b226b52257,0xb4df0770a60dfa6,0xe203fe07b1b4df7b,0xe244002b00a0042,0x7b3e2000e202110,0x8b8b0016e204fe07,0xe2021101002b0,0x67e20e620707b3e2,0x25b0e240e22b215e,0xf4225b28b8b2244e,0xdf28b260f2114a4d,0x8b0e60f4e2022fa4,0x4bdbd03fe02727b2,0x177ba4df3e710eb4,0x2005000e70a00100,0xb1e27205fe72006b,0x4df3e71e23b225b5,0xb4dfa22122177ca,0x20773b4df72b4df7,0x553e20e70e2382df,0x4df3e76e27201fe7,0x1b4dfa22122177da,0x20e72e20774b4df7,0x432df04b112e0772,0x15e40e1cb4df0e10,0x194e10b1902b2b4e,0xfe3b4e4bb4df401,0xb112e0ce1ce4ce10,0x5e41602df3e10b04,0xe1fb4df1e190a4e1,0xfe3b4e4eb4df400,0xcfe4b9e1de3bce10,0xfe3bbe491a0e10,0xb4aace5ae1ce4ce1,0x420b4426e5a452b2,0x5b4e3b2e42b0e594,0xe413b3b53b3b444e,0x2df14b112e51e3b0,0xb10b4e15e43e133,0xfe3bae4a111e2b1,0xea4df308fe3bce10,0x32df14b1133192df,0x1aceab1702df3e11,0xf3e40e14c4df1e19,0xeab00fe3b0e43c4d,0x32df04b112e019f,0x4e15e41802df2e10,0x46c4df4e493e190a,0x6e400fe100fe3b0e,0xbbe490a0ffe8bde1,0xefe4b15fe100fe3,0xf1cc4df2e191a0e1,0xe4ac4df3e411b32d,0xe3bde4de100fe3b0,0xfbc4df102fe4b01f,0xc1dfdc4df41952d,0x50dfec4df950df44,0x13e2df11b84df0e9,0xdf44fc4df41e15e4,0x9fe6b1e11e3b950,0xe12b31190e1db4e4,0xe40e11ea21c41df5,0x2df14b111e6b5e32,0xe15e41902df3e1f2,0xfe3b8e4a1e191a4,0xfa4df683df17fe10,0x14b0e1203df392df,0xab1a02df3e1e22df,0xe10d4df1e191ace,0x111feab02fe4beab,0xe812e7b1e10e7b0e,0x32df115635df0e10,0x13d2df7b7b674dfc,0xe15e47b62f7b1188,0x11e81e17e3b9b7b4,0xf635df17b7b0e42e,0x4f3dfb02df11822d,0xabf1e187b7f1df7b,0x111e40e1d32df3e1,0xf4e16e49abf111e8,0xe86e17e3b9bd32d,0x4564e7b44e7b0e41,0xf7b7bf74dfe32df4,0xb5b1e47b7b3b8d2d,0x41214b20e410b445,0xc6e3b2e4e52df1b,0x5e4df3b47b2e3b9b,0xe3b1881b0e413b3b,0xdf24ca2dfca3df42,0xdf1a1df49bf42922,0x24df7b191df7bd04,0x4752df45a463b3bf,0xf44f42df4f32df0e,0x5b5b2e4eb3b0e425,0xf54121a20e410b44,0xdf5e41e0b2e4162d,0x3b3b25f2e3b9b062,0xe3b0e413b3b6e4df,0x1e7b9b3df4488eb2,0x7b11e7b08f7b7b4b,0xf11e4dfd7f11564e,0x7b1cd2df7b7b884d,0x18b0e4006df5e47b,0xba62df7b1e14b21e,0x6e41e19b7b5e47b7,0x87b7b112e4df117b,0xf21da2dfda3df2e1,0x1e4dfd02df12a22d,0x4df7b84f7b324df1,0x11852df13a161103,0xdb5e4eb1e142f113,0xf31e1a22e174f0e1,0x1e19b36e40e1b62d,0x1481df10e442f4e4,0x48f7b783df81eb2e,0xb3e162f14b117b7b,0x91a2e10e815e49b9,0xe82e15e49b9b3e1,0x83df10ffe3b01fe4,0x2df5e1303dfebeb9,0x1e44df2e11e3b1e0,0x42df2e196e1154df,0xefe3b882e11e3b11,0x4dfa83df1ce3b9b0,0xf5e1403df592df0b,0x14e45e4df441f02d,0x441242df9e1854df,0x9e2df2e14e46e4df,0x3b4e19b08fe3b5e1,0x2df1b4dfb83df14e,0x1012df5e1503df69,0x54df10e42e4df3e4,0x2e15e41342df9e1d,0x105fe403fe1ae2df,0xe10722df04b112e0,0x90a4e15e41112df2,0x14e2df2e16e493e1,0x112e00ffe3bde43e,0x1212df2e1062f04b,0x42df3e190a4e15e4,0xfe100fe3b5e414,0xa0e110fe4b05fe3b,0x542df1ae4df2e191,0xe4de100fe3b5e411,0x9e4df104fe4bee1d,0xbe4df11e0b1252df,0xf8e0b6e15e0b1baf,0x4b0e1603dfaaf83d,0xf1de4df2e1622df1,0x191a4e15e411312d,0x3b5e411642df1a2e,0x3dfee1de4de100fe,0xfce4df1703dfaa09,0xfee4df11e0b1522d,0x642dfa11e0b17f0d,0xe0bab11dfa11e0ba,0x4df193df8e0b6e15,0xb0e1803df992df2b,0x11f4df2e1422df14,0x91a4e15e411412df,0x11742df13f4df2e1,0xfe3b4e4fe4df44,0x293df01fe1de4de1,0x1903dfa92df3b4df,0x11e0b1322df0f4df,0x11e0b18f0df4f4df,0xdf0b41152df2f4df,0x1df5f4df10e0b6f4,0x7f4df46e15e0b1c1,0xf4b4df393df7e0b4,0xf14b0e1a03dfb92d,0x5e41512df3e1222d,0x41842df3e191a4e1,0x6e400fe100fe3b5e,0xb9e92df5b4df9de1,0xb8bf1df305df81e9,0xdf2b5a1df405df2,0x50df9f0df805dfa5,0xdf989e05df91e9ba,0xdf9905df92b9505,0x82b8705df89e9ba5,0xa50dfa50df8a05df,0xb2e7a50df2bb05df,0x87cf1df34b8870e9,0xdf887177b13b77b7,0xe10e9b18841f8d05,0x33b3605df30b3931,0xb1e8391e05df192e,0x1140e85b0e803fe9,0xdf199318831b5df3,0xb8f05df0e813bc05,0x1a50df8015df2e82,0x762f71e10e9b2e78,0x21f1e8177b2e0c0b,0xf7a797a7970e9b18,0x717915df13b7815d,0x1fe9b1e877b15df7,0x5df71140e85b0e80,0xba15df1e2b10e82b,0x83b3bc15df3b3b12,0x4fe4b0e8d15df0e,0x89f1df925df81e9b,0x8b2b6c1dfa25df2b,0x9e9b8bf11dfd25df,0x8f25df82b8c25df8,0xe4b8b2b035df8b8b,0x8898a0e80e9b110f,0x5df13b8afb25df3b,0x235df0e81021dfe2,0xe803fe9b2e8b2f8,0xe83b5df81140e85b,0xe813b135df1e8b10,0x35df2e82b8335df0,0x4df5e240e2818b84,0x4df551b1b4b1e2f0,0x20b7e2b3e5a1e587,0x2b22625df0e25b0e,0xb25df2e24b22a22b,0x551e20b0b22a25df,0xf237e211e21150e2,0xb110e20a2622974d,0xe215f0e2db3e25ee,0x22a28b8b22825df0,0x8bd25dfe25df8b8b,0x116b26b4e2a5f18b,0x2]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w2,w0,w1,w55,w3,w5,w14,w4],[w2,w0,w1,w55,w3,w5,w4,w48],[w2,w0,w1,w55,w3,w5,w4,w31],[w2,w0,w1,w55,w3,w5,w4,w41],[w2,w0,w1,w80,w3,w5,w4],[w2,w0,w1,w69,w3,w5,w4],[w2,w0,w1,w29,w3,w46,w5,w4],[w2,w0,w1,w29,w3,w5,w16,w4],[w2,w0,w1,w29,w3,w5,w14,w4],[w2,w0,w1,w29,w3,w5,w4,w100],[w2,w0,w1,w29,w3,w5,w4,w31],[w2,w0,w1,w29,w3,w5,w4,w41],[w2,w0,w1,w3,0xff00ffaaff00ffaa,w5,w4],[w2,w0,w1,w3,w91,w5,w4],[w2,w0,w1,w3,0xff00fff0ff00fff0,w5,w4],[w2,w0,w1,w3,0xff00ffffff00ff00,w5,w4],[w2,w0,w1,w3,0xff0aff0aff0aff0a,w5,w4],[w2,w0,w1,w3,w50,w5,w4],[w2,w0,w1,w3,0xff0fff0f00000000,w5,w4],[w2,w0,w1,w3,0xff0fff0fff00ff00,w5,w4],[w2,w0,w1,w3,w202,w5,w4],[w2,w0,w1,w3,0xff30ff30ff30ff30,w5,w4],[w2,w0,w1,w3,w187,w5,w4],[w2,w0,w1,w3,w183,w5,w4],[w2,w0,w1,w3,w35,w5,w4],[w2,w0,w1,w3,0xff50ff50ff50ff50,w5,w4],[w2,w0,w1,w3,w196,w5,w4],[w2,w0,w1,w3,0xff55ff55ff00ff00,w5,w4],[w2,w0,w1,w3,w107,w5,w4],[w2,w0,w1,w3,0xffa0ffa0ffa0ffa0,w5,w4],[w2,w0,w1,w3,w197,w5,w4],[w2,w0,w1,w3,w23,w5,w4],[w2,w0,w1,w3,w46,w5,w8,w4],[w2,w0,w1,w3,w46,w5,w54,w4],[w2,w0,w1,w3,0xffc0ffc0ffc0ffc0,w5,w4],[w2,w0,w1,w3,w188,w11,w5,w4],[w2,w0,w1,w3,w188,w5,w4],[w2,w0,w1,w3,w40,w5,w4],[w2,w0,w1,w3,w11,w5,w16,w4],[w2,w0,w1,w3,w11,w5,w54,w4],[w2,w0,w1,w3,w165,w5,w4],[w2,w0,w1,w3,0xfff0fff0ff00ff00,w5,w4],[w2,w0,w1,w3,w61,w5,w16,w4],[w2,w0,w1,w3,w61,w5,w8,w4],[w2,w0,w1,w3,w5,w191,w4],[w2,w0,w1,w3,w5,w63,w4],[w2,w0,w1,w3,w5,0xffff0000fffff0f0,w4],[w2,w0,w1,w3,w5,w112,w4],[w2,w0,w1,w3,w5,w64,w4],[w2,w0,w1,w3,w5,0xffff00f0ffff00f0,w4],[w2,w0,w1,w3,w5,w105,w4],[w2,w0,w1,w3,w5,w32,w4],[w2,w0,w1,w3,w5,w109,w4],[w2,w0,w1,w3,w5,w162,w4],[w2,w0,w1,w3,w5,w60,w4],[w2,w0,w1,w3,w5,0xffff3030ffff3030,w4],[w2,w0,w1,w3,w5,w103,w4],[w2,w0,w1,w3,w5,w136,w4],[w2,w0,w1,w3,w5,w146,w4],[w2,w0,w1,w3,w5,0xffff5050ffff5050,w4],[w2,w0,w1,w3,w5,0xffff555500000000,w4],[w2,w0,w1,w3,w5,0xffff5555ffff0000,w4],[w2,w0,w1,w3,w5,w13,w4],[w2,w0,w1,w3,w5,w171,w4],[w2,w0,w1,w3,w5,w12],[w2,w0,w1,w3,w5,w12,w4],[w2,w0,w1,w3,w5,w9,w4],[w2,w0,w1,w3,w5,w16,w4,w48],[w2,w0,w1,w3,w5,w16,w4,w67],[w2,w0,w1,w3,w5,w16,w4,w31],[w2,w0,w1,w3,w5,w189,w4],[w2,w0,w1,w3,w5,w122,w8,w4],[w2,w0,w1,w3,w5,w122,w4],[w2,w0,w1,w3,w5,w102,w4],[w2,w0,w1,w3,w5,w8,w4,w100],[w2,w0,w1,w3,w5,w8,w4,w67],[w2,w0,w1,w3,w5,w8,w4,w31],[w2,w0,w1,w3,w5,w164,w4],[w2,w0,w1,w3,w5,w182,w4],[w2,w0,w1,w3,w5,w160,w4],[w2,w0,w1,w3,w5,w73,w4],[w2,w0,w1,w3,w5,w123],[w2,w0,w1,w3,w63,w4],[w2,w0,w1,w3,w32,w4],[w2,w0,w1,w3,w13,w4],[w2,w0,w1,w3,w9,w4],[w2,w0,w1,w3,w16,w8,w4],[w2,w0,w1,w3,w16,w14,w4],[w2,w0,w1,w3,w16,w4,w41],[w2,w0,w1,w50,w5,w4],[w2,w0,w1,w35,w5,w4],[w2,w0,w1,w23,w5,w4],[w2,w0,w1,w46,w5,w4,w31],[w2,w0,w1,w40,w5,w4],[w2,w0,w1,w11,w5,w4,w31],[w2,w0,w1,w5,w14,w4,w31],[w2,w1,w29,w3,w11,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1443) (nx := stop_x_7) (decHints stop_P 5000 [0x24622774df9e212,0xe25b22448e2b4422,0x8b2240e21cf22440,0xdf135df24225b28b,0x242215e20b122035,0x54df100e17112114,0xb0e11eeb34b12113,0x3b2b1eebde4df5ee,0x2e1235df1eb1e11e,0x1e1ebeb735dfebeb,0x37e25e12112b2b10,0x4df4e2c2203b2622,0xdf12e22e2b1e2c1f,0x122a35df222e1335,0x13e20e10e24b221e,0x21eb22062237e21e,0x22e1435df16e23e1,0xb2b221e122b35df2,0x7baa693df4e11e22,0x8f1df84b0e80e9b1,0x7b17b6a1df7b3b88,0x8a0f0e87b7baf0df,0xe1a0e81e9b274df1,0x21dfa1a8c1dfa3b1,0x801fe9b2e81a88a1,0x4b5df81140e85b0e,0x12b145df1e2b10e8,0xe83b3b245df3b3b,0xc03df2ea0e8345df,0xb2ea5f3dfa1ebeb1,0x1a18118166446644,0xaae4f2ea1d1df9ea,0x4a92ea0ba10ea118,0xa1e45b0ea440e16e,0xaa1e180eac51df0e,0x3df1b1b1e16112e4,0x1b52e1b04b1e1baf,0x1bf35df9e1b5e60e,0x1e6a1b04b22b2b1b,0xe61b1b1e63b3b7b,0xbf3df680f0e6111b,0xe6150e10104b6266,0x2b6066cc4df61559,0x4b66a66045df7e6,0xffb6e0f7e6117ba6,0x8f3df665f161a45d,0x5e60e46644664262,0x4df44e2b1e62d1df,0x45b66440e2b1e40d,0xb2b2040e62cf662e,0xe611145df4405b22,0x102727611460e415,0x3b3b0e1311fbfb0e,0x1e1ae4df11316110,0xf1080df5e11e3b2b,0x6112b2b103e1645d,0x12c1103b627273e1,0xe1313e6a26df3e61,0x1e12e2b1e13f4df1,0x45df662e1245df16,0x13e3b11a101e1668,0x1180f1101627273e,0x45df16e63e1317e6,0x1e166945df662e13,0xe8b4e166112b2b10,0xe8b293e61b1b40ef,0xb23e466b66b1e6a1,0xb1b1b41b2e42b1e8,0xe00f5b5b1e00f3e5,0xe8b211b1283e8b21,0x45ea2df55fa3df52,0xe5b0e8d22612df2,0xdf1e24b2e5bef3df,0xb229445642ab2134,0x65422441e5b290e5,0xe5b210e5b0e8d465,0x2072dfabab2e42b1,0x1e8d5b5b1e8d3e5b,0x4821512850edd2a2,0x5b8e4262793df242,0x2e41e5bce3b2e41e,0x36e3b01fe40dfe3b,0xf20b0e5b221e1262,0xb239e14b1e12ff3d,0xdfe1a2e1910b0e5,0x5e2b21b21b10feab,0xe2441e5b2b2b0e5b,0xe2b0e5b3e2b1e0c0,0x63b3b2c1e6a1e5b1,0x5b1e2b5b5b09fe2b,0xb12b2b5b5b2e2b5b,0xe52424823b3b10e2,0xe5b1e2b1e5b4e2b1,0x4e2b21b21b1e24b1,0x22441e5b1e2b1e5b,0xb5b0cfe2b63b3b54,0xb5b2b2b5b5b2b2b5,0xb5b5b215b5b2b2b5,0x24821512b2b512b2,0xe18e2b7b1b7b1b24,0xae1a1e14e2b9e181,0x121b21bbe116fe2b,0xb1e11e2b0e5b221e,0xa1e11e2b2e5b9e14,0xe13e5b8e19e0bce1,0x5b0eac2e1b1e50af,0xe0c1e242920eac0e,0x45a0e5b0e61b1b51,0xe1b65651e6a1e5b2,0xf1b226b2b1e5b212,0x3e5b1b1b0c1b4d4d,0xb212acac5b5b1eac,0xb1280e5b161df5b5,0x1e26e026b26b8211,0xe5b9e3b2e41e5b44,0xdfe3b2e41e5b1e40,0xbfb2e76e3b01fe40,0xf34b8870e0b3b3bf,0x82e0b377b387491d,0x2e38e0b3b3bfbfb3,0x88132b0e83e0b0e8,0x1302fe0b0e81ebb3,0xb0b4e818837b5df3,0x20b0e5b0e2722e70,0x71e24b1e5b2304df,0x36e0b0e5b0e6362e,0x2232b1e5b23e3b5e,0x1e0b3b3b5d4df3b3,0xf5b5b2125e0b2e5b,0xfe4b8e0b0e5b261d,0xe5d1e5b296656510,0xd5d565651e645922,0x2b1e5b2155d1e5b5,0xfbdbd6d4df8b228b,0xd5b5b21e8bbd172d,0xd5b5b5d5d5b5b5d5,0x97f5b5b215b5b5d5,0x8b28b82151280e5b,0x40e5b22e00cfe4b2,0x40dfe3b2e41e5b1e,0x3e5752e76e3b01fe,0x50b0b1e857574e0b,0x95a591e53b3bfbfb,0xe0bbbbb5455df5a5,0xebb85172b73e3b81,0x8858b5df715ee0b6,0xe65650cfe4b4e81,0xe6a1e5b2950b0e5b,0x3b2b1e5b2155e0b1,0x125e0b3e5b3e2c22,0xb0e5b561df5b5b2,0xe5b0ebc2e1b1e58e,0x1e0c1e242a20ebc0,0x290e5b229661b1b5,0xebc565651e641e5b,0xdf2b1e5b210e5b0,0xb0c1b7d4df1b2294,0x5b212bcbc7e5b1b1,0x151280e5b661df5b,0x1b21b20c2940df82,0xe41e5b440e5b5e42,0xfe3b2e41e5bce3b2,0xb0cfe4b6e3b5e418,0xe80e0b3b3b1b1b3,0x1dfa55df8ba1b98a,0xb3b2b0e85e0b8b22,0x83e0b0e82ebb81b3,0x5df0e8de0b8816df,0x21b0b0b4e810e89b,0xb1e5b0b0b2e1b21b,0x1b1b3b1e0b1e26e0,0x291b0b1e5b0b0b66,0x1e5b4e0b1e6a1e5b,0x23b2b1e5b23b3b0b,0xb3b3b8d4df3b1b2,0xb5b5b0b0b5b5b1e,0xb5b2124e0b5b5b0b,0xe28e0b0e5b761df5,0x3e6a6622084df23b,0x4e21b22426beb221,0x8b8b22955df3e24d,0xe211a55df4b22a2,0xe45e68e23b26b26b,0x1221e2b225e43e28,0xe41e524240e2111b,0x3b2e41e5b440e5b5,0xb2e41e5b440e5bbe,0xa9e56e3b5e418fe3,0x1e5aa5542b45bbe5,0xe55b0b551e0b5b5b,0x551ea5a522422411,0xb883e5fb53b1e5aa,0x5a8f5ab85291df54,0x58e0b3b3b5a51e0b,0xb2b83e3ba2e0ba5a,0xdf80b546ebb853b3,0xab5df815de0b8f16,0x22c23b1e54e810e8,0x4df20b1e5b0b0b2,0x51e0b1e24b1e5b29,0x6e0b1e5b0b0b6656,0x2150b1e5b4e0b1e6,0x993e2c223b2b1e5b,0xb5b0b0b5b5b0b0b2,0x61df5b5b2124e0b5,0x6c3df528e0b0e5ba,0x3e24b1e5014df3e5,0x125a1e5984df8e56,0xf22b22dc4df24522,0x525b1e20b3e2762d,0xf228b0e2106df20e,0x15a224b22a22e55d,0x65df165df21c1e21,0xeeb1e4ae20b0b220,0xb1e20b0e20e40e2c,0xbb1221e2b225e425,0x7b893df24240e211,0x1df44b8e47bf92df,0x494aae3b1e83e409,0x3e3b22fe482e3b3e,0xe5b3e4262993df4,0x5b7e3b2e41e5b1e4,0xce3b2e41e5b1e40e,0x5e41e3b04fe45e0b,0x29e47e67e2666e3b,0xb244224b244be22b,0x765dfcb241e21142,0x2fe47e6ae23b122,0x2440e2671df0e2db,0x240e21142b24422a,0x12e21e12623211cb,0x67e1824b1e11af0e,0x192a1e166bb5df3e,0x230e0b11feab0cfe,0x1cb5df112e21e126,0x122e0df24b2e12af,0xe19abeb5df4eab6e,0x312fe0b0ffe192a2,0x121e0df24bce4262,0x92a3e4fb5df3e46e,0x241e50ffe0b0cfe1,0xd98f0e7d3e2712df,0x2ab2534df0e422e7,0x57d662c5df4e6564,0xb27e46565a592a29,0x72dfabab42b3d122,0x4b20e7d225babab2,0x245b5b224244b242,0x82abab1283d20e1c,0x242fa2df621b3df3,0xd223c5df4e2812df,0xb2d8f24b2714df29,0x93e6363232634df4,0x41e30e42a2933922,0x2b2449d0cf0e9d2e,0xb23372df3342b312,0xf1e9d3992ae4d225,0xb21b82131283581d,0xb8e46e11e2bce421,0x2e108fe40bfe11e2,0xe29b9b21262a93df,0xe12edc001df0edc2,0x69b9b61211734df1,0x2a296dc664c5df3e,0x8b2e4611c84dfa69,0xf227e9b0e8b4e9b2,0x2425b242dc225c5d,0x5df112b2b221145b,0x3821e180ddcdc16c,0xcdcd2e29b9b21262,0xcdcd101dfcd8c5df,0x2ad0df24b2914df2,0xe61361211834df4b,0x12ecd192ac5df292,0xf22b206fe9b1e31e,0x25b242cd22b2bc5d,0xcdcd199221145b24,0x83681df0ecd0d5df,0xa2df7bb93df821e1,0x1882e11e3b1e17b0,0xdf111e3b3e12e81e,0xe3b2e82e191e13d5,0xe1262c93dfde119f,0x4df11224d5df3e21,0x5df3e65e14b2e1b1,0xdfe3ba2e1911665d,0x3df0e5bb3df5de11,0x2e5912df56e3dfe0,0x12922e6c3af0e6c2,0x4e6565281f2934df,0x6565a5921e8baa2a,0xb215c4df1e6c5225,0xf9d4df2b262df122,0xdf22472df51f475d,0xb2425b2426c227d5,0x8d5df26baa225255,0x1d5f128275df0e6c,0xa9f04b115e26e082,0xe190a3e1a3e46e10,0xfb2e72e101fe411f,0x70eadabab77b71fb,0x1891f3e889f34b88,0xabab3f55df31fbfb,0x93110ead339d5df3,0x112b32e13ecb93e8,0x35b32eab1813f3e8,0x8ead1e8f70df3e84,0xad5df4e2722e7993,0x6f24b2d14df2ad22,0xa12a4e6362e74b25,0xab2211e30b3921e1,0xf12bbb112b22e1ab,0x241e21102f11ad4d,0x11e821eab5b2425b,0xefe4b921e10e80e,0xa293390e8b3e6363,0xdf22660df1e31392,0xe8be41df0e8b3660,0xf33bd4df8b3122b1,0xb2425b241e23572d,0x9f4e8b2232660df8,0xcfe4b821310e8b0,0x1fe411fe190ace4,0xfe8b0e7cb3df72e1,0xb63f63f71fbfb109,0xcb13e897a3e8baba,0x8b13e8112b72e11e,0xf78ae8b6e8475b3e,0x76109fe4b0e7db3d,0x2211e7a792a297e6,0x8b8b112b22e1abab,0xb8b2425b241e22e1,0x3821e10e85e8b1ea,0xe2a12df27e3df262,0x2edb24af23cdbdb3,0x6363232b34df12a2,0x2edb392ed5df293e,0xb3ec22ec1e30e8b2,0xbdbfbfdbfd5dfdbd,0xcd4df2b3122b213d,0xe5dfdbdb3672df33,0x2425b242db2ecdb1,0xfdbdb3992232ec5b,0x31283c7f0edb8e5d,0xaf9e4262d93df821,0xf3e47e12b24b1e45,0xb03fe192a3e4de5d,0xeb3df4b9e110fe44,0xa45dff64df02fe4b,0x5df40f9c2df942df,0xdf5c8b40f9c1df06,0xdfc85df80e5c0f5,0xe1df765df40f8ec,0xdfd85df81e5c40f,0xe5c2f5df5c8b80d,0xdf40f326dfe85df8,0xe5cfe5df5c881d0,0xfb10efe4bfb3df4b,0xbac1df165dfab1fb,0xe80e5c1f5df5caba,0x93f8f85df2e898a0,0x8112b82e11ecb188,0xab18801f8095df2e,0x5b0e85cabab3f5df,0xdf2e80b848526df8,0x5df85c2e840f8195,0x82e5c885c3e818af,0xf2620c3dfe93df0e,0x5c3e2b12df21f03d,0x1e12e5c2f6f2cc5c,0x5c3e6a42df612118,0x5c5c59f5c4f5df5c,0xb2216118a692a296,0xdf5c6f5df5c5caba,0xbb112b2115c5c051,0xc11b1f11dd4df12b,0x25c21c5c8f5df5c5,0xe821eab5b2425b24,0xc881e5c1c1c0e5c0,0x73f11661133825e5,0x14e64b1211554df1,0x1e1862df63e1660e,0xae6f72df1e1ee4df,0x1f85df1621e1c1e1,0x121e166495df662e,0x40df0e101133114b,0xf740df01ff5df1e7,0x32f3e16115eb740d,0xdf3e108eab2e10e,0x740df2e1095df174,0x3114b123e1595df1,0x962df23e18e6ae23,0x482df1e14f4df1e1,0x221efd2e2726df22,0x1221e1c1e12e20e1,0x2695df222e1195df,0xe42623114b221e12,0x246f24b3e4df5df7,0xfe192a1e195e46e1,0xdf09fe6b6e1ee411,0x3233aa331eb6b151,0xe3aa324d34426df,0x2133fcf3e391e3db,0x6b10e6b3a321a10e,0x3e6b7a1df6bab1fb,0x2e86bbc0df6b4b88,0x3abab3a313a1872f,0xb1a31a331e1a391e,0xb13e8112b82e11ec,0xb848626df85b82ea,0x2623aa38e50f6e80,0x2ef5df4e2c12df21,0x9f24b2124df250f2,0x92e6136121184b22,0x211e31e1a2931922,0x50f61f0e50fabab2,0x1e22e12b3112b211,0xe821eab5b2425b24,0x16e2a21e10e80e11,0xa1e6b094df7e6b0e,0xc72df1e1be4df5e1,0xd81df1e2db1e17e2,0x21e1225a5df221e1,0xeb01ff5dfeb311a2,0xe18e3233754df3eb,0x1df1e1db2e36eab8,0xe1336a5df331e1e8,0xf6e19e3ce211a121,0xe211582df1e15f4d,0xf1e2db2e38eab5b0,0x227a5df221e1f81d,0xf7bf93df11a221e1,0x1f3f14bce47b2a2d,0xe191a8e43e10e80e,0x2620a3df126fe484,0x3f24b3e4006df7e4,0x11fe192a8e46e122,0x2df7b1a3df6e1ee4,0x84455f44bce47b3a,0x4eab94ace40b0b1e,0xfa0cfeabdb0dfe48,0xe4d22eb241ea2b3d,0xdd22106df225b5b0,0x34df4b1ea2b24df2,0xb0e4d403fea2ab2e,0x244dd52f0edd45b5,0xb2e2ebabab42b1ea,0x1edd4add24d4d3e5,0x9a2abab128aa81df,0xe9b194a2df6b4df,0xb1c6fc95df11e0b,0xa5df11e0b0e9b11e,0xf9ee0b2e15e0b19d,0xc35df195a2df7b4d,0xdb5df11e0b1d12df,0xb45df11e0b13e0df,0xb19eb5df11e0b19,0xf8b4df98e0b6e15e,0xc55df2b1e9b96a2d,0xf9c5dfa14df2b79f,0xdff34df933dfbd0d,0x91e9bb43df82fdc5,0xd9ac5df92b9265df,0xe9b5e2df9ec5df9c,0xb4e1df2bcc5df2b9,0x5df5f1df2bfc5df2,0x3c9bbfc5f1d5df7c,0xdf3c8e3df3c7a2df,0x3c9a1df3cec3ce12,0xdf3c9c0df3c424df,0xc45df93c92f3c044,0x9ec9465df9ac2df9,0xf95e5df9db9ed5df,0x1e1df865dfec6e2d,0xd0df0e5df8c4dfec,0x6e5dffd4df362df4,0xc2e5dfec772dfa1f,0xfec7e5dfec5e1dfe,0x8f9e5dfcd5df6f1d,0x2c3df5a3df5d0df5,0xdf013dfcc8a2dfcc,0xcc1cccf12dfcc9e3,0x1ccce54dfccaa1df,0x5df074df81c1c85c,0xdf1cbc2dfb42dfd4,0xf784df1cbc1df665,0xc8bd2dfdc0df5f5d,0x2e1df965df1c81c1,0xc0df7f5df9c4df1c,0x1c1c0e4df8462dff,0x1df1c9f5df1c845f,0x1c1cfe5df81e1c6e,0x7c3df3c3df3c585c,0x56e3c524df00fe3c,0x650e8b3e3c93e656,0xf3cac4df3c522565,0xdf6b226b2e3cec4d,0x872df12fff5df1e4,0x5de1df22106df3e2,0x3e5dfed5df3c2252,0x3c0f5df1f5df4e3c,0x3df521c6b1c26b2e,0x4e1d224de1d0e54c,0x90fa4f0e90f44564,0xed2df42106df22e5,0x90f9af0e90f46565,0x2e42e1dfc4df1d44,0xe1dabab972dfabab,0xf4726df248b8b23,0x5df3f5df2e1d24e9,0xdf720e1c242e1d2f,0x3e1c00fecc0e75c3,0x2df0e1c3e76e6761,0xe4df12ecc11e1cbe,0xc4e1ccc03fe1c112,0x4df95e1caf5df1cc,0x5b2b1e9b99a2df9b,0xaf406dfe50df2b5b,0x606df544dfe50df6,0xb5b91e9bc43df54f,0x9e50df9506df92b5,0xb9e9b7e2df9706df,0xf5b2b5b2b5b2b5b2,0xdfe50df806dfe50d,0x9e45df904fe4bb81,0x6df95d5b5b9cc2df,0xe2df9e06df98b9c0,0xbc52df5b5bdb4df8,0x4df8b451dfd06df8,0xba72dfd3ff06df3e,0xbb06df5b461df5b8,0xf8b016df8b5be3f5,0xfdaa2dffd6a3df47,0xdffd022dffdbe3df,0x1dffd6d0b0bfda54,0xf174df80b0b8fd80,0xdfdc2dfc42dff45d,0xdf6d7d2df5b5be74,0xdf80b0b86d49f616,0xdf6dd52df5b5b1c4,0x4e4df86d551df716,0x61df5b6d811f0b0b,0x780b0b880b0b85b8,0x2e71e23b3b22722e,0xe5b0e67673e0bfd,0xb1e5b5e71e69d2df,0x3b3b5e4df3bab223,0xb961df5b5b225e0b,0x816df5b5b4e0b0e5,0xdfab4df98e0b2e5b,0xdfd35dfce3df9ba2,0xb5ba04dff13df122,0xdfb16dfc4fc23df5,0x5df980b0b8c4f901,0x90b5b5b9ec2df905,0xf80b0b9c4f9d16df,0xc4ff52df5b5b2c4d,0xb8c4f651dfe16df,0x85bb61df5bc4f80b,0xb3df380b0b880b0b,0xb0e272770b2df724,0xb54df2e71e2fd0e5,0x8f3a26df630b0b77,0x2237e5b96e31e3bf,0xe0b3b3b6e4df3b3,0x2e0b6f4df0bfe4df,0xb0e5b471df5b5b22,0x2e5bf16df5b5b4e0,0xdf3e126230b0b6e3,0x3eab0e5b220e1726,0x5b235e11eabc54df,0x15eab194df3eab0e,0x8feab4e17f4dfce,0x1b9f3df2e1b5e1db,0x641ea2b35f3e2b1b,0x7e2b2c2c3b3b1b46,0xe2b0b0b00fe2b3ea,0x2b2b4a26df62e4ac,0x63b3b45ea]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 697 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w52,w2,w0,w1,w3,w5,w4],[w72,w2,w0,w1,w3,w5,w4],[w24,w2,w0,w1,w3,w5,w4],[w20,w2,w0,w1,w3,w5,w4],[w21,w2,w0,w1,w3,w5,w4],[w26,w2,w0,w1,w3,w5,w4],[w28,w2,w0,w1,w3,w5,w4],[w25,w2,w0,w1,w3,w5,w4],[w17,w2,w0,w1,w3,w5,w4],[w39,w2,w0,w1,w3,w5,w4],[w47,w2,w0,w1,w3,w5,w4],[w19,w2,w0,w1,w3,w5,w4],[w22,w2,w0,w1,w3,w5,w4],[w37,w2,w0,w1,w3,w5,w4],[w15,w2,w0,w1,w3,w5,w4],[w51,w2,w0,w1,w3,w5,w4],[w27,w2,w0,w1,w3,w5,w4],[w18,w2,w0,w1,w3,w5,w4],[w101,w2,w0,w1,w3,w5,w4],[w38,w2,w0,w1,w3,w5,w4],[w6,w2,w0,w1,w3,w5,w4],[w42,w2,w0,w1,w3,w5,w4],[w10,w2,w0,w1,w3,w5,w4],[w2,w45,w0,w1,w3,w5,w4],[w2,w36,w0,w1,w3,w5,w4],[w2,w0,w33,w1,w3,w5,w4],[w2,w0,w7,w1,w3,w5,w4],[w2,w0,w1,w55,w3,w5,w4],[w2,w0,w1,w29,w3,w5,w4],[w2,w0,w1,w3,w46,w5,w4],[w2,w0,w1,w3,w11,w5,w4],[w2,w0,w1,w3,w61,w5,w4],[w2,w0,w1,w3,w5,w16,w4],[w2,w0,w1,w3,w5,w8,w4],[w2,w0,w1,w3,w5,w54,w4],[w2,w0,w1,w3,w5,w14,w4],[w2,w0,w1,w3,w5,w4,w100],[w2,w0,w1,w3,w5,w4,w48],[w2,w0,w1,w3,w5,w4,w67],[w2,w0,w1,w3,w5,w4,w31],[w2,w0,w1,w3,w5,w4,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 697) (nx := stop_x_8) (decHints stop_P 3348 [0x2df0e0b462df0b0b,0xb0e0bb92df0e0b0a,0xf8e0b1d2df0b0b19,0xf0b0b1db0e0bc03d,0xbf0f4b14b41f4b21,0xe0b4b20f4b11e0b4,0xe0b131f81f10b4b2,0x2e15e0b130f91f11,0x11b50df8e0b11a0f,0xb0b14b0b0b10b0b,0xb792df0b0b862df,0xb0d2df0b0b19b0e,0x1e0b233dfd03df9e,0x92fc1f90b0b14c4c,0x1f11e0b182fb2f19,0xb1993f11e0b172fd,0x54f2e0b19c2f11e0,0xb0b18e0b6e12e0b,0xe0b762df0b0b14b,0xba92df0e0b1a2df,0xe03df8e0bcc2df0b,0x1f14f0b0b1db0e0b,0xe0b19b9b1e5f43ff,0xb24f0b1c3ff2f11,0x3f11e0b19b9b11e,0x11e0b34f2e0b1d2f,0xba3fde0b9b1e0b2e,0x2a2df8b12f45f0ed,0xd3f582df8b01f02f,0xdf8b9b13f9b8b11f,0xce2df8b00f00f0c2,0x3f0e4b0b8b04f95f,0xf8b0b10f0b8bb0f3,0xb75f8b23fe2fc13d,0xf8b58f8bf3fe1f8,0xe4b0e4c4ba5f4b0,0x4f4b20f4b7c0dfdb,0xf00f55f44fbc0df8,0xc0df1e4c00fe3f46,0xf00fa2f72fec0df9,0x9f1e4c00fc5fdc0d,0x1e4c65fc3ffc0df2,0x4cd5f00f0d0df00f,0x4b94b2e0df12f91e,0x9dbdb9352df0e0df,0xf9b99b6e0df1d0df,0xe0df0b9fb2df4e0d,0x4c8d8db3f9de2df9,0xbee0df66f94ca6f,0x9f9813dfde0df0b9,0x86f9a9f89f3e0dfb,0xae0df8dc8f94f78f,0x1e0df1e4c8d3d0df,0x9c9f9d8f30ffe0df,0xc98d9be0df9ad0df,0xf0df90e4ca6f4c4,0xdfce0df8dbd0df9,0x1f0dfd9f1e4c8d4d,0xd96f8d1e4c56fd2f,0x8f11f11e4c5d0df8,0xf1252df1af4b14b9,0xb1f13a2df3af1d0d,0x1dbdb1482df001df,0x10b422f4ee2df40b,0xf10b10b1e9f19b9b,0xf8f0df4afc6f413d,0xdf5af419b9b1af0d,0x8f112af0e4c446f0,0x7f0dff6f419b9b1a,0x1df0e4c601df4c44,0xc4c1e419f0df1110,0x446af42e1db0e9b4,0x4b1b0f81e11e3b4c,0xdf166f8152df14b8,0x9f1382df1a1f84a2,0xb0beb2df19b19b1e,0x1e0b151f8fe2df10,0x1df37f411dfdbdb1,0xb17afaaf1311df21,0x180e4c10b07f42f0,0xaf0b117f811df181,0xc11df4c10bf01dfb,0xb1b11df181180e4c,0xab11a3f1127f2e10,0x11e0b4cababd11df,0xe0b4c4c0b0b4c4c,0xb5a2df431df39f5b,0x82df231df221df5,0x9b5b9b731dfb6f5b,0xdb5b0e4bab2df36f,0xd7d04f5bf03dffaf,0xf931df1e0be4f5b7,0xb21df4be21dfaf2d,0x4b821df4bf21df4b,0x5f4b7d0b1e4b0b0b,0xdf4b0b4b031df4ba,0xc21df921dff4f131,0xf7d8c0b5b1bf5b0b,0xb331df7d3d0df53,0xd0b5b5b0bd21df0b,0xb74f7d6f0dfeaf7,0x8c2bf5b0ba21df0b,0xf39f907f0b0b7d4e,0xdfc41df4b94be41d,0x9b61f05f90e0bd42,0xf5b9b2df051df9b9,0x13df651dfdb98c15,0xe0bf5f99d9db3f90,0x41df96f2df551df1,0xebf9541df06ffbfa,0xf9d1e8c6bf57f52f,0xbf0b0b0cf9de3f0b,0x77f9c51df451df9c,0xc8c0b15f5b0b9daf,0x1df0b0b99d9bbf98,0x51df9d0b5b5b0b74,0xb0b151df9d7f0df9,0xd4e8c1cf5b0b87f0,0x2bb6f1f01df0b0b9,0x5f1c42df2b4b14b,0x2df2b59f16a2df2b,0xdb19b9b40b0b2bf7,0x6f1db122f1113df1,0xf97f2f2df10e0b11,0xb2b1161dfdbf661d,0x5f761df445b5b412,0xb1261df11461df4c,0xc45b961df5b412b2,0x1df14d0df861df18,0xb0e9b40b12cf1156,0x13e8c4a61df46e10,0xe0b4b0e0be4f0b1e,0xf0e0b49f0e0bf5f0,0xbdb3e0b9b0e0b16,0xdf571df2e0b51f0e,0xf3b471df371df671,0xfab0e0b3b3b4cf5c,0x1df3b1e0babd5f9c,0xfab0e0b3b3b3cf97,0xf3b5e0bab5d0df8c,0xb3b3b6cf3bab3bbc,0xe9b742df9b9bee0,0x9bd72df0e9b7a2df,0xe9b0b0e9b0f2df3e,0xe9bdb0e9b213df0,0x4bdcfbd2df0e9b0b,0xb2b9b4b2e9b4bacf,0xb58f4bdc4b821df4,0xb1e9b4bf0f4bccf4,0x1dfdc2b57f381df2,0xf681df88fdc94f48,0xf2e9bdc2e9b7cf82,0xb581df2b1e9b281d,0xfdc4cf2b09f2bdc2,0xe9b4b0e9b7afdcc7,0xb972df9b9ba42df0,0xe9b933df1f2df4e9,0xdf313df1e9b8c0b1,0xb1e9b4c4c1e9b333,0xfad2df1e9b133df0,0x9b81df091df99d2d,0x921df291df2b1e9b,0xdfcd44f491dfcd2b,0x9be81df31fb7ff81,0xf9e8f26f99b47f2e,0x9a7f9cd969f92b77,0x9b191df6e9bd81df,0x19f2bcd2be6f2b1e,0x7fcda91dfcd3cf2b,0x842df0e9b4b0e9b1,0x2df0e9b9a2df0e9b,0xb0e9b3f2df3e9bb7,0xb0e9b513df9b9b10,0xdf3a1dfcc2df9b1d,0xf9b2a1df1a1df6a1,0xf7a1df3b1e9b4a1d,0x165f9a1df13ba21d,0x3b1e9b5a1df18118,0x6faa1df13b87f79f,0xb0bbe9b0b1811815,0x8f1e11e3b10b35f0,0xdfa0e4b132df18f2,0x8b1df9ba9b3bffa1,0x4f2df4bf0baaa2df,0x1dfdbaacac221dfa,0xa6c6c01fa613dfeb,0xaf0ba0b25f0b1df,0xf1e4b18f28fca2df,0x4bacf4b4b1df1b1d,0xf4b6c4bb21df4bac,0x4b41f4b5b1df4b75,0x1dfaacab81dfaecf,0xafa6ca541df06f6c,0xa92fab8faa9f89f8,0xb1df6cacdbf5bfac,0x3c1dfc0f6c8f0dff,0xc0c1df6c1a1df43f,0x71dfac4c1dfac6ca,0x1211df6c5c1df6c3,0xf4b14b2d1dffa1df,0xbf10e9be32df0d1d,0x45f2df40b1972df7,0x1713df1db10b459f,0xb10b1a4f1db1b1f,0x1dfaafc1df8a2df1,0x21df67f419b9b1dc,0x11d1df455fb4f44c,0x7f0e9b7bf1ec1df1,0xad0dfa1adafa49b4,0x41e16e4a1a4d1dfa,0xf0b1dfa1e13b111e,0xdf4e1df4ba4b6e1d,0xbe1dfa4fa0e0bc32,0xbc72df8e1df9ba9b,0x9fa7f2dfde1df0b0,0x3df0f1dfdba0b0b4,0xdf83f8adada1fa91,0x1df1e1dfaa9af792,0xb2e1df7cfce1df5e,0x76fad0bd21dff7f0,0x7e1df80b0b8ada2f,0xa741dfa0bad81dfa,0xe0b83f8abd0dfaad,0xb2cf8bf0b0b54f0,0xf8ad9f0df2f1dfad,0xdf0b834f0b0bae1d,0xb0b81e0bad0b3f1,0x9b0e4b132df2e4b8,0x2df1e4bf62df0e4b,0xb8c0b1e4ba33df8f,0x4bdb0e4ba13df0e4,0xe4b072df0e4b0b0e,0xb4be1f9e4b1b1df3,0xcf1df91e4baf1df4,0x95d9df1df9dc1df9,0xf9202df98b9ff1df,0x161dfef1df5d1e1d,0x8baf0df002df8b5d,0x1dfe5f302dfbf1df,0x2df5d8b5dd0f8b2a,0x502df8b471df5d40,0xba2df3e4b311df8b,0x2df4b4bf32df0e4b,0xb0e4b9f2df0e4b74,0xb0e4bb13df4b4b10,0x2df4b4b10b4b4b1d,0xb9b19e4b9b7e4be6,0x9bf446bfb02df419,0x2e1df11a02df4c8f,0xe13b111e41e15e41,0xdf0e4bda2df3e4b1,0x2df0e4b9b0e4bd32,0xb0e4bbf2df0e4b94,0xdb0e4bd13df0e4b0,0x312df4b462df4b4b,0x2df412df0b04fe4b,0xdf0bec1dfe81df51,0xf812df8b0bcbf612,0x12df0b80b0b88bd8,0xf912df8b0b261df7,0x12df0b80b0b88ba8,0xf80b0b81e0b8b0ba,0xf90e4b1c1df18f28,0xdf9b99b822df222d,0xa22df0b9e12dfd12,0xdb9bcbc39f9cf2df,0xfe13df732dfd22df,0xbf12dfdb12f9433d,0xb232df322df94cd,0xb4b122df022df0b9,0x4b4b18f28fa32df4,0x4bbc4bdcf4b422df,0xb32df4bdb4be21df,0x2df522df4b23fe2f,0xf9312df4b21f4b62,0xdf62f9fc1df9922d,0x22df9bca41df9832,0x2df9dbb9f9932dfe,0xbc97f08fbc9af933,0x22dfdbc6ff22dfdb,0xdb3a1df14f432df7,0x532dfbcdbbc032df,0xdb632dfdb571dfbc,0xf222df10e9b411df,0xffa1df1fa2df342d,0xb14b4b1902df802d,0xb10b4b6f4df2df40,0xf1db111f1f13df1d,0xdfc12df10b10b1d7,0x9b0e4b4b1df4b422,0x14bf21df4b44b10e,0xb14b142df4bf3f4b,0xebf542df419b9b14,0x242df486f642df44,0x950df1e415e1df11,0xe1442df1950df0e1,0xe13b111e414a1df0,0x952df322df80e0b1,0x602df0b1df81b2df,0x9bb52dfd7f8702df,0xb0be02dfd02df9b8,0xff2df662dfd52df0,0xf02df0be4f8b33df,0x62df062dfdb88c0b,0xcb0f8533df223df5,0xdf0e4b4c5c112df5,0xb5b1df4b622df522,0xccf4b142dfaf1df4,0xb5c4b031df4b0b4b,0x4b0e0b0e4b7c0df4,0x81dfc52df852df4b,0xcfe52df0b1d1dff,0x5c1e0df162df5c0b,0x1dff52df0b80b0b8,0x5c2af262df5c0b46,0xb824f0b0ba52df8,0x5c81e0b5c0b362df,0x2df222df185c0b0b,0xb1bc1dfac1df4b27,0x9b9b19ecf372df94,0xdf44131df572df41,0xdf11852df484f772,0xb199f7bf10e9b412,0xb10b405f4203df40,0xdb11d0df1623df1d,0x1df10b10b1172df1,0xbf10e9ba72df9b9f,0x9872df449672df47,0x2df5e417e1df1191,0x111e415a1df0e147,0x982df322df91e13b,0x94b99c1df8c1df4b,0xdf242df9b8fa82df,0x2df0ba02df88fb82,0x92df50f0b331dfe8,0xb80b0b850f9c0df2,0x9bc82df172df90e0,0xb0b9d1df8d1df9b9,0x503df992dff82df0,0xbd1df0bf5f9d33df,0x23df392dfdb98c0b,0xf83f850f50f66f99,0x4d1df9d82df94f1d,0xf948f90b9092df9,0x83f80e0b892df0b5,0xf0b561df192df0b,0xb850f101df592df5,0x50f0b692df0b80b0,0xdf4b4b80b0b81e0b,0x4b1c1df06fe4ba32,0xa60fa091dfa372df,0x2dfa3e0dfa8bafbf,0x4bea2df4bac1faa8,0xdf0e4b0b0e4b9b0e,0xdf0e4bdb0e4bd51,0xb0e4b0b2df0e4b4f,0x1df3b2df60f4b4b0,0xb4af4b2df8b60f66,0xdff1f6b2df2b2df8,0xf8b60f5b2df8b6a1,0xf8b671df60f38f60,0xdf722df37f8b8b2d,0xfd7f1bf1dfc0f2b2,0xb1a81dffcf4b6c2d,0x281df9b9b442df14,0xc2df4474f8c2df41,0xa0f11a52df8429fa,0xe2df7c2df172df88,0x1a4f8d91dfc91df5,0x41191df9b9b472df,0xc2df44151df9c2df,0xdf81dc2df184d9fb,0xf4903df41e0b1ae1,0xf1e23df1db10b416,0xe40b19b9b1db1e9,0xe49b10e0b9b2e10b,0xf116cf3b1ec2df12,0xe9b3e4b27f11fc2d,0x9be72df2e9bbe4b3,0x2fed2df2bad1df2e,0xf8b78ffd2df8b2b5,0xe1dfb2f1e2dfb82d,0xb61df0e4b0bde9bc,0xb801df0e4bdb0e4b,0xe4bcd2dfdd2df1e4,0xe2df8b4b4b68f0b1,0xcf2b2e2df2b8b2b0,0x2dfaaf8b3e2df8b5,0x2df2e9bcf1dfaa92,0xf6e2df2b4b2e9bb4,0xc0df7e2dfe0f2bf4,0x1f9e2dfc52dfe0fb,0xe9ba72df9b512df8,0xdf043dfa2b9b99f3,0xc9fae0fac51df451,0xbde9ba93fad82dfa,0xdb0e9bc61df0e9b0,0x2df0e9b901df0e9b,0x2df2b9ba0b0e9b4e,0x2bae2df2be0f2b8e,0xe0fbe2dfe0f971df,0xfce4b0b7e4b811df,0x7f291df6e2df572d,0x2e4b182df4b1e8c6,0xe0df003df8bcd1df,0xbf7f0b0be82df8ba,0x4bbb2df4b0b5b5b0,0x8b5af103df8b9b2e,0x4b7a1df0b0b8c2df,0xe8cc33df3e8c4b8c,0x4ba01df0e4bdb4b0,0xb4b0b0e4bef2df0e,0x2df62f42f0b0b8b4,0xdfdf1df6c1dfaa83,0x2df381dfed2df542,0xe42df8c1bf1e8cb0,0xdf221dfa4baf42df,0xd46f603dfdd4b012,0xf612df0b0be52dfd,0xe8f26f043dfa672d,0xfadd2e8c15f1e8ca,0x8ca0ba092dfabe0d,0xdfcb2df8c961df1e,0xbe91df59fa9badb2,0x2dfddf6f703dfdd9,0x15f8c5b79f0b0b9c,0xddd0e8ce33df3e8c,0x1dfb01df033dfad,0xb403df303dfdbac,0xfbaf0b0bdd49fa1e,0x4ef1df5bf3b2df08,0x9bf8f445b5b40e9b,0x4dc0dfa03df44b2e,0x3b712df3b3bf52df,0x282df445b5b40e9b,0xfb03df4dd1df2e9b,0xbf3b3b192df4ce0d,0x49b8cce9b0e8c3b8,0x1df9b9b4db1e3b2e,0xb0e9b803df0e9bd0,0xbb11df3b3b49b3b0,0x4b4c4cbe4bb32df4,0x91df7e2df772df7e,0xf0bf603df90fb4f4,0xb0e4c633df4c8b90,0x2dfe7f2e4b682df4,0x90f76fd1f323df29,0xe4c90f761dfa03df,0xb2c2df4b1c2df4b1,0xc2dff91df4b9b2e4,0x8b9a1dff2f423dfa,0xb0b4b0e4c733df4c,0x523df90fd61df2e4,0x4c8b4b4c4b9cf90f,0x3df4b4b0e4c833df,0xb5f0b1e4b023df12,0xaa932dfe22df4b4b,0x2df642dfff1df8af,0x3df4d9bf481dffd,0xc633df4c4c4d53f0,0xfa4baabf452df0e4,0xdf162df4b212df01,0x872df812df91fa23,0x1e4cabbfa4da69fa,0xdac2fa48f2e4ca6f,0xe4c4d861dfb03df4,0x2df3c2df4c601df1,0x9b0a1dfb1fa9ba4c,0x1df03fb23dfbc2df,0x33dfa4d4d1e4caa,0xf4df61dfe61df0ba,0xa6f4c4c8cf4dc23d,0xdf723dfc11df2e4c,0xfa1fa0b85f0ba823,0xdffb1df4b2dff22d,0xaf103df40e9b1002,0xe9b652df10e4c44e,0x1912df11262df4b2,0x4951df703df40e9b,0xf2e9b782df10e4c4,0x2f1df11592dffd1d,0xb2e47e9b0e4c1e41,0xcf114071df1e9b40,0xb1d23df2e19b4c1b,0xb2df032df9b10b10,0xf0e2df4d0f0c1df5,0x48c2bf0e8c44581d,0x52df40e4c733df4c,0x2df4b404f5b4b5b7,0xe2df4a12df0b0b36,0x48c1cf0e8c44e6f8,0x33df5b882df40e4c,0x92df0e1df4b3f5b0,0xe8c0b3f1df0b0b6,0xc6af0e4c48ca61df,0xb422f49b45c2df44,0xe8c0b0b35f0b0b49,0xc0bf33df0b41edb1,0xdf4d11df1e4c42e8,0xfe4b51fab1e0bf23,0x9e2df14b4b3e0b00,0xdfa23df11e0b1b7f,0xe0bc92df2e0b1fe0,0x2df6e11e0b5f1df2,0xb9b2e0b3d2df0b2d,0xb1db03fe0bca1df0,0x32df0e0be11df1e0,0xdf1e2df1202dfaa3,0xdf323df11e0b1681,0xf0b962df2e0b1ec0,0x12df0b4b2e0ba62d,0xdfa11e0baa7fa1b,0xdf3e0b892df0ba0f,0x1dc2df2e12e0b4f1,0xd2df0b4d2df0e0b1,0xbda1df0b9b2e0b5,0xf11df1e0b1db03fe,0xdf6b2df432df0e0b,0xe0b0e9b1302df3c1,0xe0b1fc0df423df11,0xe9b14b2e0bb62df2,0x1f0dfb23df11e0b0,0xdf2e0bd92df2e0b1,0x3e0b9b2e11e0b6f1,0xe0b1db03fe0b9b9b,0xf532df0e0b021df1,0x2df1402df4c1df38,0xbc33df0b0b109f2e,0xb10d0df523df10e0,0xf14b2e0bc62df2e0,0x33df0b0b119fae2d,0xb196fc23df10e0be,0xf1df2e0be92df2e0,0xb11ec2df2e11e0b7,0xb7d2df0b6d2df0e0,0xb0bea1df0b9b2e0,0xb1db00fe0bf33df,0x632df0e0b121df1e,0x1502df5c1df8b2df,0x4c11e0b1c7f3e2df,0x2df2e0b0e4c833df,0xdfbe2df14b2e0bd6,0xe0b0e4c11e0b1a91,0xb8f1df2e0bf92df2,0xe0b11fc2df2e11e0,0xee0b9b2e0b8d2df0,0x1e0b4c0b0b2e4c]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 41 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 41) (nx := stop_x_9) (decHints stop_P 60 [0xfa3fd1fc1f14fd2f,0xa0f03f8cc2f82ff1,0xf43f4cf0f85f4c8c,0x2ff2f34fc3f10f22,0x4c8c81f68f8cb2f9,0xf51fe5f4c31f95f,0x4c8c91fb5f8c93f2,0xf13f24f4c41f04f,0xf8c4c8cb3f4c54f3,0x1f4c01f4c72f8c02,0x2]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 506469445413631812
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 15) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127521__k13

theorem PEqualNP.Outside.V_meta_127521__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506469445413631812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506469445413631812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127521__k13.upper, PEqualNP.Outside.V_meta_127521__k13.lower⟩
