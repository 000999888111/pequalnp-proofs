import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127076__k13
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 15914838024376868060
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18085043209519168250
def w4 : Nat := 3472328296227680304
def w5 : Nat := 17361641481138401520
def w6 : Nat := 18374966859414961920
def w7 : Nat := 1012762419733073422
def w8 : Nat := 17216961135462248174
def w9 : Nat := 723401728380766730
def w10 : Nat := 11574427654092267680
def w11 : Nat := 13889313184910721216
def w12 : Nat := 5787213827046133840
def w13 : Nat := 3617008641903833650
def w14 : Nat := 10127624197330734220
def w15 : Nat := 9838263505978427528
def w16 : Nat := 4919131752989213764
def w17 : Nat := 2459565876494606882
def w18 : Nat := 17506321826814554866
def w19 : Nat := 12153149036796881064
def w20 : Nat := 18229723555195321596
def w21 : Nat := 868082074056920076
def w22 : Nat := 17294086455919964160
def w23 : Nat := 1080880403494997760
def w24 : Nat := 11577242446809702570
def w25 : Nat := 18420003542893920160
def w26 : Nat := 6845575888801652480
def w27 : Nat := 18014673391583296000
def w28 : Nat := 70369817935872250
def w29 : Nat := 17364456273855836410
def w30 : Nat := 17316604797659443280
def w31 : Nat := 12295014589755599520
def w32 : Nat := 6147507294877799760
def w33 : Nat := 12249977906276641280
def w34 : Nat := 18422818335611355050
def w35 : Nat := 47851476196393130
def w36 : Nat := 6124988953138320640
def w37 : Nat := 18442521884633399280
def w38 : Nat := 67555025218437360
def w39 : Nat := 13902824189954408688
def w40 : Nat := 14699973487531969536
def w41 : Nat := 18432388630850633676
def w42 : Nat := 57421771435671756
def w43 : Nat := 3674993371882992384
def w44 : Nat := 18396359284067467084
def w45 : Nat := 18446462603027742720
def w46 : Nat := 16915778314696714944
def w47 : Nat := 17361376567555522560
def w48 : Nat := 12286007253059807872
def w49 : Nat := 18429010879589711808
def w50 : Nat := 18446674533894045888
def w51 : Nat := 5497853135693827148
def w52 : Nat := 17050888365133589664
def w53 : Nat := 11595820078744772844
def w54 : Nat := 17307597460963651632
def w55 : Nat := 12695841072718327856
def w56 : Nat := 5832250510525092080
def w57 : Nat := 13416428008381659696
def w58 : Nat := 4957412933946328268
def w59 : Nat := 71776119077928960
def w60 : Nat := 18374686483949813760
def w61 : Nat := 4919281870686178508
def w62 : Nat := 18422817605466914560
def w63 : Nat := 6125175870115086080
def w64 : Nat := 4539697694678990592
def w65 : Nat := 4557361348983324672
def w66 : Nat := 3526372316402430192
def w67 : Nat := 18389041707765399552
def w68 : Nat := 768438411859724970
def w69 : Nat := 922126094231669964
def w70 : Nat := 57646071807790284
def w71 : Nat := 12297641735351828480
def w72 : Nat := 14757170082422194176
def w73 : Nat := 11596945995831746800
def w74 : Nat := 264913582878960
def w75 : Nat := 6872211557990727680
def w76 : Nat := 5787125522518507520
def w77 : Nat := 12659337080509235200
def w78 : Nat := 5787390436101386480
def w79 : Nat := 11574515958619894000
def w80 : Nat := 6148820867675914240
def w81 : Nat := 17723336826295808240
def w82 : Nat := 12297917687000660730
def w83 : Nat := 18446650250148948650
def w84 : Nat := 17361553176610775200
def w85 : Nat := 17361464872083148880
def w86 : Nat := 18084954904991541930
def w87 : Nat := 187647121205930
def w88 : Nat := 18084767257870336000
def w89 : Nat := 275951648832250
def w90 : Nat := 17361652519204354810
def w91 : Nat := 18374967589559402410
def w92 : Nat := 18446727516610621680
def w93 : Nat := 1085086035472220160
def w94 : Nat := 14754017507706719424
def w95 : Nat := 8102099357864587376
def w96 : Nat := 17578658688232845552
def w97 : Nat := 18229710309516177648
def w98 : Nat := 8608472841084956784
def w99 : Nat := 18446742978492890880
def w100 : Nat := 3689292520605548544
def w101 : Nat := 9259542123273814144
def w102 : Nat := 280375465148160
def w103 : Nat := 17940362863843014904
def w104 : Nat := 578721382704613384
def w105 : Nat := 18446612720724707464
def w106 : Nat := 9838387132317104376
def w107 : Nat := 14757311369666396288
def w108 : Nat := 3689327842416599072
def w109 : Nat := 17072196900484849824
def w110 : Nat := 6872295447291972684
def w111 : Nat := 12948869965690413216
def w112 : Nat := 14757382013288497344
def w113 : Nat := 3689345503322124336
def w114 : Nat := 14178673876263027908
def w115 : Nat := 18229714724742558964
def w116 : Nat := 11574438692158220970
def w117 : Nat := 13889359544787725034
def w118 : Nat := 868260890725363374
def w119 : Nat := 3038287259199220266
def w120 : Nat := 4340410370284600380
def w121 : Nat := 17578605705516269760
def w122 : Nat := 11719107999768421026
def w123 : Nat := 9982943851654580874
def w124 : Nat := 18446726485818470400
def w125 : Nat := 18085041001905977592
def w126 : Nat := 17940365071456205562
def w127 : Nat := 9838301035402668714
def w128 : Nat := 8102064036053536848
def w129 : Nat := 1148435428713435120
def w130 : Nat := 1085350949055099120
def w131 : Nat := 12297828652328593920
def w132 : Nat := 17361640450346250240
def w133 : Nat := 1085102528146640640
def w134 : Nat := 15046755950319947984
def w135 : Nat := 17072280789786094828
def w136 : Nat := 18446639212082995360
def w137 : Nat := 18446687779573189836
def w138 : Nat := 225176545447116
def w139 : Nat := 18085032171453214960
def w140 : Nat := 14757245141270676548
def w141 : Nat := 17510262536618963712
def w142 : Nat := 18446475848706886668
def w143 : Nat := 12288259087233755784
def w144 : Nat := 17348130476094714048
def w145 : Nat := 1084258154755919628
def w146 : Nat := 17365019232399323388
def w147 : Nat := 17577817561837401072
def w148 : Nat := 2459715994191571626
def w149 : Nat := 3472540227093983472
def w150 : Nat := 18432387754677305088
def w151 : Nat := 3675217672255110912
def w152 : Nat := 12297791853048793224
def w153 : Nat := 17361588498421825728
def w154 : Nat := 1085099281151364108
def w155 : Nat := 13889366167627297008
def w156 : Nat := 18389322083230547712
def w157 : Nat := 14700029562624999168
def w158 : Nat := 1152640029898506240
def w159 : Nat := 13892690936171643084
def w160 : Nat := 723578337436019370
def w161 : Nat := 18442520853841248000
def w162 : Nat := 1081144286285725440
def w163 : Nat := 12297818344407081120
def w164 : Nat := 12297652773417781770
def w165 : Nat := 14757183328101338124
def w166 : Nat := 18379188984066604800
def w167 : Nat := 17294102948594384640
def w168 : Nat := 14757394382794312704
def w169 : Nat := 3689348595698578176
def w170 : Nat := 6148914326164296960
def w171 : Nat := 13455272147882261178
def w172 : Nat := 3722844848079385514
def w173 : Nat := 14747824963728362666
def w174 : Nat := 13871298511519137920
def w175 : Nat := 14954993707731570570
def w176 : Nat := 1083695196212432650
def w177 : Nat := 3708432819026329600
def w178 : Nat := 14738254668489084040
def w179 : Nat := 18446686903399861248
def w180 : Nat := 18398836449405684804
def w181 : Nat := 2497847057451721386
def w182 : Nat := 18226345803934399728
def w183 : Nat := 3746713415867891712
def w184 : Nat := 3684563667122271010
def w185 : Nat := 1128731879691390890
def w186 : Nat := 1083959766197927850
def w187 : Nat := 48131851661541290
def w188 : Nat := 14719114078010526788
def w189 : Nat := 13901135314323947754
def w190 : Nat := 14766965554206919918
def w191 : Nat := 13898320521606512864
def w192 : Nat := 13853283838127554624
def w193 : Nat := 13891565019084669128
def w194 : Nat := 18158790778715962368
def w195 : Nat := 3511172435728281786
def w196 : Nat := 18398876083363901520
def w197 : Nat := 17361377598347673840
def w198 : Nat := 13835269164735971328
def w199 : Nat := 9271364252687040682
def w200 : Nat := 17197820544983690922
def w201 : Nat := 17564306556793713600
def w202 : Nat := 18374910784321932288
def w203 : Nat := 14703351238792891404
def w204 : Nat := 18379132960513182732
def w205 : Nat := 18062524867779689130
def w206 : Nat := 8608349214746279936
def w207 : Nat := 14468034567615334600
def w208 : Nat := 17339123139398922400
def w209 : Nat := 14916149568230969088
def w210 : Nat := 13522827173100698538
def w211 : Nat := 9847833801217706154
def w212 : Nat := 6148895926524396612
def w213 : Nat := 3688504376926679856
def w214 : Nat := 12658122850304700330
def w215 : Nat := 6148909172203540560
def w216 : Nat := 18374950366740541440
def w217 : Nat := 14974412466062085324
def w218 : Nat := 13889326430589865164
def w219 : Nat := 18422724877122972330
def w220 : Nat := 48038393173158570
def w221 : Nat := 12297922840961417130
def w222 : Nat := 12297642465496268970
def w223 : Nat := 14771750482783227084
def w224 : Nat := 14699974363705298124
def w225 : Nat := 18446737480934750720
def w226 : Nat := 18394107449893519172
def w227 : Nat := 18446727516560093424
def w228 : Nat := 18446744069414584320
def w229 : Nat := 18446744072850505728
def w230 : Nat := 18446462602168762368
def w231 : Nat := 18412967080791375872
def w232 : Nat := 18446744073456906480
def w233 : Nat := 18446744072850558156
def w234 : Nat := 3435973836
def w235 : Nat := 6196671613727866880
def w236 : Nat := 18446744069427953868
def w237 : Nat := 4919337361663655748
def w238 : Nat := 18446744071709655244
def w239 : Nat := 12316782909945938124
def w240 : Nat := 1085102592318504960
def w241 : Nat := 9871608910517829632
def w242 : Nat := 12321567108377804800
def w243 : Nat := 6144316460593643332
def w244 : Nat := 13527405908887011328
def w245 : Nat := 17207315197258934784
def w246 : Nat := 18393901841219077188
def w247 : Nat := 9857254562875572428
def w248 : Nat := 13527611517561453312
def w249 : Nat := 12288258503118203392
def w250 : Nat := 18432183022176191692
def w251 : Nat := 4957618542620770252
def w252 : Nat := 18446462603011031040
def w253 : Nat := 18398611856975790080
def w254 : Nat := 14766740961777025194
def w255 : Nat := 17197782431443897344
def w256 : Nat := 18374779942438196480
def w257 : Nat := 12297642319467380872
def w258 : Nat := 18442505391958978800
def w259 : Nat := 4957412349830775876
def w260 : Nat := 18413248040372076424
def w261 : Nat := 18408462381651328768
def w262 : Nat := 9800113166905048832
def w263 : Nat := 12250071364765024000
def w264 : Nat := 18393826782370594816
def w265 : Nat := 280667522924356
def w266 : Nat := 13474975696904305408
def w267 : Nat := 13474770088229863424
def w268 : Nat := 4971692514797879296
def w269 : Nat := 18427602680072109824
def w270 : Nat := 4900196771185098496
def w271 : Nat := 4971767573646361668
def w272 : Nat := 12249978636421081770
def w273 : Nat := 13489125312045449216
def w274 : Nat := 18446538245991777484
def w275 : Nat := 18446744073692839680
def w276 : Nat := 4294901760
def w277 : Nat := 12250053549240676044
def w278 : Nat := 6196765072216249600
def w279 : Nat := 4294967040
def w280 : Nat := 14757170958595522764
def w281 : Nat := 6196766167432888320
def w282 : Nat := 4278255360
def w283 : Nat := 18422537230001766400
def w284 : Nat := 18446744073703915520
def w285 : Nat := 18374966859414896640
def w286 : Nat := 71777214294589440
def w287 : Nat := 18422818335611289600
def w288 : Nat := 3727573117447110656
def w289 : Nat := 48076068626287854
def w290 : Nat := 18374742559042843392
def w291 : Nat := 18398892597513093120
def w292 : Nat := 9857404096456984780
def w293 : Nat := 18446744073709486080
def w294 : Nat := 12321755120571187200
def w295 : Nat := 18394108034009071564
def w296 : Nat := 13474826163322893056
def w297 : Nat := 6149102338352152320
def w298 : Nat := 12297641736777957120
def w299 : Nat := 18432388046735081284
def w300 : Nat := 3675142905464404736
def w301 : Nat := 57571305017084108
def w302 : Nat := 14700011601071763114
def w303 : Nat := 57608834441325294
def w304 : Nat := 18398892232440938240
def w305 : Nat := 17207409531920646092
def w306 : Nat := 4957338167155622092
def w307 : Nat := 12297923206022496000
def w308 : Nat := 6148820870528106240
def w309 : Nat := 18446744072277895850
def w310 : Nat := 18374686482523750400
def w311 : Nat := 72057589754145450
def w312 : Nat := 71777214289019050
def w313 : Nat := 18446462601596108800
def w314 : Nat := 18374967953205537450
def w315 : Nat := 57421772576539852
def w316 : Nat := 18374966857988876800
def w317 : Nat := 71776120503992320
def w318 : Nat := 18374686483955384320
def w319 : Nat := 18446742978487320320
def w320 : Nat := 280376891211520
def w321 : Nat := 18446463479201071308
def w322 : Nat := 18389322297992282112
def w323 : Nat := 18432108255385485516
def w324 : Nat := 3689573990428311552
def w325 : Nat := 9847684267636293802
def w326 : Nat := 48001009777805482
def w327 : Nat := 4957562467527740620
def w328 : Nat := 18082217421685453040
def w329 : Nat := 12249790989299875840
def w330 : Nat := 18446744073692774400
def w331 : Nat := 14718964544429114436
def w332 : Nat := 17364467268972116730
def w333 : Nat := 18446744072837136384
def w334 : Nat := 18446462598749552640
def w335 : Nat := 18446744072850505932
def w336 : Nat := 18082228459751406330
def w337 : Nat := 18422818335611333290
def w338 : Nat := 47851476196436650
def w339 : Nat := 8574984534393648896
def w340 : Nat := 14757320200119158920
def w341 : Nat := 18374873400926579200
def w342 : Nat := 71776849222369450
def w343 : Nat := 9838338564826909900
def w344 : Nat := 14699749187159851008
def w345 : Nat := 57420895262343168
def w346 : Nat := 18374967735588290508
def w347 : Nat := 6124895494649937920
def w348 : Nat := 4278190080
def w349 : Nat := 12321754755499010730
def w350 : Nat := 18446744069431296000

def s0_T : Nat := 8536140394893047414
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16,32,64]
def s0_QM : List Nat := [1,8,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8602006544481023840
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[5,6,9,10,12],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,512,1024,4096]
def s1_QM : List Nat := [2,4,16,2048]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 5 4 16 69905 1048575 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 14033993530586874562
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,64,128]
def s2_QM : List Nat := [1,4,8,16,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w8,w5],[w9,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 15625477333024561368
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [8,16,128]
def s3_QM : List Nat := [2,4,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 6944656592455360608
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [32,64]
def s4_QM : List Nat := [2,4,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w10,w11],[w4,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w10,w2,w5],[w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 7449067447419692896
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true),(6148914691236517205,3,[2,1,3],false),(3689348814741910323,3,[2,0,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(2,3,2)]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[]),(3,[]),(0,[(2,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[5,6,8,9,10,13,14],[0,1,2,4,11,12,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,256,512,1024,8192,16384]
def s5_QM : List Nat := [1,2,4,16,2048,4096,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 7 7 127 7 7 128 4432676798593 562949953421311 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[4,1,2,7,5,0,3,6,8,12,11,9]]
def s5_d_3 : List (List Nat) := [[w13,w0,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [5]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w2,w8,w5,w6],[w0,w2,w5,w3,w6],[w4,w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 7 [121660193]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 22 [12871851791226052913,1138761760]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 8970181431921507452
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64]
def s6_QM : List Nat := [1,2,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,3,1]]
def s6_d_1 : List (List Nat) := [[w14,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w15,w2,w5],[w16,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8935278002225314816
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[10,11,12,13,14],[2,3,4,8,9,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1024,2048,4096,8192,16384]
def s7_QM : List Nat := [4,8,16,256,512,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 5 6 64 17043521 1073741823 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2016]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 18068717411758045888
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [64,128,2048,4096]
def s8_QM : List Nat := [4,8,16,32,256]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 4 5 32 33825 1048575 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8680820740569200760
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,32,64]
def s9_QM : List Nat := [2,4,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,2,5]]
def s9_d_1 : List (List Nat) := [[w15,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w15,w0,w5],[w15,w5],[w17,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 3 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 3) (nx := s9_x_2) (decHints s9_P 5 [274960]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6365935209750747224
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,16,64]
def s10_QM : List Nat := [1,2,4,32,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w0,w18],[w19,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w15,w0,w5],[w17,w0,w5],[w0,w5,w20],[w21,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8391460049216894068
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,32,64]
def s11_QM : List Nat := [1,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 3 4 2 4 85 255 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 6674436491581611168
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,4,[3,1,2],false),(18374966859414961920,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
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
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(0,0,2),(0,1,2)]),(1,[(0,0,2)]),(2,[]),(0,[]),(1,[]),(1,[(0,1,2)]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,7,10,11,12],[0,1,2,3,4,6,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,128,1024,2048,4096]
def s12_QM : List Nat := [1,2,4,8,16,64,256,512,8192,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 8 8 1023 5 10 1024 1100586419201 1125899906842623 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[5,3,0,4,2,8,9,10,7,1,6]]
def s12_d_3 : List (List Nat) := [[w10,w2,w22,w6],[w23,w10,w2,w6],[w24,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 3 [658]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 3 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w10,w2,w5,w6],[w0,w2,w22,w5,w6],[w23,w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 3) (nx := s12_x_3) (decHints s12_P 22 [240470074641748290,6489882]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 16 [7160163757678989792,1928]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 6503297094361569856
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,4,[0,3,2],false),(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,9,11,12],[0,1,2,3,4,5,7,8,10,13,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,512,2048,4096]
def s13_QM : List Nat := [1,2,4,8,16,32,128,256,1024,8192,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 12 12 2047 4 11 2048 8594130945 17592186044415 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,2,16,12,13,14,15,17,18,19,20,0,1,4,5,6],[7,8,9,10,11,21,22,23]]
def s13_d_3 : List (List Nat) := [[w0,w2,w5,w25],[w26,w0,w2,w5],[w0,w2,w5,w27],[w28,w0,w2,w5],[w9,w12,w2,w6],[w0,w2,w29,w6],[w0,w2,w30,w6],[w31,w2,w5,w6],[w32,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [6923]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 9 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w10,w0,w2,w5,w6],[w0,w2,w5,w3,w6],[w9,w0,w2,w5,w6],[w12,w0,w2,w5,w6],[w33,w0,w2,w5,w6],[w0,w2,w5,w6,w34],[w35,w0,w2,w5,w6],[w36,w0,w2,w5,w6],[w0,w2,w22,w5,w6],[w0,w2,w5,w6,w37],[w38,w0,w2,w5,w6],[w23,w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 42 [81348473283166977,6557605575637678891,10016304709228915457,155]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 12 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 12) (nx := s13_x_4) (decHints s13_P 27 [16183811040197214464,917532257126776850]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 4598245383201636304
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[]),(0,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,7,8,11,12,13],[0,2,3,5,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,128,256,2048,4096,8192]
def s14_QM : List Nat := [1,4,8,32,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 63 6 6 64 1090785345 68719476735 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s14_d_3 : List (List Nat) := [[w0,w39,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [4]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w40,w2,w5,w6],[w0,w2,w5,w6,w41],[w42,w0,w2,w5,w6],[w43,w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 12 [108920909604098]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 20 [4472074567457571328,31561843]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 17618350576968463488
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[7,10,12,13,14],[2,3,5,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [128,1024,4096,8192,16384]
def s15_QM : List Nat := [4,8,32,64,256,512,2048]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 5 7 128 270549121 34359738367 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 8592999207785232192
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [64,512,1024]
def s16_QM : List Nat := [4,16,32,128,2048]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 31 3 5 32 1057 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 6895081949609607296
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,4,2,3],false) := mkSlice (w := 2) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (18446462603027742720,6,[1,0,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (264913582878960,4,[0,3,1],false) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (9838263505978427528,4,[3,4,2],false) := mkSlice (w := 3) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SliceProp true s17_R s17_T (17361376567555522560,4,[1,0,3],true) := mkSlice (w := 20) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SliceProp true s17_R s17_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(14757395258967641292,6,[0,4,2,3],false),(17361641481138401520,6,[0,3,1,4],false),(12297829382473034410,6,[3,1,2,4],false),(67555025218437360,3,[1,0,4],false),(225176545447116,4,[0,3,2],false),(18446462603027742720,6,[1,0,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(264913582878960,4,[0,3,1],false),(3689292520605548544,4,[0,2,3],false),(9838263505978427528,4,[3,4,2],false),(18374966859414961920,4,[0,2,1,4],false),(17361376567555522560,4,[1,0,3],true),(14757170082422194176,4,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(3,[]),(1,[(0,2,3),(0,0,2)]),(2,[(3,1,2)]),(4,[]),(5,[(0,0,2),(0,1,2)]),(0,[(0,0,2)]),(6,[]),(7,[(0,0,1)]),(1,[]),(6,[(0,0,2)]),(8,[]),(1,[(3,0,2)]),(2,[(1,1,2),(0,4,0)]),(9,[(0,0,2)]),(2,[(1,1,2),(1,2,3)]),(6,[(0,0,2),(1,4,3)]),(7,[]),(10,[]),(11,[]),(2,[(1,0,1)]),(3,[(2,0,2)]),(6,[(0,1,2)]),(5,[(0,0,2)]),(9,[]),(3,[(3,0,2)]),(1,[(0,0,3)]),(3,[(3,1,2)]),(2,[(2,0,1)]),(12,[]),(6,[(3,1,3)]),(3,[(3,0,3)]),(1,[(2,0,3)]),(6,[(1,1,3)]),(3,[(2,0,3)]),(2,[(1,1,2)]),(2,[(1,2,3)]),(2,[(0,0,2)]),(6,[(3,1,2)]),(6,[(0,1,3)]),(6,[(2,1,3)]),(6,[(3,0,2)]),(13,[]),(1,[(0,2,3)]),(3,[(0,0,2)]),(1,[(2,2,3)]),(3,[(0,2,3)]),(3,[(0,0,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,14,20,21,23,24,25,26,27,28,30],[3,4,5,6,8,10,11,12,15,16,17,19,22,29,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,16384,1048576,2097152,8388608,16777216,33554432,67108864,134217728,268435456,1073741824]
def s17_QM : List Nat := [8,16,32,64,256,1024,2048,4096,32768,65536,131072,524288,4194304,536870912,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 50 50 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[13,0,2,19,11,3,6,9,26,1,12,21,25,24,30,31],[5,22,8,34,37,51,28,50,17,18,58,52,60,63,10,14],[20,54,56,57,29,61,62,38,45,88,53,55,59,33,64,66],[67,43,46,4,7,15,27,39,40,41,65,68,69,42,70,81],[85,44,47,48,16,23,32,35,36,71,72,73,74,75,76,77],[78,79,80,82,83,84,86,87,49,89]]
def s17_d_4 : List (List Nat) := [[w26,w2,w5,w44,w45],[w0,w46,w47,w6,w45],[w48,w5,w6,w49,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [1]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w10,w2,w5,w6,w44,w45],[w51,w26,w2,w5,w6,w45],[w10,w2,w52,w5,w6,w45],[w10,w53,w2,w5,w6,w45],[w10,w2,w54,w6,w45],[w0,w55,w5,w6,w45],[w56,w0,w2,w47,w6,w45],[w0,w46,w5,w6,w45],[w33,w0,w11,w47,w6,w45],[w0,w57,w5,w6,w45],[w35,w0,w11,w47,w6,w45],[w48,w11,w5,w6,w49,w45],[w48,w11,w5,w6,w45],[w0,w5,w6,w49,w50]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 69 [6563241699383679435,8624693907714837857,7384684488783126844,12471814354771184145,12817539336301514513,16999700854680247070,0]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 14 = s17_d_5.length := rfl
def s17_d_6_0 : List (List Nat) := [[w15,w0,w2,w22,w5,w6,w45],[w38,w15,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w25,w45],[w26,w0,w2,w5,w6,w45],[w51,w10,w2,w5,w6,w45],[w10,w2,w5,w6,w25,w45],[w26,w10,w2,w5,w6,w45],[w10,w40,w2,w5,w6,w45],[w42,w10,w2,w5,w6,w45],[w58,w0,w5,w6,w45],[w56,w0,w2,w5,w6,w45],[w33,w0,w11,w5,w6,w45],[w4,w33,w0,w5,w6,w45],[w33,w0,w2,w47,w5,w6,w45],[w59,w33,w0,w2,w5,w6,w45],[w0,w2,w30,w5,w6,w45],[w35,w0,w11,w5,w6,w45],[w35,w4,w0,w5,w6,w45],[w35,w0,w2,w22,w5,w6,w45],[w35,w0,w2,w47,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 14) (nx := s17_x_5) (decHints s17_P 437 [12913281065689691587,7740391594744225334,8084846598706381121,2472832515096011271,3906373563702510389,2067524023666417251,12335697175058787078,7053599302032626099,2696367074865539939,1842313107786969893,4229727441514615333,10511736619846022710,11065628725916295713,2454902915764172433,76045594005363474,3580837923585646992,16362390389339119902,7292320133478358629,2473374790162932565,16588553908225341189,2746660041579194305,1590076405819904354,5062563555979235681,2478024793633044934,9345362948063232278,9348083024331289779,3725008315474064173,168079266061489174,12836317636181864567,4259866571631624467,4280188453997190161,10055149321240787746,3797470631458913083,114800]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w35,w0,w2,w5,w60,w6,w45],[w61,w0,w5,w6,w45],[w0,w2,w5,w6,w62,w45],[w63,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w49,w45],[w64,w0,w2,w5,w6,w45],[w65,w0,w2,w5,w6],[w0,w11,w5,w6,w49,w45],[w64,w0,w11,w5,w6,w45],[w0,w11,w5,w6,w50],[w65,w0,w11,w5,w6],[w0,w11,w47,w6,w45],[w66,w0,w2,w5,w6,w45],[w0,w2,w54,w5,w6,w45],[w0,w2,w5,w6,w67],[w42,w0,w2,w22,w5,w6,w45],[w68,w0,w2,w22,w5,w6,w45],[w69,w0,w2,w22,w5,w6,w45],[w38,w0,w2,w22,w6,w45],[w70,w0,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 14) (nx := s17_x_5) (decHints s17_P 409 [2167322265980201999,3475055282632929760,3603447136064468339,91223548264665091,3475951209709514786,6004155035897896451,7215928950333747537,8575155241404183019,4765971776136238384,7354766736082038801,16149367167095148512,14609986914466405907,14893792512226049563,78956214695342354,11534072843429875882,1623092336342930950,2072748351786372174,11586649960091816641,16248425871481375242,2162256690557304321,554443855280217723,720725166790804542,1239988575328674382,6951029095036699748,6004161997151036129,16232578430423975345,8575491549285455281,2167322265560069552,340496829074249696,2171898721484495681,16145406731042808064,232791574]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := (s17_d_6_0 ++ s17_d_6_1)
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append s17_l_6_0 s17_l_6_1)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 40 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w15,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45],[w10,w2,w5,w6,w45],[w12,w2,w5,w6,w45],[w33,w0,w2,w5,w6,w45],[w35,w0,w2,w5,w6,w45],[w71,w0,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w45],[w0,w11,w5,w6,w45],[w4,w0,w5,w6,w45],[w0,w40,w2,w5,w6,w45],[w42,w0,w2,w5,w6,w45],[w0,w72,w2,w5,w6,w45],[w0,w2,w22,w5,w6,w45],[w38,w0,w2,w5,w6,w45],[w0,w2,w47,w5,w6,w45],[w0,w2,w5,w60,w6,w45],[w59,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 40) (nx := s17_x_6) (decHints s17_P 942 [3700888184980525540,248669068862895555,16515514790277632996,16775253087397757249,3842999036641759829,3978705144755981363,5993818581716259664,4478077030425252693,12875894865569812881,8948884823066514178,10421252074747474611,2586476527480613163,1495278728312137189,2176704328575770144,3617009739788141380,6003359013506733340,12784242965675397934,16625912898031131595,6004379043337429697,15214042668461146931,3667341265952003423,15614326585352860389,70001005197101845,4260673189282777915,2176774685561238287,2531924456724710212,16501737914073559811,1432238663528539441,3557405963066650907,1432728402259947857,2238590161334112286,511001396298846481,4918263129575726849,2895291473182344257,15108519165151584286,2239449086611296276,1093854773618276869,2730346736431144484,493637411991764030,1375026222507820514,1230631267431685701,8174316191433560594,7502543860516787201,3553710854155830888,4920498230351959060,16474712869606723841,16434448767431717138,9635551507093976086,2181152914591180891,2305921357589648352,16456416922828988448,14654275445545624577,7183792798766587100,5425436777325674021,7197392241089692000,3369260645326589916,17014071658422140958,13070302639876473826,13985436836312069712,18063945851188813358,6967269001681899376,435454312593011888,6967076195236072267,5778206491180906496,16681598068670514146,2598339645117038593,11014800574363694,514106220789892272,361218191841264103,16149475266574378243,1983344025042698310,16149908409245660808,361132732012458099,144116304834462469,16177406742204674050,9502628692228232147,3347265369427968440,11888]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 18 = s17_d_7.length := rfl
def s17_d_8 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 18) (nx := s17_x_7) (decHints s17_P 44 [7853242357179040971,4778240887882535125,2505255644781878301,26308346087723581]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 8603132461567997796
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,5,8,9,10,12],[0,1,3,4,7,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,32,256,512,1024,4096]
def s18_QM : List Nat := [1,2,8,16,128,2048]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 6 6 64 1090785345 68719476735 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 8946537173095054376
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[1,2,0],false),(17361641481138401520,3,[1,0,3],false),(14757395258967641292,3,[2,0,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[1]],[3,5,10,12,14],[1,2,4,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,1024,4096,16384]
def s19_QM : List Nat := [2,4,16,64,128,256,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 7 7 127 5 7 128 270549121 34359738367 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,6,4,2,8,0,3,5,7,10,11,9]]
def s19_d_3 : List (List Nat) := [[w14,w0,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [5]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w15,w0,w2,w5,w6],[w16,w0,w2,w5,w6],[w0,w11,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 7 [24389168]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 23 [2381052768370114840,8623554817]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 6908627245672194016
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,3,1],false) := mkSlice (w := 4) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,3,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(0,[(3,0,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,9,10,12,14],[1,2,3,4,13,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,512,1024,4096,16384]
def s20_QM : List Nat := [2,4,8,16,8192,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 6 6 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s20_d_3 : List (List Nat) := [[w73,w0,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [4]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w33,w0,w2,w5,w6],[w0,w2,w5,w6,w34],[w35,w0,w2,w5,w6],[w36,w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 12 [108928994247968]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 17 [6773987265814274784,123138]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 8607636129915893620
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,16,32,256,512]
def s21_QM : List Nat := [1,2,8,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 5 4 16 69905 1048575 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 6867691053371027616
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,6,[2,1,0,4],false) := mkSlice (w := 0) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (17361641481138401520,5,[4,0,1,3],false) := mkSlice (w := 4) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (18446462603027742720,4,[2,0,1,3],false) := mkSlice (w := 16) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,6,[2,1,0,4],false),(3674993371882992384,4,[0,2,4],false),(14699973487531969536,4,[0,2,4],false),(3689348814741910323,6,[0,2,4,3],false),(14757395258967641292,6,[0,3,2,4],false),(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,5,[4,0,1,3],false),(18446462603027742720,4,[2,0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,2,3),(3,4,0)]),(1,[(3,0,1),(3,3,2)]),(2,[(3,0,2),(3,3,1)]),(1,[(3,0,2),(3,3,1)]),(0,[(3,2,3),(0,0,2)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(3,[]),(4,[]),(5,[]),(6,[(1,1,3)]),(4,[(0,0,2),(1,0,1)]),(3,[(0,0,1),(1,0,3)]),(6,[]),(1,[(3,0,2)]),(4,[(2,2,3),(0,0,2)]),(3,[(3,0,1),(3,4,2)]),(4,[(3,0,2),(1,0,1)]),(3,[(3,0,1),(1,0,3)]),(0,[]),(1,[(3,0,1)]),(0,[(2,2,3)]),(3,[(1,0,3),(3,0,2)]),(4,[(0,0,3),(1,0,1)]),(3,[(0,0,2),(1,0,3)]),(1,[(0,0,2)]),(3,[(1,0,3)]),(4,[(1,0,1)]),(4,[(1,0,1),(3,0,3)]),(3,[(3,0,2),(1,4,1)]),(4,[(3,0,3),(1,4,2)]),(3,[(3,0,2),(3,4,1)]),(4,[(3,0,3),(3,4,2)]),(1,[]),(7,[]),(4,[(0,0,2)]),(3,[(0,0,1)]),(4,[(3,0,2)]),(3,[(3,0,1)]),(0,[(2,0,2)]),(3,[(3,0,2)]),(4,[(0,0,3)]),(3,[(0,0,2)]),(4,[(1,0,3)]),(3,[(1,0,2)]),(0,[(1,2,3)]),(4,[(3,0,3)]),(0,[(3,2,3)]),(4,[(0,2,3)]),(3,[(0,1,2)]),(0,[(0,0,3)]),(4,[(2,2,3)]),(3,[(2,1,2)]),(0,[(2,0,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,7,12,14,17,18,19,22,24,25,28,30],[1,2,4,6,8,9,10,16,20,21,23,29])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,128,4096,16384,131072,262144,524288,4194304,16777216,33554432,268435456,1073741824]
def s22_QM : List Nat := [2,4,16,64,256,512,1024,65536,1048576,2097152,8388608,536870912]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 54 54 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[9,13,7,19,34,8,33,26,0,10,54,14,57,17,2,5],[56,58,22,27,40,55,60,61,62,3,11,20,59,28,63,64],[65,31,32,37,46,18,21,25,38,48,49,6,12,23,24,35],[66,67,68,69,41,42,43,44,51,52,1,4,15,16,29,30],[36,39,70,45,71,72,73,74,75,76,47,77,50,78,53]]
def s22_d_3 : List (List Nat) := [[w74,w75,w2,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w75,w2,w5,w34,w45],[w74,w75,w0,w2,w6],[w74,w10,w2,w34,w45],[w76,w2,w5,w34,w45],[w77,w2,w5,w34,w45],[w78,w2,w5,w34,w45],[w79,w0,w2,w34,w45],[w80,w2,w81,w34,w45],[w80,w79,w2,w34,w45],[w79,w2,w5,w34,w45],[w79,w2,w34,w45],[w82,w2,w5,w34,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 22 [70064437113555624,4268019691583912939,539627]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 12 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w75,w0,w2,w5,w6,w45],[w10,w2,w5,w34,w45],[w80,w10,w2,w5,w6,w45],[w74,w10,w0,w2,w6,w45],[w76,w0,w2,w5,w6,w45],[w0,w77,w2,w5,w6,w45],[w12,w0,w2,w5,w34,w45],[w12,w2,w5,w34,w45],[w12,w71,w2,w5,w6,w45],[w12,w80,w2,w5,w6,w45],[w71,w2,w5,w34,w45],[w0,w2,w5,w34,w45,w83],[w80,w0,w2,w5,w34,w45],[w80,w2,w5,w34,w45],[w0,w2,w47,w5,w34,w45],[w74,w0,w2,w5,w34,w45],[w78,w0,w2,w5,w6,w45],[w0,w2,w84,w5,w6,w45],[w0,w2,w85,w5,w6,w45],[w80,w0,w2,w81,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 12) (nx := s22_x_4) (decHints s22_P 104 [13402941807959713874,2284936434482794975,17776191905474459659,13164500204531755808,12757619745176079042,4408314900663500802,10049984310822055229,14635340320992316345,8897753868172803291,13225671060145179436,223768050987461]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w80,w79,w0,w2,w6,w45],[w79,w0,w2,w5,w6,w45],[w79,w0,w2,w6,w45],[w0,w2,w5,w86,w6,w45],[w0,w82,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 12) (nx := s22_x_4) (decHints s22_P 22 [14323632379438548673,14395406462397167303,33365]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 25 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w10,w0,w2,w5,w6,w45],[w12,w0,w2,w5,w6,w45],[w0,w2,w5,w34,w45],[w71,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w83],[w87,w0,w2,w5,w6,w45],[w80,w0,w2,w5,w6,w45],[w0,w2,w47,w5,w6,w45],[w74,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 25) (nx := s22_x_5) (decHints s22_P 324 [7350736755103171089,1154293354209489664,13021507414531964945,5913537546805924084,10096019691922460709,917345713211018283,14828317061407509707,12725677724261644493,7880461265564548283,7595714995308508135,6147448683896559997,3460559153273045536,21616457389480707,14825178917641191488,14825086585884118876,1448205610009117252,153216189984695139,289127605024198417,14205086729102935118,18162754630128969049,13382938888540917712,4679504680814236613,17365014420603509824,17028763378167230465,4747135281405951228,4766028125471645441,10165115693856679473,300460055319327]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (decHints s22_P 36 [3869501037163455778,16308627968902241075,135985063204688725]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 17708423943926379968
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [64,128,1024,8192,16384]
def s23_QM : List Nat := [4,16,2048]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 18326552424675081812
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,16,512]
def s24_QM : List Nat := [1,2,8,256]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 3 4 16 273 4095 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 17690409270534796672
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[7,8,13],[2,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [128,256,8192]
def s25_QM : List Nat := [4,8,32,64,512]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 31 3 5 32 1057 32767 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 18444586011556599104
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s26_B s15_B s15_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,4,3],false),(71777214294589695,5,[0,1,4,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,8,10,12,19,20,21,23,24,25],[2,3,4,7,9,13,16,17,18])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,256,1024,4096,524288,1048576,2097152,8388608,16777216,33554432]
def s26_QM : List Nat := [4,8,16,128,512,8192,65536,131072,262144]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[3,0,1,2,4,5,6,7,8,9,10,11]]
def s26_d_4 : List (List Nat) := [[w0,w2,w5,w88,w6],[w89,w0,w2,w5,w6],[w0,w2,w90,w6,w45],[w0,w2,w5,w91,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w2,w5,w3,w6,w45],[w9,w0,w2,w5,w6,w45],[w71,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w83],[w87,w0,w2,w5,w6,w45],[w80,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w92],[w93,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 14 [9308496412693537]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 8 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 8) (nx := s26_x_5) (decHints s26_P 40 [1839546588398293537,14093617371157010,2061772664835]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 8608461639810246208
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,6,[0,2,1,3],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,6,[0,2,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,9,10,13,17,18,20,24],[1,2,4,5,7,8,19])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,512,1024,8192,131072,262144,1048576,16777216]
def s27_QM : List Nat := [2,4,16,32,128,256,524288]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 8 7 128 567382630219905 72057594037927935 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [135136]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 9186357512620507004
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s28_QM : List Nat := [1,2,128,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 10 4 16 73300775185 1099511627775 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1504]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9187198106440006656
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[10,11,12,13,14,18,19,20,21,22,24],[2,3,4,8,15,23])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [1024,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,16777216]
def s29_QM : List Nat := [4,8,16,256,32768,8388608]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 11 6 64 1171221845949812801 (ofL [1152921504606846975,63]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [992]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 4466793476670700800
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s30_B s19_B s19_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,6,[3,1,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[8,10,11,12,13,16,19,21,22],[0,3,5,9,14,15,17,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [256,1024,2048,4096,8192,65536,524288,2097152,4194304]
def s30_QM : List Nat := [1,8,32,512,16384,32768,131072,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [118752]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 18398858422458376256
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[6,13,14,15,18,20,22],[2,4,7,9,23])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [64,8192,16384,32768,262144,1048576,4194304]
def s31_QM : List Nat := [4,16,128,512,8388608]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 31 7 5 32 1108378657 34359738367 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_4 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 7451037772257126240
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s32_B s5_B s5_L (by decide +kernel)
def s32_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[5,6,8,9,10,16,17,18],[1,2,4,11,12,19,20])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,64,256,512,1024,65536,131072,262144]
def s32_QM : List Nat := [2,4,16,2048,4096,524288,1048576]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 8 7 128 567382630219905 72057594037927935 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [131040]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 6917634582367985664
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s33_B s4_B s4_L (by decide +kernel)
def s33_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[13,14],[5,6,9,10,12,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [8192,16384]
def s33_QM : List Nat := [32,64,512,1024,4096,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 2 6 64 65 4095 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2784]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 10484539913901478272
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s34_B s2_B s2_L (by decide +kernel)
def s34_Z : List SliceD := [(17361641481138401520,4,[3,0,1],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[7,8,12,15],[0,3,4,5,6,9,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [128,256,4096,32768]
def s34_QM : List Nat := [1,8,16,32,64,512,1024,2048,8192,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 1023 4 10 1024 1074791425 1099511627775 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1504]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 4608599140605429888
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (14757395258967641292,6,[2,3,0,4],false) := mkSlice (w := 2) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (18374966859414961920,4,[2,1,0,4],false) := mkSlice (w := 8) s35_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (281470681808895,5,[2,3,0,1],false) := mkSlice (w := 0) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[2,3,0,4],false),(18374966859414961920,4,[2,1,0,4],false),(281470681808895,5,[2,3,0,1],false),(18446462603027742720,5,[2,3,1,0],true),(1085102592571150095,4,[0,1,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2),(1,1,2)]),(2,[(1,0,1),(0,0,1)]),(3,[]),(1,[(0,1,2)]),(1,[]),(2,[]),(2,[(0,0,1)]),(1,[(2,1,2)]),(4,[]),(5,[]),(6,[]),(1,[(1,1,2)]),(2,[(1,0,1)]),(2,[(2,0,1)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[2]],[7,11,16,18,21,22,25,26,28],[0,3,5,6,9,10,12,15,17,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [128,2048,65536,262144,2097152,4194304,33554432,67108864,268435456]
def s35_QM : List Nat := [1,8,32,64,512,1024,4096,32768,131072,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 15 15 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[5,0,6,9,10,11,3,4,8,13,16,1,2,15,17,14],[7,12,20]]
def s35_d_5 : List (List Nat) := [[w68,w2,w5,w6,w45],[w0,w2,w22,w37,w45],[w0,w94,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 10 [27333179137002257]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 3 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w0,w2,w22,w5,w6,w45],[w0,w2,w5,w6,w37,w45],[w38,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 3) (nx := s35_x_5) (decHints s35_P 80 [6566563198790993671,7715125015660795922,2748923889673932896,36948218538449429,9814543590918660696,22353077]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 3 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 3) (nx := s35_x_6) (decHints s35_P 16 [4915595130475261408,214067]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 18437156336608079872
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s36_B s23_B s23_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[12,13,14,20,23,24,25],[4,7,8,21])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4096,8192,16384,1048576,8388608,16777216,33554432]
def s36_QM : List Nat := [16,128,256,2097152]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 15 7 4 16 17895697 268435455 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 8608480331507922752
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s37_B s16_B s16_L (by decide +kernel)
def s37_Z : List SliceD := [(71777214294589695,4,[0,1,2,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,9,10,12,18,20],[2,3,4,7,11,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,512,1024,4096,262144,1048576]
def s37_QM : List Nat := [4,8,16,128,2048,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 63 6 6 64 1090785345 68719476735 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 15564677810327967744
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [2048,4096,16384]
def s38_QM : List Nat := [8,64,256,512,1024,8192]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 63 3 6 64 4161 262143 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w0,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 6177623674283840512
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s39_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (13889313184910721216,4,[0,4,3],false) := mkSlice (w := 6) s39_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (868082074056920076,4,[0,4,3],false) := mkSlice (w := 2) s39_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (1085086035472220160,4,[1,0,3],true) := mkSlice (w := 16) s39_B s2_B s2_L (by decide +kernel)
def s39_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false),(13889313184910721216,4,[0,4,3],false),(868082074056920076,4,[0,4,3],false),(361700864190383365,3,[1,3,4],false),(1085086035472220160,4,[1,0,3],true)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[10,12,14,17,20,23,24],[1,2,4,7,8,13,18,22,25,29])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [1024,4096,16384,131072,1048576,8388608,16777216]
def s39_QM : List Nat := [2,4,16,128,256,8192,262144,4194304,33554432,536870912]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 5 5 1023 7 10 1024 1154048505100108801 (ofL [1152921504606846975,1023]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[1,0,2,4,3,5,6,7]]
def s39_d_4 : List (List Nat) := [[w16,w36,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 1 = s39_d_4.length := rfl
def s39_d_5 : List (List Nat) := [[w16,w0,w5,w6,w45],[w0,w2,w5,w6,w34,w45],[w36,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := levelStep_fast (nl := 1) (nx := s39_x_4) (decHints s39_P 17 [2315413318443065601,80]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 3 = s39_d_5.length := rfl
def s39_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 3) (nx := s39_x_5) (decHints s39_P 39 [3779756088225759233,72340172822282548,129656807456]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 8970178700322306560
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,8,12),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s40_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (18446462603027742720,4,[0,1,2],false) := mkSlice (w := 16) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s40_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s40_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (1080880403494997760,3,[4,1,0],false) := mkSlice (w := 8) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (723401728380766730,3,[4,1,3],false) := mkSlice (w := 1) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s40_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s40_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (2459565876494606882,3,[4,2,3],false) := mkSlice (w := 1) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_11 : SliceProp true s40_R s40_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_12 : SliceProp true s40_R s40_T (12249977906276641280,4,[4,1,2],true) := mkSlice (w := 9) s40_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_13 : SliceProp true s40_R s40_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s40_B s0_B s0_L (by decide +kernel)
def s40_Z : List SliceD := [(71776119077928960,4,[0,1,2],false),(280375465148160,4,[1,0,2],false),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,4,[0,1,2],false),(12297829382473034410,6,[1,2,4,3],false),(225176545447116,4,[0,2,3],false),(1080880403494997760,3,[4,1,0],false),(723401728380766730,3,[4,1,3],false),(6148914691236517205,4,[1,3,2,4],false),(47851476196393130,4,[1,2,4],false),(2459565876494606882,3,[4,2,3],false),(18374686483949813760,4,[0,1,2],false),(12249977906276641280,4,[4,1,2],true),(14699973487531969536,4,[0,2,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_13
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,1,2),(2,4,0)]),(4,[(3,2,3)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(4,[(1,1,2)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(11,[(0,0,2)]),(3,[(0,0,2)]),(0,[(0,0,1)]),(4,[(3,0,2)]),(11,[]),(4,[(1,2,3)]),(12,[]),(13,[]),(4,[(1,0,1)]),(4,[(1,0,2)]),(4,[(3,1,2)]),(4,[(2,1,2)]),(1,[(0,0,2)]),(4,[(1,0,2),(2,4,1)]),(13,[(1,1,2)]),(4,[(1,1,2),(1,2,3)]),(4,[(3,1,2),(1,2,3)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[9,11,12,13,14,18,19,20,21,22,26,27,28,29,30],[1,2,3,4,5,6,8,10,15,16,17,23,24,25,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [512,2048,4096,8192,16384,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s40_QM : List Nat := [2,4,8,16,32,64,256,1024,32768,65536,131072,8388608,16777216,33554432,2147483648]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 33 33 32767 15 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,35184372088831]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[1,5,2,4,23,8,11,0,22,12,10,3,7,9,21,28],[33,26,34,24,36,37,20,54,61,35,13,17,19,38,44,45],[46,47,48,49,50,53,60,94,95,116,40,41,42,43,52,58],[62,63,64,65,82,83,99,6,18,39,51,55,25,56,66,68],[69,71,74,75,76,77,78,79,80,81,27,92,93,96,100,101],[103,104,105,111,112,113,114,115,173,57,59,67,70,73,84,85],[86,87,88,91,97,98,102,106,107,110,31,15,72,89,90,29],[108,109,117,144,146,151,156,159,164,165,182,14,16,30,32,118],[119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134],[135,136,137,138,139,140,141,142,143,145,147,148,149,150,152,153],[154,155,157,158,160,161,162,163,166,167,168,169,170,171,172,174],[175,176,177,178,179,180,181]]
def s40_d_4 : List (List Nat) := [[w95,w0,w96,w6,w45],[w9,w15,w97,w6,w45],[w21,w15,w90,w6,w45],[w98,w0,w2,w5,w99],[w51,w2,w90,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 5 = s40_d_4.length := rfl
def s40_d_5_0 : List (List Nat) := [[w100,w101,w0,w5,w6,w45],[w102,w101,w0,w2,w5,w45],[w0,w2,w5,w103,w45,w99],[w102,w0,w2,w5,w103,w45],[w104,w0,w2,w5,w45,w99],[w102,w104,w0,w2,w5,w45],[w87,w95,w2,w5,w6,w45],[w95,w0,w72,w5,w6,w45],[w100,w95,w0,w5,w6,w45],[w102,w95,w0,w2,w5,w45],[w15,w0,w2,w5,w105,w99],[w9,w15,w5,w20,w6,w45],[w9,w21,w15,w5,w6,w45],[w9,w15,w72,w5,w6,w45],[w9,w100,w15,w5,w6,w45],[w9,w15,w2,w5,w45,w99],[w102,w9,w15,w2,w5,w45],[w21,w15,w33,w5,w6,w45],[w15,w2,w5,w90,w6,w45],[w87,w21,w15,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_0 : LevelN true s40_T 5 s40_d_5_0 := levelStep_fast (nl := 5) (nx := s40_x_4) (decHints s40_P 34 [15073560050390474871,13236452112326530492,68955358302482]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_1 : List (List Nat) := [[w21,w15,w0,w5,w45,w99],[w102,w21,w15,w0,w5,w45],[w15,w0,w5,w97,w6,w45],[w15,w0,w5,w96,w6,w45],[w98,w0,w2,w5,w6,w45],[w15,w0,w2,w5,w92,w99],[w106,w0,w2,w5,w6,w45],[w9,w51,w2,w5,w6,w45],[w102,w9,w10,w2,w5,w45],[w51,w33,w2,w5,w6,w45],[w87,w51,w2,w5,w6,w45],[w51,w0,w2,w5,w45,w99],[w102,w51,w0,w2,w5,w45],[w10,w0,w107,w5,w6,w45],[w108,w10,w0,w5,w6,w45],[w10,w2,w5,w90,w6,w45],[w10,w2,w90,w6,w45],[w0,w2,w109,w5,w6,w45],[w10,w0,w2,w97,w6,w45],[w110,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_1 : LevelN true s40_T 5 s40_d_5_1 := levelStep_fast (nl := 5) (nx := s40_x_4) (decHints s40_P 26 [13380497740618502582,358787854004595120,166077998100543]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_2 : List (List Nat) := [[w0,w111,w2,w5,w6,w45],[w10,w0,w112,w5,w6,w45],[w113,w10,w0,w5,w6,w45],[w100,w0,w114,w5,w6,w45],[w0,w114,w2,w5,w45,w99],[w102,w0,w114,w2,w5,w45],[w9,w0,w2,w97,w6,w45],[w9,w0,w112,w5,w6,w45],[w9,w113,w0,w5,w6,w45],[w9,w0,w2,w5,w92,w99],[w9,w93,w0,w2,w5,w99],[w0,w2,w5,w115,w6,w45],[w116,w2,w5,w90,w6,w45],[w0,w11,w2,w90,w6,w45],[w21,w0,w2,w90,w6,w45],[w21,w0,w2,w85,w6,w45],[w0,w117,w2,w5,w6,w45],[w118,w0,w2,w5,w6,w45],[w119,w100,w0,w5,w6,w45],[w119,w0,w2,w5,w45,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_2 : LevelN true s40_T 5 s40_d_5_2 := levelStep_fast (nl := 5) (nx := s40_x_4) (decHints s40_P 15 [1918537815544797715,235]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_3 : List (List Nat) := [[w102,w119,w0,w2,w5,w45],[w102,w21,w0,w11,w5,w45],[w120,w0,w5,w6,w45],[w0,w11,w5,w97,w6,w45],[w0,w11,w97,w6,w45],[w0,w11,w5,w121,w6,w45],[w0,w11,w5,w96,w6,w45],[w122,w0,w2,w5,w45,w99],[w102,w122,w0,w2,w5,w45],[w21,w120,w0,w5,w6,w45],[w21,w123,w5,w6,w45],[w21,w0,w2,w5,w6,w124],[w21,w0,w2,w5,w92,w99],[w0,w112,w5,w97,w6,w45],[w0,w2,w5,w125,w6,w45],[w0,w2,w5,w126,w6,w45],[w127,w2,w5,w126,w6,w45],[w128,w127,w2,w5,w6,w45],[w31,w2,w22,w5,w45],[w129,w0,w2,w5,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_3 : LevelN true s40_T 5 s40_d_5_3 := levelStep_fast (nl := 5) (nx := s40_x_4) (decHints s40_P 24 [15969800192662245650,528568840887312]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_4 : List (List Nat) := [[w130,w0,w2,w5,w6],[w131,w2,w132,w5,w45],[w131,w2,w132,w45],[w133,w0,w2,w132,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_4 : LevelN true s40_T 5 s40_d_5_4 := levelStep_fast (nl := 5) (nx := s40_x_4) (decHints s40_P 42 [792827056585868859,16149488130821500928,16179181664346316353,2953511089]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5 : List (List Nat) := ((s40_d_5_0 ++ s40_d_5_1) ++ (s40_d_5_2 ++ (s40_d_5_3 ++ s40_d_5_4)))
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := (LevelN_append (LevelN_append s40_l_5_0 s40_l_5_1) (LevelN_append s40_l_5_2 (LevelN_append s40_l_5_3 s40_l_5_4)))
def s40_x_5 := toC16 s40_d_5
set_option maxHeartbeats 0 in
theorem s40_n_5 : 84 = s40_d_5.length := by decide +kernel
def s40_d_6_0 : List (List Nat) := [[w101,w0,w2,w5,w6,w45],[w15,w0,w2,w5,w103,w6,w45],[w0,w2,w5,w103,w6,w45],[w104,w0,w2,w5,w6,w45],[w95,w15,w0,w2,w5,w6,w45],[w95,w0,w2,w5,w6,w45],[w15,w0,w2,w5,w6,w45,w105],[w9,w15,w2,w5,w6,w45],[w15,w33,w2,w5,w6,w45],[w87,w15,w2,w5,w6,w45],[w15,w0,w5,w20,w6,w45],[w21,w15,w0,w5,w6,w45],[w15,w0,w72,w5,w6,w45],[w100,w15,w0,w5,w6,w45],[w15,w0,w2,w5,w6,w45,w92],[w74,w15,w0,w2,w5,w6,w45],[w15,w0,w2,w5,w45,w99],[w102,w15,w0,w2,w5,w45],[w0,w2,w5,w18,w6,w45],[w0,w2,w134,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_0 : LevelN true s40_T 6 s40_d_6_0 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 461 [154529784315597493,10761961668746762101,12263742940103816539,2306574266379350321,13342806259761088368,4085550671238135848,5985656867280999185,5789098045657527569,18183659447607710389,3248099434676999437,7364277168422064427,14250730374640646877,312211892986234822,14152618352410230880,1229500360859995609,117354869872308186,3731427090948297681,5995297026459583249,11262541253916595001,10597835315285343641,15404897958358513660,3679739267209171357,1244134082864090899,2267439756189395996,1889646106830281278,12766866754610749721,14102478060758499600,4705439251806044439,1253709019684692404,76593271089597979,12759182361366698779,3544633319194435100,12921126471136715233,5841508547716887858,8461914535371489]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_1 : List (List Nat) := [[w21,w17,w0,w5,w6,w45],[w9,w10,w2,w5,w6,w45],[w10,w0,w2,w135,w5,w6,w45],[w51,w10,w0,w2,w5,w6,w45],[w51,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45,w136],[w75,w10,w0,w2,w5,w6,w45],[w10,w33,w2,w5,w6,w45],[w87,w10,w2,w5,w6,w45],[w10,w0,w2,w5,w20,w6,w45],[w21,w10,w0,w2,w5,w6,w45],[w10,w0,w72,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45,w137],[w138,w10,w0,w2,w5,w6,w45],[w100,w10,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45,w92],[w93,w10,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w45,w99],[w102,w10,w0,w2,w5,w45],[w0,w114,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_1 : LevelN true s40_T 6 s40_d_6_1 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 269 [3328464797494882603,10474727542141627238,2526859523165346753,11051196428376801792,1126920621079221613,601881910556558067,9655823189420103168,11574427413134193510,3952528139008144399,10055290369052027395,6201354539767099413,17300319668960298856,3940774311360679970,7739616259545723130,16191855078239714133,14102551326454448208,2316569330693192576,15066706506713275232,12804208777066820024,1020965486264955325,12875922185128063769,12161753091986]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_2 : List (List Nat) := [[w9,w0,w2,w5,w20,w6,w45],[w9,w21,w0,w2,w5,w6,w45],[w9,w0,w72,w2,w5,w6,w45],[w9,w0,w2,w5,w6,w45,w137],[w138,w9,w0,w2,w5,w6,w45],[w9,w100,w0,w2,w5,w6,w45],[w9,w0,w2,w5,w6,w45,w92],[w9,w93,w0,w2,w5,w6,w45],[w9,w0,w2,w5,w45,w99],[w102,w9,w0,w2,w5,w45],[w33,w0,w11,w2,w5,w6,w45],[w21,w33,w0,w2,w5,w6,w45],[w0,w2,w5,w139,w6,w45],[w78,w0,w2,w5,w6,w45],[w0,w2,w5,w62,w45],[w63,w0,w2,w5,w45],[w0,w140,w2,w5,w6,w45],[w0,w2,w5,w90,w6,w45],[w0,w2,w85,w5,w6,w45],[w87,w0,w11,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_2 : LevelN true s40_T 6 s40_d_6_2 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 305 [1374604642839925425,17710705300539745067,8175056630143527872,7811673396588718849,11376370900580904967,12949446968497092400,576655023985979674,9816584632189811840,4278454994044759453,122084338302720987,2369383449980046091,12232350750040348712,3602916948357378938,144148273069818624,2167886121159099168,3449790402463512123,16257461538246238240,10605785195720437249,15195551481869762597,3388600626497693375,10490624415378899716,229718815567662705,5877569926846221067,8453312584259819311,5978833560743751861,933]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_3 : List (List Nat) := [[w87,w21,w0,w2,w5,w6,w45],[w119,w0,w2,w5,w6,w45],[w21,w0,w11,w5,w6,w45],[w21,w0,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w45,w50],[w0,w11,w5,w20,w6,w45],[w0,w11,w72,w5,w6,w45],[w100,w0,w11,w5,w6,w45],[w0,w11,w2,w5,w6,w45,w92],[w0,w11,w2,w5,w45,w99],[w102,w0,w11,w2,w5,w6,w45],[w102,w0,w11,w2,w5,w45],[w19,w0,w2,w5,w6,w45],[w122,w0,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w45],[w21,w0,w2,w5,w141,w6,w45],[w21,w0,w2,w5,w6,w45,w142],[w21,w4,w0,w5,w6,w45],[w21,w0,w2,w22,w5,w6,w45],[w21,w23,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_3 : LevelN true s40_T 6 s40_d_6_3 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 294 [4441520059203400695,144151691316640085,9437621959244091511,1348016730706931743,2306424743529139281,5879736552708964624,4906069352133079733,10715384995252900833,15721941062989771233,4473271902015270427,76935328299373849,1518064935325731605,12754759574005027857,12773529065315500068,1225280141946646967,11003192273044029712,4947398873229426723,9870561557189089,3601359810036004610,2306424741909713951,510068040093729040,5859731448883059503,365356719353754641]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_4 : List (List Nat) := [[w21,w0,w2,w5,w6,w45,w92],[w74,w21,w0,w2,w5,w6,w45],[w21,w0,w2,w5,w45,w99],[w102,w21,w0,w2,w5,w6,w45],[w102,w21,w0,w2,w5,w45],[w123,w0,w2,w5,w6,w45],[w123,w2,w5,w6,w45],[w143,w2,w5,w6,w45],[w0,w2,w144,w5,w6,w45],[w145,w0,w2,w5,w6,w45],[w0,w2,w5,w146,w6,w45],[w0,w2,w54,w5,w6,w45],[w0,w2,w5,w147,w6,w45],[w0,w39,w2,w5,w6,w45],[w148,w0,w2,w5,w6,w45],[w0,w2,w5,w97,w6,w45],[w149,w0,w2,w5,w6,w45],[w0,w2,w5,w150,w45],[w151,w0,w2,w5,w45],[w152,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_4 : LevelN true s40_T 6 s40_d_6_4 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 366 [7398032235217096711,14123358873210409759,4906424490089858074,4620732937573368385,77067252241904321,5985621325125562385,13050886435400328499,6188274839852438194,16236028478871644971,2167885217449188936,77144018638622688,1306469645569622048,9817285414000525824,10097992405366840,4905003320427953666,1230436420995252736,3906346015243771920,2458420111856504833,2306505555485720609,17366146110100407088,10588559843112259424,9535094083744017,144148253740711426,2166759260087771168,145520372014252520,2162262312942177250,15201108906993385953,11605513667228992090,254276]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_5 : List (List Nat) := [[w0,w2,w153,w5,w6,w45],[w154,w0,w2,w5,w6,w45],[w127,w0,w2,w5,w6,w45],[w127,w2,w5,w6,w45],[w0,w2,w5,w96,w6,w45],[w0,w155,w2,w5,w6,w45],[w0,w2,w5,w156,w45],[w0,w157,w2,w5,w45],[w69,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w124],[w158,w0,w2,w5,w6],[w0,w2,w22,w5,w37,w45],[w31,w2,w5,w6,w45],[w38,w23,w0,w2,w5,w45],[w0,w159,w2,w5,w6,w45],[w160,w0,w2,w5,w6,w45],[w0,w2,w5,w161,w45],[w162,w0,w2,w5,w45],[w0,w2,w47,w5,w6,w92],[w163,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_5 : LevelN true s40_T 6 s40_d_6_5 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 391 [2585348766281444149,11761746449154507264,4539927629025841153,1238491964548137972,1167278928073932627,18022869010103781918,5755633403095612003,13627360118266994928,12921918183935181537,1233425547506344242,135492826080088544,136829900836439294,7340900455843095070,535961478730229299,2746674493121512806,16653789574670012902,2449966396955406883,16222564140793864715,17322500160527408737,3148061352686387329,16455597134383939614,2491039035626057217,81687349339251200,4950059898701472272,144156090423115812,2198285612187979827,166083146396080096,2162262312942177250,52636164634313185,16063415789952880,12819408049130307619,176]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_6 : List (List Nat) := [[w0,w112,w2,w5,w6,w45],[w0,w112,w5,w6,w45],[w113,w0,w5,w6,w45],[w0,w2,w5,w92,w99],[w164,w0,w2,w5,w6,w45],[w0,w165,w2,w5,w6,w45],[w74,w93,w0,w2,w5,w6],[w116,w0,w2,w5,w6,w45],[w116,w2,w5,w6,w45],[w0,w2,w5,w166,w45],[w0,w2,w167,w5,w45],[w93,w0,w2,w5,w99],[w102,w0,w2,w5,w45],[w131,w2,w5,w6,w45],[w0,w168,w5,w6,w45],[w169,w0,w5,w6,w45],[w0,w2,w132,w5,w6,w45],[w0,w2,w132,w6,w45],[w133,w0,w2,w5,w6,w45],[w133,w0,w2,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_6 : LevelN true s40_T 6 s40_d_6_6 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 410 [148619988433451321,16234094678348206112,13022049537849499284,13021896376665469300,1689259654755348852,1081424733250041009,16437595364353178840,16082177450121723409,1516317795209179897,1011920893855340319,792645676289798400,3470887270843351070,6192724603696054787,95019329148465639,16244853364880318481,2166759550892503122,11664608015096625011,11830852735979666027,2166319244761227371,145520372012155368,1288625436885918177,13681968792050196510,16166466150029393920,1864966051500924435,4264347993618374686,2183085245561979360,18302960946271617512,137392779050737920,1446784576691635454,2460375322103644644,16725881796313502688,8072612180234471425,16149912736022890208,8093500825011356241,2163748731631863776,83755492]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_7 : List (List Nat) := [[w102,w0,w2,w5,w99],[w131,w2,w5,w45,w99],[w170,w2,w5,w45,w99],[w0,w168,w5,w45,w99],[w169,w0,w5,w45,w99],[w0,w2,w132,w5,w45,w99],[w0,w2,w132,w45,w99],[w133,w0,w2,w5,w45,w99],[w133,w0,w2,w45,w99],[w0,w2,w5,w45,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6_7 : LevelN true s40_T 6 s40_d_6_7 := levelStep_fast (nl := 84) (nx := s40_x_5) (decHints s40_P 217 [16153955660590090210,16149488132700586307,17428943331188278194,4279655934634094769,13393738553019466678,9079793540377837056,1864502340379083236,52319292293832798,4614816340520757406,147212181083930945,13858948291186656512,2236087800713592846,13970178817367748108,12961431283982409230,8514626233106976,3318801433302335664,1062850276028727784,4279459650958393828,2801251741488741894,34]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6 : List (List Nat) := (((s40_d_6_0 ++ s40_d_6_1) ++ (s40_d_6_2 ++ s40_d_6_3)) ++ ((s40_d_6_4 ++ s40_d_6_5) ++ (s40_d_6_6 ++ s40_d_6_7)))
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := (LevelN_append (LevelN_append (LevelN_append s40_l_6_0 s40_l_6_1) (LevelN_append s40_l_6_2 s40_l_6_3)) (LevelN_append (LevelN_append s40_l_6_4 s40_l_6_5) (LevelN_append s40_l_6_6 s40_l_6_7)))
def s40_x_6 := toC16 s40_d_6
set_option maxHeartbeats 0 in
theorem s40_n_6 : 150 = s40_d_6.length := by decide +kernel
def s40_d_7_0 : List (List Nat) := [[w15,w0,w2,w5,w6,w45],[w17,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45],[w9,w0,w2,w5,w6,w45],[w33,w0,w2,w5,w6,w45],[w35,w0,w2,w5,w6,w45],[w71,w0,w2,w5,w6,w45],[w87,w0,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w45],[w0,w2,w5,w20,w6,w45],[w21,w0,w2,w5,w6,w45],[w4,w0,w2,w5,w6,w45],[w0,w40,w2,w5,w6,w45],[w0,w2,w5,w6,w41,w45],[w42,w0,w2,w5,w6,w45],[w43,w0,w2,w5,w6,w45],[w0,w72,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w137],[w138,w0,w2,w5,w6,w45],[w100,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_7_0 : LevelN true s40_T 7 s40_d_7_0 := levelStep_fast (nl := 150) (nx := s40_x_6) (decHints s40_P 1155 [13382986682757931795,9137823848538989258,15222100645560648057,7006636549095644720,1604519247144030529,3544786355497303148,81413412026913054,2225643543936966913,12933799662927850526,2243057944641254716,5549883931742319422,14065809666616719191,9828382009412247099,6235339439895795670,6986792729968595983,17487936036723215160,12727841601962062611,4373808860409592434,7531755190923242414,7531902014873204751,7930705700806463275,2486587405540407453,2461254730941342338,3689114655535598896,4620170069000658480,2486585639777198599,6917634581025796658,16368019888644775936,1726096353664582,847724002024962,3386711519692652545,8282715676594930181,18303157969868753379,8584977023312790276,7052679360401585143,3489794599782522418,1157431774839578414,12685232807369246209,1816582510620292352,1347784467903369905,5841487565559963435,1681974545643225154,1243346568323723536,4751671738019942845,15066264040381563157,2240736731888164370,11741976173575475991,81875263304105441,11210551299936428289,1284367886755379513,7201275955887751825,10869908365665900439,1233864888891184911,17501341430992215497,1275075180994970753,3545228009062318580,2437277397967720209,5900000152241897729,16276844549517945643,7144436488474795591,2315420168314086929,4621296016948339746,16285034945043308865,7502453967593436929,13621782986621544,2306425879525339184,3316706520592408622,3475336490552002639,5692560163903513216,2306520756681739786,16150224932247257568,2449993390755020833,3120750588202201650,2166268946937564962,3324185394657763814,2310630153993125921,1372840335721505298,1720542250394575180,9276510899073024,15060038662028789232,2166266468048576027,288301911263743885,3320016123912458257,288303906277097728,1154152056011821073,1665786513218211856,1256804948042126099,1122257560130412577,1153731849247262618,4792773065576704,6192452799907762192,17293952242756355679,6855007042415894661,17419975164929572874,16149366338029100208,843800]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7_1 : List (List Nat) := [[w0,w2,w22,w5,w6,w45],[w0,w2,w5,w6,w37,w45],[w38,w0,w2,w5,w6,w45],[w23,w0,w2,w5,w6,w45],[w0,w2,w47,w5,w6,w45],[w0,w2,w5,w6,w45,w92],[w74,w0,w2,w5,w6,w45],[w93,w0,w2,w5,w6,w45],[w0,w2,w5,w60,w6,w45],[w0,w2,w5,w6,w45,w99],[w0,w2,w5,w45,w99],[w102,w0,w2,w5,w6,w45],[w102,w0,w2,w5,w45],[w59,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_7_1 : LevelN true s40_T 7 s40_d_7_1 := levelStep_fast (nl := 150) (nx := s40_x_6) (decHints s40_P 834 [16293569517322379750,3125253096874574433,2451999020332217426,3269333927989825056,2819816690352531519,9232381883560780834,4746846989968270832,2440971752392622622,2306491733455677503,4611703612764076768,9396875402901586466,16149910592728080384,9535141988794913,2387512684814934018,153812751820480290,5269005982731478502,11609941390655970,529011778388055,10233633193345445635,9139003715485953,4575096947787962096,18425369546483076618,3960642576792943552,511755678943508279,1249457830805704720,11813064999687360887,49737442349942640,3996231567322120823,607829687870617397,1260013328640517376,8101983781613690639,76578816371135751,12682351988231393285,10876196412373076736,2337369306133695087,3499891015217152,6775310563348115937,4552589738074046945,7075755478438977037,2387508003214582322,3148784844757024289,2450571995933433918,16177607608982838816,13747127358339873,81592842678710320,3417951939519775790,35780337463336455,154106460961112447,1264423128580354082,12731741983923580731,12895352999429797888,1154750267607073265,18248305019345110911,4542865008396697479,153687751896781310,207730877900390946,12835851994440339894,13930180861103317025,2459493308188205598,3251319526662479904,9042521604862466,6985559229183819039,7057616368276577563,16144009384152888305,4503668355248177,1306875054015905904,2166759323825891358,31527396983185410,35652128]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
def s40_d_7 : List (List Nat) := (s40_d_7_0 ++ s40_d_7_1)
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := (LevelN_append s40_l_7_0 s40_l_7_1)
def s40_x_7 := toC16 s40_d_7
theorem s40_n_7 : 34 = s40_d_7.length := rfl
def s40_d_8 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_8 : LevelN true s40_T 8 s40_d_8 := levelStep_fast (nl := 34) (nx := s40_x_7) (decHints s40_P 42 [14099426503321695067,4336153958969240882,4466898532618230860,17644574616411163564,1120689790964710641,3]) s40_cfg s40_l_7 s40_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 9 := lowSearch s40_B s40_l_8 (by decide +kernel)

def s41_T : Nat := 3834027833273168896
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s41_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_1 : SliceProp true s41_R s41_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s41_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_2 : SliceProp true s41_R s41_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s41_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_3 : SliceProp true s41_R s41_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s41_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_s_4 : SliceProp true s41_R s41_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s41_B s23_B s23_L (by decide +kernel)
def s41_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false),(6124988953138320640,4,[1,2,4],false),(93823560602965,4,[1,2,3],false),(71776119077928960,3,[2,1,0],true),(3689348814741910323,4,[0,3,2,4],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_4
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[10,12,13,18,20,21,24],[2,4,5,8,9,11,15,17,19,22,25,30])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [1024,4096,8192,262144,1048576,2097152,16777216]
def s41_QM : List Nat := [4,16,32,256,512,2048,32768,131072,524288,4194304,33554432,1073741824]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 5 5 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0,1,2,4,5,6,7,3]]
def s41_d_4 : List (List Nat) := [[w2,w3,w20,w6,w45],[w4,w2,w3,w6,w45],[w171,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 0 []) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
def s41_x_4 := toC16 s41_d_4
theorem s41_n_4 : 3 = s41_d_4.length := rfl
def s41_d_5 : List (List Nat) := [[w2,w5,w3,w6,w45],[w0,w2,w5,w20,w6,w45],[w4,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_5 : LevelN true s41_T 5 s41_d_5 := levelStep_fast (nl := 3) (nx := s41_x_4) (decHints s41_P 12 [88379490369620]) s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
def s41_x_5 := toC16 s41_d_5
theorem s41_n_5 : 3 = s41_d_5.length := rfl
def s41_d_6 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 3) (nx := s41_x_5) (decHints s41_P 25 [3544673983932679136,5099611737690674]) s41_cfg s41_l_5 s41_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 7 := lowSearch s41_B s41_l_6 (by decide +kernel)

def s42_T : Nat := 4608656315210087552
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (225176545447116,4,[2,0,3],false) := mkSlice (w := 2) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s42_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (14757170082422194176,4,[0,2,3],true) := mkSlice (w := 18) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s42_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s42_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s42_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s42_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s42_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s42_B s11_B s11_L (by decide +kernel)
def s42_Z : List SliceD := [(12297641735351828480,4,[1,2,3],false),(225176545447116,4,[2,0,3],false),(11574427654092267680,4,[1,3,4],false),(6124988953138320640,4,[1,2,4],false),(57421771435671756,3,[0,2,4],false),(14757170082422194176,4,[0,2,3],true),(93823560602965,4,[1,2,3],false),(264913582878960,4,[1,0,3],false),(71777214294589695,4,[0,1,2,4],false),(5787213827046133840,3,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(4919131752989213764,3,[2,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2)]),(2,[(3,0,2)]),(3,[(3,0,2)]),(2,[]),(3,[]),(0,[(0,0,1)]),(4,[]),(5,[(2,0,2)]),(6,[]),(3,[(3,1,2)]),(7,[(1,1,2)]),(8,[]),(3,[(1,0,2)]),(9,[]),(10,[(3,0,2)]),(11,[]),(5,[]),(7,[]),(10,[]),(0,[(0,0,2)]),(5,[(1,0,2)]),(12,[]),(1,[(2,1,2)]),(1,[]),(3,[(1,1,2)]),(10,[(3,1,2)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[7,10,11,12,13,16,18,20,21,22,23,24,25,26,27,28,29],[2,3,4,5,6,8,9,14,15,17,19,30,31])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [128,1024,2048,4096,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912]
def s42_QM : List Nat := [4,8,16,32,64,256,512,16384,32768,131072,524288,1073741824,2147483648]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 27 27 8191 17 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,268468228]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[4,5,0,9,8,12,17,7,1,16,11,18,19,6,24,3],[14,22,20,27,30,31,36,13,34,35,85,28,10,32,33,38],[40,53,57,58,72,37,44,45,47,52,54,59,60,61,65,66],[68,82,29,41,43,46,48,50,63,64,67,69,71,73,75,76],[77,78,79,87,88,89,90,91,93,95,96,100,2,39,42,49],[51,55,56,62,70,74,80,81,83,84,86,92,94,97,98,99],[102,103,104,105,106,15,21,101,25,112,113,115,122,125,126,142],[155,23,26,107,108,109,110,111,114,116,117,118,119,120,121,123],[124,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141],[143,144,145,146,147,148,149,150,151,152,153,154,156,157,158,159],[160,161,162,163]]
def s42_d_4 : List (List Nat) := [[w172,w11,w5,w6,w45],[w11,w173,w5,w6,w45],[w174,w2,w175,w6,w45],[w176,w177,w178,w2,w6],[w176,w177,w178,w6],[w35,w11,w5,w6,w179],[w11,w5,w6,w180,w45],[w181,w11,w5,w6,w179],[w0,w11,w182,w6,w179],[w66,w0,w11,w6,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 3 [546]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
def s42_x_4 := toC16 s42_d_4
theorem s42_n_4 : 10 = s42_d_4.length := rfl
def s42_d_5_0 : List (List Nat) := [[w35,w11,w2,w5,w6,w45],[w177,w0,w178,w2,w5,w6],[w177,w0,w178,w5,w6],[w11,w40,w5,w6,w34,w45],[w43,w11,w5,w6,w34,w45],[w2,w175,w5,w6,w45],[w66,w2,w5,w6,w34,w45],[w172,w2,w5,w6,w45],[w183,w2,w5,w6,w34],[w39,w2,w5,w6,w34,w45],[w173,w2,w5,w6,w45],[w177,w178,w2,w5,w6,w34],[w177,w2,w5,w6,w34],[w184,w178,w5,w6,w45],[w176,w178,w2,w6,w45],[w177,w178,w5,w6,w34],[w176,w178,w6,w45],[w185,w2,w5,w6,w45],[w158,w2,w5,w6,w34],[w186,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_0 : LevelN true s42_T 5 s42_d_5_0 := levelStep_fast (nl := 10) (nx := s42_x_4) (decHints s42_P 122 [338352655265073186,9727783991417473793,4689525944620187016,4841473086632756,2539513110813808652,1251446684586676704,2486694951452783074,2169011143911281138,2031987511418073826,35257423471048]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_1 : List (List Nat) := [[w187,w2,w5,w6,w45],[w0,w11,w188,w5,w6,w45],[w0,w189,w2,w5,w6,w45],[w35,w11,w190,w5,w6,w45],[w35,w191,w2,w5,w6,w45],[w188,w2,w5,w29,w6,w45],[w35,w192,w2,w5,w6,w45],[w35,w11,w188,w5,w6,w45],[w35,w193,w2,w5,w6,w45],[w35,w189,w2,w5,w6,w45],[w35,w11,w40,w5,w6,w45],[w35,w43,w11,w5,w6,w45],[w35,w11,w5,w6,w45,w137],[w138,w35,w11,w5,w6,w45],[w35,w2,w5,w194,w45],[w195,w2,w5,w6,w45],[w35,w66,w2,w5,w6,w45],[w35,w2,w5,w6,w179],[w138,w35,w40,w5,w6,w45],[w35,w39,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_1 : LevelN true s42_T 5 s42_d_5_1 := levelStep_fast (nl := 10) (nx := s42_x_4) (decHints s42_P 32 [3170547332898885888,13989376733877386379,136099138]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_2 : List (List Nat) := [[w2,w5,w6,w180,w45],[w35,w2,w153,w5,w6,w45],[w35,w2,w5,w6,w124],[w2,w5,w6,w196,w45],[w35,w2,w197,w5,w6,w45],[w138,w0,w198,w5,w6,w45],[w0,w11,w40,w5,w49,w45],[w199,w11,w2,w5,w6,w45],[w64,w0,w11,w40,w5,w45],[w138,w64,w0,w5,w6,w45],[w181,w11,w2,w5,w6,w45],[w11,w40,w200,w5,w6,w45],[w181,w11,w40,w5,w6,w45],[w0,w11,w40,w182,w6,w45],[w66,w0,w11,w40,w6,w45],[w0,w11,w40,w5,w6,w179],[w0,w11,w5,w6,w179],[w183,w0,w11,w40,w5,w6],[w0,w11,w40,w5,w6,w45],[w0,w11,w5,w201,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_2 : LevelN true s42_T 5 s42_d_5_2 := levelStep_fast (nl := 10) (nx := s42_x_4) (decHints s42_P 42 [3611328633301369916,12589162789556367363,14032018781848648624,47281763169346]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_3 : List (List Nat) := [[w0,w11,w5,w202,w6,w45],[w21,w66,w0,w2,w6,w45],[w66,w2,w200,w5,w6,w45],[w183,w2,w200,w5,w6],[w181,w66,w2,w5,w6,w45],[w181,w2,w5,w6,w179],[w138,w181,w40,w5,w6,w45],[w0,w2,w5,w182,w6,w179],[w66,w0,w2,w5,w6,w179],[w66,w183,w0,w2,w5,w6],[w66,w0,w5,w6,w45,w137],[w138,w66,w0,w5,w6,w45],[w0,w40,w153,w5,w6,w45],[w0,w203,w5,w6,w45,w137],[w0,w2,w5,w6,w204,w45],[w38,w0,w2,w5,w202,w45],[w138,w0,w203,w5,w6,w45],[w158,w2,w5,w205,w6],[w68,w2,w5,w6,w45,w124],[w68,w2,w5,w6,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_3 : LevelN true s42_T 5 s42_d_5_3 := levelStep_fast (nl := 10) (nx := s42_x_4) (decHints s42_P 28 [5598576012934283952,4222864740974378673,547]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5 : List (List Nat) := ((s42_d_5_0 ++ s42_d_5_1) ++ (s42_d_5_2 ++ s42_d_5_3))
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := (LevelN_append (LevelN_append s42_l_5_0 s42_l_5_1) (LevelN_append s42_l_5_2 s42_l_5_3))
def s42_x_5 := toC16 s42_d_5
set_option maxHeartbeats 0 in
theorem s42_n_5 : 80 = s42_d_5.length := by decide +kernel
def s42_d_6_0 : List (List Nat) := [[w95,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w105],[w206,w0,w2,w5,w6],[w15,w2,w5,w3,w6,w45],[w15,w0,w11,w2,w5,w6,w45],[w0,w2,w134,w5,w6,w45],[w0,w207,w2,w5,w6,w45],[w0,w114,w2,w5,w6,w45],[w14,w0,w2,w5,w6,w45],[w35,w2,w5,w6,w45],[w33,w0,w11,w2,w5,w6,w45],[w35,w2,w5,w34,w45],[w0,w178,w2,w5,w6,w45],[w0,w178,w5,w6,w45],[w184,w0,w5,w6,w45],[w0,w2,w208,w6,w45],[w176,w0,w2,w6,w45],[w11,w2,w5,w6,w34,w45],[w4,w2,w5,w6,w34,w45],[w40,w2,w5,w6,w34,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_0 : LevelN true s42_T 6 s42_d_6_0 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 379 [2530477709588435424,16223620661461049394,2166761651999295019,71516510339600866,1157953273946306571,148618861792535057,4818875653372471614,1967513532608086289,1953154992866153440,3612764396793946146,2172161464397402368,3319629769823597280,16230982617120375040,2166266811565482561,1158234474061869451,16145439711562293278,16293483454465442066,16149382564552057026,2441335831401127953,16146214033897323822,16261936807751589393,16293484553958440449,6773697505006804481,135422594655530497,14112360676544640,10016053034966817664,3172836536785862656,38281176653771299,4445423933495513348,1734193289947849253,31554417]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_1 : List (List Nat) := [[w43,w2,w5,w6,w34,w45],[w178,w2,w5,w6,w34,w45],[w178,w5,w6,w34,w45],[w184,w2,w5,w6,w34,w45],[w184,w5,w6,w34,w45],[w72,w2,w5,w6,w34,w45],[w100,w2,w5,w6,w34,w45],[w2,w22,w5,w6,w34,w45],[w2,w208,w6,w34,w45],[w176,w2,w6,w34,w45],[w2,w47,w5,w6,w34,w45],[w2,w5,w60,w6,w34,w45],[w0,w188,w2,w5,w6,w45],[w0,w2,w30,w5,w6,w45],[w35,w0,w11,w2,w5,w6,w45],[w35,w2,w190,w5,w6,w45],[w35,w188,w2,w5,w6,w45],[w35,w2,w5,w29,w6,w45],[w35,w2,w30,w5,w6,w45],[w2,w5,w6,w34,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_1 : LevelN true s42_T 6 s42_d_6_1 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 465 [2466496508077279249,4468100280333404851,16150456147732627937,16149386822508617233,414364232136530129,85016274340541154,2170877825874264545,2170735415665758688,2170836183535190272,14110995296296160,16299090186880498479,5842189076947804723,3613063529489440770,13548235058317853986,281529793258067,11385630088916708865,135391654264824065,16213242204457128077,1369657479390174721,216803948230795345,1374179571000227971,4684044054305169884,1634816634191420177,229990051929534720,1466846372616474910,7571711031444124384,2167379384187552189,1158551356131316941,2170384362419528257,2463751668102512915,541042148818883,1152991899642167297,282574522089729,2463471063220382769,135739116567265555,128880542158]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_2 : List (List Nat) := [[w35,w11,w2,w5,w6,w45],[w35,w2,w5,w20,w6,w45],[w35,w21,w2,w5,w6,w45],[w35,w4,w2,w5,w6,w45],[w35,w40,w2,w5,w6,w45],[w35,w43,w2,w5,w6,w45],[w35,w2,w5,w6,w45,w137],[w138,w35,w2,w5,w6,w45],[w35,w2,w22,w5,w6,w45],[w35,w23,w2,w5,w6,w45],[w35,w2,w5,w6,w45,w92],[w74,w35,w2,w5,w6,w45],[w102,w35,w2,w5,w6,w45],[w0,w2,w85,w5,w6,w45],[w119,w0,w11,w2,w5,w6,w45],[w0,w198,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w49,w45],[w64,w0,w11,w2,w5,w6,w45],[w64,w0,w2,w5,w6,w45],[w0,w11,w40,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_2 : LevelN true s42_T 6 s42_d_6_2 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 447 [4908378016331166193,10123036449187254549,4611756415894232333,9077641016332768,2328378601870590299,1447941668677615664,2616895446817205060,16261461708219089986,3832231587213017171,1446029139337377731,2468329730990808500,3612507318053521604,2614129438760182049,2387280674930107426,1235744417598481170,4766001658572522021,1230968434835128322,76617620961514240,1974851761602897,4521196108579329,3611326167405633283,3621529696258363397,13916685949420458258,4819169424573735981,1432163502068408657,2513041646482572801,6293024105718353936,1845476619358385497,17966549558475366645,288529517671108912,4681339346448766304,13155103576375226517,1648]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_3 : List (List Nat) := [[w0,w11,w40,w5,w6,w45],[w42,w0,w11,w2,w5,w6,w45],[w43,w0,w11,w5,w6,w45],[w0,w11,w5,w6,w45,w137],[w138,w0,w11,w5,w6,w45],[w0,w2,w5,w194,w6,w45],[w0,w11,w2,w5,w6,w45],[w0,w2,w5,w141,w6,w45],[w21,w0,w40,w2,w5,w6,w45],[w42,w21,w0,w2,w5,w6,w45],[w171,w2,w5,w6,w45],[w123,w2,w5,w6,w45],[w0,w2,w209,w5,w6,w45],[w4,w0,w40,w5,w6,w45],[w40,w2,w200,w5,w6,w45],[w2,w200,w5,w6,w45],[w181,w40,w2,w5,w6,w45],[w181,w2,w5,w6,w45],[w0,w40,w2,w5,w182,w6,w45],[w66,w0,w40,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_3 : LevelN true s42_T 6 s42_d_6_3 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 405 [1157562111291166481,17849932525399504752,2246009127282147505,8174309644724990653,3110856357618607719,948926987446823697,3098663681651908139,589971761147678475,14141813977016088576,95385041889345785,6774614592430724382,626810173739115091,12970370372281126976,22519453596724079,72939633762440981,8117334740375510965,8392141357395832833,72076415220063780,80576478060121616,94862577074701057,4940454732306121045,8606686138131100195,7238480882308944379,2704563373270557044,1762612872989345058,16321350155495782273,1175740849158446593,3406182895920198974,1113533800244262208,1466842035675758109,135446926669767710,1184923864593401179,18379155948738420983,193]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_4 : List (List Nat) := [[w66,w0,w2,w5,w6,w45],[w0,w40,w2,w5,w6,w179],[w0,w2,w5,w6,w179],[w183,w0,w40,w2,w5,w6],[w183,w0,w2,w5,w6],[w0,w40,w5,w6,w45,w137],[w138,w0,w40,w5,w6,w45],[w0,w2,w144,w5,w6,w45],[w0,w40,w2,w5,w6,w45],[w0,w2,w54,w5,w6,w45],[w210,w2,w5,w6,w45],[w211,w2,w5,w6,w45],[w0,w39,w2,w5,w6,w45],[w152,w2,w5,w6,w45],[w212,w2,w5,w6,w45],[w38,w0,w2,w5,w6,w45,w137],[w0,w2,w153,w5,w6,w45],[w0,w2,w5,w202,w6,w45],[w138,w0,w2,w22,w5,w6,w45],[w138,w38,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_4 : LevelN true s42_T 6 s42_d_6_4 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 454 [2544538552851566593,3671048945974197298,8985247461256013141,7297204639436731733,17122166501404866259,2626819342605443810,13197066305971991838,13021372425388568371,17910551467315737940,16936628866415036385,5429172387721556787,8579763540278016587,8372041295231992367,8876895243068969335,15545598511713163323,86614798421391811,1161388036265730305,1226388157444006657,2460426961035714817,8077125946806612789,16246461899322954000,125539021302534401,1302206604447389038,16437598072202989710,13475054726336945681,3612819309627248717,12997441169151845956,16221440158592131397,135749311425248769,2030861817420571230,4629802809226777328,153211538543750980,1103946306096800375,5977693998628815224,9404169278239678754,445646528508632114]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_5 : List (List Nat) := [[w0,w157,w2,w5,w6,w45],[w2,w22,w5,w205,w6,w45],[w2,w5,w205,w6,w45],[w68,w2,w22,w5,w6,w45],[w68,w2,w5,w6,w45],[w69,w0,w2,w5,w6,w45],[w0,w2,w22,w5,w6,w45,w124],[w0,w2,w22,w5,w6,w124],[w0,w2,w5,w6,w124],[w158,w0,w2,w22,w5,w6],[w158,w0,w2,w5,w6],[w0,w94,w2,w5,w6,w45],[w0,w94,w5,w6,w45],[w213,w0,w5,w6,w45],[w0,w203,w2,w5,w6,w45],[w0,w2,w22,w5,w6,w45],[w214,w2,w5,w6,w45],[w24,w2,w5,w6,w45],[w0,w159,w2,w5,w6,w45],[w2,w5,w86,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_5 : LevelN true s42_T 6 s42_d_6_5 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 424 [2455362653442344193,4842233039050834001,96674780177670964,517814048249610497,2172161455805169950,317908648464352,3410069417331331089,207448226928104184,3594277162885054480,1153731857611817246,8588965926820381013,5932097389915690361,6151124972635280114,2690218029309580404,5135588217321426846,795859374177997282,2041066809338360613,6172924109018977564,6388517922100936250,1432169835546695800,12734523958468158238,12734523979941404832,1288050247214686368,207638378731136030,2463750578528051457,1237933746539272595,2473320625847210464,1544173706526339922,1864510115827278417,135492825996203744,14112579991242542,16322092039640495957,2070946110977]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_6 : List (List Nat) := [[w160,w2,w5,w6,w45],[w162,w0,w2,w5,w6,w45],[w163,w2,w5,w6,w45],[w215,w2,w5,w6,w45],[w0,w2,w5,w216,w6,w45],[w0,w217,w5,w6,w45],[w0,w218,w5,w6,w45],[w0,w2,w167,w5,w6,w45],[w93,w0,w2,w5,w6,w99],[w2,w5,w6,w219,w45],[w220,w2,w5,w6,w45],[w0,w2,w132,w5,w6,w45],[w221,w2,w5,w6,w45],[w222,w2,w5,w6,w45],[w0,w2,w197,w5,w6,w45],[w0,w223,w5,w6,w45],[w0,w224,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_6 : LevelN true s42_T 6 s42_d_6_6 := levelStep_fast (nl := 80) (nx := s42_x_5) (decHints s42_P 361 [9225924004652516065,1161981549460206049,11052639093523758,232312871123485490,1576293000444510622,2171971321898459166,4994493442212898272,2459336902992491847,3334712586923803397,7927353505703278048,136055775956285499,4468824630926250798,7220173107933417811,16150797983998485044,2444893718386839889,4662598938193166625,3612764397904191818,7233309871230288609,1193983866143053412,4689775540201660961,5625152142854455778,16293480164737964870,2622327600626806289,3319756901138497586,16221475343704702486,1776682169068110897,1288906986170823454,30]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6 : List (List Nat) := ((s42_d_6_0 ++ (s42_d_6_1 ++ s42_d_6_2)) ++ ((s42_d_6_3 ++ s42_d_6_4) ++ (s42_d_6_5 ++ s42_d_6_6)))
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := (LevelN_append (LevelN_append s42_l_6_0 (LevelN_append s42_l_6_1 s42_l_6_2)) (LevelN_append (LevelN_append s42_l_6_3 s42_l_6_4) (LevelN_append s42_l_6_5 s42_l_6_6)))
def s42_x_6 := toC16 s42_d_6
set_option maxHeartbeats 0 in
theorem s42_n_6 : 137 = s42_d_6.length := by decide +kernel
def s42_d_7_0 : List (List Nat) := [[w15,w0,w2,w5,w6,w45],[w0,w2,w8,w5,w6,w45],[w17,w0,w2,w5,w6,w45],[w16,w0,w2,w5,w6,w45],[w10,w0,w2,w5,w6,w45],[w0,w2,w5,w3,w6,w45],[w9,w0,w2,w5,w6,w45],[w12,w0,w2,w5,w6,w45],[w33,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w34,w45],[w2,w5,w6,w34,w45],[w35,w0,w2,w5,w6,w45],[w35,w2,w5,w6,w45],[w36,w0,w2,w5,w6,w45],[w71,w0,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w83],[w87,w0,w2,w5,w6,w45],[w80,w0,w2,w5,w6,w45],[w0,w11,w2,w5,w6,w45],[w0,w2,w5,w20,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_7_0 : LevelN true s42_T 7 s42_d_7_0 := levelStep_fast (nl := 137) (nx := s42_x_6) (decHints s42_P 976 [16252103334352126225,78250581233306665,76579954351971102,3612799593244963585,16167924728173101313,16303337612414681532,9007267976015361,1224981165080305696,1238790239777722848,1157443864951284192,72411792442392672,112028337842487811,7196787389447019264,12759179193531611104,80503085220240934,72058693570396416,2167885155005235456,698091021544731171,271306842965737726,13393738421853337134,2306405967757115393,1432385474655027489,16145457441218236416,3612764392498847772,12682246364903890960,9007315218939406,1276172497502134304,12817562461030719921,1288048301376409883,1158288298457694235,48414799801947360,144960717653745175,1153376706715779553,2167322205020741708,16324711019022655984,1360260045851282945,52917433062661648,14989140360097279436,4781140999950844,12754765646466647583,7197035887431566539,511401773814033,77036256526147857,4814765741314075,3256121428731233473,3463289151034583808,2220799186942431264,17717111538006147389,2374413025667522304,5833077346525985311,346777270344693263,72059234732212480,2171264289241694464,2162029160648545760,1161946369062461729,77124148198973440,72372199880655024,144119302686048770,3665983091781998222,72389659453369824,2238816855027442657,1161928772849524251,27617537630998544,1161963957253185044,112031095186513950,5621545679999474432,6774309014118014466,12321879499956883986,12753400005440757856,2098516444103706112,3508975239696359193,1110154840041848928,10862953541126459241,18302829412025929872,8390315921190706434,281475775595236,9090298413059]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_1 : List (List Nat) := [[w21,w0,w2,w5,w6,w45],[w4,w0,w2,w5,w6,w45],[w0,w40,w2,w5,w6,w45],[w0,w2,w5,w6,w41,w45],[w42,w0,w2,w5,w6,w45],[w43,w0,w2,w5,w6,w45],[w0,w72,w2,w5,w6,w45],[w0,w2,w5,w6,w45,w137],[w138,w0,w2,w5,w6,w45],[w100,w0,w2,w5,w6,w45],[w0,w2,w22,w5,w6,w45],[w0,w2,w5,w6,w37,w45],[w38,w0,w2,w5,w6,w45],[w23,w0,w2,w5,w6,w45],[w0,w2,w47,w5,w6,w45],[w0,w2,w5,w6,w45,w92],[w74,w0,w2,w5,w6,w45],[w93,w0,w2,w5,w6,w45],[w0,w2,w5,w60,w6,w45],[w0,w2,w5,w6,w45,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_7_1 : LevelN true s42_T 7 s42_d_7_1 := levelStep_fast (nl := 137) (nx := s42_x_6) (decHints s42_P 1196 [1364590772469430240,16141175805769162752,749469941868064871,9834444662139486,5552769015810561643,4774452515098935670,2264127568892659379,2265416167395166217,9264032408028989248,18171744881591222336,1662115728791114066,1088412133879386545,9436964338523005201,17741198836305686608,4556304971282510483,1161785833788797436,9164664916851101974,18308563205007036693,7009366964981272576,131715862813041633,2382744920558928145,76847006038950625,16226769778203947265,1598241241476165647,4473119394211395190,1175182287071807083,4568080443899274257,7715019187634193216,4690993637807034801,6994483178142496385,9819119397051327553,3621509969727271233,302689105433735730,7148448541649888259,807307780420822180,18006009386927104186,149184095360246304,16354650955447678194,4542850216300274804,16285616595667182193,2171054021124498354,144715736728739873,18222192055770293170,3415494659896697505,17343994548172768847,2391446729412184883,4698169973888201762,2531907149115051825,11845349043632040995,839681783590319220,1157446211351028282,5734473312264056833,1089800810067460106,6579607833363415299,8232422566838861974,17497887869363028241,1153026230120556004,1864513425821466641,16151579615647637216,72234274936713314,1153484467476693406,1244665929013468673,85868701613556799,648800925409947137,1203374880313172368,17501021208455486977,17293928123929387093,3458799699332620405,13233002144925285344,3472646543370346656,675312587313774896,3688483417491243838,9491401635779525430,6859317803416171043,3459364847320891402,819477033034580770,135748205740318542,12889950855025274374,16145969818167500544,2464073874235597089,3315214474733031954,4613377076002497026,2162326576386164294,17560063700383957730,216180409977004277,3612876153375556510,2387245512549148640,17514805658788110625,12831337192832959014,1248398367268244096,1247550642170569272,16222567158077661754,2441309739491065951,17501584182526481966,1301822939833233747,4702]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7_2 : List (List Nat) := [[w102,w0,w2,w5,w6,w45],[w59,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_7_2 : LevelN true s42_T 7 s42_d_7_2 := levelStep_fast (nl := 137) (nx := s42_x_6) (decHints s42_P 119 [6264824850312864273,17438503053830545954,1302123111286776422,6081093226598560033,2167324683569865745,16246443452203536658,1202743679585285041,2168667985793651502,3606014538718264099,146963]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_d_7 : List (List Nat) := (s42_d_7_0 ++ (s42_d_7_1 ++ s42_d_7_2))
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := (LevelN_append s42_l_7_0 (LevelN_append s42_l_7_1 s42_l_7_2))
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 42 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 42) (nx := s42_x_7) (decHints s42_P 42 [15797550708468550795,17930450931131661291,2287226824796446001,17735171402359766228,15573215639275076721,6458906500829]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def s43_T : Nat := 6582954512789232192
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s43_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_1 : SliceProp true s43_R s43_T (18374686483949813760,4,[1,0,2],true) := mkSlice (w := 24) s43_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_2 : SliceProp true s43_R s43_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s43_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_3 : SliceProp true s43_R s43_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s43_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_4 : SliceProp true s43_R s43_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s43_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_5 : SliceProp true s43_R s43_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s43_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_s_6 : SliceProp true s43_R s43_T (1085102592571150095,4,[1,3,0,4],false) := mkSlice (w := 0) s43_B s23_B s23_L (by decide +kernel)
def s43_Z : List SliceD := [(57421771435671756,4,[0,4,2],false),(18374686483949813760,4,[1,0,2],true),(23925738098196565,3,[1,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(225176545447116,4,[0,3,2],false),(281470681808895,6,[0,1,2,3],false),(1085102592571150095,4,[1,3,0,4],false)]
theorem s43_Z_ok : ∀ s ∈ s43_Z, SliceProp true s43_R s43_T s := by
  intro s hs
  unfold s43_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s43_s_6
  exact absurd hs (by simp)
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)]),(1,[]),(3,[]),(4,[]),(5,[(3,0,1)]),(5,[(3,0,2)]),(6,[]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(2,0,2)]),(5,[])]
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[6,9,11,12,14,16,19,20,22,24],[0,3,4,8,13,15,18,21,23,26])
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [64,512,2048,4096,16384,65536,524288,1048576,4194304,16777216]
def s43_QM : List Nat := [1,8,16,256,8192,32768,262144,2097152,8388608,67108864]
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 14 14 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
def s43_P : List (List Nat) := [[6,2,5,0,4,9,7,14,8,11,3,15,16,17,18,19],[13,1,10,12]]
def s43_d_4 : List (List Nat) := [[w0,w2,w5,w3,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_4 : LevelN true s43_T 4 s43_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 0 []) s43_cfg (LevelN_nil true s43_T 3) rfl rfl (by decide +kernel)
def s43_x_4 := toC16 s43_d_4
theorem s43_n_4 : 1 = s43_d_4.length := rfl
def s43_d_5 : List (List Nat) := [[w0,w8,w5,w3,w6,w45],[w12,w0,w8,w5,w6,w45],[w16,w0,w5,w3,w6,w45],[w16,w12,w0,w5,w6,w45],[w0,w2,w5,w27,w3,w45],[w28,w0,w2,w5,w3,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 1) (nx := s43_x_4) (decHints s43_P 9 [237467932339]) s43_cfg s43_l_4 s43_n_4 rfl (by decide +kernel)
def s43_x_5 := toC16 s43_d_5
theorem s43_n_5 : 6 = s43_d_5.length := rfl
def s43_d_6 : List (List Nat) := [[w0,w8,w5,w6,w45],[w16,w0,w5,w6,w45],[w10,w0,w2,w5,w6,w45],[w0,w2,w5,w3,w6,w45],[w9,w0,w2,w5,w6,w45],[w12,w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_6 : LevelN true s43_T 6 s43_d_6 := levelStep_fast (nl := 6) (nx := s43_x_5) (decHints s43_P 159 [16419563366094672418,3103457185814969857,459431633768952083,2454461874511951456,1460309990744265601,5844389714828792064,12984787094873462865,5085898479776836,16214155151656690192,4913728460340431698,613920094223877123]) s43_cfg s43_l_5 s43_n_5 rfl (by decide +kernel)
def s43_x_6 := toC16 s43_d_6
theorem s43_n_6 : 6 = s43_d_6.length := rfl
def s43_d_7 : List (List Nat) := [[w0,w2,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_7 : LevelN true s43_T 7 s43_d_7 := levelStep_fast (nl := 6) (nx := s43_x_6) (decHints s43_P 44 [3797575387046872834,2314885530820805444,3869718271930675232,91]) s43_cfg s43_l_6 s43_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 8 := lowSearch s43_B s43_l_7 (by decide +kernel)

def stop_T : Nat := 6177812446669500592
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,6,14),(4,3,19),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,4,5,2],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085086035472220160,6,[0,3,1,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294901760,6,[0,3,1,2],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (217020518514230019,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (225176545447116,4,[0,5,3,2],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,0,3],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,4,3,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (9838263505978427528,5,[3,4,5,2],false) := mkSlice (w := 3) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,5,0,2,3],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,4,5,2,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,4,1,5,2],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (723401728380766730,6,[3,1,4,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,3,4,5,2],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (93823560602965,4,[1,5,3,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757395255531667456,6,[4,2,0,3],false) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085102592318504960,6,[1,0,4,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3435973836,6,[4,0,3,2],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446462598732906495,7,[1,0,3,4,2],false) := mkEqSlice (src := 4) (dst := 5) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (71777214294589695,5,[1,5,4,0,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71776119077928960,4,[1,2,5,0],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16711935,4,[1,4,0,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,3,1,2,5],false) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4294967295,8,[1,4,0,3,2],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (281470681808895,5,[1,0,5,3,2],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4042322160,5,[0,3,4,1],true) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,4,1,2,5],false) := mkSlice (w := 8) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4278255360,4,[0,4,1,2],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1080880403494997760,4,[0,4,1,5],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4222189076152335,4,[1,0,5,4],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374687579166474495,7,[0,1,5,3,2],false) := mkEqSlice (src := 3) (dst := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,4,2,5],false) := mkSlice (w := 10) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14106333703424951235,9,[4,0,3,5,1],false) := mkEqSlice (src := 1) (dst := 2) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,3,4,2],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (12273903644374837845,7,[1,4,0,5,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (12297829381041378645,9,[1,4,3,0,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (12297735558912431445,8,[3,1,0,5,2],false) := mkEqSlice (src := 0) (dst := 4) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,2,5,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
def stop_Z : List SliceD := [(2459565876494606882,5,[3,4,5,2],false),(1085086035472220160,6,[0,3,1,5],false),(4294901760,6,[0,3,1,2],false),(217020518514230019,5,[0,3,4,5],false),(225176545447116,4,[0,5,3,2],false),(13889313184910721216,4,[4,0,3],false),(1085102592571150095,9,[0,1,4,3,5],false),(9838263505978427528,5,[3,4,5,2],false),(14757395258967641292,8,[4,5,0,2,3],false),(6148914691236517205,7,[1,4,5,2,3],false),(12297829382473034410,7,[3,4,1,5,2],false),(723401728380766730,6,[3,1,4,5],false),(3689348814741910323,6,[0,3,4,5,2],false),(93823560602965,4,[1,5,3,2],false),(14757395255531667456,6,[4,2,0,3],false),(1085102592318504960,6,[1,0,4,3],false),(3435973836,6,[4,0,3,2],false),(18446462598732906495,7,[1,0,3,4,2],false),(71777214294589695,5,[1,5,4,0,2],false),(71776119077928960,4,[1,2,5,0],false),(16711935,4,[1,4,0,2],false),(18446462603027742720,7,[0,3,1,2,5],false),(4294967295,8,[1,4,0,3,2],false),(281470681808895,5,[1,0,5,3,2],false),(4042322160,5,[0,3,4,1],true),(18374966859414961920,5,[0,4,1,2,5],false),(4278255360,4,[0,4,1,2],false),(1080880403494997760,4,[0,4,1,5],false),(4222189076152335,4,[1,0,5,4],false),(18374687579166474495,7,[0,1,5,3,2],false),(14699973487531969536,4,[0,4,2,5],false),(14106333703424951235,9,[4,0,3,5,1],false),(3689348813882916864,5,[0,3,4,2],false),(12273903644374837845,7,[1,4,0,5,2],false),(12297829381041378645,9,[1,4,3,0,2],false),(12297735558912431445,8,[3,1,0,5,2],false),(6148820867675914240,4,[1,2,5,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,2),(2,4,0)]),(2,[(1,1,2),(2,4,0)]),(3,[(0,0,2)]),(4,[]),(5,[(0,0,2)]),(6,[]),(7,[]),(8,[]),(9,[(2,0,4)]),(10,[(0,0,1)]),(11,[(2,0,2)]),(10,[(2,0,1)]),(8,[(3,0,4),(3,5,2)]),(3,[]),(12,[]),(8,[(0,0,2),(3,0,4)]),(8,[(0,0,2),(0,0,4)]),(13,[]),(9,[(2,0,4),(1,5,2)]),(14,[(0,2,3)]),(15,[(2,0,1),(0,1,3)]),(16,[(0,1,2)]),(9,[]),(3,[(0,0,1)]),(8,[(0,0,2),(0,5,4)]),(15,[(2,0,1),(0,1,2)]),(2,[(3,0,2)]),(17,[(2,0,1)]),(14,[]),(18,[]),(19,[]),(1,[(0,0,1),(3,4,2)]),(20,[]),(19,[(1,1,2)]),(15,[(3,2,3),(3,4,1)]),(21,[]),(21,[(3,1,2)]),(5,[(0,0,1)]),(21,[(3,1,2),(1,5,4)]),(22,[(3,1,3),(3,5,2)]),(14,[(3,0,3)]),(2,[(3,1,2)]),(2,[(2,0,1)]),(8,[(0,0,4),(3,1,4)]),(9,[(3,1,4)]),(8,[(1,2,4)]),(8,[(3,0,4),(3,1,4)]),(23,[]),(24,[]),(25,[]),(22,[]),(26,[]),(9,[(1,1,4)]),(27,[]),(28,[]),(11,[]),(14,[(3,2,3),(3,4,0)]),(22,[(3,2,3),(0,0,2)]),(14,[(3,2,3)]),(8,[(3,2,4)]),(29,[(0,0,1)]),(30,[]),(9,[(1,0,4)]),(8,[(0,0,2),(2,2,4)]),(31,[(3,1,4),(1,5,2)]),(8,[(2,2,4)]),(32,[]),(6,[(0,1,2),(2,5,3)]),(16,[(2,1,2)]),(11,[(0,0,2)]),(11,[(3,0,2)]),(14,[(0,0,2)]),(8,[(0,0,2)]),(31,[(3,2,4),(1,0,4)]),(31,[(3,2,4),(2,0,4)]),(21,[(3,0,2)]),(10,[(1,0,1)]),(1,[(3,0,2)]),(10,[(3,0,1)]),(10,[(1,0,2)]),(31,[(3,1,4),(0,1,2)]),(9,[(2,0,2)]),(8,[(1,0,4),(3,1,4)]),(8,[(2,0,4),(3,1,4)]),(8,[(0,0,2),(3,5,4)]),(31,[(3,1,4),(0,0,1)]),(16,[(0,0,1)]),(15,[(2,0,1)]),(8,[(3,0,4)]),(22,[(2,0,3),(2,0,2)]),(8,[(0,0,4)]),(8,[(0,0,4),(3,5,2)]),(29,[(3,0,1)]),(8,[(1,0,4),(0,5,2)]),(9,[(3,1,4),(1,5,0)]),(21,[(1,1,2)]),(8,[(0,2,4)]),(22,[(0,2,3),(3,5,0)]),(2,[(0,0,1),(1,0,1)]),(22,[(0,2,3),(3,5,1)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(9,[(0,0,4)]),(16,[(0,1,2),(1,1,2)]),(1,[(0,0,1),(1,0,1)]),(22,[(0,2,3),(1,2,3)]),(33,[(2,1,3)]),(6,[(2,1,3),(1,5,4)]),(15,[(0,1,3)]),(22,[(2,0,3)]),(8,[(0,2,4),(1,5,0)]),(15,[(2,1,3)]),(10,[(1,0,1),(2,5,3)]),(2,[]),(10,[(1,1,3),(2,5,0)]),(2,[(1,0,1)]),(1,[(2,0,1)]),(21,[(2,0,1)]),(1,[(1,0,1)]),(29,[]),(22,[(1,2,3),(0,5,1)]),(14,[(1,2,3)]),(34,[]),(22,[(3,1,3)]),(22,[(0,1,3)]),(10,[(1,1,3),(0,5,0)]),(22,[(2,2,3),(3,5,1)]),(8,[(2,2,4),(1,5,0)]),(8,[(2,2,4),(1,0,1)]),(22,[(3,2,3),(3,5,0)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(10,[(2,1,3)]),(31,[(0,0,1),(1,5,2)]),(22,[(0,1,2),(3,5,3)]),(31,[(0,0,1),(3,5,2)]),(31,[(0,0,1),(1,5,4)]),(31,[(0,0,1),(2,5,4)]),(31,[(0,0,1),(1,0,4)]),(15,[(0,1,2)]),(15,[(2,1,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(14,[(2,0,2)]),(10,[(1,0,3)]),(15,[(3,1,2)]),(15,[(0,2,3)]),(15,[(3,2,3)]),(15,[(2,2,3)]),(17,[]),(15,[(1,2,3)]),(14,[(0,0,3)]),(22,[(2,0,3),(3,5,1)]),(8,[(0,0,4),(1,0,4)]),(8,[(0,1,4),(3,0,4)]),(31,[(3,2,4),(0,0,2)]),(31,[(3,2,4),(2,0,2)]),(29,[(2,1,3)]),(6,[(0,1,2),(1,5,3)]),(8,[(1,0,3),(1,0,4)]),(8,[(1,0,3)]),(1,[(1,1,2)]),(8,[(1,0,3),(3,0,4)]),(8,[(1,0,3),(1,0,1)]),(21,[(1,2,3),(1,2,4)]),(8,[(3,0,1),(1,0,3)]),(21,[(3,2,4),(1,2,3)]),(8,[(1,0,4),(1,0,1)]),(22,[(0,0,1),(2,5,3)]),(1,[(2,1,2)]),(14,[(2,0,3)]),(35,[(3,0,2)]),(29,[(1,0,3)]),(9,[(1,2,3)]),(29,[(2,0,3)]),(8,[(2,0,4),(2,1,3)]),(6,[(0,0,1),(1,5,3)]),(6,[(0,0,1),(3,5,3)]),(6,[(0,0,1),(3,5,2)]),(21,[(0,0,2)]),(22,[(0,0,2),(3,5,1)]),(6,[(3,0,3),(0,0,1)]),(22,[(2,1,2),(0,0,2)]),(31,[(0,0,2)]),(6,[(0,0,1),(0,2,3)]),(6,[(1,2,3),(0,0,1)]),(16,[]),(6,[(0,0,1),(3,2,3)]),(6,[(0,0,1),(2,2,3)]),(31,[(2,0,2)]),(10,[]),(31,[(3,1,4)]),(8,[(1,0,4)]),(6,[(3,0,1),(3,2,3)]),(8,[(2,0,4)]),(31,[]),(6,[(0,0,3),(3,5,1)]),(6,[(0,0,3),(3,5,2)]),(33,[]),(6,[(2,1,3),(0,1,3)]),(22,[(2,0,3),(0,0,3)]),(6,[(0,0,3),(2,1,3)]),(22,[(0,2,3)]),(6,[(2,1,3)]),(6,[(0,1,2),(0,0,3)]),(31,[(0,1,2)]),(35,[]),(6,[(2,2,3),(0,0,3)]),(22,[(3,2,3)]),(10,[(2,0,3)]),(10,[(1,1,3)]),(6,[(2,2,4),(3,0,3)]),(6,[(1,0,3)]),(6,[(1,0,3),(0,2,3)]),(22,[(1,2,3)]),(6,[(1,0,3),(2,2,3)]),(6,[(1,3,4),(1,0,3)]),(6,[(2,3,4),(1,0,3)]),(6,[(1,2,4),(1,0,3)]),(6,[(1,0,3),(2,2,4)]),(6,[(2,0,3),(3,5,2)]),(36,[]),(6,[(0,1,3),(2,0,3)]),(6,[(2,1,3),(2,0,3)]),(22,[(2,2,3)]),(6,[(0,1,2),(2,0,3)]),(31,[(2,1,2)]),(9,[(2,0,1)]),(6,[(0,2,3),(2,0,3)]),(6,[(2,2,3),(2,0,3)]),(9,[(1,2,4)]),(9,[(3,2,4)]),(9,[(1,1,2)]),(6,[(3,0,3),(2,2,3)]),(6,[(1,3,4),(3,0,3)]),(6,[(3,0,3),(2,3,4)]),(6,[(1,2,4),(3,0,3)]),(6,[(0,0,2),(1,5,3)]),(6,[(0,0,2),(3,5,3)]),(6,[(0,1,3),(0,0,2)]),(31,[(0,0,1)]),(6,[(0,0,2),(2,1,3)]),(6,[(0,1,2),(0,0,2)]),(6,[(0,2,3),(0,0,2)]),(6,[(0,0,2),(2,2,3)]),(8,[(3,0,2)]),(6,[(2,0,2),(3,5,1)]),(6,[(2,0,2),(1,5,3)]),(6,[(2,0,2),(3,5,3)]),(8,[(3,0,2),(3,5,4)]),(6,[(0,2,3),(3,0,2)]),(6,[(3,0,2),(2,2,3)]),(6,[(3,0,2),(2,3,4)]),(6,[(0,1,3),(3,5,2)]),(6,[(0,1,3),(0,2,3)]),(6,[(2,2,3),(0,1,3)]),(6,[(2,1,3),(3,5,2)]),(8,[(0,1,4)]),(31,[(3,2,4)]),(6,[(0,2,3),(2,1,3)]),(6,[(2,2,3),(2,1,3)]),(21,[(1,2,3)]),(6,[(0,1,2),(3,5,3)]),(6,[(0,1,2),(1,5,4)]),(6,[(0,1,2),(3,5,4)]),(6,[(0,2,3),(0,1,2)]),(6,[(0,1,2),(2,2,3)]),(6,[(2,1,2),(1,5,3)]),(6,[(2,1,2),(3,5,3)]),(16,[(0,0,2)]),(34,[(0,1,2)]),(6,[(0,2,3),(2,2,3)]),(8,[(2,0,4),(0,0,4)]),(6,[(0,2,3),(1,2,3)]),(6,[(1,2,3),(2,5,4)]),(6,[(3,2,3),(1,5,0)]),(6,[(3,2,3),(3,5,0)]),(6,[(3,2,3),(3,5,1)]),(6,[(1,3,4),(0,5,2)]),(6,[(2,3,4),(3,5,2)]),(6,[(1,2,4),(0,5,3)]),(6,[(1,2,4),(2,5,3)]),(6,[(0,0,1)]),(6,[(0,0,3)]),(6,[(2,0,3)]),(6,[(0,0,2)]),(6,[(2,0,2)]),(6,[(0,1,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(6,[(2,1,4)]),(6,[(0,2,3)]),(6,[(2,2,3)]),(6,[(1,2,3)]),(6,[(3,2,3)]),(34,[(2,1,2)]),(6,[(1,3,4)]),(6,[(2,3,4)]),(6,[(1,2,4)]),(6,[(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,7,12,13,14,15,19,20,21,23,26,28,30,36,37,39,40,41,42,43,45,46,47,48,49,51,52,53,56,58],[3,6,8,9,10,11,16,17,18,22,24,27,29,31,32,33,35,38,50,57,59,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,128,4096,8192,16384,32768,524288,1048576,2097152,8388608,67108864,268435456,1073741824,68719476736,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,2251799813685248,4503599627370496,9007199254740992,72057594037927936,288230376151711744]
def stop_QM : List Nat := [8,64,256,512,1024,2048,65536,131072,262144,4194304,16777216,134217728,536870912,2147483648,4294967296,8589934592,34359738368,274877906944,1125899906842624,144115188075855872,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 301 301 4194303 30 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304,274877972480]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,15,23,29,36,8,48,50,30,14,31,51,18,114,191,147],[6,20,88,52,149,112,67,143,56,140,44,120,37,33,116,4],[7,55,84,91,123,62,148,22,49,47,76,125,12,19,10,110],[122,109,39,68,73,118,66,132,108,3,45,59,204,60,151,171],[71,200,83,72,144,257,89,9,119,42,46,117,152,159,101,187],[79,26,77,124,180,131,213,41,97,212,196,13,70,195,82,24],[260,27,43,102,142,53,169,193,201,210,292,78,202,85,261,272],[145,293,35,63,90,242,54,96,103,141,203,224,225,301,11,308],[309,313,314,316,133,307,310,312,317,319,40,359,211,302,303,315],[318,127,135,154,214,220,253,286,304,306,311,321,324,335,336,337],[338,339,341,342,355,146,221,284,285,295,25,32,57,320,322,331],[332,333,334,340,343,344,345,354,360,153,379,380,381,383,384,385],[199,209,279,287,288,289,294,5,305,16,58,80,323,325,326,330],[346,348,98,349,353,100,358,382,386,387,182,184,194,197,215,408],[452,249,264,274,281,283,297,298,34,327,329,347,350,351,352,105],[363,364,365,366,368,369,372,373,374,375,376,377,378,156,161,177],[179,188,198,399,400,401,402,409,427,428,429]]
def stop_d_3 : List (List Nat) := [[w63,w226,w227,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w63,w97,w226,w45,w228],[w63,w5,w226,w45,w229],[w63,w5,w226,w230,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [591]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 3 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w0,w2,w6,w231,w92,w232],[w33,w97,w6,w226,w45,w228],[w33,w5,w6,w226,w45,w229],[w63,w72,w5,w226,w45,w228],[w100,w63,w5,w226,w45,w228],[w63,w5,w226,w45,w228,w233],[w234,w63,w5,w226,w45,w228],[w71,w97,w6,w226,w45,w228],[w71,w5,w6,w226,w45,w229],[w16,w235,w5,w6,w45,w236],[w237,w235,w2,w5,w6,w228],[w42,w237,w33,w5,w45,w228],[w16,w63,w5,w6,w45,w238],[w16,w63,w5,w6,w45,w236],[w16,w63,w97,w6,w45,w228],[w16,w63,w5,w6,w45,w229],[w237,w0,w5,w6,w45,w236],[w0,w239,w20,w6,w92,w228],[w0,w239,w2,w6,w92,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 16 [16079244159603592960,1156846764861812992,1067394833013736015]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 19 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w0,w2,w5,w6,w231,w92,w228],[w0,w2,w5,w6,w231,w45,w232],[w240,w0,w2,w5,w6,w231,w45],[w241,w0,w2,w5,w6,w45,w232],[w240,w241,w0,w2,w5,w6,w45],[w102,w15,w242,w2,w5,w6,w228],[w235,w2,w5,w6,w226,w45,w228],[w33,w72,w5,w6,w226,w45,w228],[w63,w2,w5,w6,w226,w45,w228],[w63,w2,w5,w226,w45,w228],[w243,w2,w5,w6,w226,w45,w228],[w71,w72,w5,w6,w226,w45,w228],[w234,w71,w5,w6,w226,w45,w228],[w0,w5,w6,w226,w45,w229],[w42,w0,w244,w5,w60,w6,w228],[w102,w42,w0,w244,w5,w6,w228],[w42,w16,w235,w5,w6,w45,w228],[w234,w16,w235,w5,w6,w45,w228],[w102,w16,w235,w2,w5,w6,w228],[w16,w33,w5,w6,w45,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 19) (nx := stop_x_5) (decHints stop_P 62 [14479723007581507404,18162795137305959515,15635758162325224896,15416333773689912927,17307233266511966255,10400203384785207349,1953156035382931737,3242641275750124367,30235818378836815]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w42,w16,w33,w5,w45,w99,w228],[w102,w42,w16,w33,w5,w45,w228],[w16,w245,w5,w6,w45,w228],[w16,w33,w5,w6,w150,w45,w228],[w16,w33,w5,w6,w45,w229],[w33,w2,w5,w6,w246,w45,w228],[w237,w33,w2,w5,w6,w45,w228],[w63,w243,w2,w5,w6,w45,w228],[w16,w63,w247,w5,w6,w45,w228],[w42,w16,w63,w5,w6,w45,w228],[w16,w63,w72,w5,w6,w45,w228],[w234,w16,w63,w5,w6,w45,w228],[w16,w71,w5,w6,w67,w228],[w16,w71,w5,w6,w45,w236],[w16,w71,w5,w6,w150,w45,w228],[w16,w71,w5,w6,w45,w229],[w16,w0,w5,w6,w67,w99,w228],[w16,w0,w5,w60,w6,w45,w236],[w16,w0,w5,w6,w45,w99,w236],[w102,w16,w0,w5,w6,w45,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 19) (nx := stop_x_5) (decHints stop_P 79 [3410632439038463083,1958506594962522868,17721716576104704795,3419638870981073999,5693385898309244400,15190903145752238858,17415457031288026354,16581972923991982164,3250299265789682417,14996229453613302480,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w59,w16,w0,w5,w6,w45,w236],[w42,w16,w0,w5,w60,w99,w228],[w42,w0,w248,w5,w6,w45,w228],[w42,w237,w0,w5,w6,w45,w228],[w16,w249,w5,w6,w150,w45,w228],[w234,w0,w5,w6,w246,w45,w228],[w0,w248,w2,w5,w60,w6,w228],[w58,w0,w5,w6,w250,w45,w228],[w58,w251,w0,w5,w6,w45,w228],[w251,w0,w5,w6,w45,w228],[w59,w58,w0,w5,w6,w45,w232],[w59,w240,w58,w0,w5,w6,w45],[w235,w178,w2,w5,w6,w45,w228],[w235,w0,w2,w5,w6,w45,w236],[w102,w33,w178,w2,w5,w45,w228],[w0,w2,w245,w5,w6,w45,w232],[w240,w0,w2,w245,w5,w6,w45],[w63,w178,w2,w5,w6,w45,w228],[w71,w2,w5,w6,w34,w252,w228],[w0,w2,w5,w6,w253,w45,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 19) (nx := stop_x_5) (decHints stop_P 23 [5521454671149892304,3389890048273072255,3586125500212]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w2,w254,w5,w6,w45,w232],[w240,w0,w2,w254,w5,w6,w45],[w0,w2,w5,w6,w62,w45,w229],[w63,w0,w2,w5,w6,w45,w238],[w63,w0,w2,w5,w6,w45,w236],[w63,w0,w2,w5,w6,w45,w229],[w0,w2,w255,w5,w6,w45,w232],[w240,w0,w2,w255,w5,w6,w45],[w0,w239,w2,w5,w6,w92,w228],[w93,w0,w239,w2,w5,w6,w228],[w0,w239,w2,w5,w6,w45,w232],[w240,w0,w239,w2,w5,w6,w45],[w0,w2,w5,w139,w6,w67,w228],[w71,w0,w2,w5,w6,w67,w232],[w240,w71,w0,w2,w5,w6,w67],[w0,w2,w5,w256,w6,w45,w236],[w257,w2,w5,w6,w45,w236],[w42,w222,w2,w5,w6,w45,w236],[w222,w2,w5,w6,w45,w236],[w42,w0,w5,w60,w6,w45,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 19) (nx := stop_x_5) (decHints stop_P 41 [3981029181945228563,5716743977067630337,10360796813561163086,15000907162893413788,4574862471884500695,60393910503]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w42,w59,w0,w5,w6,w45,w229],[w220,w0,w2,w6,w258,w45,w232],[w220,w0,w2,w60,w6,w92,w232],[w70,w0,w2,w6,w258,w45,w232],[w70,w0,w2,w60,w6,w92,w232],[w59,w259,w0,w5,w6,w45,w232],[w59,w240,w259,w0,w5,w6,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 19) (nx := stop_x_5) (decHints stop_P 4 [677260228399]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 87 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w2,w5,w60,w6,w260,w45,w228],[w102,w0,w2,w5,w6,w260,w45,w228],[w0,w2,w5,w6,w231,w45,w228],[w241,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w261,w45,w228],[w262,w0,w2,w5,w6,w45,w228],[w15,w242,w2,w5,w6,w45,w228],[w36,w15,w2,w5,w60,w6,w45,w228],[w36,w15,w2,w5,w6,w45,w99,w228],[w102,w36,w15,w2,w5,w6,w45,w228],[w59,w36,w15,w2,w5,w6,w45,w228],[w15,w263,w2,w5,w6,w45,w228],[w15,w0,w2,w5,w60,w6,w99,w228],[w33,w2,w5,w6,w226,w45,w228],[w71,w2,w5,w6,w226,w45,w228],[w0,w72,w5,w6,w226,w45,w228],[w234,w0,w5,w6,w226,w45,w228],[w0,w2,w5,w60,w6,w226,w45,w228],[w102,w0,w2,w5,w6,w226,w45,w228],[w0,w2,w5,w6,w264,w226,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 317 [18238205265805441794,5499265689063201772,17464785973114946998,6967966589116486709,6587177552096264843,18257323728245756993,5837230966030960344,8614176614801431377,12913843992052121974,1262509283757525024,3508660447684881499,25928710633210035,15842286742121096528,6636933776599310107,1091489728646672818,3316274131787210498,153122753946344540,12453312726329834928,18071343882949232703,17922280069424873651,5716458707320081331,15780616390140920827,16069984747675320539,2223478550754029632,384018729724232704,15195448667970520309,1844462439959083803,13308510792725926977,11026587944114389000,8367119695560248081,17820393891052749808,2000932995]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w2,w5,w6,w264,w45,w228],[w265,w0,w2,w5,w6,w226,w45,w228],[w58,w0,w266,w5,w6,w45,w228],[w0,w267,w2,w5,w6,w45,w228],[w268,w0,w2,w5,w6,w45,w228],[w42,w0,w266,w5,w6,w45,w228],[w0,w244,w2,w5,w6,w269,w45,w228],[w0,w2,w5,w6,w269,w45,w228],[w270,w0,w244,w2,w5,w6,w45,w228],[w270,w0,w2,w5,w6,w45,w228],[w42,w0,w244,w5,w6,w45,w228],[w0,w244,w2,w5,w60,w6,w228],[w102,w0,w244,w2,w5,w6,w228],[w16,w235,w2,w5,w6,w45,w228],[w42,w16,w33,w5,w6,w45,w228],[w16,w33,w72,w5,w6,w45,w228],[w234,w16,w33,w5,w6,w45,w228],[w16,w33,w2,w5,w60,w6,w45,w228],[w16,w33,w2,w5,w6,w45,w99,w228],[w102,w16,w33,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 451 [17752024640975340034,2193606241724593682,2117181674206475019,565223787770228,7740423014660020376,12760480470682212812,807001293198157509,1536044141617375880,3678145757860031067,1757828070034748939,1769920499387801848,10310577284512430721,5837230754468160254,8614176614801431377,795854310009698151,10309194133638165363,6149685254190949998,12773359069271186200,14323358350824223536,17295319973430892130,10606285583802147853,36301542557769502,1591590778719789359,1366300377729797622,517324491677999,17374833001382280444,17311697295534128131,7129268050566543107,1031881007429711135,5833500860135617819,1105058396337164108,17338579488321851637,17775737444768165664,5746859072136675367,14757231584782205693,11457632442210460080,5827450041855057409,3023798173435359233,922323277088829184,7710637605847633392,13069220662383162096,5477216089812307446,7710284959886307435,13965780229905411020,58713342]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w59,w16,w33,w2,w5,w6,w45,w228],[w16,w63,w2,w5,w6,w45,w228],[w42,w16,w71,w5,w6,w45,w228],[w16,w71,w72,w5,w6,w45,w228],[w234,w16,w71,w5,w6,w45,w228],[w16,w0,w5,w6,w67,w45,w228],[w16,w0,w5,w6,w45,w236],[w42,w16,w0,w5,w60,w6,w45,w228],[w42,w16,w0,w5,w6,w45,w99,w228],[w102,w42,w16,w0,w5,w6,w45,w228],[w42,w59,w16,w0,w5,w6,w45,w228],[w16,w0,w5,w6,w150,w45,w228],[w16,w0,w5,w6,w45,w229],[w234,w16,w0,w5,w60,w6,w45,w228],[w234,w59,w16,w0,w5,w6,w45,w228],[w0,w2,w5,w60,w6,w246,w45,w228],[w0,w2,w5,w6,w246,w45,w228],[w70,w16,w0,w5,w60,w6,w45,w228],[w59,w16,w0,w2,w5,w60,w6,w228],[w16,w0,w2,w5,w60,w6,w99,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 347 [17888824512626755359,13039415282666118402,9846080761961757,17617881572088017471,14177863031856447267,2762036861739556,17293954468068884251,2228437708379717824,55449265280917936,14988058663340810244,121599865710251518,17144390061194147359,2242794963712285692,441073144054210310,396091298612048687,12826728793672409584,6142505299356614689,1000081774192211055,8889550957290094382,9797140458704659294,17876317101788903279,17659862808034807621,9723483734389813606,17924590513534286143,8006022798226509703,2312300510193844647,12759235415978945407,8427326722473808305,247467093324073697,7129681664050887518,6481185756679353903,5490714894926885617,6107511363838540605,3442172831092522322,11512623354162255121,1449617011213452725,7013805783539324436,16106825821632201926,3408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w248,w2,w5,w6,w45,w228],[w237,w0,w2,w5,w6,w45,w228],[w271,w0,w2,w5,w6,w45,w228],[w59,w16,w272,w2,w5,w6,w45,w228],[w0,w273,w2,w5,w6,w45,w228],[w58,w0,w2,w5,w60,w6,w45,w228],[w58,w0,w2,w5,w6,w45,w99,w228],[w102,w58,w0,w2,w5,w6,w45,w228],[w59,w58,w0,w2,w5,w6,w45,w228],[w58,w0,w5,w6,w45,w274,w228],[w58,w0,w273,w5,w6,w45,w228],[w58,w0,w5,w60,w6,w45,w228],[w58,w0,w5,w6,w45,w99,w228],[w102,w58,w0,w5,w6,w45,w228],[w59,w58,w0,w5,w6,w45,w228],[w235,w2,w5,w6,w34,w45,w228],[w42,w235,w0,w2,w5,w6,w45,w228],[w234,w235,w0,w2,w5,w6,w45,w228],[w235,w0,w2,w5,w60,w6,w228],[w102,w235,w0,w2,w5,w6,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 455 [283796436956566098,807000939848757595,13790849164885512415,3391808857026932672,17311655682694403408,3678055791712557827,18166934789184953611,18205784103388720925,4540754075976921135,1520898471904830192,6995801342104107611,5832638370115433227,5943655411125757199,1005904779792158802,12912014849741272740,1843820621431503120,7716098487830846527,1510660170322745009,7715042955252642080,144856375173964139,7767602872363378944,12763042538006317675,7769263642341548305,17374496789724508440,1993008620882788713,14729985211136224364,144908972843368888,1016548768411548073,12373281997017893512,36611023254888321,13306035285616239232,9812226417649043126,1993159503431471544,3168963395576177081,2233972339536266175,1127324126480900773,3895044855027618037,9181240891810096415,6872952442281110012,5484087223673693861,9414922546375582306,18434432977949196840,562424678628]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w235,w0,w2,w5,w6,w45,w228,w275],[w33,w178,w2,w5,w6,w45,w228],[w33,w2,w5,w34,w45,w99,w228],[w102,w33,w2,w5,w34,w45,w228],[w276,w33,w2,w5,w6,w34,w45,w228],[w33,w0,w2,w5,w6,w45,w236],[w42,w33,w0,w2,w5,w45,w99,w228],[w102,w42,w33,w0,w2,w5,w45,w228],[w0,w2,w245,w5,w6,w45,w228],[w33,w0,w2,w5,w6,w150,w45,w228],[w33,w0,w2,w5,w6,w45,w229],[w277,w0,w2,w5,w6,w45,w228],[w278,w0,w2,w5,w6,w45,w228],[w279,w33,w0,w2,w5,w6,w45],[w33,w0,w280,w5,w6,w45,w228],[w281,w0,w2,w5,w6,w45,w228],[w63,w2,w5,w6,w34,w45,w228],[w71,w178,w2,w5,w6,w45,w228],[w71,w2,w5,w60,w6,w34,w45,w228],[w59,w71,w2,w5,w6,w34,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 414 [4539640247036060486,13971343651691862525,12081656727970223866,8697787113354741674,9762221655512810023,9759784747777163264,2132166937807456395,13118414461410954234,15983574157632799450,14407815458345308886,3242635651510514509,17777796163209724624,9217774882933206896,5887630921852460547,12751394785439188225,2666430437875538689,2158457732010806098,12754669232253767510,555867825903764230,2163613718562937696,2798618192093643423,13424204714994176529,50437563321684229,2306549939877644800,2612751004040107345,5907085586397339650,7725559609694560119,13417127873311370093,4947951544350260150,1191895992295143098,685426207470165768,9358527906500461696,6129962215395160064,801715525005006257,1006192436800696843,11457208196376734263,6676624021769724379,7057950655465326016,18266637398196356130,1243619388]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w71,w2,w5,w6,w34,w45,w228,w275],[w282,w71,w2,w5,w6,w34,w45,w228],[w0,w178,w2,w5,w60,w6,w45,w228],[w102,w0,w178,w2,w5,w6,w45,w228],[w187,w0,w2,w5,w60,w6,w45,w228],[w187,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w283,w99,w228],[w279,w0,w2,w5,w6,w34,w45],[w0,w2,w5,w6,w283,w45,w228,w275],[w0,w2,w5,w6,w34,w252,w45,w228],[w282,w0,w2,w5,w6,w283,w45,w228],[w0,w2,w5,w6,w283,w62,w45,w228],[w0,w2,w5,w6,w283,w45,w228,w284],[w0,w2,w5,w285,w6,w34,w45,w228],[w0,w2,w5,w285,w34,w45,w228],[w286,w0,w2,w5,w34,w45,w228],[w0,w2,w5,w6,w287,w45,w228],[w288,w0,w2,w5,w6,w45,w228],[w0,w188,w2,w5,w60,w6,w45,w228],[w102,w0,w188,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 282 [1212584506935341762,1089095962463641359,8684106212199952735,2259423076364059602,801643216772989424,17302738775138896691,15057587923181842177,17921917244095905039,17488448623618791181,4301997331344463629,4884061234904136503,6846100801461171828,879060832225316960,12925458965285178468,9811138760139124832,13237721819449115592,3694331641577326039,8834976435542318396,5239330925576928316,15408244861199565620,4883552428987839925,13885495608771019330,12778139674698176691,12760236329244298741,3082319293623350064,13623953735692696848,2889989397]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w40,w2,w5,w6,w253,w45,w228],[w42,w0,w2,w5,w6,w253,w45,w228],[w234,w0,w2,w5,w6,w253,w45,w228],[w0,w2,w5,w6,w253,w99,w228],[w0,w2,w5,w6,w253,w45,w228,w275],[w282,w0,w2,w5,w6,w253,w45,w228],[w35,w80,w2,w5,w6,w45,w228,w275],[w282,w35,w80,w2,w5,w6,w45,w228],[w102,w35,w0,w40,w2,w5,w45,w228],[w35,w0,w2,w5,w6,w45,w236],[w102,w35,w42,w0,w2,w5,w45,w228],[w0,w2,w254,w5,w6,w45,w228],[w35,w151,w0,w2,w5,w6,w45,w228],[w35,w0,w2,w5,w6,w45,w229],[w289,w0,w2,w5,w6,w45,w228],[w35,w0,w2,w5,w290,w6,w45,w228],[w279,w35,w0,w2,w5,w6,w45],[w35,w0,w280,w5,w6,w45,w228],[w0,w2,w5,w6,w291,w45,w228],[w35,w0,w2,w5,w285,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 283 [12820651652776595649,7047032827545638911,4939043547173596194,880487826632150135,203137230691503204,15193664998502236881,3687841107889278989,2209863134534762667,5837141347909159888,6565083165231210321,16071995818917564417,12754669136523426145,556962802046075649,12685148365187128160,13452278535097614337,140954853782458666,807001013147926875,4229726704907710896,12356675832330522283,1006408093891263403,2274599357847885591,17487693135458402800,3043450379050945,16649243158197235743,13093758156034605570,795765219500144058,2726325606151303346,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w292,w0,w2,w5,w60,w6,w45,w228],[w292,w0,w2,w5,w6,w45,w99,w228],[w102,w292,w0,w2,w5,w6,w45,w228],[w59,w292,w0,w2,w5,w6,w45,w228],[w0,w242,w2,w5,w60,w6,w228],[w102,w0,w242,w2,w5,w6,w228],[w0,w242,w2,w5,w6,w45,w228,w275],[w0,w242,w2,w5,w6,w228,w293],[w276,w0,w242,w2,w5,w6,w228],[w279,w36,w0,w2,w5,w6,w45],[w0,w294,w2,w5,w6,w45,w228],[w36,w0,w2,w5,w285,w45,w228],[w286,w36,w0,w2,w5,w45,w228],[w0,w2,w5,w6,w295,w45,w228],[w0,w296,w2,w5,w6,w45,w228],[w0,w72,w2,w5,w6,w62,w45,w228],[w234,w0,w2,w5,w6,w62,w45,w228],[w0,w2,w5,w60,w6,w62,w45,w228],[w0,w2,w5,w60,w62,w45,w228],[w63,w247,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 350 [17375152694760686577,17299535750479535904,1301282048560992192,4990105519581576475,9668221688621712480,38292176065028479,9808248420243507743,5047194714923901434,792820554229851811,14778544640084650507,49551692249211386,10732564344564678667,14778545368336546127,12065160775593014186,12014050926567078707,1661256104388131396,1918549937971005895,163296967817277781,14772071430181882635,2638056579856565720,9404080002950202440,3056724569562599439,1095294431528724338,2168853010135699680,11050555516090324245,2675335200473702681,1250744345747085333,11029738847508063574,6628948396117229791,2625811186883564939,4933425539589301186,17825084536518721781,250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w42,w63,w0,w2,w5,w6,w45,w228],[w63,w0,w72,w2,w5,w6,w45,w228],[w234,w63,w0,w2,w5,w6,w45,w228],[w63,w0,w2,w5,w60,w45,w228],[w59,w63,w0,w2,w5,w45,w228],[w0,w2,w255,w5,w6,w45,w228],[w0,w239,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w6,w67,w228],[w71,w0,w2,w5,w6,w45,w236],[w71,w0,w2,w5,w6,w150,w45,w228],[w151,w71,w0,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w6,w45,w229],[w297,w0,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w6,w252,w228],[w298,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w299,w45,w228],[w300,w0,w2,w5,w6,w45,w228],[w0,w140,w5,w6,w299,w45,w228],[w300,w0,w140,w5,w6,w45,w228],[w301,w0,w2,w5,w256,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 494 [5844676123343794031,9151685993742550175,1684218692046949876,4794178497398407628,11972297073816273477,13431461036763750902,1297262788162466881,10956683607616344338,12686927270304710879,1092615448399229744,12778150368987128108,6135515130032033269,10116276591530242,17469990359108153919,14695533726683576093,123425875362383734,15850058308583948720,15064544064185753279,558214850188336829,204772075141018320,17433064914964972240,2256869039522914672,13617478892531399,17752053368310430481,3959192848228352139,36293092154803743,2306665355372785328,12732340165353870673,17874517759912853536,17790333565698583680,4517163410981120896,429565320094489443,210309219394936859,818507153375842592,16936686946065845026,2382044356307499023,1665796452566192727,8480713247001220369,12912019436694247771,9897523389446378784,9298581979387990363,565715678566673,13564589302139653183,12876271003865704731,1233583472919100347,1198725763878831131,2170130714]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w42,w0,w2,w5,w256,w6,w45,w228],[w0,w302,w2,w5,w6,w45,w228],[w303,w0,w2,w5,w6,w45,w228],[w87,w0,w2,w5,w6,w67,w228],[w87,w0,w2,w5,w6,w45,w236],[w0,w2,w5,w60,w6,w304,w45,w228],[w0,w2,w5,w60,w304,w45,w228],[w263,w0,w305,w5,w6,w45,w228],[w306,w263,w0,w5,w6,w45,w228],[w306,w0,w5,w6,w45,w228],[w263,w0,w2,w5,w60,w45,w228],[w59,w263,w0,w2,w5,w45,w228],[w0,w307,w2,w5,w6,w45,w228],[w308,w0,w2,w5,w6,w45,w228],[w59,w0,w2,w5,w60,w6,w228,w309],[w0,w2,w5,w310,w6,w45,w228],[w311,w0,w2,w5,w60,w6,w45,w228],[w311,w0,w2,w5,w6,w45,w228],[w312,w0,w2,w5,w60,w6,w45,w228],[w0,w2,w5,w60,w6,w313,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 419 [725662629799656511,2691932968339199393,3389533983406555474,1176936767552656121,1153244015241186139,2020428254708183819,126388925150006799,12807309216987269905,15064544064185752764,18154809639868163069,791709561859328,2242234546796773245,17331738434909663984,7820157774030929929,6686776218503673856,3200942265773588639,686455932288598184,576463813466557056,11015242081683123308,13526767684511328649,4936021333290695595,2263621788577812918,1992387502650327795,14424803060349617322,17492764971353807881,8045387926329634643,3508941964089951674,1855493801872781491,3196997439172949,13334889335525491211,3058145561817092344,13093395772795302411,14280434323916840036,51244510198078315,5429957213910250055,13885917096275368779,2162989793740372425,3798504831040503371,7759715]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w0,w2,w5,w6,w314,w45,w228],[w315,w0,w5,w316,w6,w45,w228],[w315,w0,w5,w6,w45,w228],[w317,w0,w2,w5,w6,w45,w228],[w312,w0,w2,w5,w318,w6,w45,w228],[w0,w2,w5,w318,w6,w45,w228],[w0,w2,w5,w6,w313,w45,w319,w228],[w0,w2,w5,w6,w45,w319,w228],[w320,w0,w2,w5,w6,w313,w45,w228],[w320,w0,w2,w5,w6,w45,w228],[w42,w183,w0,w5,w6,w45,w228],[w183,w0,w2,w5,w60,w6,w228],[w102,w183,w0,w2,w5,w6,w228],[w0,w40,w2,w5,w60,w99,w228],[w222,w40,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w45,w321,w236],[w42,w257,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w67,w45,w236],[w0,w2,w5,w6,w67,w322,w45],[w0,w2,w5,w6,w67,w99,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 444 [6600970083651756210,11169010270473293467,14446990358562511883,1433174545944819862,16365685881188648190,6129962205537937554,5431415941990299057,5217905816199967499,6578452085514306167,807001365032480331,3931888473438844535,3527927485948822018,13219195234382472974,7764330758503084208,14245260632818483814,3678038194867518411,2168414318131854347,1249102443791310592,4927295614582561075,9982337179973981718,17907520251488208920,10590927729999686802,9812568615592053039,5226554879018221340,215978666625040820,4552609384867976,16248161803388647376,15679807110325458899,15554341371842394999,17077652037805855540,1080894714077449936,17081044164788882686,17208747723520516576,16851798914032861440,15219018939443789746,17429280206935233012,8323200825104077287,18338631230229262519,4678315398481080197,2003879796]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w42,w0,w2,w5,w60,w6,w45,w236],[w102,w42,w0,w2,w5,w6,w45,w236],[w0,w2,w5,w60,w6,w45,w236],[w0,w2,w5,w6,w45,w99,w236],[w102,w0,w2,w5,w6,w45,w236],[w59,w0,w2,w5,w6,w45,w236],[w42,w0,w2,w5,w60,w6,w322,w45],[w42,w151,w0,w5,w6,w45,w228],[w42,w0,w5,w6,w45,w229],[w42,w0,w72,w5,w60,w6,w45,w228],[w42,w59,w0,w72,w5,w6,w45,w228],[w234,w42,w0,w5,w60,w6,w45,w228],[w0,w2,w5,w60,w6,w323,w45,w228],[w42,w0,w2,w5,w60,w99,w228],[w42,w222,w2,w5,w6,w45,w228],[w0,w2,w97,w6,w150,w45,w228],[w151,w0,w2,w97,w6,w45,w228],[w0,w2,w97,w6,w45,w229],[w324,w0,w2,w97,w6,w45],[w151,w0,w2,w5,w6,w150,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 425 [17379900103404359148,1373647376542071681,8635602690385427923,13022014825349461207,3243390455784977599,1022596218994496272,1005163765461739479,2202149240427369,1716772495450647933,15555353801398144465,13582161579512902871,204873959428947214,9069539080759612112,13217920437381478269,10439196291769399737,80714652550635451,79527208780109968,3329824639334561505,6787364309921892601,5890866114309632244,1736413466500092993,5676854520248541064,17431116350662898805,9653316872148905861,8610478825279290895,13598407453955834098,2036783730423460860,17816231292188819279,14682011930692898784,1088776546786932939,1288047149151215870,11592034614828274207,15677358017220787440,14656508799902097912,4183264740080596683,1790499679413288177,1806227037448031073,78357697385439455,11592003288427266321,17743785167403191828,13123132409369287181,16984174935102503787,11385400029343365985,16811399339213689569,8794957917639317857,515985686]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w2,w5,w6,w150,w45,w229],[w324,w0,w2,w5,w6,w150,w45],[w249,w0,w2,w5,w6,w150,w45,w228],[w0,w2,w5,w60,w6,w150,w45,w228],[w0,w2,w5,w60,w150,w45,w228],[w151,w0,w2,w5,w6,w45,w229],[w151,w324,w0,w2,w5,w6,w45],[w151,w325,w0,w2,w5,w6,w45,w228],[w151,w0,w280,w5,w6,w45,w228],[w151,w0,w2,w5,w60,w45,w228],[w59,w151,w0,w2,w5,w45,w228],[w0,w2,w5,w60,w6,w45,w229],[w59,w0,w2,w5,w6,w45,w229],[w326,w0,w2,w5,w290,w6,w45,w228],[w234,w70,w0,w5,w60,w6,w45,w228],[w234,w59,w0,w2,w5,w60,w6,w228],[w327,w0,w5,w60,w6,w45,w228],[w0,w2,w328,w60,w6,w45,w228],[w329,w2,w5,w6,w219,w45,w228],[w0,w2,w5,w6,w219,w45,w228,w330]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 359 [3321581605244493840,12793053020526518495,4304234397040212887,13374335415221994255,16221404020419377336,17546572475537628819,12804984718751629680,892452556516487441,2167106765464814711,17562966467366590843,10456266592925725618,50437605375997545,3112288510687756574,6994866183310227487,13914303714845131270,16279407337775080526,7226047953537501585,7377681931878162785,16116709559374340378,3904904208971840160,8884329968253743457,5418757907557002827,3538422364758238763,13128263924537064211,17417138574783101364,2333628122134581056,144785851268030816,7379256595322410694,14295018018969929403,14323318398422246596,9648543039347910754,11804411703105286582,12905911040002410182,760833]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w2,w5,w60,w6,w219,w99,w228],[w0,w331,w2,w5,w60,w6,w45,w228],[w0,w2,w5,w332,w60,w6,w45,w228],[w220,w70,w0,w2,w5,w6,w45,w228],[w220,w0,w2,w5,w6,w258,w45,w228],[w220,w0,w2,w5,w60,w6,w92,w228],[w220,w0,w2,w5,w60,w6,w45,w232],[w220,w240,w0,w2,w5,w60,w6,w45],[w220,w0,w2,w5,w6,w45,w228,w330],[w220,w0,w2,w5,w60,w6,w99,w228],[w0,w2,w5,w60,w6,w45,w333],[w70,w21,w0,w5,w60,w6,w45,w228],[w70,w0,w2,w5,w6,w258,w45,w228],[w70,w0,w2,w5,w60,w6,w92,w228],[w70,w0,w2,w5,w60,w6,w45,w232],[w70,w240,w0,w2,w5,w60,w6,w45],[w70,w0,w2,w5,w60,w6,w99,w228],[w0,w2,w5,w60,w6,w334,w228],[w0,w280,w5,w6,w45,w335],[w59,w259,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 169 [16097080290835275999,5421495780430847056,13023779265205854129,12311890420662841861,14553046436239438479,12741576339260764191,502729649257552896,13238475235493351451,3799268680892987316,5425818667539924147,5492420882544137563,10632737007271365707,13731721035886703759,7148536649154847204,4475979968564774500,18136526471096397331,13555766651684396993,76136143378]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w59,w259,w0,w5,w6,w45,w228],[w59,w0,w2,w5,w336,w6,w45,w228],[w59,w272,w0,w2,w5,w6,w45,w232],[w59,w240,w272,w0,w2,w5,w6,w45],[w59,w0,w224,w2,w5,w6,w45,w232],[w59,w240,w0,w224,w2,w5,w6,w45],[w0,w2,w5,w285,w6,w337,w45,w228],[w338,w0,w2,w5,w285,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 87) (nx := stop_x_6) (decHints stop_P 65 [1986574046877260705,15704528788503191994,8096251790782217887,18279918467071058426,16108122208461918001,4168912752828084400,9387137996626626745,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ (((stop_d_7_7 ++ stop_d_7_8) ++ (stop_d_7_9 ++ stop_d_7_10)) ++ ((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ stop_d_7_14))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_7 stop_l_7_8) (LevelN_append stop_l_7_9 stop_l_7_10)) (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 stop_l_7_14))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 288 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w2,w5,w6,w260,w45,w228],[w339,w0,w2,w5,w6,w45,w228],[w206,w0,w2,w5,w6,w45,w228],[w36,w15,w2,w5,w6,w45,w228],[w80,w15,w2,w5,w6,w45,w228],[w15,w0,w2,w5,w60,w6,w45,w228],[w15,w0,w2,w5,w6,w45,w99,w228],[w102,w15,w0,w2,w5,w6,w45,w228],[w59,w15,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w226,w45,w228],[w0,w266,w2,w5,w6,w45,w228],[w0,w244,w2,w5,w6,w45,w228],[w16,w33,w2,w5,w6,w45,w228],[w16,w71,w2,w5,w6,w45,w228],[w42,w16,w0,w5,w6,w45,w228],[w16,w0,w72,w5,w6,w45,w228],[w234,w16,w0,w5,w6,w45,w228],[w16,w0,w2,w5,w60,w6,w45,w228],[w16,w0,w2,w5,w6,w45,w99,w228],[w102,w16,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1662 [2473129703123264033,10456836903752442450,1249487148153246097,1995641031821975311,13212564845518879115,13516656619691034053,8236821024562975951,8313465110694425183,4085733225497314756,3325108686656417975,6655054803797864725,5358299568215017692,3186362366565939784,1808494385769357579,1301278673370947825,17990061285639655951,17494561566555187981,3183072661863934733,6417367041708305338,13356671291067076950,6871380796156697701,818588862270279966,17406853472508256801,12781524769964093840,10517696205846854427,7336184544086440297,13527506021266880799,144838626921263327,11885808803802796112,16180912034429411808,5836558812330283261,17298133752573132703,5711971289953996793,67571556521325813,3426958872512364431,2462430498933506080,2720786271692792288,1142595981788718126,5832642070899178933,2241626975623821583,1121668646244684281,10516390079423516153,12803926479622372347,1950535122778002964,1973780059551401414,12834128620927404875,12804946617932193825,16076612279773500689,13380440349964614064,13136943157715120369,17807076757576151265,8620751304382275376,3394077054122369786,3124532745205978186,1112660821201187599,10518771921698386423,5859474618968089330,13136734765899682297,2274875328878580209,1498629477951995081,1296280041264353777,6561483178664563186,13371740139992719189,14754703643275032769,14976386020197523150,17951142495552429963,17072214867185548417,17951227167804227069,2004961622729887340,1948962931319353623,1536046447269622289,1991419762589765113,2241522114990644108,8582624059094596021,13957422402376189034,16076474037965010887,3521563240080211376,17559599834158076349,8426862977356595316,315035729644370768,2006652954621489211,8150337847666229471,15839649743121404181,17832437946255260955,15903324879201876403,15819911545671622073,10049984762507292945,897403748751452151,13513907697740090251,94614852508289979,16607277090880272,7714951692101595195,6593852179380657439,8034722295392558188,12928439810949153953,7715065381866163254,7716550085637643551,15824128014094636721,9982947365947815609,2574488247737281387,4252437087078464336,12683174505493496752,13119362133266545411,17397235734497054133,5332172951653572586,13127771053206757649,11333292646548969744,15823909238353272081,9293700553764531641,18229542109443193307,7131467056501712511,4264847340639060214,526704568453235170,4252436240679320379,9164297880467755554,1517133434071293479,17323983207367356523,15129474414031170358,15799469393100621552,13165200229479068719,9797140458805970621,13167624564365903727,12698808453577780422,12698808464264859315,2460003588986089539,2170772983472345637,11317218556456328912,15032355783110553757,17122043602396842457,5543328595731803611,15808477870253141467,1117163390603426892,16284032155561779960,1537153647176638753,5900010125423648558,9164283867481837909,3315334519075189012,11500286031473543551,17526108882861001206,2167732889577930643,1458630057190583826,9164266067793613486,4472286496422977034,11093229090462831551,14970450679841067489,17523985671172256191,16216073646665044289,17717514920473071908,819124408409122113,9164267167305216737,14409182222407654923,18157209923449189935,7010746657177046043,4401531822406497233,15457432952235844561,5425444847542420547,2316190494033124109,17925404879429239760,17925764261893394706,1366768267935095657,17320757304422903675,14973764609494302545,11742889123433612799,12068011989428073231,5124840323415295775,3140730774532068372,2265582325808034575,2819249458153222391,287156183876371196,5907627803629190191,18193243954959101777,18219301499340603259,4610837955656097550,13912907821810401785,1233214254545236447,6174700221683990994,18193412312448180165,14501366035755564172,13966137144410889934,15295382247027134347,9366303910427885505,18166826000280710397,18166389564224769821,1016405892594203407,17374499568892]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w59,w16,w0,w2,w5,w6,w45,w228],[w58,w0,w2,w5,w6,w45,w228],[w58,w0,w5,w6,w45,w228],[w235,w0,w2,w5,w6,w45,w228],[w33,w2,w5,w6,w34,w45,w228],[w33,w0,w40,w2,w5,w6,w45,w228],[w42,w33,w0,w2,w5,w6,w45,w228],[w33,w0,w72,w2,w5,w6,w45,w228],[w138,w33,w0,w2,w5,w6,w45,w228],[w234,w33,w0,w2,w5,w6,w45,w228],[w33,w0,w2,w5,w60,w6,w45,w228],[w33,w0,w2,w5,w6,w45,w99,w228],[w102,w33,w0,w2,w5,w6,w45,w228],[w59,w33,w0,w2,w5,w6,w45,w228],[w33,w0,w2,w5,w6,w45,w228,w275],[w282,w33,w0,w2,w5,w6,w45,w228],[w33,w0,w2,w5,w6,w45,w228,w293],[w276,w33,w0,w2,w5,w6,w45,w228],[w71,w2,w5,w6,w34,w45,w228],[w0,w178,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1467 [887762575895273751,12837157794673008922,1103654249714897169,10662483633966663605,17992357389210828595,7671787121893436173,13241060890200159812,3409775520369801153,3394336619714531570,18428834476513531634,16222336741401220365,5841550320770946481,1711105161307599185,1302122005651337483,17370824742379052577,1284072427616276945,15127892216704520689,2159686686980093673,14729985533048111094,10489201436169825228,17376890608591950321,12654519821232322333,13516058476237991826,14698552000117707439,8789825495080107455,11629950626296477599,13464757701814887781,820255721691324517,4478688190537545274,5511549162881953727,5524217629730731210,12007475653141721551,11471222196416454506,18041578071713545466,2452740677468551704,13843554802742955835,4251620083021949962,15814542969809930752,13449172608293264263,2511754397159897277,6980446626198910850,12698747673325303930,1299469429413788419,6149684053020070833,12105782418458341648,2315888159574145192,482005035918590688,7782361769870105354,1135171867353728712,1436648434407842306,17775709587348588240,6633538914857255129,1135172359266832469,3805769404776509441,1436771436887672019,16230706012383904224,125200034024122865,1161969943584026898,13897982079332064017,3725310615318221245,1945615455794244399,14992132277265101536,482026344795870198,1098821136488986288,13897827091066518815,9808270446252789245,3598376239743762689,14701632007340426960,11110935607198982410,11664370533665098240,703151082803671520,9009544323779788,1948378639652161232,1226480391849965232,12876687438699654523,5112113390747852018,15471749147304079104,10086087948430220166,4878069422918777791,9530890630197297723,6264982984260646902,12720559741095622658,7790005168391416582,13316136307709741100,8141434388667136129,11754167414570753530,10961192677293073167,7420295198597648171,11502228814986966815,17518841638828403470,12141952776242999089,12286346911895470028,9377198129800774180,7769262102361408432,9716571132366282504,14452008101742348936,18144369150362693886,646974924586207281,10365175269177412552,17518901953202520975,13897842486506172209,1992509044933394479,8621779411068918637,12389886094521146139,1989213403297201855,17416186916196729962,1004532373560695670,3942543819412715533,8893885217319365683,799655783175294764,17777597306186238771,7712044934591444819,16625158332569447787,7740463688162131136,2355385951884909603,7710768050358104587,7748081242244296811,7740468979645396666,8893885217319387955,13273012659462256776,16625188532821340336,12368778397604034256,7889105243243506539,3705067918697593709,4775059318859565987,6875707763351534236,482003267468044961,13289396184581761899,3523708329553274550,2788690459746548162,13174911735322247202,12805625362372802262,1959970421280454326,2241520949465430891,13165904844327109742,16625721281175308529,12839060910402613680,13893869128397226531,16608020560632837,15839427896965185596,17560572949239282959,12956219576157945040,10156218434687401405,14686147072941308988,265777267374490547,1225508311652179516,1045361977399913985,6562060350423949662,13911972266554499409,1098333711808662293,16117319967395384863,25429722257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w2,w5,w60,w6,w34,w45,w228],[w0,w2,w5,w6,w34,w45,w99,w228],[w102,w0,w2,w5,w6,w34,w45,w228],[w59,w0,w2,w5,w6,w34,w45,w228],[w0,w2,w5,w6,w34,w45,w228,w275],[w282,w0,w2,w5,w6,w34,w45,w228],[w0,w2,w5,w6,w283,w45,w228],[w0,w2,w5,w6,w34,w45,w228,w293],[w276,w0,w2,w5,w6,w34,w45,w228],[w0,w188,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w253,w45,w228],[w35,w80,w2,w5,w6,w45,w228],[w35,w0,w40,w2,w5,w6,w45,w228],[w35,w42,w0,w2,w5,w6,w45,w228],[w35,w0,w72,w2,w5,w6,w45,w228],[w138,w35,w0,w2,w5,w6,w45,w228],[w234,w35,w0,w2,w5,w6,w45,w228],[w35,w0,w2,w5,w60,w6,w45,w228],[w35,w0,w2,w5,w6,w45,w99,w228],[w102,w35,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1451 [9836345487391851138,2161462903511963855,2276001301483354937,16816242260249056763,10511187508269798338,8192532288279983990,12742447390968462396,8824567038089417908,8845192951553793852,17830612877190394103,8700127445329321936,8392772313365822583,12713701469000771396,8336034778997526386,2576059112069200055,12821752266303159298,2106626056595426575,15615622409745318111,16077072802008764303,18141022455087416465,18301851329000062160,14420258018266216252,17303515865534299083,8624946946587953136,8347178092745212455,18000740889050789771,11208630404191333457,16684584335672663927,13205807603981530050,17798497819250105202,4301060927536840620,1006474784691744823,11316973546834189725,8266300980405696427,795765713258197175,10511132197342355504,17919858112294274938,11254085752737362160,10056027208450673501,15243343051796314248,6750066774105372853,10511273400864582539,15614176929932030651,265777265042464261,4251462920022524475,940976069885836032,13859282859480891468,15056589411976611267,1143029591174877147,15808705289019745725,17612931411031612220,2158286514038163741,10511345402589351033,7194814799383888843,4351543151591207875,14603508905556930783,4301039907349799875,13767239143091721147,17565687611777553911,6893811522366037425,6737263956108844529,809597057678308823,4619037309438724915,13103420754610111952,17361411758046441704,12824668055378267919,216220292291000157,13102616978688033456,14506061385673951473,8909799789134853059,4928578196241181279,10019158271357662150,16235794763717753949,16221438290319778081,12777093746921510321,11664060337796485395,16253790882840513298,10453344093992786898,12414768285661388734,8019787170231508667,14312966609782568139,12514770408099332452,2262486662431663606,1005910988616087280,18074876483802750189,8049892274923285942,15050826231326900731,9952386548693517246,2159935477160920588,17081573626733813674,2498770835807269731,2450570294050611771,12947913815762161188,4252436133873400579,12467582644899481024,18281535248713646512,13199799465593789264,15767592364871318973,13200029607697510842,2238019361905425105,6988126267826565461,3734317116634606592,16200556169522064687,121787456196119233,18234506168951681195,1345542807780043790,6273638595889025969,76403203577548885,5562875082897300592,22236532287188994,16116975807621001387,1970414908608161,629325760468683791,13808563641941689591,801060307783916408,15064634562905702914,7225463258208931320,1945557249639529263,1005112916011233280,12816970762437722174,12682895074833472257,17294297609058391288,1004322589195054605,9605402630152014,770117666586361915,10019014646913163015,40566489980686602,2862248543208621,13985698853218803885,9605402782281481,4674462680728928258,15060933990371339525,556962802046096731,3510452414432621296,12696474183156105395,18157136593849884168,5412022791248781791,4928013038778260251,9232423357582193078,851210134526998587,1004789482204932891,1972029036525722462,12805857634877667325,8079311253538318193,11664232274783531791,8338198261445699368,15721915801200718607,506562854386673450,8696484973814197181,12327751547027056411,2161686964642642615,12466579289905222249,2282035412529385149,13454705585710349008,5340704897335068858,4666256824109899708,18268886783905362116,16114407219342072061,1979080741721407994]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w35,w59,w0,w2,w5,w6,w45,w228],[w35,w0,w2,w5,w6,w45,w228,w275],[w282,w35,w0,w2,w5,w6,w45,w228],[w35,w0,w2,w5,w6,w45,w228,w293],[w276,w35,w0,w2,w5,w6,w45,w228],[w292,w0,w2,w5,w6,w45,w228],[w0,w242,w2,w5,w6,w45,w228],[w36,w0,w2,w5,w60,w6,w45,w228],[w36,w0,w2,w5,w6,w45,w99,w228],[w102,w36,w0,w2,w5,w6,w45,w228],[w59,w36,w0,w2,w5,w6,w45,w228],[w36,w0,w2,w5,w6,w45,w228,w275],[w282,w36,w0,w2,w5,w6,w45,w228],[w36,w0,w2,w5,w6,w45,w228,w293],[w276,w36,w0,w2,w5,w6,w45,w228],[w61,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w62,w45,w228],[w63,w0,w2,w5,w6,w45,w228],[w71,w0,w40,w2,w5,w6,w45,w228],[w42,w71,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1461 [13188512517263176306,11202388373572910193,3132736279712907751,12324026722264789106,12353856977459667167,1004779591878282155,12913908592661728110,17810460507484370875,795856424911215133,809412296655810738,15922442257941100299,15036115881260231346,12806749764015352507,160714175461120698,12361024914402619424,4086656759334939531,12747640757896592307,13261749652914303666,13456420945656341240,13167025076936239800,1582939105153233723,12829404088739605853,13393951154019543850,12511385787813273082,18064987795929871021,12817031971851644948,12360989730311682744,4229771872874275598,12324869832817386155,12370011224685590318,12370116845449734939,4229080455059544955,6980313456759741235,1056961604655100347,12817615147951565595,5859483673012674325,3533942251564634401,1287467716018483473,17370963403267333657,2159953070833864992,6826272989847347115,46425779569951291,4268009127302902704,12698743827708183951,15899314240785879043,11899233306914246,17315215467106405216,5478066684105638049,7699931237529136336,7907434876123205083,16115826830584164831,16096078234542518193,12817240122187096513,4621854715545044153,2159058501220443680,161360962806659291,148346227065520648,7812804637775326344,9983591972656941100,2159211524260351368,5380166557864497067,1094641614839589540,2842325137004753587,12313389002480615456,9847868978156927519,11727900979069779162,36592305924374532,38316820846879360,10149047066139599352,14677758869250365645,18051628104392679931,15802992535922076445,10149459490786760833,17302832620718697096,12313087320168468256,8982282126440106154,13451704503266041724,13382924263609184697,1006303216924620274,9983038775322606254,16103670723456257450,12876572755762531296,4552025637236973042,8448597595181349327,13839316395649663490,10148911109186249202,15914335497621197,9370584247501369867,1006563454278074368,69991236028725454,10151359282607786168,3690712711542782075,16354962848724594872,14810242272050675960,16203806028257942186,16116769303914249133,309070522550890689,11533438217648843268,17351525970660169210,12313400826744860704,16116846339854033119,16573977791931841,12166436314763051,17158435369305251842,5740626957537627521,18311490653868762617,17601357029750569953,1084016258122118804,13118407067798574320,1282869269182414367,2242534993184248145,17370784113599011601,798176521785277469,2153303492174876977,11318000366044504465,13496440343872049425,9293195130058110991,9286330970054582971,8462735031548039414,13457815378526689985,17833427191751113416,12967472859579223987,16108198237601337308,1006762392833359584,8917654667500069614,14492011354345490188,12930037598181410619,2461414849824995128,6364218597051302367,15892577212560097759,13423060088170854943,16288242166053735299,18006191883354801906,4576290024943927201,4587738783903653362,9385497354011899378,12673375273187155820,18306560051987216927,18306560050442789087,14419714543805341176,1300041496731803522,1225544441397302257,18248320767765714257,17527217004170889312,1067353249724498642,139856908558324720,193913195047014635,17298908776494989469,2450556400667058112,1058526163621883904,21706515610337437,126860208601423851,18032150060561947089,991319098429345728,1070026153383900368,11321497302683664624,2105591585232]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w71,w0,w72,w2,w5,w6,w45,w228],[w234,w71,w0,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w60,w6,w45,w228],[w59,w71,w0,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w6,w45,w228,w275],[w282,w71,w0,w2,w5,w6,w45,w228],[w0,w340,w2,w5,w6,w45,w228],[w0,w2,w5,w341,w6,w45,w228],[w342,w0,w2,w5,w6,w45,w228],[w0,w140,w2,w5,w6,w45,w228],[w0,w140,w5,w6,w45,w228],[w0,w2,w5,w6,w91,w45,w228],[w0,w2,w5,w256,w6,w45,w228],[w87,w0,w40,w2,w5,w6,w45,w228],[w87,w42,w0,w2,w5,w6,w45,w228],[w343,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w304,w45,w228],[w263,w0,w2,w5,w6,w45,w228],[w80,w0,w2,w5,w60,w6,w45,w228],[w59,w80,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1618 [1229576317078409732,15438073409959908694,6921682842594434920,3315214728127262515,17501058527953795711,11817075994649378573,18151966050688496,14628451008784752619,3116224818450792605,129534498279868004,16937668763170513409,6935672128879791600,12758791588587683504,17996910995947044535,50437553567948594,12683032654295826206,18114677194144914690,7082865824671419643,16097560525390177202,945184616944106177,12805072605748180550,4735762617325019180,17356850305259341380,7224535698888748724,2830059659806370660,12709758894226488162,17356849902545675779,4809491142150515557,7345616850337430628,7048660797761218203,14635375093650004836,1006066772786395599,1145025594288122719,3205414956426130232,3692583026081868919,3617493511496731435,1125088461756358556,1007345486318764280,16933569943256836990,12876053785976158672,5671416537347517294,17933579919219223531,1058947256150113565,17199506036506931259,4551991244620739250,13744625113938231550,3678081774510640007,14943495653760175883,13744474850688110075,1521850256209473202,16160850676755076368,1563050276508343829,1230068831403203601,1814406052560571157,2180280216179316161,2162260114338104297,10045147811393595,4252436240621305915,386202132207895472,193725429752530305,15890314383516350507,13669195291252537032,4910089368217236156,9503733393912934584,4259844750473082923,9064157741017571586,4774453596640758748,2161924304938929012,4251462920413884475,12393971061609216772,12694244390068489392,13669195291254291634,16461420984348619452,1302122024458850577,2239891970117905953,1282714390085964063,1518016201704152561,1232034736450384139,17356610279137284377,1237101300526878998,12818439235721663153,16306093968341221858,15122839960473377041,17356752778538783775,1005069206564167575,16437623098916911487,16117480496766254625,11634330189347731696,10308167573877497413,13248593657234251687,10308162014373272741,3110648421391477707,12989423680683209399,16293531657446846642,17405487524410601679,16106421539992612621,2173864540228156144,14473590348146197944,7706473060476087030,2459724870086241227,9451660905608885316,3135264794991440563,16275738647018464299,17370477608089690146,17296261861681475424,17573221806057141202,4540103690989858962,1301138944806628110,13911654587432894913,14632460241779933441,8477197903925020,914230861833777997,17419928031798955583,26491625626684957,2165299035374627627,5840829088101506058,2242534993187377409,1250893581633280785,797439571433443665,16239045799727665169,13496322682480541329,12683174743116996702,265714830443524099,774808252897800251,408719632311779440,8597645126334595245,4565380942454127423,13308171729677385163,2157225164445646269,8696669736817254254,2828476563871102859,12505101381209099147,16611078674364207,6404645731598438203,10007525149250618757,25669188947045467,9451942373677638272,12947849774531052275,6408872614863846147,13836096247723735808,13880234813740490501,17884346936315632645,2295669790546569777,18053451092206519027,18051263139395718685,16090038738849385090,2332906527474281456,7385373385122866726,12742007940701887992,14998711206442808273,16097563878183166387,4808701869401357296,33289100566684772,2738195308052902438,14658355729369992962,14395268212066764356,8532551969439069383,13381961193858164492,13051373563342336697,4919667811241182305]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w80,w0,w2,w5,w6,w45,w228,w275],[w282,w80,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w60,w6,w45,w228,w309],[w59,w0,w2,w5,w6,w45,w228,w309],[w0,w2,w5,w316,w6,w45,w228],[w312,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w313,w45,w228],[w42,w0,w40,w5,w6,w45,w228],[w0,w344,w2,w5,w6,w45,w228],[w0,w40,w2,w5,w6,w45,w179,w228],[w183,w0,w40,w2,w5,w6,w45,w228],[w183,w0,w2,w5,w6,w45,w228],[w0,w40,w2,w5,w60,w6,w45,w228],[w0,w40,w2,w5,w6,w45,w99,w228],[w102,w0,w40,w2,w5,w6,w45,w228],[w59,w0,w40,w2,w5,w6,w45,w228],[w345,w0,w2,w5,w6,w45,w228],[w42,w0,w2,w5,w6,w45,w321,w228],[w42,w0,w2,w5,w6,w67,w45,w228],[w0,w2,w5,w6,w67,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1461 [18045778275853871915,13741959298201451430,232233387367117616,10447755060895366915,18288928946855016719,17334618857164122963,8055691773486894992,5063750411302908602,2161217145235115819,1022070862186214382,12722942790177722112,4927697465925154300,8915776765799665910,3425190619107228511,18316017573011963582,3162370057187504053,1093015236114976526,15052351224590492345,18107842781283288240,16121808518792301435,796349010510725089,5404402081143764491,3111738804330946304,17428731870855683854,4950664649874819939,11203552003244575563,5475847126697868187,8073178187444204299,1052465033259891200,16841151131002313515,7465695008582934003,4252438051409316276,265906045349536688,4252436240679306160,2157511422500864768,216225581085351791,13674834711330095875,12085545305913460151,16104873315228965755,808662075953160433,9095734682801945027,5985323146550116923,15888078533411147859,5136125630504524667,11254693033502437855,12698747636804172227,265777265038831619,217017413252874299,17850931347534840579,17428672116384562034,12698776593531088755,4254496725469772547,12698743827708185346,1176301726826770435,15815287499963695187,6592105314277645179,16418830883709500870,16122638111696970418,895919319716592881,8503683785367030,4481279112798997296,711944026258821601,6129704821808038161,17370719251016396309,1096080274888816480,4408869246595522806,15997877833218249459,2170488669408178657,12764029392440613723,14114574849532965136,7199401574602935832,11966616970085762698,1087928346091720705,3106271131785117207,10813026222872912289,17527217077635877017,10812884669077512402,17527217076377575673,1810431515592491474,12772474494594939929,12817286907622726171,11940750530692518177,11845774873422841564,838623086188564757,6925130707891720193,13942036417524466096,1715855923436551191,12436621634725550017,18370428350199604905,3312097419368390464,1099153603645385216,9807500278122900164,5440541088878220272,13814223758435832161,5440351508413827183,9870572624286911819,16106578705462464507,14983722246805819376,3313115709752117378,12295661647921973280,12304695610850492332,18062324739832083215,8579123304400366370,17730572842699944183,9991941672128745106,10173406859533037480,1243841082441596936,1753404460376606040,9982375975350919409,10362651888306695987,9866521178161527836,18143815495608599620,14496967331936791681,2031029561319917698,9847790165452452181,11652253815254760751,4929127986414525303,14395606412136395446,12152963723039989674,6565705171246062282,1250693506454752529,1382904915674862111,2152739382586182430,17806237381346954718,1157924404504623026,1280115123252957456,1441960854778679068,206914894224863921,1232893495515622917,1121890954121072977,2042601756085514689,1229500379900989717,1243488256349116943,1252051210042479041,11597859826615320191,16237945150756143585,17370279244992137409,5553351008614887072,11598351308779769139,12682805169737474288,2157717133934854177,2283882532644696142,1583878796642071035,11601186857256296369,13736249003669936942,16076836899620490310,2238850311401883650,3904936485640595441,1950391254655]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w42,w0,w2,w5,w6,w45,w236],[w0,w2,w5,w6,w45,w236],[w42,w0,w2,w5,w6,w322,w45],[w42,w0,w72,w5,w6,w45,w228],[w234,w42,w0,w5,w6,w45,w228],[w42,w0,w2,w5,w60,w6,w45,w228],[w42,w0,w2,w5,w6,w45,w99,w228],[w102,w42,w0,w2,w5,w6,w45,w228],[w42,w59,w0,w2,w5,w6,w45,w228],[w0,w72,w2,w97,w6,w45,w228],[w0,w72,w2,w5,w6,w150,w45,w228],[w0,w2,w5,w6,w150,w45,w228],[w151,w0,w72,w2,w5,w6,w45,w228],[w151,w0,w2,w5,w6,w45,w228],[w0,w72,w2,w5,w6,w45,w229],[w0,w2,w5,w6,w45,w229],[w324,w0,w72,w2,w5,w6,w45],[w0,w72,w2,w5,w60,w6,w45,w228],[w59,w0,w72,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w346,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1500 [1233374836308377873,1230611755266413021,1229501438037983967,1239300473302883808,3314036774805508371,216557850094073744,16072677526842706929,423865056038424225,3544668469065745155,3314036774805516593,207113003802484656,10655799365879291454,3103282719729226001,16145703806182486289,5553255128592650525,5570274860612842977,16083283687890805977,1157739897387187970,1445960412551844942,2159776316311802014,1230983536710312240,2025545136491015667,2025530413754323865,16212412424072139487,797436961602214963,3320313451727687697,1537220678734140447,3884880248166222638,13695412330750233902,5442630099509403192,5849607534128461103,3310381315538270991,17306758027098934160,13902824215163964685,13283456511430686912,3312618261796851647,5643838331166986049,17421978566244375580,2269268721134231853,16659087474948714359,5868612724258718785,3311007156287914324,11495996803357833152,1114583505654517630,1105441643774614647,8137073306631135486,5581961180304563996,2057173182983664461,1662637232235741212,2074770680905553180,15335659256175247631,14752872949439648223,16105419567673560779,18307058612595051010,5196575350665518977,14478206991295554015,13901681648373658049,8436391388455749489,13201167229845315445,17993974833838562937,13902619931686985773,17812845998200149361,2518870315535660816,8631005272052331199,3744615044884927199,1260461560648217407,16275447275921146113,1231755247359473874,18136524826256937695,16262830288455967021,16230114206340421842,2158981887712173717,7761424798038744928,2242249318516916667,16222513548016823794,1949989566748372467,10021020641302484751,2169660875363717855,15067970220802294517,6224274723380732408,14046757127313356100,2157261536755957520,175643620348555368,13477216240505003504,1085773329024356112,1661570362348237079,8584414008928311055,17705657806299984415,2512729513437273633,14048850913083722865,10031499388083291253,2164186038145846131,6150526286610305759,17673340004880404753,10583741699265082290,1231455082832794335,18167259127650980575,1806826219817214509,181948906884438799,6561722740466966302,7807979605291111916,5358932886913140956,12881284228200290888,17329974640014065680,198334842837932829,1147311710898555935,17014249661628543259,16112358390254804673,17494637501583694496,3313112630167105565,2288377004086655090,76844734538125740,8871556984329265630,16073660511951067055,1382060496922939938,7608302249566200113,3464925501376074467,9358206999029456656,3100959099197710087,3310483358111248432,8860747686380507921,16391686140726849403,3310905179999533810,17429266119927391122,3399007128901360050,1157443893423452859,3312764873948074014,16073656040898552241,16226771972884864530,10511730482165518738,12805531110178657822,7256495384411475041,1526521700344791519,16097659149446636822,7074583706944270370,15441578881260610811,14201561998911385808,2159721986654285304,4912195869123972512,452156447480034886,1231265510575927728,15469897674514650454,1953272713865094216,134942736806687158,8530732055849012731,13142766442413451020,13597126722348789241,16103821422440162044,17334636527772416769,175643273575055389,1711653795893624896,13913150970668716412,8753897894539706711,16491238144620214695,12876934552369762193,4932584477196292370,3751277535732978772,1982647]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w2,w5,w290,w6,w45,w228],[w234,w0,w2,w5,w60,w6,w45,w228],[w234,w59,w0,w2,w5,w6,w45,w228],[w329,w0,w2,w5,w60,w6,w45,w228],[w0,w2,w5,w60,w6,w219,w45,w228],[w220,w0,w2,w5,w60,w6,w45,w228],[w347,w0,w2,w5,w60,w6,w45,w228],[w0,w344,w2,w5,w60,w6,w45,w228],[w70,w0,w2,w5,w60,w6,w45,w228],[w70,w0,w2,w5,w6,w45,w228],[w59,w0,w2,w5,w60,w6,w45,w228],[w59,w0,w2,w5,w60,w6,w228],[w0,w2,w5,w60,w6,w45,w228,w330],[w348,w0,w2,w5,w60,w6,w45,w228],[w0,w2,w5,w60,w6,w99,w228],[w0,w2,w5,w60,w6,w45,w228,w275],[w282,w0,w2,w5,w60,w6,w45,w228],[w0,w168,w2,w5,w6,w45,w228],[w279,w0,w2,w5,w6,w45],[w221,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 1267 [11273300756467713,338296672484991711,12824862033097458692,2283630654126010655,6597687671052836785,5230588866699320428,3110752598992484638,2237027072969294097,9304300370633898033,14173308186772235307,16149332881126319288,2158557681266504140,10158989792532515808,6396536656713940095,12975679270166867441,16480840062490099636,3678204778975576754,11175431936439888651,2277427753376226506,8587972242811500981,17294719339406313914,3133269057853542706,807001178237694735,14535852355810161679,13118470877571246519,2512811159821727329,17633402487072122045,9180039312813614674,15048298699571902063,2751456240158949808,3600283088408504454,17738665630825367206,2013722518432934018,1953161186097266784,2004367018815077883,1365066977949465931,1016443187978416431,17416613020170203871,5412029629262926637,3665925677617909067,1953237443590091954,13020388402558352704,14559563766638715092,4840802598763849352,16076445447461215003,13272916737599321650,3394468569677938641,18113959347970321911,9666524384861048059,13021836294323167711,16096340471236899028,11670733601272007840,15432822621611673254,6925135868675090060,17633387695935212428,7377509684472445778,5454754102730818271,10354164274098655446,7387641082901261416,15263181163532259830,18107616156557140403,12742447394344093179,3310230087743362228,13812929023039815747,11178743019195632751,17640092725101277919,14177826133438886701,3314102945525522676,2382686851658685460,1250612146888618465,11597139924079432017,1229501437500919985,10101038252410609120,16797331696513027089,17374853229246007492,7043945501078458129,13160849602500474395,1953261330076419140,7225599320108975206,12988210103943708571,5061556396663129154,14342962913729427270,4919413212875015152,17415720883947598023,12805497295864797957,12808204213620799585,9677128519693255666,13556643092948498551,17489860571442724706,7117451321013898819,3310201660222502955,4416706439126133907,1292848975839179039,7947581531558202363,3796768366625864747,9421779669032686771,4950692623456449611,18157188903270551115,12878125646741811487,1953265590642859876,16480840062461932390,5432243526353468514,17897170737134200845,3312621323669195735,12818519391187689235,6885080994349363682,17830317033797201400,17489833791689613613,3335046953481992325,3110803765267839151,14135535582423597540,16092472816690559040,1293611390525949920,8933817827529527795,826335951365831499,3110712043429890867,12991554838235859847,18428646875557253348,3509442330599770897,4921110051104885572,3424060294427534516,13813404219741179390,13311658517446571967,3134699645829427385,1230803025850485640,2170136959351919120,2239720239941153115,798563286878851346,14047036398384517425,4508635521972519649,3654639341728346596,17515026145701127246,16089948054441636125,16455644944520836529,4832889595343271857,4252436240679428190,6629363538516968368,3099606866286349488,1287971498987664048,13597512825148481092,532293200265906]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w222,w2,w5,w6,w45,w228],[w0,w280,w2,w5,w6,w45,w228],[w0,w280,w5,w6,w45,w228],[w59,w0,w349,w2,w5,w6,w45,w228],[w59,w272,w0,w2,w5,w6,w45,w228],[w59,w0,w224,w2,w5,w6,w45,w228],[w0,w224,w2,w5,w6,w45,w228],[w59,w0,w2,w5,w6,w45,w228,w350],[w59,w0,w2,w5,w6,w45,w228,w275],[w282,w59,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w252,w45,w228],[w0,w2,w5,w6,w334,w45,w228],[w0,w2,w5,w285,w6,w45,w228],[w286,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 288) (nx := stop_x_7) (decHints stop_P 910 [13047454799391371234,3418564101758004732,14696638333544504896,17502203241104216543,18209480318552592669,5704701684025142260,72868075859418703,1293079941681635345,1520825882389845425,12817582162766532884,1085676546398687408,1445959019063611675,10512561045574331153,4808753419985740862,16070551969945616670,3099606870338243457,3310621752669831856,12768881363881378130,5049062492896989874,4806107579123153182,507811033958460190,1991066142971584944,1979228381725303226,11216153031792358687,1973780207986389434,1953243876846967707,13958655404780952332,11653657367200637360,8942771685702635035,4818645090429289007,4907686760897444277,17416186916196729962,9524540653546403691,14396319210836597531,912274128243857239,11821738949796995273,13424275527401021211,11212603406948254889,11830385861783353131,15997877833218203148,5862298165316006369,2517883075301544257,2518604054277591217,10668867615090472417,17586451819799352335,11586144408344181568,13382362795132123660,14535168838094342073,11176539660809352048,11212627114247031707,12982601321763740540,6050435782838695497,11203619911366479351,13200955454403344311,12984849917511692464,14372129155564286128,13198774497591749047,8769762416171294329,11176697924156074907,5310503627441281916,17524649267364067172,9443814753510849344,14533313047146051403,13220794685196974519,12805861824402141881,1956299585452110263,1953345207588495792,9094229127081113131,10329985929786658683,3133230965258418423,15303463408233773867,876842246828245168,805634941102403782,1980206702526969827,6945143269460941707,3832903245361453851,16115488853179726686,13238350755837491217,12982482869361534898,6981338372663173298,17849985285265339875,17344538584593051546,2161325260304204845,16365594716125913081,16365592739541373718,9635374091652675507,5222904098377415087,4662363876238746398,4891822067854543668,6004163799442663230,2159371696473864979,4903083760697441185,2159390135050711219,729011014457221025,2183088163549994919,2182692739634147811,8518892582515427]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8))))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8))))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 174 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w15,w0,w2,w5,w6,w45,w228],[w16,w0,w2,w5,w6,w45,w228],[w33,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w34,w45,w228],[w35,w0,w2,w5,w6,w45,w228],[w36,w0,w2,w5,w6,w45,w228],[w71,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w45,w83,w228],[w87,w0,w2,w5,w6,w45,w228],[w80,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w45,w228,w309],[w0,w40,w2,w5,w6,w45,w228],[w42,w0,w2,w5,w6,w45,w228],[w0,w72,w2,w5,w6,w45,w228],[w138,w0,w2,w5,w6,w45,w228],[w234,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w60,w6,w45,w228],[w0,w2,w5,w6,w45,w99,w228],[w102,w0,w2,w5,w6,w45,w228],[w59,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 174) (nx := stop_x_8) (decHints stop_P 1823 [12835806436195115493,2455129346811044373,11248234897159954964,17501786362544541874,12320066245802189528,2250303626041469689,6121605363564260084,4752199340661093407,4260158112307421669,12948329362451684155,17560574276383405555,5815189117523243460,12691254740508618322,16501754437099278115,5716552211543887345,13392471336376295000,6907186969113648029,17524666164704175349,2690023650328059713,14335620763837002277,2460128833159148066,2356117258231292271,4584139538047586094,17554771857391997425,15129915377707823057,17627038360769003439,4595625726001102835,14335309212580562673,17618019066873904239,8009369635385671511,17579079071231374323,153860305695408642,4251968072601284667,17361641481138340354,361326255044358384,18378925161673854735,4277016327098146481,9189304146382613279,4248477435910137849,4268009724303163195,11473747640252084235,13773455984199436790,12836862175594306337,13982307672408728099,3325221946638113833,4471506877147915199,15667950295266729917,2160550586662395387,15487966903100489046,17316295419882827855,11517658418735050710,17388281741851952635,7778084982886475293,5781218616948357055,4255254815867400272,4252589072769506107,4252307391856631611,2315888288473418555,2314891505153278496,148339576208818208,148339576208818703,16284380871683863055,2295670198746619867,8205466135246366974,18212482085748678130,16314569750132199272,3197315711117709907,2085767016423250722,804387984281582370,8008143350994891490,1007075957391240742,10348437388056829215,4551953923207451713,6866370701419333114,14266382361212772172,4103978345710139967,4806514169651433259,2603645742220444162,6629333989199985410,11458287774685990064,14639797969981474062,4253002999751494619,13600222973435033008,4252666743914119858,2458450104050496432,12696689343171599938,17762723743829151264,6566855801937491997,10961183298216129058,804387984281582370,10342794385191604194,2159177914759642296,14636183248039894968,14666239249896749199,3106994128370044715,361326163559310366,12743844832812850949,973304439975031731,12731713729719122747,147931733389717555,2571594626598564411,144750859075584959,289849252595566016,13113843707390836828,18283966590037483483,3142655233559833525,162890634049157839,793198692017504770,3472328296191728670,265800545607561264,13236844280254674869,12707815705059307709,12876796150224214787,10511185055530425842,822221339500755717,12947913832388311838,1298074776011213635,4175005012758488379,17341143285979191792,2275920163982291009,14921926791319723807,16120949275305254396,5815307315012377745,1123918653433360222,11022014287673530614,16111896081864799759,2161606737035918737,17524666418119057162,5401258766206247233,1085632565262375701,11664070275818149297,12775056225219854658,15210522771540008752,5040342768580959732,900454595297214735,5778203033735200911,2158320756546670366,13695716509110101386,5619646603770634719,265748993471761715,12173385394932759314,4618705948939394544,2159857643211129520,10344189940589338602,16139245186278864314,16076476218469191857,3725003767038694065,818280685521646047,3339597104427881739,10207682173030186580,10316403758230835012,3654585195118140922,4256939729704104627,12988928832115655968,12817037937373824021,16504360108909745497,2157500130781950097,5108492662403514438,4765335699461215973,16441282358962764062,4254143658740363953,2248898549143831473,17523860137836229407,17718640821986865473,17314634340443913172,2164827004207126045,3337365122596074981,8877190765200138107,806338616713247531,13483199708867452686,3410905834142522891,3220600756108260085,2158045685339763167,11239752628290141179,17551054472131920527,10156453635455578141,2026045392469148127,17928146080084705759,15619687137401416221,17705109791289768128,17509765945520762866,4985470447407789359,18387931140891561775,2158425931630587890,13969896721266093884,2158362272798465845,17353969411877520508,3116720575819516957,18212081642006095092,430216188106870712,12949014665529019071,2160808147357053410,16081875087841308649,18208584036597975745,12989607479637691320,3155819316591169349,12998501112181814315,16082886480404300258,13969949732975102913,5901083432938912588,5747120804709287237,17506694292048376923,17604301856228553188,16644864191147741104,2818687666255986635,18210339363546591716,18090952135360278448,17488242746824789996,17502368025069734785,3135064710465702886,9363743079124746980,12737218586572014052,3394058189063134707,14110304492397595730,4567759181341521328,3412307681686603187,3112202078495224015,4541583558513610507,12103282384732906483,17601069235582886367,3135101226859834268,11664098692627100479,5166155588984316656,3151145290286441204,4845701620465660735,12916152165594784756,14142528732826395634,3129190257717619520,4371499]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w2,w5,w6,w45,w228,w275],[w282,w0,w2,w5,w6,w45,w228],[w0,w2,w5,w6,w45,w228,w293],[w276,w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 174) (nx := stop_x_8) (decHints stop_P 318 [2807919256119259619,3119019542498376575,3725493054803201835,5995168564207924124,8915710797808358195,1011956076896025387,13970090123496469939,12906766076652729016,12984779564988184288,11255536960682537136,4372772806976557875,17528928061214120755,12644733573283941661,17707971161926388476,2165031796448534475,12644715819997116899,13596221226745526204,12878537773200126128,3810242157658054130,2440865364837524235,5602315168450541499,5315438648212982558,16191297227707507515,12834686870982312768,12901417782270353275,2440746163601359072,16473355946304413259,4963164830500199922,5995307274824530371,3869492765518934867,811176466018675507,13556362378181325283,4809491991251343095,16191360325400965812,13556362075992618929,3102429497055687751,811176467811216196,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 24 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w5,w6,w45,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 24) (nx := stop_x_9) (decHints stop_P 48 [17536768850831692367,5711965448480591829,6174639389428921589,17687031450559640923,5746130609417270597,17325078557915829757,3121451755047735]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12268931627040051023
def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [11, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127076__k13

theorem PEqualNP.Outside.V_meta_127076__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12268931627040051023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12268931627040051023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127076__k13.upper, PEqualNP.Outside.V_meta_127076__k13.lower⟩
