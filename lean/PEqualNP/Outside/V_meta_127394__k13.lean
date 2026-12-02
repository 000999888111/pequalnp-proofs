import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127394__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 9838263505978427528
def w6 : Nat := 2459565876494606882
def w7 : Nat := 16204198715729174752
def w8 : Nat := 1012762419733073422
def w9 : Nat := 7378697629483820646
def w10 : Nat := 10995706271387654296
def w11 : Nat := 17216961135462248174
def w12 : Nat := 16927600444109941482
def w13 : Nat := 12153149036796881064
def w14 : Nat := 4340410370284600380
def w15 : Nat := 13889313184910721216
def w16 : Nat := 144680345676153346
def w17 : Nat := 11574427654092267680
def w18 : Nat := 723401728380766730
def w19 : Nat := 14468034567615334600
def w20 : Nat := 12587190073825341102
def w21 : Nat := 9259542123273814144
def w22 : Nat := 578721382704613384
def w23 : Nat := 3038287259199220266
def w24 : Nat := 18085043209519168250
def w25 : Nat := 18374403900871474942
def w26 : Nat := 9982943851654580874
def w27 : Nat := 5787213827046133840
def w28 : Nat := 6124988953138320640
def w29 : Nat := 17339123139398922400
def w30 : Nat := 14738254668489084040
def w31 : Nat := 17699416607230588320
def w32 : Nat := 18422818335611355050
def w33 : Nat := 18206079296368868520
def w34 : Nat := 1030777093124656718
def w35 : Nat := 14612714913291487946
def w36 : Nat := 3684563667122271010
def w37 : Nat := 13893816853258617040
def w38 : Nat := 1083695196212432650
def w39 : Nat := 18374966859414961920
def w40 : Nat := 18386788988828188458
def w41 : Nat := 10127624197330734220
def w42 : Nat := 4919131752989213764
def w43 : Nat := 4629771061636907072
def w44 : Nat := 13871298511519137920
def w45 : Nat := 4551519824092217130
def w46 : Nat := 6076574518398440532
def w47 : Nat := 14954993707731570570
def w48 : Nat := 886096747448503372
def w49 : Nat := 13890439101997695172
def w50 : Nat := 5497853135693827148
def w51 : Nat := 18413248040372076424
def w52 : Nat := 14178673876263027908
def w53 : Nat := 18377781652132396810
def w54 : Nat := 17651002172490708212
def w55 : Nat := 12731870419501494448
def w56 : Nat := 17506321826814554866
def w57 : Nat := 17940362863843014904
def w58 : Nat := 3472328296227680304
def w59 : Nat := 3617008641903833650
def w60 : Nat := 14754017507706719424
def w61 : Nat := 17294086455919964160
def w62 : Nat := 18442521884633399280
def w63 : Nat := 67555025218437360
def w64 : Nat := 1080880403494997760
def w65 : Nat := 12288259052874017408
def w66 : Nat := 12659513689564487840
def w67 : Nat := 18432372086636605632
def w68 : Nat := 13527497718107952
def w69 : Nat := 6158479458852884592
def w70 : Nat := 12297818344407081120
def w71 : Nat := 18433216511566934208
def w72 : Nat := 14084993063193146
def w73 : Nat := 47851476196393130
def w74 : Nat := 18446727516610621680
def w75 : Nat := 14073963587174450
def w76 : Nat := 12320336729096233210
def w77 : Nat := 70369817935872250
def w78 : Nat := 18432653561613381824
def w79 : Nat := 70380813052152570
def w80 : Nat := 18390431696621662256
def w81 : Nat := 4520161022316304
def w82 : Nat := 18424225667545563040
def w83 : Nat := 1130122718951178400
def w84 : Nat := 12288259087233755784
def w85 : Nat := 18441942416235622634
def w86 : Nat := 6156525626689871728
def w87 : Nat := 18432388630850633676
def w88 : Nat := 6147518289994080080
def w89 : Nat := 16492674420480
def w90 : Nat := 13511005043687472
def w91 : Nat := 12297818387356754090
def w92 : Nat := 12299518258103495344
def w93 : Nat := 12302603487731753136
def w94 : Nat := 6144129543616877892
def w95 : Nat := 11578942317556443824
def w96 : Nat := 12302614482848033456
def w97 : Nat := 12288248057757737088
def w98 : Nat := 18441953411351902954
def w99 : Nat := 9581324715297322
def w100 : Nat := 12299523755661635504
def w101 : Nat := 6148633211964773716
def w102 : Nat := 12298099819383857312
def w103 : Nat := 12302333050820930234
def w104 : Nat := 12302322055704649914
def w105 : Nat := 6129503616602496784
def w106 : Nat := 1167013060648505394
def w107 : Nat := 5835065303242526970
def w108 : Nat := 12249977906276641280
def w109 : Nat := 18037191733322775120
def w110 : Nat := 14355429974016048
def w111 : Nat := 18398876083363901520
def w112 : Nat := 3689345503322124336
def w113 : Nat := 18432385332315749580
def w114 : Nat := 18014673391583296000
def w115 : Nat := 47862471312673450
def w116 : Nat := 18422818292661682080
def w117 : Nat := 18070969245931993800
def w118 : Nat := 18376357741624422400
def w119 : Nat := 18028747355170470450
def w120 : Nat := 18028747346580535856
def w121 : Nat := 18389305796714557488
def w122 : Nat := 14073997946912826
def w123 : Nat := 56304650441722056
def w124 : Nat := 14076162610430514
def w125 : Nat := 18397485201154441040
def w126 : Nat := 5787406241581039440
def w127 : Nat := 12659530182238908320
def w128 : Nat := 12297829339523361440
def w129 : Nat := 5787230319720554320
def w130 : Nat := 18436875754984501456
def w131 : Nat := 18432388579311026112
def w132 : Nat := 18082228416801733360
def w133 : Nat := 6191981019813271022
def w134 : Nat := 18446462603027742720
def w135 : Nat := 6195921729617679868
def w136 : Nat := 12263488911320328752
def w137 : Nat := 17364456273855836410
def w138 : Nat := 17350382310268661960
def w139 : Nat := 17316604797659443280
def w140 : Nat := 18084480250975681272
def w141 : Nat := 17359952605507940586
def w142 : Nat := 9570329599017002
def w143 : Nat := 18445883091680293104
def w144 : Nat := 6148909172203540560
def w145 : Nat := 12301770092277443256
def w146 : Nat := 280375465148160
def w147 : Nat := 1085102528146640640
def w148 : Nat := 12297642465496268970
def w149 : Nat := 17361657973812822000
def w150 : Nat := 12288248092117475464
def w151 : Nat := 18432372138176213196
def w152 : Nat := 18446744009285042160
def w153 : Nat := 6144140538733158212
def w154 : Nat := 11574427697041940650
def w155 : Nat := 11574438649208548000
def w156 : Nat := 6144140573092896588
def w157 : Nat := 12288264601971765132
def w158 : Nat := 6144124028878868544
def w159 : Nat := 18080528546054992106
def w160 : Nat := 6148644241440792412
def w161 : Nat := 70932776479359228
def w162 : Nat := 12302322012754976944
def w163 : Nat := 18388477864458649392
def w164 : Nat := 5787389748906618960
def w165 : Nat := 18085032171453214960
def w166 : Nat := 14073954997239856
def w167 : Nat := 6144129577976616268
def w168 : Nat := 9581290355558946
def w169 : Nat := 66992049495081194
def w170 : Nat := 6148627697226764368
def w171 : Nat := 2464067337229312048
def w172 : Nat := 12320336686146560240
def w173 : Nat := 2459563668881416224
def w174 : Nat := 13455272147882261178
def w175 : Nat := 3617006434290642992
def w176 : Nat := 18389040814412201776
def w177 : Nat := 6144140521553289024
def w178 : Nat := 6144129526437008704
def w179 : Nat := 12288264550432157568
def w180 : Nat := 3472893453794423346
def w181 : Nat := 52366139660569274
def w182 : Nat := 18446639212082995360
def w183 : Nat := 6510615555426900570
def w184 : Nat := 12297828652328593920
def w185 : Nat := 11574532107696930720
def w186 : Nat := 17207390840222969548
def w187 : Nat := 47851433246720160
def w188 : Nat := 18374950366740541440
def w189 : Nat := 71777149870080240
def w190 : Nat := 18389040823002136370
def w191 : Nat := 264913582878960
def w192 : Nat := 1085086035472220160
def w193 : Nat := 57421771435671756
def w194 : Nat := 56295854348697800
def w195 : Nat := 5787224865112087130
def w196 : Nat := 17216958927849057516
def w197 : Nat := 18389322289388977968
def w198 : Nat := 18360329937284300492
def w199 : Nat := 3689067335470166834
def w200 : Nat := 14757382013288497344
def w201 : Nat := 18397468708480020560
def w202 : Nat := 18446550907555369040
def w203 : Nat := 18446742978492890880
def w204 : Nat := 49258808130601120
def w205 : Nat := 17348130476094714048
def w206 : Nat := 12297266423929547432
def w207 : Nat := 18445899635894321148
def w208 : Nat := 14770906264011328764
def w209 : Nat := 18422801799987261600
def w210 : Nat := 18445320141726740720
def w211 : Nat := 3472891254771167282
def w212 : Nat := 3674993371882992384
def w213 : Nat := 18446463333172183210
def w214 : Nat := 1085086078421893130
def w215 : Nat := 18446726829415854160
def w216 : Nat := 18446650250148948650
def w217 : Nat := 18432294880304474760
def w218 : Nat := 18446650104120060552
def w219 : Nat := 18446727310452191424
def w220 : Nat := 48115702584504570
def w221 : Nat := 18379172491392184320
def w222 : Nat := 18422801842936934570
def w223 : Nat := 6153699838856156518
def w224 : Nat := 12295014589755599520
def w225 : Nat := 281406257299440
def w226 : Nat := 11577242446809702570
def w227 : Nat := 18446479095702163200
def w228 : Nat := 18080539541171272426
def w229 : Nat := 17723060866057041396
def w230 : Nat := 6147507294877799760
def w231 : Nat := 6146381377790825804
def w232 : Nat := 12320347724212513530
def w233 : Nat := 6864716479280209732
def w234 : Nat := 732409065076558378
def w235 : Nat := 18398892576038322000
def w236 : Nat := 3688504376926679856
def w237 : Nat := 2464069544842502706
def w238 : Nat := 70369774986199280
def w239 : Nat := 67007459837742830
def w240 : Nat := 66992066674950382
def w241 : Nat := 17364467268972116730
def w242 : Nat := 18420003542893920160
def w243 : Nat := 361419384918639876
def w244 : Nat := 18445336677350834170
def w245 : Nat := 3689347710935314994
def w246 : Nat := 71777192819753210
def w247 : Nat := 2814792717434890
def w248 : Nat := 14757397466580831950
def w249 : Nat := 722838769837279752
def w250 : Nat := 17709549861013353924
def w251 : Nat := 11038065953290
def w252 : Nat := 18446649520004508160
def w253 : Nat := 6172840429334713770
def w254 : Nat := 18441958926089912302
def w255 : Nat := 9570295239278626
def w256 : Nat := 1084258154755919628
def w257 : Nat := 730144440490
def w258 : Nat := 15982393049595305420
def w259 : Nat := 187647121205930
def w260 : Nat := 281251638476748
def w261 : Nat := 17341937932116357290
def w262 : Nat := 18216212550151634124
def w263 : Nat := 17721934948970067440
def w264 : Nat := 1085097073538173450
def w265 : Nat := 71776849222369450
def w266 : Nat := 17361652519204354810
def w267 : Nat := 18432201129758315844
def w268 : Nat := 12252792698994076170
def w269 : Nat := 18446463633819894000
def w270 : Nat := 12288822045777242762
def w271 : Nat := 18446462809186172976
def w272 : Nat := 12297917687000660730
def w273 : Nat := 12297652773417781770
def w274 : Nat := 18374967890207113200
def w275 : Nat := 12297829236444146312
def w276 : Nat := 6148914618222073156
def w277 : Nat := 6148914669761680720
def w278 : Nat := 3689348801857008432
def w279 : Nat := 12297642422546596000
def w280 : Nat := 3689292726763978800
def w281 : Nat := 9982380893111093896
def w282 : Nat := 14973571339666640844
def w283 : Nat := 4991190446555546948
def w284 : Nat := 14757451334060670924
def w285 : Nat := 18374961361856821760
def w286 : Nat := 14757398557502525388
def w287 : Nat := 18446738554676574970
def w288 : Nat := 275951648832250
def w289 : Nat := 18446473641093696010
def w290 : Nat := 18446743708637331370
def w291 : Nat := 281105609588650
def w292 : Nat := 18446556061516125440
def w293 : Nat := 18374967589559402410
def w294 : Nat := 18446743854666219468
def w295 : Nat := 18062524867779689130
def w296 : Nat := 768438411859724970
def w297 : Nat := 18446726485818470400
def w298 : Nat := 12658122850304700330
def w299 : Nat := 6148914326164296960
def w300 : Nat := 12297922840961417130
def w301 : Nat := 18446744069414584320

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8680820740569200760
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64]
def s1_QM : List Nat := [2,4,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w0,w4],[w5,w4],[w6,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7523377975159973992
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0,1],[1],[1,0],[0],[0,1,0]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64]
def s2_QM : List Nat := [1,2,4,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,6,15,4,1,8,35,5,2,54,10,11,14,25,26],[16,7,9,12,32,65,82,72,84,50,51,106,60,17,36,71],[55,57,58,63,53,70,13,22,90,27,49,78,80,134,108,86],[87,88,93,69,120,18,46,23,148,24]]
def s2_d_1 : List (List Nat) := [[w5,w7],[w8,w9],[w10,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 3 = s2_d_1.length := rfl
def s2_d_2_0 : List (List Nat) := [[w0,w2,w4],[w5,w11,w4],[w5,w12,w4],[w13,w2,w4],[w14,w0,w2],[w5,w0,w7],[w14,w0,w15],[w14,w0,w1],[w5,w7,w11],[w5,w7,w4],[w5,w7],[w8,w5,w11],[w16,w0,w15],[w5,w17,w15],[w18,w0,w19],[w8,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_0 : LevelN true s2_T 2 s2_d_2_0 := levelStep_fast (nl := 3) (nx := s2_x_1) (decHints s2_P 12 [35328275529984]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2_1 : List (List Nat) := [[w18,w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_1 : LevelN true s2_T 2 s2_d_2_1 := levelStep_fast (nl := 3) (nx := s2_x_1) (decHints s2_P 1 [6]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2 : List (List Nat) := (s2_d_2_0 ++ s2_d_2_1)
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := (LevelN_append s2_l_2_0 s2_l_2_1)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 17 = s2_d_2.length := rfl
def s2_d_3_0 : List (List Nat) := [[w18,w17,w2,w4],[w18,w0,w2,w4],[w21,w0,w2,w4],[w0,w2,w12,w4],[w22,w0,w2,w4],[w23,w0,w2,w4],[w5,w0,w11,w4],[w5,w11,w4],[w5,w17,w2,w4],[w18,w0,w15,w2],[w18,w0,w2,w24],[w13,w2,w4,w1],[w13,w0,w2,w4],[w13,w2,w4],[w0,w2,w4,w25],[w8,w0,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_0 : LevelN true s2_T 3 s2_d_3_0 := levelStep_fast (nl := 17) (nx := s2_x_2) (decHints s2_P 38 [7477884531522128240,13531849863504530299,14176129533156175992,13420667218438311372,1]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_1 : List (List Nat) := [[w8,w0,w2,w4],[w8,w0,w2],[w16,w0,w2,w4],[w5,w0,w2,w4],[w0,w20,w2,w4],[w26,w0,w2,w4],[w0,w2,w11,w4],[w18,w27,w0,w2],[w18,w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_1 : LevelN true s2_T 3 s2_d_3_1 := levelStep_fast (nl := 17) (nx := s2_x_2) (decHints s2_P 12 [13669492745366624433,5]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3 : List (List Nat) := (s2_d_3_0 ++ s2_d_3_1)
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := (LevelN_append s2_l_3_0 s2_l_3_1)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 25 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w5,w0,w2,w4],[w0,w2,w11,w4],[w18,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 25) (nx := s2_x_3) (decHints s2_P 48 [13987407319696931819,14040883528413918896,15335266592324961968,5246831195348711125,15911411869621792157,972733]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 3 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 3) (nx := s2_x_4) (decHints s2_P 12 [1957730122785261136]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 14033993530586874562
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,64,128]
def s4_QM : List Nat := [1,4,8,16,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,2,1]]
def s4_d_1 : List (List Nat) := [[w8,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w2,w11,w4],[w18,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 4424854151807647080
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (71777214294589695,6,[0,1,2],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(14757395258967641292,4,[2,0,3],false),(6148914691236517205,4,[1,2,3],false),(71777214294589695,6,[0,1,2],false),(1085102592571150095,3,[0,1,3],false),(18374966859414961920,4,[0,1,2],true),(3689348814741910323,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,1,2)]),(2,[(0,0,1)]),(3,[(0,1,2),(1,3,0)]),(4,[]),(2,[]),(3,[(0,0,1),(1,0,1)]),(3,[(1,0,2),(0,3,1)]),(3,[(1,0,1),(2,3,2)]),(5,[(2,0,1)]),(3,[]),(3,[(0,1,2),(0,0,2)]),(3,[(0,0,1),(0,0,2)]),(3,[(0,1,2),(1,1,2)]),(5,[]),(3,[(1,1,2),(2,3,0)]),(3,[(1,1,2),(0,3,0)]),(2,[(2,0,1)]),(3,[(1,0,1)]),(6,[]),(3,[(3,0,1),(3,3,2)]),(0,[]),(1,[]),(5,[(1,0,1)]),(3,[(0,0,2)]),(5,[(2,0,2)]),(3,[(2,0,2),(0,1,2)]),(3,[(3,0,1),(0,3,2)]),(2,[(3,0,1)]),(3,[(3,0,2),(3,3,1)]),(3,[(3,0,1),(3,0,2)]),(3,[(3,0,1)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(0,0,1)]),(3,[(2,0,2)]),(3,[(2,1,2),(1,3,0)]),(3,[(1,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[3,5,6,8,10,11,12,13],[0,1,2,4,7,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,32,64,256,1024,2048,4096,8192]
def s5_QM : List Nat := [1,2,4,16,128,512,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 38 38 255 8 8 256 72340172838076673 18446744073709551615 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[5,1,0,2,10,14,21,19,22,13,7,31,17,18,33,11],[8,3,32,4,39,45,35,40,41,42,51,12,48,49,15,52],[53,38,55,43,44,46,47,50,60,61,34,57,63,59,65,67],[64,54,20,62,66,68,70,58,76,78,36,37,56,83,90,23],[25,93,69,71,73,75,95,77,79,6,9,16,81,82,85,86],[24,26,27,28,29,30,98,100,109,108,114,116,115,92,88,94],[84,72]]
def s5_d_2 : List (List Nat) := [[w28,w19,w29],[w15,w30,w31],[w14,w12,w32],[w28,w15,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 4 [4370]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w0,w19,w29,w32],[w19,w12,w4,w32],[w34,w2,w4,w32],[w15,w35,w2,w32],[w18,w15,w30,w32],[w18,w36,w15,w32],[w18,w37,w2,w32],[w15,w12,w1,w32],[w30,w12,w4,w32],[w38,w2,w12,w32],[w23,w15,w1,w32],[w14,w0,w15,w32],[w0,w15,w33,w32],[w20,w2,w29,w32],[w14,w0,w12,w39],[w0,w15,w1,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 19 [3538898686771799746,54511120843]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w14,w28,w0,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 0 []) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ s5_d_3_1)
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 s5_l_3_1)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 17 = s5_d_3.length := rfl
def s5_d_4_0 : List (List Nat) := [[w2,w11,w4,w24,w32],[w0,w19,w11,w4,w39],[w41,w0,w11,w4,w39],[w42,w2,w4,w24,w32],[w0,w30,w11,w4,w32],[w0,w19,w2,w4,w32],[w0,w19,w4,w32],[w8,w0,w2,w32],[w30,w11,w4,w32],[w8,w2,w32],[w30,w2,w4,w24,w32],[w38,w2,w11,w4,w32],[w0,w19,w12,w4,w39],[w18,w15,w2,w32],[w18,w30,w2,w4,w32],[w18,w36,w2,w4,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 17) (nx := s5_x_3) (decHints s5_P 73 [17298628032758639393,2171642882802023648,1106578318173564067,4760535832721526303,5413628099271211442,1229114091319913250,575938]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w0,w15,w35,w2,w39],[w43,w0,w2,w4,w32],[w41,w0,w2,w4,w32],[w42,w0,w30,w4,w32],[w38,w27,w0,w2,w32],[w0,w2,w12,w4,w32],[w15,w2,w12,w4,w32],[w2,w12,w4,w32],[w23,w15,w2,w4,w32],[w0,w44,w2,w4,w32],[w45,w0,w2,w4,w32],[w0,w15,w1,w32],[w0,w15,w30,w4,w32],[w38,w0,w15,w2,w32],[w46,w0,w2,w4,w32],[w0,w2,w4,w33,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 17) (nx := s5_x_3) (decHints s5_P 66 [81964473017635547,1222123404964604593,4738374753613791280,1353773559390581760,14682054012616491468,14019293625373]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_2 : List (List Nat) := [[w0,w20,w2,w4,w32],[w20,w2,w4,w32],[w0,w2,w47,w4,w32],[w3,w0,w2,w29,w32],[w48,w0,w2,w4,w32],[w0,w49,w2,w4,w32],[w0,w15,w12,w1,w39],[w0,w15,w2,w4,w40],[w23,w0,w15,w1,w39],[w14,w0,w15,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 17) (nx := s5_x_3) (decHints s5_P 42 [3437443961452495131,12339511320003148608,3682881662906798924,29306080273]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ (s5_d_4_1 ++ s5_d_4_2))
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 (LevelN_append s5_l_4_1 s5_l_4_2))
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 42 = s5_d_4.length := rfl
def s5_d_5_0 : List (List Nat) := [[w50,w0,w2,w4,w39],[w0,w2,w4,w51],[w5,w0,w15,w4,w39],[w3,w17,w0,w2,w39],[w0,w2,w11,w4,w24,w39],[w42,w0,w2,w4,w24,w39],[w0,w2,w11,w4,w32],[w2,w11,w4,w32],[w0,w19,w2,w4,w39],[w0,w19,w4,w39],[w8,w0,w2,w39],[w0,w52,w2,w4,w39],[w0,w2,w4,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_0 : LevelN true s5_T 5 s5_d_5_0 := levelStep_fast (nl := 42) (nx := s5_x_4) (decHints s5_P 227 [8205634750247957472,1663868975106293899,16367808596168357349,2645317342007124849,2386654600257188114,9059027424488005995,12691408096594046472,2383564402145013762,1928350980656939435,17514289018229736062,4157790485903314752,6143191689414099767,2537563723777057380,16889104065148630578,6567955942990817826,6605473727034537394,2645829689874996156,7205838431766008850,6182434]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_1 : List (List Nat) := [[w18,w2,w4,w32],[w18,w0,w15,w2,w39],[w43,w0,w2,w4,w39],[w42,w0,w2,w4,w54,w39],[w42,w0,w55,w2,w4,w39],[w41,w0,w2,w4,w39],[w42,w27,w0,w2,w4,w39],[w42,w0,w2,w4,w32],[w0,w15,w2,w4,w32],[w0,w2,w4,w1,w32],[w3,w0,w2,w4,w32],[w0,w30,w2,w4,w32],[w38,w0,w2,w4,w32],[w0,w15,w2,w12,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_1 : LevelN true s5_T 5 s5_d_5_1 := levelStep_fast (nl := 42) (nx := s5_x_4) (decHints s5_P 272 [3436899556907680000,3594536955373636638,13123311404283515723,6145117124474053439,2244994348338650676,6142946207563384696,13227618627745447092,117647231830604920,1172436401248518145,3246003572306926336,1086233358571203804,15065144062236570166,15130354374906598737,72357769857261087,8138323252912167341,12826289676127174997,2171211242597064983,18176573241023413051,13961389382028230916,15352822953273544900,306878102306624249,3102747400417112338,8598869381691985182,62522745800887]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_2 : List (List Nat) := [[w0,w2,w12,w4,w39],[w23,w0,w15,w2,w4,w39],[w0,w15,w1,w39],[w46,w0,w2,w4,w39],[w0,w20,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5_2 : LevelN true s5_T 5 s5_d_5_2 := levelStep_fast (nl := 42) (nx := s5_x_4) (decHints s5_P 120 [7722982011655648115,3400253645167225836,1379988614091573378,15559247539701793011,11042150512151920349,1157734148227272553,4333044780943679489,2428033347592535213,13186680308320173501,76227175145729]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5 : List (List Nat) := (s5_d_5_0 ++ (s5_d_5_1 ++ s5_d_5_2))
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := (LevelN_append s5_l_5_0 (LevelN_append s5_l_5_1 s5_l_5_2))
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 32 = s5_d_5.length := rfl
def s5_d_6_0 : List (List Nat) := [[w5,w0,w2,w4,w39],[w0,w2,w11,w4,w39],[w18,w0,w2,w4,w39],[w42,w0,w2,w4,w39],[w0,w2,w4,w32],[w0,w15,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6_0 : LevelN true s5_T 6 s5_d_6_0 := levelStep_fast (nl := 32) (nx := s5_x_5) (decHints s5_P 264 [4664884814795551456,13693194959581721856,14974399255811689655,9799973530133053632,11253099153702551736,1736137660154555179,9663897888271544619,4707023658789444712,6918303086039539243,7485057476543709248,7071995147293798400,765821578308534,4662122250615838151,9225764591526524171,795743849607399616,1083882896198698887,4832356954416155858,17679115701129588036,15264335699371110320,10048990408122681097,12886967564143846959,12991627649362670775,9684100970920115031,13238248317948245176,4]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_1 : List (List Nat) := [[w0,w2,w4,w1,w39],[w3,w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6_1 : LevelN true s5_T 6 s5_d_6_1 := levelStep_fast (nl := 32) (nx := s5_x_5) (decHints s5_P 101 [15420713279137677592,9655991383734882202,12833035073030071510,162505968681625955,2765908799282901238,15809755049700250548,7353881127334667810,627970988738146]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6 : List (List Nat) := (s5_d_6_0 ++ s5_d_6_1)
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := (LevelN_append s5_l_6_0 s5_l_6_1)
def s5_x_6 := toC16 s5_d_6
theorem s5_n_6 : 8 = s5_d_6.length := rfl
def s5_d_7 : List (List Nat) := [[w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 8) (nx := s5_x_6) (decHints s5_P 20 [3227881008537574252,5029036205850028868,94]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 6365935209750747224
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,64]
def s6_QM : List Nat := [1,2,4,32,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w0,w56],[w13,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w0,w4],[w6,w0,w4],[w0,w4,w1],[w3,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3761688987579986996
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32]
def s7_QM : List Nat := [1,2,8,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w2,w57],[w52,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w5,w2,w4],[w42,w2,w4],[w2,w4,w24],[w18,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 6944656592455360608
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [32,64]
def s8_QM : List Nat := [2,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,3,2]]
def s8_d_1 : List (List Nat) := [[w17,w15],[w58,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w17,w2,w4],[w58,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [4896]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 7449067447419692896
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,3,[2,0,3],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true),(6148914691236517205,3,[2,1,3],false),(3689348814741910323,3,[2,0,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(2,3,2)]),(1,[]),(2,[]),(0,[(1,0,1)]),(0,[]),(3,[]),(0,[(2,0,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[5,6,8,9,10,13,14],[0,1,2,4,11,12,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [32,64,256,512,1024,8192,16384]
def s9_QM : List Nat := [1,2,4,16,2048,4096,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 7 7 127 7 7 128 4432676798593 562949953421311 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[4,1,2,7,5,0,3,6,8,12,11,9]]
def s9_d_3 : List (List Nat) := [[w59,w0,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [5]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w2,w11,w4,w39],[w0,w2,w4,w24,w39],[w58,w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 7 [121660193]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 22 [12871851791226052913,1138761760]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4017272166323075008
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s10_B s7_B s7_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(0,[]),(1,[]),(0,[(1,1,2)]),(2,[]),(0,[(2,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,7,9,10,12,13],[1,2,3,4,11,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,1024,4096,8192]
def s10_QM : List Nat := [2,4,8,16,2048,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 6 6 63 6 6 64 1090785345 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s10_d_3 : List (List Nat) := [[w0,w60,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [4]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w2,w61,w4,w39],[w0,w2,w4,w39,w62],[w63,w0,w2,w4,w39],[w64,w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 12 [35597245875458]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 15 [8322109356397044448,152]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17285079119224172512
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,256,512]
def s11_QM : List Nat := [1,2,8,16]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3945213472756741824
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,6,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[6,7,9,10,12],[1,2,3,4,8,11])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,512,1024,4096]
def s12_QM : List Nat := [2,4,8,16,256,2048]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 5 6 64 17043521 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6 : List (List Nat) := [[w0,w2,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [45024]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 6153986785621269088
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,2,4],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (56294136361779,6,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (14355442858917939,3,[2,0,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (3689348814741910323,8,[2,0,3,4],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (3689292520605548544,4,[2,0,3],true) := mkSlice (w := 16) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (281470681808895,7,[1,0,3,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_18 : SliceProp true s13_R s13_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_19 : SliceProp true s13_R s13_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_20 : SliceProp true s13_R s13_T (23925738098196565,3,[2,1,4],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_21 : SliceProp true s13_R s13_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(18374966859414961920,4,[0,2,4],false),(71776119077928960,4,[2,0,1],true),(17361376567555522560,4,[0,1,3],false),(225176545447116,4,[0,3,2],false),(868082074056920076,4,[0,3,4],false),(187647121205930,4,[1,2,3],false),(723401728380766730,4,[1,4,3],false),(56294136361779,6,[0,2,3],false),(14699973487531969536,4,[0,2,4],false),(71777214294589695,6,[0,1,2,4],false),(2459565876494606882,4,[3,2,4],false),(1085102592571150095,6,[1,0,3,4],false),(14355442858917939,3,[2,0,4],false),(3689348814741910323,8,[2,0,3,4],false),(264913582878960,4,[0,1,3],false),(3689292520605548544,4,[2,0,3],true),(6148914691236517205,4,[1,3,2,4],false),(281470681808895,7,[1,0,3,2],false),(3674993371882992384,4,[0,2,4],false),(1095216660735,4,[0,1,2],false),(23925738098196565,3,[2,1,4],false),(217020518514230019,4,[0,3,4],false)]
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_21
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,0,1),(2,3,2)]),(2,[(1,1,2)]),(3,[]),(4,[(1,1,2),(0,3,0)]),(1,[(1,0,2),(2,3,1)]),(5,[(1,0,2)]),(6,[(2,0,2)]),(1,[(1,0,1)]),(4,[(2,0,1)]),(3,[(0,0,1)]),(7,[(0,0,2),(0,1,2)]),(4,[(0,0,1)]),(1,[(2,0,1)]),(8,[(1,1,2)]),(7,[(0,0,1),(0,1,2)]),(9,[(1,0,2),(1,2,3)]),(10,[(1,1,2)]),(7,[(1,0,1),(2,3,2)]),(4,[]),(4,[(2,1,2)]),(4,[(1,1,2)]),(6,[(1,0,2)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[(3,1,2)]),(11,[(0,1,2),(1,0,2)]),(12,[]),(3,[(2,0,1)]),(13,[(1,0,3)]),(7,[(0,0,1),(3,3,2)]),(14,[(1,1,2)]),(11,[(1,0,2)]),(15,[(2,0,1)]),(6,[(0,0,1),(1,3,2)]),(16,[(1,0,1)]),(9,[(3,2,3)]),(11,[(1,0,2),(2,2,3)]),(13,[]),(11,[]),(5,[]),(2,[]),(13,[(1,0,1),(1,0,3)]),(17,[(1,0,2),(0,1,2)]),(10,[(3,1,2)]),(13,[(3,0,3),(2,1,2)]),(17,[(1,0,2),(2,1,2)]),(17,[]),(17,[(2,1,2),(3,4,3)]),(7,[(1,0,1)]),(17,[(1,0,2),(0,4,3)]),(13,[(3,0,3)]),(2,[(2,1,2)]),(15,[(1,0,1)]),(18,[(1,1,2)]),(19,[]),(17,[(1,0,2)]),(11,[(1,0,2),(1,2,3)]),(11,[(0,2,3)]),(11,[(1,2,3),(0,4,1)]),(13,[(0,1,2),(1,0,3)]),(7,[(0,0,2),(1,3,1)]),(6,[]),(7,[(2,0,2),(1,3,1)]),(1,[]),(0,[]),(7,[(2,0,2),(0,1,2)]),(13,[(2,1,2),(1,0,3)]),(15,[]),(7,[(2,0,2),(3,3,1)]),(13,[(0,1,2),(1,1,2)]),(7,[(1,1,2),(0,3,0)]),(13,[(3,0,3),(3,1,2)]),(9,[(1,0,1)]),(7,[(1,0,1),(0,3,2)]),(7,[(0,0,1)]),(7,[(0,1,2),(3,3,0)]),(13,[(1,0,2),(1,0,3)]),(20,[]),(13,[(1,0,2),(0,4,1)]),(10,[]),(9,[]),(11,[(2,2,3)]),(8,[]),(9,[(1,0,2)]),(9,[(1,0,2),(2,4,1)]),(17,[(0,1,2)]),(9,[(3,0,2)]),(17,[(2,1,2)]),(13,[(1,0,1),(0,4,2)]),(17,[(3,0,3)]),(9,[(1,2,3)]),(17,[(0,2,3)]),(17,[(1,1,3)]),(0,[(2,1,2)]),(13,[(3,0,1),(3,1,2)]),(13,[(3,0,1),(3,0,3)]),(19,[(3,0,2)]),(14,[]),(5,[(3,0,1)]),(17,[(0,1,3)]),(11,[(1,2,3)]),(11,[(3,2,3)]),(7,[(0,0,2)]),(13,[(2,1,2),(3,1,2)]),(9,[(1,1,2)]),(9,[(3,1,2)]),(13,[(1,0,3),(3,1,2)]),(13,[(3,0,3),(0,1,2)]),(8,[(3,1,2)]),(13,[(2,1,2),(0,0,2)]),(8,[(2,1,2)]),(13,[(0,0,2)]),(13,[(1,0,3),(2,0,2)]),(13,[(0,0,1),(0,4,2)]),(13,[(0,1,2),(0,0,2)]),(13,[(0,0,1),(3,4,2)]),(13,[(1,0,3),(0,4,2)]),(7,[(2,0,2)]),(13,[(3,0,2),(3,0,3)]),(6,[(3,0,1)]),(17,[(3,0,3),(1,4,2)]),(7,[(3,1,2),(3,3,0)]),(13,[(0,0,1),(1,4,3)]),(13,[(0,0,1),(1,0,1)]),(13,[(3,0,1)]),(13,[(3,0,3),(1,0,1)]),(13,[(1,0,1),(2,4,2)]),(13,[(3,0,1),(0,1,2)]),(13,[(2,1,2),(3,0,1)]),(13,[(1,0,1)]),(13,[(3,0,1),(1,0,3)]),(13,[(2,0,1),(1,4,3)]),(13,[(1,0,3),(2,0,1)]),(13,[(2,0,1),(1,2,3)]),(13,[(0,1,2)]),(13,[(0,1,2),(1,4,0)]),(13,[(2,1,2)]),(13,[(3,1,2)]),(13,[(0,1,2),(2,0,2)]),(13,[(3,0,3),(1,1,2)]),(13,[(1,1,2),(2,4,0)]),(13,[(1,1,2),(1,0,3)]),(13,[(2,1,2),(1,4,0)]),(13,[(1,1,3),(2,4,0)]),(13,[(1,1,2)]),(13,[(1,0,2)]),(13,[(2,0,2)]),(21,[]),(13,[(3,0,3),(1,0,2)]),(13,[(2,0,2),(3,4,1)]),(17,[(3,2,3)]),(13,[(2,0,2),(1,4,3)]),(13,[(3,0,2),(3,4,1)]),(13,[(3,0,2),(1,0,3)]),(13,[(2,0,3),(3,4,1)]),(13,[(1,2,3),(2,4,0)]),(13,[(2,2,3),(1,4,0)]),(13,[(0,0,1)]),(13,[(2,0,1)]),(13,[(1,1,3)]),(13,[(2,1,3)]),(13,[(3,0,2)]),(13,[(2,0,3)]),(13,[(1,2,3)]),(13,[(2,2,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,6,9,11,12,14,16,17,18,21,22,24,26,28],[0,1,2,3,4,7,8,10,13,15,19,20,23,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,64,512,2048,4096,16384,65536,131072,262144,2097152,4194304,16777216,67108864,268435456]
def s13_QM : List Nat := [1,2,4,8,16,128,256,1024,8192,32768,524288,1048576,8388608,33554432,134217728,536870912]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 166 166 65535 14 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,268439552]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,41,3,19,6,39,22,36,32,40,14,62,64,0,47,56],[8,17,38,29,25,9,81,44,65,26,91,13,16,18,43,46],[7,27,42,78,12,83,45,60,77,10,55,71,35,49,68,75],[51,54,67,93,28,33,20,84,88,72,11,1,87,89,23,100],[21,80,15,52,86,24,137,179,79,177,167,168,183,186,37,96],[108,4,171,175,198,57,254,146,173,176,181,185,199,201,113,118],[170,172,174,178,180,184,31,166,169,182,187,195,221,256,277,278],[281,109,130,133,135,140,5,188,189,192,48,50,208,211,212,58],[246,282,90,125,145,194,200,210,214,215,220,223,225,226,229,231],[238,252,262,263,270,272,273,275,283,308,320,92,98,191,193,196],[197,216,218,227,228,230,63,239,241,66,249,255,269,274,276,290],[296,303,307,310,313,318,319,326,119,127,190,202,209,213,222,232],[233,240,248,253,257,258,259,260,265,279,280,284,286,287,288,289],[292,293,294,297,298,300,306,325,328,333,336,340,85,353,53,203],[204,205,206,217,219,224,234,235,236,242,243,247,70,251,261,264],[266,267,268,291,295,299,301,302,304,309,311,312,315,316,321,322],[329,334,337,339,102,112,446,138,151,207,61]]
def s13_d_2 : List (List Nat) := [[w65,w66,w67],[w68,w69,w0],[w65,w70,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [11051]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 3 = s13_d_2.length := rfl
def s13_d_3_0 : List (List Nat) := [[w72,w73,w0,w74],[w75,w0,w76,w74],[w77,w70,w0,w78],[w79,w0,w39,w80],[w81,w0,w67,w74],[w73,w0,w66,w67],[w0,w66,w82,w67],[w27,w65,w67,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_0 : LevelN true s13_T 3 s13_d_3_0 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 6 [3429561495719723]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_1 : List (List Nat) := [[w73,w83,w0,w67],[w84,w4,w85,w74],[w86,w0,w87,w74],[w69,w0,w67,w62],[w88,w84,w87,w74],[w68,w84,w0,w74],[w69,w0,w39,w71],[w84,w70,w39,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_1 : LevelN true s13_T 3 s13_d_3_1 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 3 [49348367]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_2 : List (List Nat) := [[w89,w90,w69,w0],[w90,w84,w91,w74],[w70,w92,w87,w74],[w0,w92,w67,w74],[w0,w93,w67,w62],[w94,w88,w87,w74],[w95,w0,w87,w74],[w0,w96,w4,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_2 : LevelN true s13_T 3 s13_d_3_2 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 2 [6422287]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_3 : List (List Nat) := [[w86,w0,w67,w74],[w97,w98,w62,w74],[w68,w97,w0,w74],[w99,w68,w0,w74],[w0,w100,w67,w74],[w68,w0,w67,w71],[w101,w102,w39,w67],[w91,w103,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_3 : LevelN true s13_T 3 s13_d_3_3 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 4 [11731406607]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_4 : List (List Nat) := [[w0,w104,w87,w74],[w99,w103,w39,w74],[w105,w0,w87,w74],[w90,w65,w70,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_4 : LevelN true s13_T 3 s13_d_3_4 := levelStep_fast (nl := 3) (nx := s13_x_2) (decHints s13_P 3 [2042667]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3 : List (List Nat) := ((s13_d_3_0 ++ s13_d_3_1) ++ (s13_d_3_2 ++ (s13_d_3_3 ++ s13_d_3_4)))
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := (LevelN_append (LevelN_append s13_l_3_0 s13_l_3_1) (LevelN_append s13_l_3_2 (LevelN_append s13_l_3_3 s13_l_3_4)))
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 36 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w106,w107,w0,w39,w74],[w107,w0,w87,w74],[w75,w108,w0,w74],[w73,w0,w109,w87,w74],[w0,w109,w87,w74],[w73,w84,w24,w87,w74],[w73,w70,w24,w87,w74],[w73,w0,w24,w67,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 28 [16052463816859212868,4667026912806191807,14046939171513998348]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w110,w73,w0,w24,w74],[w70,w2,w24,w39,w111],[w112,w0,w24,w39,w111],[w73,w0,w24,w113,w74],[w73,w79,w0,w2,w74],[w75,w0,w114,w74],[w75,w70,w0,w39,w74],[w115,w59,w0,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 20 [14540639654050307243,68318219919966213,15]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w0,w24,w116,w87,w74],[w77,w70,w0,w87,w74],[w70,w24,w116,w87,w74],[w77,w0,w117,w39,w74],[w77,w0,w117,w87,w74],[w77,w0,w117,w74],[w77,w0,w67,w74],[w72,w0,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 18 [194411396988056240,35230306020142]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w72,w0,w39,w67,w74],[w72,w0,w39,w74],[w77,w0,w4,w80],[w77,w0,w76,w2,w74],[w75,w77,w70,w0,w74],[w77,w70,w0,w2,w118],[w70,w119,w39,w74],[w0,w120,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 44 [14046743876472058336,13165907127121916384,17302736502890086626,7736159707044195312,17492757878482669342,3840]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w75,w77,w0,w114,w74],[w75,w77,w0,w117,w74],[w77,w0,w121,w74],[w115,w77,w0,w2,w74],[w77,w0,w80,w74],[w77,w0,w80],[w77,w0,w78,w74],[w122,w0,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 39 [3128642805501569884,13165907127138693163,13822311102153144290,770117674640023042,98573867]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w123,w79,w0,w39,w74],[w124,w79,w0,w39,w74],[w70,w0,w125,w87,w74],[w0,w125,w67,w74],[w73,w107,w0,w87,w74],[w73,w0,w66,w87,w74],[w73,w27,w0,w67,w74],[w0,w66,w2,w39,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 17 [3121824337505342194,513229427459765035]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w112,w27,w0,w39,w111],[w126,w0,w87,w74],[w0,w66,w82,w87,w74],[w0,w66,w39,w67],[w27,w0,w116,w87,w74],[w0,w127,w87,w74],[w27,w128,w0,w87,w74],[w27,w128,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 29 [3418778326133638333,17501112337195774646,12709706472768933456,1718]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_7 : List (List Nat) := [[w129,w0,w87,w74],[w27,w91,w0,w87,w74],[w0,w39,w67,w130,w74],[w27,w0,w67,w131,w74],[w84,w0,w132,w87,w74],[w133,w84,w4,w134],[w135,w0,w87,w74],[w101,w108,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_7 : LevelN true s13_T 4 s13_d_4_7 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 29 [16335156949310029245,1147339586551116016,1064480359505473779,15512560]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_8 : List (List Nat) := [[w136,w0,w87,w74],[w0,w137,w111,w87,w74],[w73,w0,w138,w137,w74],[w73,w0,w137,w67,w74],[w84,w0,w137,w87,w74],[w73,w83,w0,w87,w74],[w73,w0,w139,w67,w74],[w83,w0,w2,w39,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_8 : LevelN true s13_T 4 s13_d_4_8 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 16 [11187714199393013606,2022032737584683]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_9 : List (List Nat) := [[w73,w0,w140,w87,w74],[w73,w84,w140,w87,w74],[w84,w141,w4,w134],[w73,w84,w4,w67,w74],[w0,w4,w87,w85,w134],[w0,w4,w67,w85,w134],[w0,w4,w87,w85,w74],[w0,w4,w67,w85,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_9 : LevelN true s13_T 4 s13_d_4_9 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 15 [7811528078345542891,11545544735]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_10 : List (List Nat) := [[w142,w0,w4,w67,w74],[w73,w0,w67,w143,w74],[w108,w0,w140,w87,w74],[w97,w0,w87,w62,w74],[w69,w0,w87,w62,w74],[w84,w70,w87,w62,w74],[w144,w84,w87,w62,w74],[w84,w0,w67,w62,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_10 : LevelN true s13_T 4 s13_d_4_10 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 17 [16209547907625058992,54314641491767091]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_11 : List (List Nat) := [[w84,w0,w145,w39,w74],[w84,w0,w39,w71,w74],[w90,w97,w0,w39,w74],[w90,w69,w0,w39,w74],[w90,w84,w70,w39,w74],[w89,w90,w84,w0,w74],[w146,w69,w0,w4,w87],[w147,w84,w0,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_11 : LevelN true s13_T 4 s13_d_4_11 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 20 [13771799548650007330,17491733760957411554,48253734297536]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_12 : List (List Nat) := [[w84,w148,w4,w87,w74],[w84,w0,w149,w87,w74],[w89,w69,w0,w4,w87],[w69,w0,w4,w39,w67],[w84,w128,w4,w87,w74],[w150,w0,w4,w87,w74],[w84,w91,w4,w87,w74],[w84,w0,w4,w151,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_12 : LevelN true s13_T 4 s13_d_4_12 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 15 [3126044465499717021,207807998593200]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_13 : List (List Nat) := [[w0,w92,w87,w134,w74],[w0,w92,w87,w74],[w0,w93,w87,w62,w74],[w94,w70,w87,w62,w74],[w94,w0,w67,w62,w74],[w147,w94,w0,w87,w74],[w94,w148,w4,w87,w74],[w94,w0,w149,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_13 : LevelN true s13_T 4 s13_d_4_13 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 19 [2250040798725760620,17446666711526777586,52596629773]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_14 : List (List Nat) := [[w0,w93,w4,w39,w67],[w0,w96,w4,w87,w74],[w94,w128,w4,w87,w74],[w94,w0,w4,w67,w152],[w153,w0,w4,w87,w74],[w94,w91,w4,w87,w74],[w94,w154,w4,w87,w134],[w95,w0,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_14 : LevelN true s13_T 4 s13_d_4_14 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 13 [441085852842394143,13464727780671]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_15 : List (List Nat) := [[w94,w155,w4,w87,w134],[w0,w67,w98,w62,w134],[w99,w0,w67,w62,w134],[w68,w0,w67,w134],[w156,w0,w87,w62,w74],[w88,w70,w0,w87,w74],[w88,w0,w87,w74],[w157,w0,w87,w62,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_15 : LevelN true s13_T 4 s13_d_4_15 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 12 [17883515603251101804,242]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_16 : List (List Nat) := [[w99,w0,w87,w62,w74],[w68,w0,w67,w87,w74],[w68,w0,w87,w74],[w97,w0,w67,w62,w74],[w0,w67,w98,w62,w74],[w99,w0,w67,w62,w74],[w158,w0,w67,w62,w74],[w68,w0,w67,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_16 : LevelN true s13_T 4 s13_d_4_16 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 29 [12315572565977856,2809752654229534704,283726922457744239,725024319]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_17 : List (List Nat) := [[w0,w4,w159,w87,w134],[w101,w70,w39,w87,w74],[w101,w0,w39,w67,w74],[w101,w102,w39,w87,w74],[w101,w39,w67,w74],[w160,w0,w39,w87,w74],[w161,w70,w0,w87,w74],[w161,w144,w0,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_17 : LevelN true s13_T 4 s13_d_4_17 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 29 [810490645775854444,4551809893298582512,2500025743959158539,2983848782626]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_18 : List (List Nat) := [[w70,w103,w39,w87,w74],[w0,w162,w39,w87,w74],[w89,w0,w103,w87,w74],[w0,w103,w39,w67,w74],[w70,w0,w39,w87,w71],[w70,w0,w163,w87,w74],[w90,w91,w0,w87,w74],[w0,w163,w67,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_18 : LevelN true s13_T 4 s13_d_4_18 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 29 [12694400457991434795,11599058991147848434,2258266177747992351,9172070401]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_19 : List (List Nat) := [[w99,w90,w0,w39,w74],[w164,w148,w0,w87,w74],[w0,w165,w116,w87,w74],[w166,w70,w0,w39,w74],[w65,w128,w4,w87,w74],[w167,w128,w4,w87,w74],[w168,w0,w4,w87,w74],[w97,w4,w39,w98,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_19 : LevelN true s13_T 4 s13_d_4_19 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 21 [3130268578751902384,3110698036012052495,167242326512]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_20 : List (List Nat) := [[w97,w0,w4,w131,w74],[w169,w0,w4,w67,w74],[w99,w0,w4,w131,w74],[w170,w0,w39,w67,w74],[w65,w0,w4,w67,w74],[w88,w0,w2,w87,w74],[w171,w0,w172,w39,w74],[w171,w70,w0,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_20 : LevelN true s13_T 4 s13_d_4_20 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 16 [12967850330116083952,1111099567313646048,0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_21 : List (List Nat) := [[w173,w70,w174,w39,w74],[w175,w70,w174,w39,w74],[w70,w0,w39,w176,w74],[w70,w174,w39,w87,w74],[w105,w0,w2,w39,w74],[w58,w97,w0,w39,w74],[w58,w84,w70,w39,w74],[w177,w0,w4,w131,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_21 : LevelN true s13_T 4 s13_d_4_21 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 10 [11712654199050955693,1712]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_22 : List (List Nat) := [[w65,w70,w4,w131,w74],[w178,w70,w4,w131,w74],[w90,w70,w0,w131,w74],[w179,w0,w4,w131,w74],[w144,w65,w4,w131,w74],[w115,w180,w0,w39,w74],[w181,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_22 : LevelN true s13_T 4 s13_d_4_22 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 22 [13165904224811659264,1005726593847457458,18614791722199842]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := ((((s13_d_4_0 ++ s13_d_4_1) ++ (s13_d_4_2 ++ (s13_d_4_3 ++ s13_d_4_4))) ++ ((s13_d_4_5 ++ (s13_d_4_6 ++ s13_d_4_7)) ++ (s13_d_4_8 ++ (s13_d_4_9 ++ s13_d_4_10)))) ++ (((s13_d_4_11 ++ (s13_d_4_12 ++ s13_d_4_13)) ++ (s13_d_4_14 ++ (s13_d_4_15 ++ s13_d_4_16))) ++ ((s13_d_4_17 ++ (s13_d_4_18 ++ s13_d_4_19)) ++ (s13_d_4_20 ++ (s13_d_4_21 ++ s13_d_4_22)))))
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_4_0 s13_l_4_1) (LevelN_append s13_l_4_2 (LevelN_append s13_l_4_3 s13_l_4_4))) (LevelN_append (LevelN_append s13_l_4_5 (LevelN_append s13_l_4_6 s13_l_4_7)) (LevelN_append s13_l_4_8 (LevelN_append s13_l_4_9 s13_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s13_l_4_11 (LevelN_append s13_l_4_12 s13_l_4_13)) (LevelN_append s13_l_4_14 (LevelN_append s13_l_4_15 s13_l_4_16))) (LevelN_append (LevelN_append s13_l_4_17 (LevelN_append s13_l_4_18 s13_l_4_19)) (LevelN_append s13_l_4_20 (LevelN_append s13_l_4_21 s13_l_4_22)))))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 183 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w0,w24,w39,w87,w182],[w73,w0,w4,w87,w182],[w183,w0,w39,w87,w134],[w17,w0,w132,w87,w134],[w17,w0,w137,w87,w134],[w17,w184,w4,w87,w134],[w185,w0,w4,w87,w134],[w0,w186,w24,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 100 [13091967811243230344,12340989337221988830,1058873908939614054,7052753352930663659,17429006288429279664,14371514238293246049,3462102438369034946,4853574737678583219,2271812]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w106,w107,w0,w4,w39,w134],[w107,w0,w4,w87,w134],[w107,w0,w2,w39,w74],[w75,w108,w0,w4,w134],[w59,w108,w0,w39,w74],[w108,w0,w24,w87,w74],[w108,w0,w4,w117,w134],[w77,w108,w0,w2,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 151 [5383420067972072571,7734163736761745412,5023115680403342066,6587547360051710644,5052480897281710876,14024908990671241247,12013917098058366663,17629692649487266889,17362533532307618048,13971393012828236636,318730121047179774,10710761011692746176,18275642387079113707,3183037421692005530,183315031851036]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w73,w0,w4,w109,w87,w134],[w73,w0,w2,w109,w39,w74],[w0,w4,w109,w87,w134],[w0,w2,w109,w39,w74],[w73,w0,w24,w39,w87,w74],[w73,w0,w4,w117,w39,w134],[w73,w84,w4,w24,w87,w134],[w73,w0,w24,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 75 [14372371027584209655,11245184061119625033,17350612520976798976,14261590554878700370,11294020898203484896,3408432452592912159,5057339106170783685,517863329351052062]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w73,w0,w4,w117,w87,w134],[w73,w0,w4,w117,w134],[w187,w0,w2,w24,w39,w74],[w0,w2,w24,w39,w111,w74],[w73,w70,w2,w24,w39,w74],[w73,w112,w0,w24,w39,w74],[w73,w0,w2,w24,w188,w74],[w73,w189,w0,w2,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 52 [318707505772096379,11584494557697428656,4556249390010343178,16280526272153455631,13871929145330135802,178728704]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w75,w0,w24,w39,w74],[w75,w0,w4,w114,w134],[w59,w0,w114,w39,w74],[w59,w0,w114,w74],[w77,w59,w0,w74],[w0,w4,w39,w190,w74],[w0,w39,w190,w134,w74],[w0,w39,w190,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 176 [1080868597187068675,144150557853008112,2165122142453483968,11275922816492812226,1255309058439408491,1153203053827537209,14318836339361714177,10705355388341698809,11725879193660031252,12326353916515789612,14069246408433252676,3112747290582005189,12817925532913160674,3615031653433483954,12835923504141131307,8098337506]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w191,w0,w39,w190,w134],[w192,w0,w4,w39,w190],[w75,w0,w39,w74],[w59,w70,w0,w39,w74],[w59,w0,w188,w39,w74],[w84,w0,w24,w39,w87,w74],[w77,w0,w4,w87,w74],[w0,w4,w117,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 134 [2501153843226749731,4806101672817348398,8944907386267633967,1635115831168571330,10380590437107764992,3182394363701510148,1103134793720212267,17544972602820919456,3126307810479092593,16168032615034040459,3675834499137220658,2236448550915]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w77,w0,w87,w134,w74],[w70,w0,w24,w39,w87,w74],[w70,w24,w39,w87,w74],[w144,w24,w39,w87,w74],[w0,w114,w24,w87,w74],[w77,w0,w24,w39,w87,w74],[w77,w0,w24,w87,w74],[w77,w0,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 116 [288305144083267627,17609907636989266974,16160527548928306961,5621693586275219122,2017628800424110940,869084974600798896,6641405305332915230,2162886739775986756,13033465335065539103,3988663128208450,3116492176049318699,11722034239]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w0,w117,w24,w39,w87,w74],[w0,w117,w24,w39,w74],[w0,w24,w39,w67,w87,w74],[w0,w24,w39,w67,w74],[w110,w0,w24,w39,w74],[w191,w77,w0,w87,w134],[w77,w192,w0,w4,w87],[w192,w0,w4,w117,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 115 [4914331761388273699,3399661119625900800,156850842834629360,17488287495408005888,2162293451015585987,12898910916874076284,12876601068958724149,535928751519564322,3458811794381199792,15903846577734693632,5]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w77,w0,w4,w117,w39,w134],[w77,w0,w4,w117,w87,w134],[w77,w0,w4,w117,w134],[w193,w77,w0,w4,w74],[w194,w77,w0,w4,w74],[w75,w77,w0,w4,w74],[w75,w77,w0,w134,w74],[w195,w70,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 97 [17351093628780606075,16159444103065519137,17501744767006995186,12334404034157751168,13970938174012449456,432454118230569445,18020997254899296,4468771498123078443,2603987199082500]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w195,w0,w2,w39,w74],[w0,w2,w24,w39,w116,w74],[w77,w70,w0,w2,w39,w74],[w77,w70,w0,w2,w74],[w70,w2,w196,w24,w39,w74],[w173,w70,w2,w24,w39,w74],[w195,w70,w2,w39,w74],[w70,w2,w24,w39,w116,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 72 [1459545909986727248,2062840148907879180,1294135951794712474,5722768433225333355,4812864428686982938,13947655445407858756,2733707456]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w187,w70,w2,w24,w39,w74],[w70,w2,w24,w39,w87,w74],[w193,w70,w24,w39,w74],[w0,w24,w39,w197,w74],[w77,w112,w0,w74],[w0,w24,w198,w39,w74],[w77,w0,w2,w114,w74],[w0,w114,w24,w198,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 137 [12712332382250213132,3942538384856106422,1093015167394964915,2716707667995212536,12262082961596963635,13407233797417249579,4841651148154383274,3614877573352390660,17998282641139326008,1482969675419589777,12334351318898094785,11537096363738136849,135320167769992028]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_11 : List (List Nat) := [[w77,w0,w2,w74],[w199,w0,w39,w74],[w75,w77,w0,w24,w39,w74],[w75,w77,w0,w24,w74],[w77,w0,w19,w74],[w193,w77,w0,w74],[w77,w0,w2,w188,w74],[w194,w77,w0,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_11 : LevelN true s13_T 5 s13_d_5_11 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 140 [3182826313319486537,77687182345179137,10705441292376218288,6630131810721595412,85388262001209359,54307705187209007,3182966507110485508,4612048071554051115,17862035052185059345,3124490286170778548,12300109186705653803,16335014459489764042,13098356551552272635,1478]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_12 : List (List Nat) := [[w75,w77,w0,w74],[w77,w0,w2,w118,w74],[w77,w0,w200,w74],[w115,w0,w2,w24,w39,w74],[w0,w24,w39,w113,w74],[w79,w0,w2,w39,w74],[w191,w75,w77,w0,w134],[w75,w77,w192,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_12 : LevelN true s13_T 5 s13_d_5_12 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 141 [12291626322562603,140372736960999211,18276733896222695467,2518668882395278123,14326736199111214068,7757092031735863986,14316710303867087660,3175319289091653650,16208951154203291841,26038506359530208,1153535921819178288,77055703720598574,11212555990881479486,11574199296]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_13 : List (List Nat) := [[w75,w77,w0,w4,w114,w134],[w75,w77,w0,w4,w117,w134],[w0,w125,w87,w134,w74],[w0,w125,w87,w74],[w70,w0,w2,w39,w125,w74],[w0,w2,w188,w125,w74],[w0,w2,w39,w201,w74],[w73,w0,w4,w87,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_13 : LevelN true s13_T 5 s13_d_5_13 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 84 [3544062137928211548,9442955728100470339,883074130523144888,2175677539416246404,15250107619949478090,3110651069215698230,66246806708317474,508059190443]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_14 : List (List Nat) := [[w27,w108,w0,w87,w74],[w73,w107,w0,w4,w87,w134],[w73,w107,w0,w2,w39,w74],[w73,w27,w0,w39,w87,w74],[w73,w27,w0,w87,w74],[w187,w27,w0,w2,w39,w74],[w27,w0,w2,w39,w111,w74],[w73,w0,w66,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_14 : LevelN true s13_T 5 s13_d_5_14 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 63 [16999941041231432939,885449949960211468,11116507809036484804,1102342922876079183,4948123383641321679,17705262789369180751,2664487146623946536]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_15 : List (List Nat) := [[w73,w112,w27,w0,w39,w74],[w73,w27,w0,w2,w188,w74],[w73,w189,w27,w0,w2,w74],[w27,w0,w87,w74,w203],[w146,w27,w0,w87,w74],[w0,w66,w39,w87,w74],[w27,w70,w0,w39,w87,w74],[w27,w0,w87,w74,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_15 : LevelN true s13_T 5 s13_d_5_15 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 106 [5382958978262430043,288234920238334299,17590501790242377724,297833561447203044,3685335122731599037,13295225062760542020,17314989864193818678,17488233820313841428,5833586050464870561,12682225542418599759,31484678]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_16 : List (List Nat) := [[w89,w27,w0,w87,w74],[w27,w0,w39,w67,w74],[w27,w184,w4,w87,w134],[w126,w0,w4,w87,w134],[w126,w0,w2,w39,w74],[w0,w66,w2,w39,w82,w74],[w204,w0,w66,w2,w39,w74],[w112,w0,w66,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_16 : LevelN true s13_T 5 s13_d_5_16 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 102 [16194100243175780848,3462102425802027697,878952838775909168,482271549159688367,3315775444896189547,199317757962698756,2594089117835580416,1207191539045703250,13991071017605318958,908912540914480]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_17 : List (List Nat) := [[w27,w0,w2,w39,w116,w74],[w112,w27,w70,w0,w39,w74],[w27,w0,w39,w197,w74],[w115,w27,w0,w2,w39,w74],[w0,w127,w2,w39,w74],[w27,w128,w0,w2,w39,w74],[w27,w128,w2,w39,w74],[w129,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_17 : LevelN true s13_T 5 s13_d_5_17 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 68 [3687140982311032074,14318826407226033069,17350915099642037265,68943785178696858,1436871283132199402,12474498332466678796,33057302351628]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_18 : List (List Nat) := [[w27,w91,w0,w2,w39,w74],[w84,w0,w4,w132,w87,w134],[w0,w205,w132,w87,w134],[w0,w132,w87,w74],[w6,w0,w2,w132,w39,w74],[w0,w2,w132,w87,w74],[w133,w0,w4,w87,w134],[w135,w0,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_18 : LevelN true s13_T 5 s13_d_5_18 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 78 [11285030882633604864,5624633537784340326,4602795118933827819,4469431684250216112,6629426717580631196,12998594070040282951,14897915745207765433,260500889717198]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_19 : List (List Nat) := [[w108,w206,w4,w87,w134],[w101,w108,w4,w87,w134],[w108,w0,w87,w207,w74],[w136,w0,w4,w87,w134],[w90,w108,w0,w87,w74],[w108,w0,w2,w208,w74],[w0,w2,w39,w209,w210,w74],[w73,w0,w4,w137,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_19 : LevelN true s13_T 5 s13_d_5_19 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 109 [11269696131640105883,17609090785511847148,3530473629968712757,3890762970603024364,14898769498209317647,14895198378868519875,18018637039414464190,3143792635370452134,11598634870373270982,5676469326069807852,14330100730467163844,28646702888961758]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_20 : List (List Nat) := [[w73,w0,w137,w87,w134,w74],[w73,w0,w137,w87,w74],[w191,w73,w0,w137,w87,w134],[w73,w192,w0,w4,w137,w87],[w73,w0,w138,w4,w137,w134],[w0,w2,w137,w39,w111,w74],[w73,w0,w2,w137,w188,w74],[w211,w0,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_20 : LevelN true s13_T 5 s13_d_5_20 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 78 [13381395201414594603,12151439094079938,12876997441776534623,3142108143837037242,11857767108941361252,16328550359907345503,1585291973762097843,256]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_21 : List (List Nat) := [[w0,w137,w39,w87,w74],[w84,w0,w4,w137,w87,w134],[w0,w137,w87,w74],[w0,w2,w137,w87,w74],[w193,w0,w137,w39,w74],[w212,w0,w2,w137,w74],[w0,w139,w4,w87,w134,w213],[w214,w0,w2,w139,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_21 : LevelN true s13_T 5 s13_d_5_21 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 86 [194413311217245320,5621251774107230240,2166191492176771766,13145166177421192111,3110683367804362858,3874699523451486451,6920540253944949596,12352630143683636139,52617587547]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_22 : List (List Nat) := [[w73,w0,w4,w87,w215],[w73,w0,w139,w87,w134,w74],[w73,w0,w139,w87,w74],[w0,w2,w139,w39,w111,w74],[w73,w83,w0,w2,w39,w74],[w73,w0,w2,w139,w188,w74],[w73,w214,w0,w4,w87,w134],[w84,w0,w4,w87,w134,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_22 : LevelN true s13_T 5 s13_d_5_22 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 63 [12351878470702263083,13741249596528265062,13162689287603007586,16085638225758713418,18076901282038468064,123578167373508810,164919764]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_23 : List (List Nat) := [[w73,w84,w4,w87,w134,w216],[w73,w0,w4,w217,w87,w134],[w73,w0,w4,w140,w87,w134],[w73,w94,w84,w4,w134],[w73,w84,w0,w4,w87,w74],[w73,w192,w84,w0,w4,w87],[w73,w84,w4,w140,w87,w134],[w73,w84,w4,w87,w134,w218]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_23 : LevelN true s13_T 5 s13_d_5_23 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 42 [17996025327821012091,5072349815732556885,8211845514794056843,14540351078070118059,107792118]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_24 : List (List Nat) := [[w73,w84,w205,w4,w134],[w73,w84,w4,w87,w134,w74],[w73,w84,w4,w87,w74],[w73,w192,w84,w4,w87],[w94,w133,w4,w87,w134],[w73,w94,w4,w87,w134,w74],[w73,w94,w4,w87,w74],[w73,w192,w94,w4,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_24 : LevelN true s13_T 5 s13_d_5_24 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 71 [5649418752436532955,7688404011236236701,13454129393181683499,8618655673275242930,5072260279815494068,3126259306354099355,7226502671693951462,2484]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_25 : List (List Nat) := [[w0,w141,w4,w87,w134],[w73,w0,w4,w87,w219],[w73,w0,w4,w111,w87,w134],[w73,w0,w4,w67,w87,w134],[w73,w0,w4,w67,w134],[w73,w0,w4,w111,w87,w74],[w73,w70,w0,w4,w87,w74],[w73,w0,w4,w67,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_25 : LevelN true s13_T 5 s13_d_5_25 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 85 [6943425165346387575,12322107152120000512,13452735213522825222,7625839906097133061,65020371744414635,6605403957180882543,5476477203166659679,17570746602208256756,11762618748118]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_26 : List (List Nat) := [[w73,w0,w4,w67,w74],[w110,w73,w0,w4,w74],[w73,w220,w0,w4,w87,w134],[w73,w0,w2,w221,w74],[w70,w0,w2,w4,w39,w111],[w112,w0,w4,w39,w111],[w73,w0,w2,w4,w222,w74],[w73,w0,w4,w113,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_26 : LevelN true s13_T 5 s13_d_5_26 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 81 [1008154306229001051,861119716851535711,14029195433356455723,17487477540632134329,12991372798472203122,9364038329276226234,15347739264321006506,764666717664322282,11344825563362667264,43803]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_27 : List (List Nat) := [[w108,w0,w4,w140,w87,w134],[w84,w0,w140,w39,w87,w74],[w0,w140,w39,w87,w74],[w223,w0,w4,w39,w134],[w223,w84,w4,w39,w134],[w84,w224,w4,w87,w134],[w84,w0,w87,w62,w134,w74],[w84,w0,w87,w62,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_27 : LevelN true s13_T 5 s13_d_5_27 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 116 [18228195815933790896,17838538784911902451,13022219906780946517,14536689560638947572,16299426631083373387,3683270614715314994,2459866045198736157,14294946114411323872,3905584258764298697,4247139643846688811,3654212790017766942,14479]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_28 : List (List Nat) := [[w225,w84,w0,w4,w87,w134],[w226,w84,w4,w87,w134],[w84,w0,w4,w87,w134,w227],[w84,w4,w228,w39,w134],[w84,w0,w205,w4,w134,w203],[w84,w0,w145,w4,w39,w134],[w90,w84,w0,w39,w74],[w69,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_28 : LevelN true s13_T 5 s13_d_5_28 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 75 [131121673931653824,18204095788909226672,4908415811463631088,18283965934127565236,9161080177364693681,7606337820939412000,13515068743430646630,210731641]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_29 : List (List Nat) := [[w144,w84,w4,w39,w87,w134],[w84,w0,w4,w87,w74,w203],[w146,w84,w0,w4,w87,w74],[w97,w0,w4,w39,w87,w74],[w69,w0,w4,w39,w87,w74],[w84,w70,w4,w39,w87,w74],[w144,w84,w4,w39,w87,w74],[w84,w0,w4,w87,w74,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_29 : LevelN true s13_T 5 s13_d_5_29 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 62 [2670506196585169563,17331530729141320690,14463392815885381681,16079587122880706289,6558042553102957296,6927296715057734323,13046800356522092127,14034865445874]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_30 : List (List Nat) := [[w89,w84,w0,w4,w87,w74],[w84,w0,w4,w39,w67,w74],[w147,w84,w0,w4,w87,w134],[w84,w148,w4,w87,w134],[w84,w0,w4,w149,w87,w134],[w0,w229,w39,w87,w74],[w0,w92,w4,w87,w134],[w94,w224,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_30 : LevelN true s13_T 5 s13_d_5_30 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 102 [2234207103516371952,6570955248198008579,919447867686639856,4320376605739130141,15474883565398606967,13627062345399105017,16169650142127349612,3458823632782393442,11307132310781388288,13180888150957449195,7012987199497]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_31 : List (List Nat) := [[w94,w0,w87,w62,w134,w74],[w94,w0,w87,w62,w74],[w225,w94,w0,w4,w87,w134],[w94,w226,w4,w87,w134],[w94,w0,w4,w87,w134,w227],[w0,w93,w4,w39,w87,w134],[w94,w70,w4,w39,w87,w134],[w94,w0,w4,w87,w74,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_31 : LevelN true s13_T 5 s13_d_5_31 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 58 [7161628034200933872,17295775430379700230,2879689080641369765,7689334049671086291,2236518492509305862,467177585674]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_32 : List (List Nat) := [[w146,w94,w0,w4,w87,w74],[w0,w93,w4,w39,w87,w74],[w94,w70,w4,w39,w87,w74],[w94,w0,w4,w87,w74,w152],[w89,w94,w0,w4,w87,w74],[w94,w0,w4,w39,w67,w74],[w147,w94,w0,w4,w87,w134],[w94,w148,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_32 : LevelN true s13_T 5 s13_d_5_32 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 57 [9525658792784509997,6558436939322370891,1146430683484648115,454700095848315125,4409232057376701791,17671961282154328155,4674538909306249485,289893555529]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_33 : List (List Nat) := [[w94,w0,w4,w149,w87,w134],[w224,w0,w4,w39,w87,w74],[w192,w224,w0,w4,w39,w87],[w230,w0,w39,w87,w74],[w224,w0,w87,w62,w74],[w231,w224,w0,w4,w87,w134],[w224,w0,w4,w87,w74],[w192,w224,w0,w4,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_33 : LevelN true s13_T 5 s13_d_5_33 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 89 [4359541552156057072,9836988154084262584,883464964223551620,9417029778990609076,432348530756051640,12961392010205391616,1861383763905742,7620106919234625771,235]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_34 : List (List Nat) := [[w230,w0,w87,w62,w74],[w0,w87,w62,w219],[w0,w67,w87,w62,w134],[w0,w67,w62,w134],[w70,w0,w87,w62,w74],[w144,w0,w87,w62,w74],[w0,w67,w87,w62,w74],[w0,w67,w62,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_34 : LevelN true s13_T 5 s13_d_5_34 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 148 [460126788743890432,9477928778000631342,3489220350758216451,3472328332063828992,14096031498453070595,6774314339665948166,17333214635959205743,16168732684279809625,7376621440686044001,10333403170980365824,17337718235187376952,14408220222174039,18077635798686627999,1040397243]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_35 : List (List Nat) := [[w110,w0,w62,w74],[w128,w0,w4,w87,w134],[w128,w4,w87,w134],[w0,w232,w39,w87,w74],[w233,w226,w0,w4,w87,w134],[w226,w0,w4,w87,w74],[w192,w226,w0,w4,w87],[w234,w0,w4,w87,w134,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_35 : LevelN true s13_T 5 s13_d_5_35 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 78 [12813832676749215715,15824412266667555257,4925578189733892064,3118094181024344896,132394837406237363,8504673387495994942,14315536298747065568,15]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_36 : List (List Nat) := [[w184,w0,w205,w4,w87,w134],[w148,w0,w205,w4,w87,w134],[w0,w205,w149,w87,w134],[w101,w0,w39,w87,w74],[w101,w39,w87,w74],[w70,w0,w39,w87,w207,w74],[w144,w0,w39,w87,w207,w74],[w0,w39,w67,w207,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_36 : LevelN true s13_T 5 s13_d_5_36 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 108 [14696302202164232415,3601708464428368095,3110652689482118368,12989330389709654084,2500624139537236658,6857648192896220928,2500081762445827619,3106968755414097963,16570571727243780879,18356464339151687467,2164999064710687536,2461796824172866347,32]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_37 : List (List Nat) := [[w0,w103,w39,w87,w74],[w0,w39,w87,w71,w74],[w90,w70,w0,w39,w87,w74],[w89,w90,w0,w87,w74],[w90,w0,w39,w67,w74],[w184,w0,w4,w87,w74],[w147,w0,w87,w74],[w0,w4,w67,w87,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_37 : LevelN true s13_T 5 s13_d_5_37 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 147 [9795859440601416840,13041283100065313252,3143779274298698530,3143787632010731647,3099233193035883186,9808312562749845583,13416750080434606015,12729699289668755698,932248078557140978,9151362516120174635,356350426279490089,63818399963331087,14971056023664601899,4340603754540566195,9082739187513031648,16150511561887495874,8602320929]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_38 : List (List Nat) := [[w148,w0,w4,w87,w74],[w0,w149,w87,w74],[w0,w4,w39,w67,w98,w134],[w99,w0,w4,w39,w67,w134],[w70,w0,w165,w39,w87,w74],[w70,w0,w4,w116,w87,w74],[w0,w4,w116,w87,w74],[w156,w0,w4,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_38 : LevelN true s13_T 5 s13_d_5_38 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 75 [794721406288832,6867434852736529908,17780228784477952984,17555003794854562601,17319441584998630413,17296689118171848508,12686124480071167970,13308622551009733378,5186090444050771976]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_39 : List (List Nat) := [[w0,w4,w235,w87,w74],[w157,w0,w4,w39,w87,w74],[w128,w0,w4,w87,w74],[w128,w4,w87,w74],[w0,w4,w67,w87,w152],[w91,w0,w4,w87,w74],[w0,w4,w151,w87,w74],[w99,w0,w4,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_39 : LevelN true s13_T 5 s13_d_5_39 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 115 [3098588880214637636,3106076967339057840,14938226686279857794,6625145861826283196,17789266004942990123,16155570691502296851,16164530347026809525,7929663429153784498,17320630888713416799,15123213782094798715,53225108442934267,13308137380639539888,756457336218320904]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_40 : List (List Nat) := [[w0,w39,w67,w87,w143,w74],[w0,w4,w67,w131,w87,w74],[w97,w0,w4,w39,w67,w74],[w0,w4,w39,w67,w98,w74],[w99,w0,w4,w39,w67,w74],[w158,w0,w4,w39,w67,w74],[w0,w39,w67,w143,w74],[w0,w4,w67,w131,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_40 : LevelN true s13_T 5 s13_d_5_40 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 81 [12103608713773536,18203506768650371760,2349186443834965897,13786908450185146475,4897017888883320826,418554111528975007,16297119688144464670,17779542189193387780,16153051965152011293,758526308647601]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_41 : List (List Nat) := [[w154,w0,w4,w87,w134],[w164,w148,w0,w4,w87,w134],[w155,w0,w4,w87,w134],[w193,w224,w0,w4,w39,w74],[w230,w70,w2,w39,w74],[w112,w230,w0,w39,w74],[w88,w70,w0,w2,w39,w74],[w88,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_41 : LevelN true s13_T 5 s13_d_5_41 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 83 [1134908072698958304,8073686677900095952,11465320282190172119,12012982581698768385,12878784347417658442,17366190917231313314,14646232741606211723,2066081405424]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_42 : List (List Nat) := [[w70,w0,w2,w87,w62,w74],[w236,w70,w0,w2,w39,w74],[w144,w0,w2,w87,w62,w74],[w236,w144,w0,w2,w39,w74],[w0,w113,w62,w74],[w237,w0,w39,w74],[w70,w232,w2,w39,w74],[w0,w172,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_42 : LevelN true s13_T 5 s13_d_5_42 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 78 [13983030458743272412,136194461695948333,12961955670978126686,5280832940646555170,13092502072871404010,16079737747703969462,13165910346453625921,5]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_43 : List (List Nat) := [[w112,w0,w232,w39,w74],[w70,w0,w172,w2,w39,w74],[w70,w0,w2,w208,w39,w74],[w164,w148,w0,w2,w39,w74],[w173,w58,w70,w0,w39,w74],[w0,w2,w165,w39,w116,w74],[w187,w0,w2,w165,w39,w74],[w175,w70,w0,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_43 : LevelN true s13_T 5 s13_d_5_43 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 74 [7724635653386478130,13092274207880231594,220512754750690390,7850422225328610175,15181422191015059360,18419505868964834338,12686545596329323324,1882368217452310]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_44 : List (List Nat) := [[w238,w70,w0,w2,w39,w74],[w70,w0,w1,w39,w87,w74],[w161,w70,w0,w2,w39,w74],[w70,w174,w2,w39,w74],[w70,w0,w2,w39,w163,w74],[w58,w70,w0,w39,w87,w74],[w97,w0,w2,w4,w39,w74],[w156,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_44 : LevelN true s13_T 5 s13_d_5_44 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 58 [18044557794433890649,17514387264077238064,16808602380403322341,3297672228065047617,9004997057389600250,12655381640215765455,1445363746945824]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_45 : List (List Nat) := [[w84,w70,w2,w4,w39,w74],[w70,w0,w4,w131,w74],[w144,w0,w1,w39,w87,w74],[w161,w144,w0,w2,w39,w74],[w157,w0,w2,w4,w39,w74],[w144,w84,w2,w4,w39,w74],[w144,w0,w4,w39,w121],[w144,w0,w4,w131,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_45 : LevelN true s13_T 5 s13_d_5_45 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 95 [7712050286268396034,16171112474118110335,2060344752993970,1127223721075798123,1094649880736903411,3272815323776216051,10055178057463573867,15471753366254587499,7712044942451913146,7752135261805785824,16171137243920380640,2231793]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_46 : List (List Nat) := [[w239,w0,w2,w4,w39,w74],[w240,w0,w2,w4,w188,w74],[w115,w0,w2,w241,w39,w74],[w115,w0,w2,w139,w39,w74],[w115,w0,w2,w1,w39,w74],[w115,w58,w0,w2,w39,w74],[w46,w0,w2,w188,w39,w74],[w0,w174,w2,w188,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_46 : LevelN true s13_T 5 s13_d_5_46 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 28 [2520698436058108555,4585910342175714592,559198771385297707]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_47 : List (List Nat) := [[w0,w2,w188,w163,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_47 : LevelN true s13_T 5 s13_d_5_47 := levelStep_fast (nl := 183) (nx := s13_x_4) (decHints s13_P 14 [12020866834810677869,3058191]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := (((((s13_d_5_0 ++ (s13_d_5_1 ++ s13_d_5_2)) ++ (s13_d_5_3 ++ (s13_d_5_4 ++ s13_d_5_5))) ++ ((s13_d_5_6 ++ (s13_d_5_7 ++ s13_d_5_8)) ++ (s13_d_5_9 ++ (s13_d_5_10 ++ s13_d_5_11)))) ++ (((s13_d_5_12 ++ (s13_d_5_13 ++ s13_d_5_14)) ++ (s13_d_5_15 ++ (s13_d_5_16 ++ s13_d_5_17))) ++ ((s13_d_5_18 ++ (s13_d_5_19 ++ s13_d_5_20)) ++ (s13_d_5_21 ++ (s13_d_5_22 ++ s13_d_5_23))))) ++ ((((s13_d_5_24 ++ (s13_d_5_25 ++ s13_d_5_26)) ++ (s13_d_5_27 ++ (s13_d_5_28 ++ s13_d_5_29))) ++ ((s13_d_5_30 ++ (s13_d_5_31 ++ s13_d_5_32)) ++ (s13_d_5_33 ++ (s13_d_5_34 ++ s13_d_5_35)))) ++ (((s13_d_5_36 ++ (s13_d_5_37 ++ s13_d_5_38)) ++ (s13_d_5_39 ++ (s13_d_5_40 ++ s13_d_5_41))) ++ ((s13_d_5_42 ++ (s13_d_5_43 ++ s13_d_5_44)) ++ (s13_d_5_45 ++ (s13_d_5_46 ++ s13_d_5_47))))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 (LevelN_append s13_l_5_1 s13_l_5_2)) (LevelN_append s13_l_5_3 (LevelN_append s13_l_5_4 s13_l_5_5))) (LevelN_append (LevelN_append s13_l_5_6 (LevelN_append s13_l_5_7 s13_l_5_8)) (LevelN_append s13_l_5_9 (LevelN_append s13_l_5_10 s13_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_12 (LevelN_append s13_l_5_13 s13_l_5_14)) (LevelN_append s13_l_5_15 (LevelN_append s13_l_5_16 s13_l_5_17))) (LevelN_append (LevelN_append s13_l_5_18 (LevelN_append s13_l_5_19 s13_l_5_20)) (LevelN_append s13_l_5_21 (LevelN_append s13_l_5_22 s13_l_5_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_24 (LevelN_append s13_l_5_25 s13_l_5_26)) (LevelN_append s13_l_5_27 (LevelN_append s13_l_5_28 s13_l_5_29))) (LevelN_append (LevelN_append s13_l_5_30 (LevelN_append s13_l_5_31 s13_l_5_32)) (LevelN_append s13_l_5_33 (LevelN_append s13_l_5_34 s13_l_5_35)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_36 (LevelN_append s13_l_5_37 s13_l_5_38)) (LevelN_append s13_l_5_39 (LevelN_append s13_l_5_40 s13_l_5_41))) (LevelN_append (LevelN_append s13_l_5_42 (LevelN_append s13_l_5_43 s13_l_5_44)) (LevelN_append s13_l_5_45 (LevelN_append s13_l_5_46 s13_l_5_47))))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 377 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w108,w0,w2,w4,w242,w134],[w0,w4,w242,w87,w134],[w0,w2,w24,w39,w182],[w73,w0,w2,w4,w39,w182],[w70,w0,w2,w4,w39,w182],[w0,w4,w39,w87,w182],[w183,w0,w2,w39,w134],[w17,w0,w24,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 250 [13174829191825427626,9273121359210137456,14115231877775199262,14389995300243016808,4843936107337615800,3472578778257200469,3472616946148521649,818265354550710289,6127992855151194987,821444695182809958,8635206647176698795,6165445574049098496,6597774993224571739,3425006539484694027,3958929836903991436,6739790355329194782,16509692322076374227,4711997445127748785,2250870608593433547,4689439852626771120,16772232431336900616,901983809]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w17,w0,w2,w132,w39,w134],[w17,w108,w0,w4,w87,w134],[w17,w0,w2,w137,w39,w134],[w73,w17,w0,w4,w87,w134],[w17,w0,w4,w39,w87,w134,w203],[w17,w0,w4,w87,w134,w203],[w146,w17,w0,w4,w87,w134],[w17,w184,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 241 [1535921056092588800,9129250048305580481,13180759639615020523,13096102445778387182,17302092905578413745,1075023346775535826,840485293724391068,14605478502834641569,13505088116084200184,373519350073065627,12351603857925630646,5072262945720703844,597579740466276011,2495539826215407560,16162094482337346831,1103650189807231474,346862100110311893,14989958006293071616,2530746042619461633,21193417841490898,11641806209291238720,3521533550411055130,1252555705497182715]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w185,w0,w2,w4,w39,w134],[w18,w0,w24,w39,w87,w134],[w0,w186,w4,w24,w39,w134],[w107,w0,w2,w4,w39,w134],[w59,w108,w0,w4,w39,w134],[w108,w0,w4,w24,w87,w134],[w108,w0,w2,w24,w39,w74],[w77,w108,w0,w2,w4,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 279 [4276015542931490673,4261827946840013653,1232817268728839483,16160191025471678604,14718294934931944897,4404312917185540658,6279216875608241987,12837281110475280245,16696191530369111,13607661242302110011,12645027612860659306,17067495230735853505,10206767408353243,15679334401272228162,57241133499875404,5480676538245140148,14186618945211952196,15128466894614676547,14145278190599784115,11050498443462422529,16626180539082275241,14107824839680693680,15847282993667524017,14608793981220163564,19703672711469754,169264544452788]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w73,w0,w2,w4,w109,w39,w134],[w0,w2,w4,w109,w39,w134],[w73,w0,w4,w24,w39,w87,w134],[w73,w0,w4,w24,w87,w134],[w73,w0,w2,w24,w39,w74],[w75,w0,w4,w24,w39,w134],[w59,w0,w24,w39,w74],[w59,w0,w4,w114,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 268 [8464960188206741317,3391485133095154757,859039043661074682,4284589381447647993,11188949168948198144,17645930193411109623,5494143357485874338,2810104623832974918,3710000459295726404,64163376226443132,11068246532393898863,17358769892596562586,8018365351553767683,4842217553795280949,1941108141289844788,9009457227890991,10516867662983185219,1482972024852714347,1225594502783254529,1297319271482822561,2427202438612918528,12654095644156992636,236800965545235185,2306154510592378371,67125760]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w59,w0,w4,w114,w134],[w77,w59,w0,w4,w134],[w0,w4,w39,w190,w134],[w75,w0,w4,w39,w134],[w59,w0,w4,w39,w74],[w59,w0,w39,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 250 [1138175267085960348,4613445257618717122,1224985722558368073,13671437532020146735,5044147326029057212,19703715251008512,644313831061061732,11212796721266626576,9292547109152344924,2886589329293155122,8859542495408355343,11178639035006643442,15789112194023434255,2585943754692840975,3684562665035067954,2536145772814152482,7665323589754893075,1306627951977259009,10705582042671620352,2460091374316364324,55117316497697]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w59,w0,w39,w74],[w191,w59,w0,w39,w134],[w192,w59,w0,w4,w39],[w84,w0,w4,w24,w39,w87,w134],[w0,w4,w24,w39,w87,w74],[w0,w24,w39,w87,w134,w74],[w0,w24,w39,w87,w74],[w191,w0,w24,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 251 [11623551699053717442,11139705549378122994,3594612595561140623,5631662540539966046,18150205994123282761,4819776604604605164,7843982081960178556,612630314239920258,18094337967714732160,2531743376912362240,9439548513898744627,15344524656199615560,339089387264548896,4890988118648310603,13903107826360792064,5711464068615709172,535678263805110014,10304586880426553131,5896208197551603,2162221397784395851,5198828539448307547,12682211903662491656,3874420256631981813,0]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w192,w0,w4,w24,w39,w87],[w0,w4,w114,w24,w87,w134],[w77,w0,w4,w24,w39,w87,w134],[w77,w0,w4,w24,w87,w134],[w77,w0,w4,w87,w134],[w0,w4,w117,w24,w39,w87,w134],[w0,w4,w117,w24,w39,w134],[w0,w4,w117,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 239 [9799837944385404928,12684230605068863616,14060856193896126201,8571723291855684661,7782234131075747072,6661633170938528271,5028755444853480179,296683171482488836,17608793133794853888,5461092701990223944,554727488144964820,28180502273579931,27131550078029236,17331804184626803952,7817125496830821526,4908413647182836831,14749291197705352160,328664847578262533,3949515502249980750,7816972885820979267,3946472707713366907,12939428367]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w0,w4,w117,w39,w134],[w243,w0,w4,w39,w87,w134],[w0,w2,w4,w114,w74],[w77,w0,w2,w4,w39,w74],[w77,w0,w2,w4,w74],[w77,w0,w2,w39,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 309 [10589866203729297459,217087594082595572,3886662068232794115,8872362603544973164,517970315176050752,21146851427225211,792692641275065163,13117752818681997766,16933832228872462000,1269165636213041931,8070660199912938496,13308907404601131025,76584672291859240,6969620637543366746,3815317111393299562,52461113011284780,13144336066985764369,7119258262821335744,13126884610550071562,7349902496287995498,120189890855964716,4291932792925410577,1266800746019666193,3182686854783877833,76588995283327276,73282983057]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w77,w0,w2,w134,w74],[w70,w0,w2,w24,w39,w74],[w70,w2,w24,w39,w74],[w144,w2,w24,w39,w74],[w112,w0,w24,w39,w74],[w0,w2,w114,w24,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 293 [667321846813463625,667821995250499841,4684035275106107649,3709840266078716185,14335456101210840956,12797378111163452991,7715107340803526549,17766469730216909041,7780811335605174742,5719305400676716017,13793136975736804789,1153226857712936688,10706199811419344926,77002735971729492,1229037992907550992,1157426204031181056,8426555113885872384,2734800925220737584,285615407644965979,16114179641475862891,6417630705954589424,17420904197285026137,5698937075733855275,1233541506552739515,17420222494568128796,4296085605]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w0,w2,w114,w24,w74],[w0,w2,w39,w244,w74],[w77,w0,w2,w24,w39,w74],[w77,w0,w2,w24,w74],[w77,w0,w2,w39,w74],[w77,w0,w2,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 305 [4611986821986470217,1157722434233087665,17370665311345404688,1152939165540807013,11817464750802553161,17375171041129374394,122144338992959751,7752200443526361104,2052676003640343676,13912908501778173953,11166308907202211090,6853371497238679375,14502876130535543046,1253673245139330738,1441170680981000448,10311572992987960001,11601555218907529488,17450220000845125977,13866478913440525332,10347489197026876050,13924896582738415894,1255708982865212098,2277038698866997930,1270797258563777231,3211380374463760479,12029660304575]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w0,w2,w24,w188,w39,w74],[w189,w0,w2,w24,w39,w74],[w191,w77,w0,w2,w39,w134],[w191,w77,w0,w2,w134],[w192,w0,w2,w4,w114],[w77,w192,w0,w2,w4,w39],[w77,w192,w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 286 [1472426722614952204,14249138772000053790,15060337441333821895,2058040649231309848,4964077021246373889,14005972411149474651,13914997033226248615,13094807583044098832,76578906406792725,16505114481611837697,12334314058336108578,288312499731197787,1227988096998703361,18066949404820282143,19328629511302267,914402265417384004,12686275783743891217,1420859203977420414,11179576781077574577,74891036845235490,14670187416631153809,5260503457813179547,7832181602261978004,1228551046918571520,28147930041727775,6]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w0,w4,w24,w198,w39,w134],[w77,w0,w2,w4,w114,w134],[w0,w4,w114,w24,w198,w134],[w199,w0,w4,w39,w134],[w75,w77,w0,w4,w24,w39,w134],[w75,w77,w0,w4,w24,w134],[w75,w77,w0,w4,w134],[w245,w0,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 242 [13763900975296491571,8575735714140062514,415319764152011264,11250269728045708400,31533766169708895,12379068578926247940,434222623007419597,4611760786310061841,14609902593371332676,17996386376232209589,2176613952268722194,9161203580082997577,4547217023584460320,1081390975181428210,5331076348396687,11186389034991878148,315259512734559276,16171880746361527104,288305144622089313,17328708380796111600,10705587713949032983,1374604851617316]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w246,w0,w2,w4,w134],[w247,w0,w4,w87,w134],[w0,w248,w4,w39,w134],[w18,w27,w0,w39,w87,w134],[w18,w0,w186,w4,w39,w134],[w18,w108,w0,w4,w87,w134],[w73,w18,w0,w4,w87,w134],[w249,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 228 [489514732194862153,4613459207675446368,72127981572997124,12682271919673638928,2310311878495927815,1990069568918381342,2271588974858220258,6648472487229130880,2857097745786941443,8575757249413326262,14275642173892336902,8270336507657326,12992515554838273120,15428611552160888430,15296018764403179521,2117894972815874913,13236215055923754598,2097889398645010551,58782691]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_13 : List (List Nat) := [[w0,w4,w250,w39,w87,w134],[w18,w0,w4,w39,w87,w74],[w18,w192,w0,w4,w39,w87],[w0,w4,w125,w87,w134],[w0,w2,w39,w125,w134,w74],[w0,w2,w39,w125,w74],[w73,w0,w2,w4,w39,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_13 : LevelN true s13_T 6 s13_d_6_13 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 267 [5636316739947472947,12683459295108299623,560707514153317828,12683459410098390528,9477825965664534660,9561147175753440264,225803404569937928,14089659217619191808,3800082915123128373,16768584076440495166,4673339709093087154,11957816904535785955,12201842193342800683,14101818999022685338,11140121634637764000,3113017638905682337,15718585495303465823,17504020580693326390,417484339944745527,13454860520452801616,308352979408991217]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_14 : List (List Nat) := [[w0,w4,w39,w87,w202],[w27,w108,w0,w4,w87,w134],[w27,w108,w0,w2,w39,w74],[w73,w107,w0,w2,w4,w39,w134],[w73,w27,w0,w4,w39,w87,w134],[w73,w27,w0,w4,w87,w134],[w73,w27,w0,w2,w39,w74],[w27,w0,w39,w87,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_14 : LevelN true s13_T 6 s13_d_6_14 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 250 [16376002056348348904,12924636638864474177,17370360802747221041,14541769982673742754,1097819393130974899,13036771934209835073,16999755937638271438,11437713252885393609,7724571415936765081,14504241774493189134,11271177193881406528,10346927541252394091,17636579143003797758,12758559158244294416,5310980103802105870,4919272490203890859,18012415292483193526,15417025159927237857,17985488267118681873,5716188025680875805,4175574738388301494,9563537332132558856,4486487106634075016,5183656682802922347,9358937042948]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_15 : List (List Nat) := [[w27,w0,w39,w87,w74],[w27,w0,w4,w39,w87,w134,w203],[w27,w0,w4,w87,w134,w203],[w146,w27,w0,w4,w87,w134],[w112,w27,w0,w39,w134,w74],[w27,w0,w2,w39,w74,w203],[w146,w27,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_15 : LevelN true s13_T 6 s13_d_6_15 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 246 [2587518040007015560,17671918500409242344,7724812754011173988,3514952909851771075,597579388742941119,288231218335317960,5425502607689970212,4922698276844618464,4630228500108826608,288354039521898496,5457555982821408000,341429165193118176,221770447920842736,1231436745773622074,868087571738058603,10741456306547196721,11460725991127752641,4904755580151840964,4707688338492298517,1532467880840597908,9154882468009082961,504414404]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_16 : List (List Nat) := [[w0,w66,w2,w39,w74],[w27,w70,w0,w2,w39,w74],[w251,w27,w0,w2,w39,w74],[w112,w27,w0,w39,w74],[w27,w0,w2,w188,w39,w74],[w27,w0,w2,w39,w74,w152],[w89,w27,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_16 : LevelN true s13_T 6 s13_d_6_16 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 266 [14498049526872118287,11031870819512999824,11505218258129331051,15472326761522728106,1228563451040590644,10556321738822193420,13766496029548560633,17586918336888624636,10472550383542299481,869407395184587537,1459475863889969220,13785010704640731916,3331031482925526589,1621132150133803967,5718059770230916785,18033803539569438916,2158363368253082309,7723888225972962323,1216184181919542028,16074860956376629441,1505875148050208096,1228370447516227860,13911914129342771563,17600608244712021520,1207364282739790215,913406437976088577,294798246332319]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_17 : List (List Nat) := [[w189,w27,w0,w2,w39,w74],[w27,w184,w2,w4,w39,w134],[w126,w0,w2,w4,w39,w134],[w0,w186,w4,w39,w74],[w192,w0,w186,w4,w39],[w0,w4,w132,w87,w134],[w0,w2,w132,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_17 : LevelN true s13_T 6 s13_d_6_17 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 255 [4960140674300167514,1635704705544555532,14603657341960241345,1360302175335259376,40550098917130508,1589196169711318559,8872789954139133471,10376640142457395061,15064410947021781819,3689050150742389019,6584744957699112223,3642067061655675446,14011317715763081755,2843785066699168929,8491380838417687326,941021481301895005,537931694237269790,148387931052966095,75333167770226622,4798247455183109,12812735563123786001,5061176509306879,12682201423221686753,17826067]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_18 : List (List Nat) := [[w0,w4,w87,w134,w252],[w253,w0,w2,w4,w134],[w108,w0,w4,w87,w254,w134],[w255,w108,w0,w4,w87,w134],[w94,w108,w0,w4,w87,w134],[w108,w0,w205,w4,w87,w134],[w108,w0,w4,w87,w207,w134],[w90,w108,w0,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_18 : LevelN true s13_T 6 s13_d_6_18 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 278 [2178702925441659360,4340377142333400000,16411150286225204160,12451176752216260609,14648402406001789836,7831960061861055668,7249551168329010068,4912570210281506246,7416107737338871492,8920711928942972612,4342855342169509100,2133752657339018476,7981575833915547628,7977079716230121926,17612518506514632372,2181506855755744781,8219046696050247404,14253523440293964656,13902249686360567817,14109424353066005449,13382956268268736179,14510844206610509833,5368268890160963070,17071999309626393836,13749154723307252892,1008441067391143614,13902250221493276582,14109424353218048974,16962246061693364659,14897543422514293774,3790]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_19 : List (List Nat) := [[w256,w108,w0,w4,w87,w134],[w108,w0,w4,w87,w74],[w192,w108,w0,w4,w87],[w63,w108,w0,w2,w74],[w38,w0,w4,w39,w87,w134],[w0,w4,w39,w32,w87,w74],[w192,w0,w4,w39,w32,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_19 : LevelN true s13_T 6 s13_d_6_19 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 276 [11260157337019205488,4349241650626424044,704472218208086892,13815295222004764336,128773769974953951,410332657987025899,4605893857454174236,13140203753684364484,14538974109409857201,1989565861418712179,16414710124930088055,5674204470238234481,17000221416950464182,7632359933782723484,13384907769658711275,15694967468389440368,11268206042811584438,13958573575375007926,9799842098528765369,337775152354295814,61744175070053988,3110692303008872004,5143867807585536102,12837721504258446973,5437080786448679352,9756093630148723892,6711029317113245824]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_20 : List (List Nat) := [[w0,w2,w4,w39,w209,w134],[w112,w0,w4,w39,w32,w74],[w0,w2,w4,w39,w209,w74],[w73,w0,w4,w137,w87,w134],[w73,w0,w2,w4,w137,w39,w74],[w73,w0,w2,w137,w39,w134,w74],[w73,w0,w2,w137,w39,w74],[w191,w73,w0,w2,w137,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_20 : LevelN true s13_T 6 s13_d_6_20 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 231 [12805535870666258756,6032918436298565553,809410602904630196,11718976646911059285,4227291988655924922,13437926979189485984,6992695332087373825,2932559255916144224,4270571279216155419,15450348432003413397,13143193231928442076,15121802223305861997,11465773069910887345,17712615515456784380,11230656273758004253,15351375032093039579,7998575073289871271,14602012262303506603,4746513265185205921,17488298059601979803,2209309903454696477,6980397593578823500,645631]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_21 : List (List Nat) := [[w73,w192,w0,w2,w4,w137,w39],[w211,w0,w4,w39,w134],[w0,w4,w137,w39,w87,w134],[w0,w4,w137,w87,w134],[w0,w2,w137,w39,w74],[w0,w2,w139,w4,w39,w134,w213],[w73,w0,w139,w4,w87,w134],[w73,w0,w2,w4,w39,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_21 : LevelN true s13_T 6 s13_d_6_21 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 250 [8121625531365609483,7038877955096542761,3359442476484125290,494108261116578910,490611550140996430,7784613636596566016,1101974855980427983,52686420446154168,15820589874374893319,15915911246578840288,13448246636158433958,16857291172716019728,5899627136141479850,1229515752358858658,77599133631820282,14178743076696813840,494247042194988880,7241138043337743206,13135509841502713444,17755921761509383665,4182619645924046109,7395385621831746979,12334063183785015978,11113091212966]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_22 : List (List Nat) := [[w73,w0,w2,w139,w39,w134,w74],[w73,w0,w2,w139,w39,w74],[w73,w0,w4,w87,w134,w213],[w73,w214,w0,w2,w4,w39,w134],[w0,w4,w87,w134,w213],[w257,w0,w4,w87,w134],[w73,w253,w0,w2,w4,w134],[w73,w0,w258,w4,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_22 : LevelN true s13_T 6 s13_d_6_22 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 204 [12056663602778213536,6992869985139467460,11991565823559470246,15758860707898829738,16115319761358202534,15037238622943947601,4614418048403479882,13003101704262769476,5520222500746388673,13878770905733480671,8504554581142813524,15356696249244130807,504486918797412820,16157910521193694462,11187457009966385076,13315680312731172356,13219354192265284460,13455831510833064634,13027587248882412730,13000408565981529674,10196446628314]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_23 : List (List Nat) := [[w73,w0,w4,w87,w134,w216],[w259,w73,w0,w4,w87,w134],[w73,w0,w4,w39,w87,w74],[w73,w192,w0,w4,w39,w87],[w73,w84,w0,w4,w87,w134],[w73,w84,w4,w87,w134],[w73,w94,w0,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_23 : LevelN true s13_T 6 s13_d_6_23 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 274 [14109707284393245787,17745418816246324723,14124625732236014877,11187420978601019251,7673216835630148,13316065759401876800,2489195954075782914,18110084741997800331,6981342544351656747,15552274401452567339,14173586358566830007,2726727266505897156,8367253029477729746,14685050322200148407,2160815053823788988,2160827054101896692,2091392022523616725,2144833499014317126,15181471932860708011,7052468366482939385,2133505683834150386,13671162355491125687,18066710789061720505,1005058548119193117,18066702094573739398,16117164651172292125,7052528901500565345,14037524023619467737,5057066108005934662,12640553452051897670,301155857474]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_24 : List (List Nat) := [[w73,w94,w4,w87,w134],[w73,w0,w205,w4,w87,w134],[w73,w256,w0,w4,w87,w134],[w73,w0,w4,w87,w134,w74],[w73,w0,w4,w87,w74],[w191,w73,w0,w4,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_24 : LevelN true s13_T 6 s13_d_6_24 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 274 [13158351986248113115,7233987980591602505,12351603694309125996,2158469289038192116,15833789240255821014,6629417152806264310,2160239384215971499,17734596672894461542,12386853797880972390,11271384911160258748,11217134188252343040,13162802634714015387,900504814917229417,122943785520979712,698059839355486896,2159302157894360560,11331536175727266998,13025743058019698333,8205306832193110458,13814349517097646514,18010022581995793615,9036674792033312811,8205280001485671293,2746622168653887075,16124608460349792735,12877528199664985201,8205372832264996042,16097684888726125238,7225704112651958385,14247089895954298436,12988388658456353267,18895776618]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_25 : List (List Nat) := [[w73,w192,w0,w4,w87],[w260,w73,w0,w4,w87,w134],[w73,w0,w2,w261,w4,w134],[w73,w0,w4,w262,w134],[w73,w63,w0,w2,w134,w74],[w73,w63,w0,w2,w74],[w73,w0,w2,w4,w39,w111,w134],[w0,w2,w4,w39,w111,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_25 : LevelN true s13_T 6 s13_d_6_25 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 261 [11170562494051771588,2181391262750194784,5063818689262734412,16090170242737856991,323058552486456673,1989862970724433947,15695048849062736966,5520081367110111241,13454299822047278964,720776564487271530,16617616019676703654,12350571577311191217,13389406021131922102,5665733115568110042,800420732807535172,7379831523471155382,13405996277468101290,13161372550920317626,13162176591422006954,12369900375568157546,13422873625345263034,1993436519656879541,13059121610621090587,1962349287118729651,3908949]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_26 : List (List Nat) := [[w187,w0,w2,w4,w39,w74],[w73,w0,w2,w4,w39,w111,w74],[w0,w2,w4,w39,w111,w74],[w73,w70,w0,w2,w4,w39,w74],[w73,w112,w0,w4,w39,w74],[w73,w0,w2,w4,w188,w74],[w73,w189,w0,w2,w4,w74],[w73,w220,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_26 : LevelN true s13_T 6 s13_d_6_26 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 223 [11593314755890689466,2210528424726538837,6564950810074884907,2160215533591151071,11472632458454411831,12042052536585532848,1957010348617476635,5899533729274993578,18392485322156227417,1563241733148418547,5763386917607305483,14567634114004775098,11533752332097489468,12334140741913796379,11458274383365267243,7204258272652671649,1208123524217707291,17298251891023879664,2161651656979291974,12281234936407260119,1199569797540127159,13453019987010718368,18133368323895589554,1973696410632713583,193404405]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_27 : List (List Nat) := [[w0,w258,w4,w39,w74],[w192,w0,w258,w4,w39],[w0,w2,w263,w39,w74],[w84,w0,w4,w39,w87,w134,w216],[w264,w0,w4,w39,w87,w134],[w265,w0,w4,w87,w134],[w0,w4,w39,w217,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_27 : LevelN true s13_T 6 s13_d_6_27 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 262 [11964669149670748707,3612768941595735563,3689066137163348146,9091110278878343994,2851314155974172275,13117629423305979678,1252200857286542944,18157224133661169152,7279524539675769707,4327960594817986565,5444208472744653515,2451928549892819019,7378027243506588934,276338065633468416,13122933466810008768,7214208582032230329,6945676819975484416,17416545954227662848,576533642809111837,8896780917400086024,12836580560159472637,548]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_28 : List (List Nat) := [[w264,w0,w2,w39,w74],[w0,w4,w266,w39,w87,w134],[w0,w2,w266,w39,w74],[w0,w4,w39,w267,w87,w134],[w259,w0,w205,w4,w39,w87,w134],[w84,w0,w4,w140,w39,w87,w134],[w0,w4,w140,w39,w87,w134],[w94,w84,w0,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_28 : LevelN true s13_T 6 s13_d_6_28 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 292 [6945116188371336032,13117643210894631178,7716355086182910816,1224998181644475163,4630972243911118849,15824242226797589472,14255530956772484807,10754684165641208514,13983712101445735572,1153223676271899346,1418634136035332113,9224007877313970432,8625654916333355136,12836580560144661360,12682255435504583204,3620841216976356100,14947974294984221151,9404134154501017014,3688501291742862835,8575751449793979136,9476153266706291456,12835262790401787059,15285851470897029671,7111021377083071678,279654]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_29 : List (List Nat) := [[w84,w0,w4,w39,w87,w134,w218],[w84,w0,w4,w39,w254,w134],[w84,w4,w39,w254,w134],[w84,w0,w4,w87,w62,w134],[w64,w84,w0,w4,w87,w134],[w84,w0,w205,w4,w39,w134],[w90,w84,w0,w4,w39,w134],[w84,w0,w4,w39,w87,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_29 : LevelN true s13_T 6 s13_d_6_29 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 248 [7792742341898599771,17477515551241862508,12988873271995996189,10097953492219219385,17994609221846315554,2585961336783447067,9455556848395697699,12739571523699042355,15788885695457660263,17540445491212550623,14761448508542109725,8558842011663194931,15476270279086251372,8133279665020739057,3474184285752663539,3908631620734904451,3705392810034995742,10961184533517424227,3613683363235652067,9358231771245956300,2530499809909876426,3614628766987444955,9358237256333878883,5404402614232161836,2837794695484997740,16078492913327267724,174634173567205249]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_30 : List (List Nat) := [[w84,w0,w4,w39,w87,w74],[w192,w84,w0,w4,w39,w87],[w84,w0,w4,w87,w134,w203],[w146,w84,w0,w4,w87,w134],[w255,w94,w0,w4,w39,w134],[w0,w4,w229,w39,w87,w134],[w94,w0,w4,w87,w62,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_30 : LevelN true s13_T 6 s13_d_6_30 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 288 [3677222029408204834,7389153324254022792,5706784064797220339,17488147914173461298,16084920487119128093,3617293757619844241,6421556701782613490,5414649984781291999,8597926063766647266,2248180727505297245,2981910286016838069,11669427319821513758,14755114149852356352,5833585692911600579,16080808214745924066,7795212612015959937,13966453898621055447,14596693716009866950,2233840331205128150,15327071283007763011,2346902238428802011,3684608755393224514,3614618380952202180,2533313836752183859,8303390724999807846,12683459848209195008,7365218518008083908,936868096274817024,7410987637335602739,17950783592237286195,43452838371]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_31 : List (List Nat) := [[w64,w94,w0,w4,w87,w134],[w94,w0,w4,w39,w87,w134,w74],[w94,w0,w4,w39,w87,w74],[w192,w94,w0,w4,w39,w87],[w94,w0,w4,w87,w134,w203],[w146,w94,w0,w4,w87,w134],[w224,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_31 : LevelN true s13_T 6 s13_d_6_31 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 270 [14296244309616191175,2158170036687200102,13836806842353937450,338835089630913343,7052412311809574064,2158043486325710331,2460872833239211866,10044865774626927464,11664041986939995662,14275833259046941751,2157984433437614886,17987903808673559545,2644258650710845981,16563913438097449758,2159955701309667136,18615750623372502,1201431817374239,17600667970528592836,14043008818253814301,5099275945023647094,14009692293624078815,2471108617441649190,173984461401406795,10284120139290408832,21110949361011830,15820140235365922333,18420249205112769805,14293886896925]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_32 : List (List Nat) := [[w230,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w62,w74],[w0,w39,w87,w62,w74],[w192,w0,w4,w39,w87,w62],[w224,w0,w4,w87,w62,w134],[w224,w0,w4,w87,w134],[w230,w0,w4,w87,w62,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_32 : LevelN true s13_T 6 s13_d_6_32 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 273 [17111225059370301440,12989507547370867848,4733810175088283065,3129922578333611460,4035311603572940278,10024459180028987448,18098641992152025272,12694287473455083051,12803735603319352066,16335084692821278946,194502624136397360,13186665843619004491,50066784723094276,15601444940938340416,13298488068018822533,12683876037087780973,58810689520610829,13969804305024475371,16144821077355182540,9358231446357979345,3674400859004003,5412746213903478998,9226116421462908672,4471246527176140912,7718592381928367835,1536]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_33 : List (List Nat) := [[w0,w205,w87,w62,w134],[w256,w0,w87,w62,w134],[w0,w4,w87,w62,w74],[w0,w87,w62,w134,w74],[w0,w87,w62,w74],[w191,w0,w87,w62,w134],[w192,w0,w4,w87,w62]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_33 : LevelN true s13_T 6 s13_d_6_33 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 214 [50373029391118824,12816972448411433094,2162259653843697287,136102168314282467,136102166432449251,16069375118824474654,9815745164241405105,16358068576214059136,16797849592004558337,3666126852901237472,2157280297470849152,8854129659455860875,17950771100906391680,12817080840844653023,2159479507681931274,2165051851982102475,136194342825506536,14413873969604298846,17302321691678416445,15598361545168411421,8770437]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_34 : List (List Nat) := [[w0,w4,w87,w134,w152],[w225,w0,w4,w87,w134],[w0,w232,w4,w39,w87,w134],[w268,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w269],[w63,w0,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_34 : LevelN true s13_T 6 s13_d_6_34 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 176 [16081806410722947552,15781173848489004977,17861411364145705696,16090801558948798642,1143925429247923841,537087832347647616,12907935334632634804,9807747024605720580,8072253139660850012,13143342418236224035,2200234588198833593,122128725322431260,14121940260673415264,16107157266106097153,3351391551915721153,12818197484140178203,13813070791274027873,31660850]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_35 : List (List Nat) := [[w226,w0,w4,w87,w134],[w0,w4,w87,w134,w227],[w64,w0,w4,w87,w74],[w64,w192,w0,w4,w87],[w0,w4,w228,w39,w87,w134],[w234,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_35 : LevelN true s13_T 6 s13_d_6_35 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 184 [7093414730397673335,16211910883859881899,7458487775191396289,6946240558035498667,14177858294040621056,5834556112540184591,18307065278319424783,537931733536930819,217259651568361262,9808279115218847806,6805070008498007683,584908813514359263,4919593384356093496,4933488780408004083,5418448418782035132,7455214970945161984,5404402231560358854,13969943676067210888,2245]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_36 : List (List Nat) := [[w0,w4,w39,w87,w219],[w0,w205,w4,w87,w134,w203],[w146,w0,w205,w4,w87,w134],[w206,w0,w4,w39,w87,w134],[w206,w4,w39,w87,w134],[w101,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_36 : LevelN true s13_T 6 s13_d_6_36 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 235 [8025941388366819816,16081097003565265443,6739789874229839793,3610535265822257587,9358275249676361522,2326988962981338922,18161362729832854048,2328082702061797922,3256648402709970978,144124816838887175,12826852537177223666,2306443665945526788,11177260786101991470,2176560390610626523,14824075197161638941,3612464295670144552,2940210339091811358,945231721578881886,8380558666368256738,12978869115852851239,3701436469366536189,9611665062616867]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_37 : List (List Nat) := [[w101,w4,w39,w87,w134],[w0,w39,w87,w207,w74],[w0,w103,w4,w39,w87,w134],[w270,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w271],[w90,w0,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_37 : LevelN true s13_T 6 s13_d_6_37 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 185 [16336805126530089443,16333462874655702581,2441724363461766578,2160252135500013438,3108094164070236348,17476362054492959474,16738509981067959325,4749078950714229825,2644706204451554423,6667838861689259186,9059472680914158114,11197752442637038050,12819533884872467163,13396060612599701941,2159628725046859912,16107168656612583660,17465718800940974017,11598472312602675229,3106672242683161382,8089574898]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_38 : List (List Nat) := [[w70,w0,w4,w39,w87,w134],[w144,w0,w4,w39,w87,w134],[w0,w4,w87,w74,w203],[w146,w0,w4,w87,w74],[w0,w4,w39,w67,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_38 : LevelN true s13_T 6 s13_d_6_38 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 213 [11208465792728619008,5434756699579456475,6564911269011818523,28325479175626011,2163715123792949254,8594235448896042168,21190373358879268,4631081532193355188,17626893283047530496,16081797512178104349,16144924185631523793,9109582421761525,5621821302186396418,15122839088373116423,10511199198134484487,12690619147225002528,1665753175952457956,17488440673111164012,5415661172994312989,539143857853640227,2476168296067487671,233664579882928928]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_39 : List (List Nat) := [[w0,w4,w39,w67,w134],[w110,w0,w4,w39,w134],[w70,w0,w4,w39,w87,w74],[w144,w0,w4,w39,w87,w74],[w0,w4,w87,w74,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_39 : LevelN true s13_T 6 s13_d_6_39 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 218 [12858303662800973827,2794995801835566789,1961794684485382656,17451923674474939136,555474234195532548,356347327766052816,3738580869240265474,16310871936821058334,2159476494360002097,2157726172711898029,12808715339263060925,17757079662071717375,1971199335004041444,11664104360751952351,124607511495311464,8528968034271711,5425505735377165083,18094450571463538280,10011574225831064102,7370455209206986304,2157342633206939744,122072207781545676,16080994556211273518,16275728548452239777,17315529079879593473,10016158440782573085,736]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_40 : List (List Nat) := [[w89,w0,w4,w87,w74],[w0,w4,w39,w67,w87,w74],[w0,w4,w39,w67,w74],[w110,w0,w4,w39,w74],[w0,w272,w4,w39,w87,w134],[w273,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_40 : LevelN true s13_T 6 s13_d_6_40 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 259 [9015625912898417376,2159369772505095936,16095313808628497769,17416452152686019025,7341394477742774045,17488526415807091167,5435314737182395165,17455320894870435880,9087693065453514013,2157271714062401675,3689014489921007662,17357354248243779056,11393536281315862301,1945585542384771551,3459243742478839811,5692599535663980016,13682462931480675568,12682166262062755848,3612768925067194805,3689115717874162483,13094059644918897499,2178562629213204481,306781521522831906,15824316994741109936,6637888792318648887,7256627795008716803,338652020285859447,6637883665802364080,3]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_41 : List (List Nat) := [[w0,w4,w274,w87,w134],[w184,w0,w4,w87,w134],[w147,w0,w4,w87,w134],[w260,w0,w4,w87,w203],[w148,w0,w4,w87,w134],[w0,w4,w149,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_41 : LevelN true s13_T 6 s13_d_6_41 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 181 [2177168930285924840,15542916804849827853,16211832766740504064,8206630406425137089,4743837695478799676,1062968387961079020,3316025655830723644,8583309825567285727,17658421692472438279,14042308429282855453,5414422630283484687,16149382560259104843,132705879297418419,15288687254120292126,4612200718788281081,15716987230974238493,2762506287455748,3315775520930976223,15842135026696253919,2157355552498916859,203471761163280524,222]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_42 : List (List Nat) := [[w275,w0,w4,w39,w87,w134],[w276,w0,w4,w39,w87,w134],[w224,w0,w2,w39,w62,w74],[w224,w0,w2,w4,w39,w74],[w192,w224,w0,w2,w4,w39],[w230,w0,w2,w39,w62,w74],[w230,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_42 : LevelN true s13_T 6 s13_d_6_42 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 294 [11240311180851623970,3797137784012744492,3683431820811678131,15687295564672859427,12836580874365924418,3688979002623804212,6547164978277918146,5042429070740389,1885648276611010827,2489083348181426458,7303929646030001547,1918726959786692609,17632120281469930001,841805803535736605,8461846773477857,969777327911019101,801070938598342667,13839208409969570271,1153221372070970173,17490310799112057322,1612598804747086621,5013793099819861038,5280111301849355413,4702586903502361753,7740463702815406761,2833494063315473]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_43 : List (List Nat) := [[w70,w0,w2,w39,w62,w74],[w144,w0,w2,w39,w62,w74],[w112,w0,w39,w62,w74],[w0,w2,w188,w62,w74],[w189,w0,w2,w62,w74],[w128,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_43 : LevelN true s13_T 6 s13_d_6_43 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 266 [1233047438922865664,819406579456405520,85319841301771697,13452778870853726384,3319347641772347825,1449220148022205440,4686939964460172297,17417937498952218900,1269766541320895261,3655290825476215142,17132012949976445619,89823438511873696,282643225850640,1283455189090215634,2161643853470241024,4802672074649007,12892149875648475409,1154358278326297506,1224997790643001877,4504703702470912,13234519099313366960,12754212675900387331,2157700108183255717,286068219]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_44 : List (List Nat) := [[w128,w2,w4,w39,w134],[w277,w2,w4,w39,w134],[w278,w0,w4,w39,w134],[w237,w0,w4,w39,w134],[w0,w232,w2,w39,w74],[w279,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_44 : LevelN true s13_T 6 s13_d_6_44 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 227 [6605191927787530765,16076458318893223937,1157706651588731073,13027577815640313856,28147812433002572,7205840887024954550,9089390227114426464,16310817783777911323,3810850050546998833,2458457294557714718,3716970930416770851,5544458445863340436,5472400390261152073,17428812575081567385,3943495338683877709,11659522426306521963,16406991340169071132,6147760093782560944,1275000282261337014,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_45 : List (List Nat) := [[w280,w0,w4,w39,w134],[w279,w0,w2,w4,w39,w269],[w280,w0,w4,w39,w269],[w0,w2,w39,w221,w74],[w63,w70,w0,w2,w39,w74],[w63,w112,w0,w39,w74],[w226,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_45 : LevelN true s13_T 6 s13_d_6_45 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 244 [13449351452575250402,14989354164740628005,2041550105027728182,1972583282636102826,16362390103411253531,1328052816555189681,18059915751258575104,10430276315323799325,18244568191555277083,12804599176476491043,6530678347869010853,10799383416569531166,16072112257853599925,3949957798763212802,13092164647893714643,3616920147847065777,4450369997934637619,1992511758282928563,12684970686600557034,7301754469796590120,800526928678229373,12392564899182194865,1174417053201]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_46 : List (List Nat) := [[w192,w226,w0,w2,w4,w39],[w281,w0,w282,w4,w39,w134],[w283,w0,w282,w4,w39,w134],[w0,w282,w4,w39,w74],[w192,w0,w282,w4,w39],[w112,w70,w0,w4,w39,w134],[w70,w0,w2,w4,w39,w74],[w112,w144,w0,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_46 : LevelN true s13_T 6 s13_d_6_46 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 271 [15142746228708847931,8842659562144464981,3711636960259129823,7791846613636852344,15562865275612570147,6639205398926751590,11969591999561081635,10031964880149807126,81882935223066936,16318637632416768528,9644279650085969537,1953345824270889518,3702204231377224913,82422909504301659,1499700167798296048,10440383355679191041,13330937910072581205,1246682406279209141,13464312297327497393,12275460335240679857,12682847994613273179,1950357776799495605,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_47 : List (List Nat) := [[w0,w4,w39,w197,w134],[w184,w0,w2,w4,w39,w74],[w147,w0,w2,w39,w74],[w148,w0,w2,w4,w39,w74],[w0,w284,w4,w39,w74],[w0,w2,w149,w39,w74],[w70,w0,w2,w196,w4,w39,w74],[w173,w70,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_47 : LevelN true s13_T 6 s13_d_6_47 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 304 [6601040494926463219,12908923684069808957,1971213307762400057,2475742974016806691,97023279809846171,6257577504930817,17416503950967935254,4340521235719601437,1157990322216177681,7870884789599055931,12254296079286889898,1277363839022603069,2489083292068745217,4275341210745312651,1279524865477687254,2287748148249705789,1383487104730266385,2463750547562414899,1390357985640100387,76080926952731186,10448633766849875216,144414260019854108,15551457258456681761,5769410194651074480,1153224626222596177,15616546920699995345,16139479554110196506,514]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_48 : List (List Nat) := [[w70,w0,w2,w165,w39,w74],[w70,w0,w2,w4,w39,w116,w74],[w0,w2,w4,w39,w116,w74],[w187,w70,w0,w2,w4,w39,w74],[w6,w70,w0,w2,w4,w39,w74],[w70,w0,w2,w1,w39,w74],[w58,w70,w0,w2,w39,w74],[w70,w0,w2,w4,w39,w87,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_48 : LevelN true s13_T 6 s13_d_6_48 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 227 [3311752220720114688,72499141170880304,16074702875297953209,3310446226408600834,14563458064618295648,13627312690952080881,1881002830743760785,11726478286197270022,5881800801368191627,52384763086106714,16115882711173504096,2932499704570049538,13164910882499637643,7719769101218394112,10453051614988138161,16073541340066018063,5843423673600759554,16109572428785339659,12734494053430434050,3310862106480439536,7395186196454515232,3311853683113659147,5443482556031651248,15000912204681706408,206897165353726143,799091925288234487]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_49 : List (List Nat) := [[w193,w70,w0,w4,w39,w74],[w70,w0,w200,w4,w39,w74],[w112,w70,w0,w4,w39,w74],[w245,w0,w4,w39,w74],[w0,w2,w4,w285,w74],[w246,w0,w2,w4,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_49 : LevelN true s13_T 6 s13_d_6_49 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 276 [1967258566633672075,3941426834672147291,7736159535968754795,14246493897906255887,1112654853521651125,12686661638910685191,15090255501979249462,6110770753443028,5616039251475222891,12505133535580590350,1369117177582534061,16094645002019795472,1564357102175066224,3616972258803769088,10025912287844508450,7665323597731771171,5104152844918785,6969707521880318129,819673142589986315,4816940778126187,1153228268541904401,7116174089873569386,462290492828553226,1271705071670892033,17830144]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_50 : List (List Nat) := [[w0,w248,w4,w39,w74],[w0,w2,w4,w39,w235,w74],[w144,w0,w2,w1,w39,w74],[w144,w0,w2,w4,w39,w87,w74],[w193,w144,w0,w4,w39,w74],[w144,w0,w200,w4,w39,w74],[w112,w144,w0,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_50 : LevelN true s13_T 6 s13_d_6_50 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 290 [6605192078919152163,1959948892613316609,2536392149368474418,778179812392960290,13750016515978143357,12279744351045847970,13410425123178349989,2960143835566481409,4686893690205059876,3311940197998604532,10034320333773826817,3310751538312940322,1359914545192856353,13166473728871066464,7739072874756294088,7723925991233362702,13961918288535227996,14246510453500265685,12682617886615122405,3531110950508377784,1636690589249138027,12754483001492418576,1229037744726062774,15770155306541239067,231565950994553619,1761153039094985249,608231533163774209,1215762731265]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_51 : List (List Nat) := [[w0,w4,w39,w197,w74],[w0,w2,w11,w4,w188,w39,w74],[w6,w0,w2,w4,w188,w39,w74],[w115,w0,w2,w4,w39,w74],[w0,w2,w1,w188,w39,w74],[w58,w0,w2,w188,w39,w74],[w0,w4,w39,w113,w74],[w128,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_51 : LevelN true s13_T 6 s13_d_6_51 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 304 [6619151812717936883,1962772477316377387,6569400224540482395,16105140376770360275,6569374559964871024,10028209237855640363,2028329431730886834,2788366923910812383,2932337906570439275,3310300791933196466,10311836465388082577,16076473102373166589,1953431921823185426,3529716957235903483,12802098701226139403,1272874594210621992,4962262788940065,11894478387435012378,1359992719959841295,3312011572619881134,4434684612494554801,11608777982241055371,16116970315035557683,3580363572644007281,2530498401919695411,11664354419063595815,6391215557624144307,102083905145733377,8642425350353718624,11605777732945569265,1229959546510711613,7706]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_52 : List (List Nat) := [[w128,w2,w4,w39,w74],[w277,w2,w4,w39,w74],[w278,w0,w4,w39,w74],[w91,w0,w2,w4,w39,w74],[w0,w286,w4,w39,w74],[w154,w0,w2,w4,w39,w134],[w164,w148,w0,w2,w4,w39,w134],[w155,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_52 : LevelN true s13_T 6 s13_d_6_52 := levelStep_fast (nl := 377) (nx := s13_x_5) (decHints s13_P 314 [6621963813733116429,12295109561773284266,1277363826406136637,135390155557113857,11988864327473586448,13450668860558565558,11966170931289267105,2531641131133899008,12908313940254732850,6116195349762872,4504845758436145,6163158566951395979,17298350358284195356,18425303395106299015,1260921111487135261,14601166091044725297,4085382938457341969,3680347658495144587,8872789456072025891,18158535366947459077,2161668932287609659,16074838076873833710,8872789456074964961,12740684700714489717,1089300191918425011,1117453]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := (((((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ ((s13_d_6_9 ++ s13_d_6_10) ++ (s13_d_6_11 ++ s13_d_6_12)))) ++ (((s13_d_6_13 ++ (s13_d_6_14 ++ s13_d_6_15)) ++ (s13_d_6_16 ++ (s13_d_6_17 ++ s13_d_6_18))) ++ ((s13_d_6_19 ++ (s13_d_6_20 ++ s13_d_6_21)) ++ ((s13_d_6_22 ++ s13_d_6_23) ++ (s13_d_6_24 ++ s13_d_6_25))))) ++ ((((s13_d_6_26 ++ (s13_d_6_27 ++ s13_d_6_28)) ++ (s13_d_6_29 ++ (s13_d_6_30 ++ s13_d_6_31))) ++ ((s13_d_6_32 ++ (s13_d_6_33 ++ s13_d_6_34)) ++ ((s13_d_6_35 ++ s13_d_6_36) ++ (s13_d_6_37 ++ s13_d_6_38)))) ++ (((s13_d_6_39 ++ (s13_d_6_40 ++ s13_d_6_41)) ++ ((s13_d_6_42 ++ s13_d_6_43) ++ (s13_d_6_44 ++ s13_d_6_45))) ++ ((s13_d_6_46 ++ (s13_d_6_47 ++ s13_d_6_48)) ++ ((s13_d_6_49 ++ s13_d_6_50) ++ (s13_d_6_51 ++ s13_d_6_52))))))
set_option maxRecDepth 16384 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append (LevelN_append s13_l_6_9 s13_l_6_10) (LevelN_append s13_l_6_11 s13_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_13 (LevelN_append s13_l_6_14 s13_l_6_15)) (LevelN_append s13_l_6_16 (LevelN_append s13_l_6_17 s13_l_6_18))) (LevelN_append (LevelN_append s13_l_6_19 (LevelN_append s13_l_6_20 s13_l_6_21)) (LevelN_append (LevelN_append s13_l_6_22 s13_l_6_23) (LevelN_append s13_l_6_24 s13_l_6_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_26 (LevelN_append s13_l_6_27 s13_l_6_28)) (LevelN_append s13_l_6_29 (LevelN_append s13_l_6_30 s13_l_6_31))) (LevelN_append (LevelN_append s13_l_6_32 (LevelN_append s13_l_6_33 s13_l_6_34)) (LevelN_append (LevelN_append s13_l_6_35 s13_l_6_36) (LevelN_append s13_l_6_37 s13_l_6_38)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_39 (LevelN_append s13_l_6_40 s13_l_6_41)) (LevelN_append (LevelN_append s13_l_6_42 s13_l_6_43) (LevelN_append s13_l_6_44 s13_l_6_45))) (LevelN_append (LevelN_append s13_l_6_46 (LevelN_append s13_l_6_47 s13_l_6_48)) (LevelN_append (LevelN_append s13_l_6_49 s13_l_6_50) (LevelN_append s13_l_6_51 s13_l_6_52))))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 375 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w0,w2,w4,w39,w242,w134],[w0,w2,w4,w39,w134,w182],[w0,w2,w4,w39,w182],[w17,w0,w2,w24,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 232 [12304670643584709485,8120458163880987564,15795146323231771532,8908744285765742351,12159824431972314403,17562376916839221900,1987694187588957040,4679533655474048793,12930100497021469616,3531723772141596913,4309472292571937555,1085650102117446997,3807042634850043668,17343843016690192563,5556967711716608978,1390833215896121843,1950370055275101779,2239667127961145685,5280845858203180624,13627677763589229358,10707656329683996156,68238921]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w17,w108,w0,w2,w4,w39,w134],[w73,w17,w0,w2,w4,w39,w134],[w259,w17,w0,w2,w4,w39,w134],[w17,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 276 [8165226033553913205,8763090883487772855,12954446757528308747,10128863570879952304,15496758994428956427,10837156801404832852,822200551272401169,10124646982711035532,13525816059368303516,8138207684367330224,5814677021469904691,14603978081930679909,14679214338599516571,15946132526023684276,10136207921400295609,6125089790744907279,1806987140798855483,7573107699342399795,13312838697325084678,304902889708697008,5730849550589387072,10067549091805220488,2241535097457640072,14044706302300200583,5565946529350844920,9436399447952615622,531397294476303]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w17,w0,w2,w4,w39,w134,w203],[w146,w17,w0,w2,w4,w39,w134],[w18,w0,w2,w24,w39,w134],[w108,w0,w2,w4,w24,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 260 [4285921721952906240,94949098436624641,10376852185188094033,3408392682491474316,1238831911364575480,6273823317045482773,6131395681183653653,5580225140481377889,3180152665683349781,1158470898940430105,10109895073479737584,6130541614631016751,27127680593167877,10706557477082300673,18208557969777623108,4612966266518445920,14541349158545068049,395328088188075223,13348673985680362832,14541169665949048464,16082298610626042572,11079973335622270172,14525172936494126969,3]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w73,w0,w2,w4,w24,w39,w134],[w59,w0,w4,w24,w39,w134],[w59,w0,w4,w39,w134],[w0,w4,w24,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 265 [17867187473599678925,2202463902384793337,14531930434545730765,6986788600780120314,13229775046898510091,3761853229603531163,1138064563783197564,1169022960060612406,220962255914963683,17370666562458026755,1158263761309081430,14020338976419745824,13992450188453815079,3002935714214256170,17631320897915793937,17879592314899985242,5706004852520192209,19197391218867775,4035366038273543940,5732043394282096696,15783910705718316802,10013479373981941071,2323631180246349679,1946030350190707247,3473473644026905776]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w0,w2,w4,w24,w39,w74],[w0,w2,w24,w39,w134,w74],[w0,w2,w24,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 231 [13117664449954984828,8959846952908886368,4084821536208026709,4019393738433400595,5860679915925634172,1168965239393571157,73095604601904913,6145096253693836033,1789072615248532629,8935713165178634265,1043736666130657042,4077297287825348,170879435979952508,4268160107315181776,10179173165615528144,8959156094581870608,9725986262924743966,5112966303280339311,8024988771433301423,12662703297179633146,15065579920369375996,13671171748792]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w191,w0,w2,w24,w39,w134],[w192,w0,w2,w4,w24,w39],[w0,w2,w4,w114,w24,w39,w134],[w0,w2,w4,w114,w24,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 295 [10936925608741278437,1242998209963709491,14001465595440279587,10309038688036991698,19052338476013302,15405463063361016836,10161159303976746072,5845201947808565456,6707509876652329262,5709640390151622691,1289460318414437555,17356867402189418353,10705502258852894468,2375584966798817220,17375152422260228988,1138048397162302294,17370489732769796322,288300791097004357,296700396682662161,10466648754029382464,14654720059480032404,14636964938599100943,2376969321232405007,76567817578910193,17389789112479314192,4521260805522663]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w0,w2,w4,w114,w134],[w0,w2,w4,w39,w244,w134],[w77,w0,w2,w4,w24,w39,w134],[w77,w0,w2,w4,w24,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 272 [13364732110591463951,16985056687487523195,4103086071918696817,7262983183421845265,450364469308331008,8920414513085991776,5156360763513898929,10309021095048537088,4613066943494160645,1122901792053593008,6323123418509592518,1266637670195188992,11609856607991927185,14692146401760819905,13470565966573266447,4891191839958028561,16072890758688183296,13480768015518448368,4684190343636926468,3227779137901173057,1365062150217852913,1210044500942012420,68988964880]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w77,w0,w2,w4,w39,w134],[w77,w0,w2,w4,w134],[w0,w2,w4,w39,w134,w287],[w288,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 303 [8924776001235688394,12083934258074888827,2167279328713973269,18219612509039674297,1353632514426182099,3199523563990953121,833475635492936492,1580868051941331211,2168940269902175663,12459193857493019801,1265706180567809964,10455547510937916105,18063675945294434604,17356623851989032741,4941737420544232628,15903899553204600973,13597493461943890354,7345701634663545623,293025140218791430,17373505280770404672,4270825609906147464,10161159227712882608,15062078986865848336,1172225166400591000,3178183629310364992,72058698918538541,67127504]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w0,w2,w4,w39,w53,w134],[w247,w0,w2,w4,w39,w134],[w0,w2,w4,w39,w134,w289],[w251,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 310 [6969989685341234699,1253713784755099222,13125314137778141862,6201844911685685927,1228099560259606038,13119291632360954049,8868152917019914515,4251680638564507152,840638280822925933,2295618281488322561,1225279265768659883,819849746024763392,798838493959688294,449063654371254528,97702247216667488,434071226286584080,265867424993116416,1160546622158995473,2308079490942897950,122002416084941585,72501632135399185,1202743681736072081,1563235955466678528,4785143324610816,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w18,w27,w0,w2,w39,w134],[w18,w108,w0,w2,w4,w39,w134],[w73,w18,w0,w2,w4,w39,w134],[w18,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 272 [1599845860025258165,13539251307723245078,2590637610326639420,293089990789173195,12733212270626125175,12733498710726589632,10105051767729776832,2273255199210741515,7373812063959073268,7548233136401518601,7389435745963901151,528510297272093451,10111741368363694279,12734210067311669264,7641384233999182784,13371386037649326263,10343668892315314368,17332244662398273739,12685996641527217937,17736059103449887229,9820945268290662459,14314964954077729264,9655871958864541944,609657772216158208,12894334100277688415,3160879]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w18,w0,w2,w4,w39,w74],[w18,w192,w0,w2,w4,w39],[w0,w2,w4,w39,w125,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 211 [14201410252528354645,1169529310186004743,6130900352242003984,1536114505691127989,9286270644139193685,1536061935244021235,72343123732271845,6185169773031413051,1159122067299659857,3678051182947939073,16528410792242009430,5999344594862686705,12218563887052844318,16518811775554097049,13417309215506772897,17173189896269701687,11029591004840459663,255847045691]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w0,w2,w4,w39,w134,w202],[w0,w2,w4,w39,w202],[w27,w108,w0,w2,w4,w39,w134],[w73,w27,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 244 [74666273721893689,16542912240277997889,232290641933710769,14867006549552481073,5278501377557222715,6427548529967169799,2186798444704242462,4122061255248442139,11029759369409717553,11297751134978371855,4357688597763582731,13335432340480531353,6359024472530555132,12819884415664801041,9156092686612101440,10806681888750309617,13335422583965867929,10669384055652135740,10712220781884582857,11372936608314117241,18041327285504510873,10556315164728496053,9]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w27,w0,w4,w39,w87,w134],[w27,w0,w2,w39,w134,w74],[w27,w0,w2,w39,w74],[w27,w0,w2,w4,w39,w134,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 243 [2199093466699874184,9821088034740276151,17503322737782275867,13112897999951951907,4034204569325289012,17599842992795890152,2690836257873760016,4268941524619293413,4941737640380552507,3941935319146383689,7715573548755369055,1823833815668190003,5818950650193450303,6178708170330176558,9194485200136789806,17540285873815330706,7725994890491816759,5184944142242748915,1420774020042860800,364814750749265936,1480542503577829781,9286215668679637268,1530961350741414134,303757612110161]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w146,w27,w0,w2,w4,w39,w134],[w0,w186,w4,w39,w134],[w0,w2,w4,w132,w39,w134],[w0,w2,w4,w39,w134,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 290 [4707694374546904407,1550360534743894932,8183816954236191825,4268163470588350735,15064515400626405641,2972174629627818267,13527533006607039682,14389689319316724519,17416109957901875132,13821308780347859817,1225105478250925552,8912825221360177393,8863655473677668353,17996308829020337953,8151076620866141180,1157521797101875472,265843568144004887,10653824668869001473,40800433133260801,4268304392581485505,18269399118025003009,2340486146766780187,4323741270761674672,4356959346500896001,33622738211156087]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w108,w0,w2,w4,w32,w134],[w108,w0,w4,w87,w134],[w63,w108,w0,w2,w4,w134],[w108,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 258 [13239399261876493241,14647843000621438576,5149661967879455167,18209342794788550174,10694153605894345755,8867512603657192971,1980685667037462459,10372625704834267295,13545314390240073722,13792270282122795836,13959926409285803517,795795846279755763,16113012406981422011,858911518752684928,13386681315404540683,13252711689037265787,16962503886064262001,18224832514862659083,6853083403799763868,13603087213895139006,14757236902759218376,14231128255750704011,18094352844717755153,801302201582600539,795894620150841099,6560367085158600443,17062907515467733771,12731886976600420790,12810787627651098111,7343293887]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w192,w108,w0,w2,w4,w39],[w73,w0,w2,w4,w32,w134],[w0,w4,w39,w32,w87,w134],[w38,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 286 [14500595997543986103,17946653147520777363,15545351111261539472,6295290239571142517,801167907019519767,8583388043524149433,13517285306935506207,11225620143499029689,5063819170413122683,5281797448780368276,7585200199938911435,13206320053202848660,11190803796338645883,7761793127204933044,15810369091430308680,13527053784026968500,13382345112959037693,12982103422000216957,11188265403454606151,2772815935674057755,6989787076678366752,819852700946545413,6204959542480998,16117516628794933350,51246454560836992,68737302784]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w0,w2,w4,w39,w32,w134,w74],[w0,w2,w4,w39,w32,w74],[w192,w0,w2,w4,w39,w32],[w0,w2,w4,w39,w134,w290]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 309 [11859269290544183620,10861154577738215866,12304321040850295755,5280862402962866266,4294879858983016404,1987129455143880251,821512486645678287,12659812862875035302,11988782379496945163,16721296453429518522,1006189103956790186,839545750641097448,11031102564685387350,16072132912812359081,5273223364405717553,5279261601051679179,10900477243361563707,11815031653656328599,4775465661184655295,6058562463718361949,4613459207681460502,13114589404259961161,13597493493232245676,1153027482043744775,1441223370506305792,1114589]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w291,w0,w2,w4,w39,w134],[w73,w0,w2,w4,w137,w39,w134],[w0,w2,w4,w137,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 250 [164293680063660976,4877486426365655874,5792850297700617,12754221907654775956,1441228510404391349,15654530176099811344,840888542857460956,8001501604948806316,15670762590742966283,17874219344004690108,12812700320965315260,3241125033136532173,861871429409124831,1953238953665269943,1017550435092492108,850425447475515664,1927823219566381996,4391327923861696891,4746597192534305997,17874220532973418227,48432456915750913,365090706842054928,73095880503902481,268516097]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w73,w0,w2,w139,w4,w39,w134],[w73,w0,w2,w4,w39,w134,w213],[w0,w2,w4,w39,w134,w213],[w257,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 287 [4674511374338011407,12397179100027992773,13366472230414794598,12376092303994588048,12383711492958759612,12733021508206294698,12023850190469602801,795832003525807014,12442674962033892187,13910173720420065024,15113470917582500068,13421253672721237917,13457242481058554289,12300489401866173905,1153365542714386327,1495477501736900955,12754215811867193565,1994465842883187125,8871480762361977691,4503668650389536,5476663848918385921,1215149121367395549,554259557313482526,10867485591130407173,13836405684403437978,13468561915397603348,282900910840737,326422499329]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w73,w28,w0,w2,w4,w134],[w73,w0,w2,w4,w39,w134,w216],[w259,w73,w0,w2,w4,w39,w134],[w73,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 268 [1007882140936400121,5301968973419220102,4746659926855350676,8390406726257260927,820469201973759156,13350370876956690123,4270643928948198293,11044052864446774016,13807784956864547148,833366500610654641,10642463976255327129,14178672708014272571,12219524848262302363,805056008278350196,4291948154028559104,4824702741689686843,10498085008637939483,13671156948694316919,12870016410677123981,11176556910469684009,11959535582814358555,10122886741283797943,1953239370561199067,13510158681697400652,5899464053794511835,13026396650173940146,5484147456972914105]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w73,w0,w4,w87,w134],[w73,w0,w2,w61,w4,w134],[w73,w63,w0,w2,w4,w134],[w73,w0,w2,w4,w39,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 286 [15795282717506735803,18090919552665254687,14131726366584634288,13327118734289969115,12753549083022130015,18419525066866184671,2161091995552926844,16119823402195176597,16130570968571890769,18066962241104957009,12757396744285653990,12349081016881628688,6968769698648725110,12709684865613560503,12392897624767426746,13189648512313633563,14582849889341497520,845282094386507962,13121829879298046650,13156862474559597728,795847066372582240,3344685844712698038,12352646703103391243,7052402754730765165,10025729430297381730,11048976885921029621,4313622301795136442,16073524098885597755,11050594637112783713,10500577985517313371,14116491602186407549,13457239316138543067,15927908117975272352,13236003289503161676,3109058570070961]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w73,w0,w2,w4,w39,w74],[w191,w73,w0,w2,w4,w39,w134],[w73,w192,w0,w2,w4,w39],[w0,w258,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 265 [4022696930236496891,2157690357789920125,795911547125439044,7358303040443915770,11885193694776091103,1012095779143093003,16704046390482952187,17791429997633019382,16114084706224150045,2161655097910604385,818066758243957414,14558818959110201823,14180650690727743674,13886207163614341748,6127992866860089890,821444695719689062,2001038533492519983,795813369480328875,8591544409583733836,13104281654208617415,11066763849509068624,9069648348676671820,801285443051970007,8208874199741599929,13599979299457187004,17109369281168767943,16121650502201588002,8874100224685145921,1956598220786727917,8194271063316455903,2]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := [[w0,w2,w4,w263,w39,w134],[w0,w2,w4,w39,w134,w292],[w28,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 255 [1177293283750098443,28710546600072784,2214489431444847462,1225110353624498199,8459175657015828959,10480003532912081671,4616268320981652628,8142535904793213769,8882224670488468251,4511366845542432,8392184612624860417,12733496335269313287,3951378652763753312,16073547552909888267,14702857868372176737,13117608074075484342,16192141654653232736,819855292181299120,18157224019285991647,1975773034851400555,14517647017551902235,95536561]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := [[w192,w28,w0,w2,w4,w39],[w259,w0,w2,w4,w39,w216],[w0,w4,w39,w87,w134,w216],[w0,w2,w4,w39,w216,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 277 [17208786851909432247,17471536054727129489,8175570259771123229,16665084569778091383,4615692082364733330,1025483983795847232,5280822433869515643,14635321974373879355,1696318821718811,1971239656687210497,12979944901280657844,6919218302244991460,576712204195508258,5408309779828342811,6588795991883209534,17415952689084177179,13021228280393643805,6969707521880318129,1589771815501411851,12885275390447583494,77432763603162545,72427032999387408,18091210067291345157,383088543111647248,5247233]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := [[w264,w0,w2,w4,w39,w134],[w265,w0,w2,w4,w39,w134],[w0,w2,w4,w266,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 260 [173300995080828496,6989787216198269794,12947867624744923399,819858954424552288,16076548875342580502,12722914400795488400,2157523290290192401,4295248839714017351,13414581150653561676,4272808928546264487,1228245295976202721,814044653340431801,11705382214693464593,1202659841877850651,5538666755608285370,4904429978203242977,1172225171829837883,8863655473677700416,15191421585940360225,15060038258019008578,1184883245970824696,635162648308550337,274948897677]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := [[w0,w2,w4,w39,w293,w134],[w259,w0,w4,w39,w87,w134],[w259,w63,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 213 [12991077986073135433,11607695868726823235,8881740277735889834,4703325508065104937,16231273859669639445,1029982091238159425,8072704188949065856,12715044872223044795,5412002352191512097,5174384465907286156,12746508218674717324,12691855262533922821,16478920423366571188,12778191057136669959,7381865230930621200,75202344061191179,12732718142955983792,1229483461462550032,4379]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := [[w259,w0,w2,w4,w39,w74],[w84,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w254,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 226 [5803753448817036859,1176864540262789392,72357009010262449,13335176197237298513,1157866012710345621,6564890476265946384,16406643202357002257,17974393342118658064,10661929330276083485,14391178721995705271,17632380871428238454,17524827880853063453,14823819447725427948,16079756475011631864,2159126576105467249,16130542067353776823,9358251885056507761,17546550965302063649,2372488265302493213,16318826195506552795,13381509479848156722,16350069901020230221,2486798701031509234,17449829104871420546,5417307791154016944]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_27 : List (List Nat) := [[w255,w0,w4,w39,w87,w134],[w94,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w62,w134],[w0,w4,w87,w62,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_27 : LevelN true s13_T 7 s13_d_7_27 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 269 [12837548272212590370,16378235205001057533,2939460342795335873,2532117202899951406,16098182713040577342,14769211140885924225,13509601979884469115,1964891686088859500,13793456264179294644,2161083858972040011,2157825341340959861,4215896858729652872,9358237180633407340,17212337621235670524,656952491763555104,11230741325252952802,2161091973740214235,14020233250347003929,10067523774729666575,10511129364609074139,10511121946318336435,8073748554114255285,9834456649656285616,12689738231730865148,9358255687151911044,12821756462223662586,16108020172269851103,13527417527368956305,10511341185917902600,13672807380928290701,16068896501216555063,7010713761]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_28 : List (List Nat) := [[w63,w0,w4,w39,w87,w134],[w64,w0,w4,w87,w134],[w0,w205,w4,w39,w87,w134],[w0,w4,w39,w87,w207,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_28 : LevelN true s13_T 7 s13_d_7_28 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 247 [4187776492230277256,9836573763728814824,16738223889095899259,15824360149931570353,16749986945500454455,3596223387111295026,16400908616660890415,12712005865163176817,2157359254136930811,3495320526800009082,4051264945989885427,18201893762892947208,11664193987757507331,5899675296993132171,16096484239702094696,9834603434377488497,2157708576653085623,16130636593906182346,2570697211998275985,2515856287688941531,10812571180513501263,16327252882472154751,17501563325173603826,3711496242743876381,3639526572763415352,15790425265596472818,12890015183505264114,4927012]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_29 : List (List Nat) := [[w90,w0,w4,w39,w87,w134],[w256,w0,w4,w39,w87,w134],[w0,w4,w39,w87,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_29 : LevelN true s13_T 7 s13_d_7_29 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 229 [6565677096035547272,9821086936293290728,2199081194265189874,17468822724665827551,17476361971373844509,17559010682503461661,8300734665970627528,12839348810735399867,17782519773689230132,3947776570275074845,10511361069576889122,9455351957154902922,589445847789859634,16072814201109217679,9358236175115336273,13021227812268336316,16076472988899941873,1985121923180300721,16480956144681101312,12803985189083854290,12817046607198100980,11664043417313522875,12902332563338233600,2002727383252382132,14923559289618280927,8697019]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_30 : List (List Nat) := [[w0,w4,w39,w87,w74],[w191,w0,w4,w39,w87,w134],[w192,w0,w4,w39,w87],[w0,w4,w39,w87,w134,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_30 : LevelN true s13_T 7 s13_d_7_30 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 222 [18102210412866901240,13050853728646069151,16129674995822616571,2159489344072695729,10511200448429547321,4074101797011185549,6722528105879286239,12808764126487546699,2158281810418343423,16107271135010337612,9287750374851643073,10067549064727042846,9839111212984992392,2157705925103223375,1983978455114593989,1030067032760947167,13312047531785512120,17834105566118512612,6349503544365207547,2158791985748631330,16560723782409353465,15824271897488556784,16482526120570772379,9205834483248382385,12691947526679101467,9230980661155837108,5436377681905696704,5439023760934849467,489168547915]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_31 : List (List Nat) := [[w0,w4,w87,w134,w203],[w146,w0,w4,w87,w134],[w0,w4,w39,w87,w134,w294],[w260,w0,w4,w39,w87,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_31 : LevelN true s13_T 7 s13_d_7_31 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 194 [17448776602211060751,703089290779555869,5404932676068895216,2157225203895230283,2157757187254845450,16480835199623187388,14708188724609121200,12745979399099244295,2161322103812701108,2157757143499874936,5456988310330155754,13671162316768535374,16351477272802958885,5425463315595533810,3252487483058873523,2442273513711854770,2459442731074866763,2484630521265201704,12898367272943057787,12817908529057817013,5425463298936025572,1966748275202476827,1029957504605478731]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_32 : List (List Nat) := [[w0,w2,w4,w295,w39,w134],[w296,w0,w2,w4,w39,w134],[w0,w4,w262,w39,w134],[w0,w2,w4,w39,w134,w297]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_32 : LevelN true s13_T 7 s13_d_7_32 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 232 [8617998077666800587,4013872182489666020,6037977431472321394,8919829087465701630,6087023588636113735,6798102424574430037,1601886701344233079,8592399916301246731,3971706528254619830,13222096932505587387,802284007867095921,803617784355404727,2845073727238853147,2184442905969669918,12758715366347223223,12930368416359971856,3679497000475279313,13713835951195830193,8004991139494319419,24017394695079792]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_33 : List (List Nat) := [[w0,w2,w4,w39,w297],[w224,w0,w2,w4,w39,w62,w134],[w224,w0,w2,w4,w39,w134],[w230,w0,w2,w4,w39,w62,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_33 : LevelN true s13_T 7 s13_d_7_33 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 240 [14392109617994478397,13492145904078074143,6031135443753451463,14068611919077536693,7055254016585821,12754493326229557457,15057382794811470096,4474539332934360335,15339553972118671839,827269425270945712,817622737831268629,15253922703192453301,2166425831264530640,940034667418717195,939863686398021901,8727397261741456655,941548988275691277,15122824837114956555,3677922986422545,825662137964442588,12249803549495644401,16130675679641535499,13163119135150684305,1469881282576179552,65]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_34 : List (List Nat) := [[w230,w0,w2,w4,w39,w134],[w0,w2,w4,w39,w62,w74],[w0,w2,w39,w62,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_34 : LevelN true s13_T 7 s13_d_7_34 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 263 [5169202472265924884,5158105464229544293,12997666373341811771,5389001792872016204,18072020388104389780,14633339738246555933,7264833486467457380,6151287336107854153,15122824467731272017,14219288995158884609,17551054636672474205,3714304433004001565,6796266354682050736,1224998156779197777,6565927452730786736,1159379559183899562,1949737649993871632,14041099949837160927,2143716642794507725,104041356782671189,4255919309761548656,6141510214424924219,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_35 : List (List Nat) := [[w0,w2,w39,w62,w74],[w191,w0,w2,w39,w62,w134],[w192,w0,w2,w4,w39,w62],[w0,w2,w4,w39,w134,w152]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_35 : LevelN true s13_T 7 s13_d_7_35 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 252 [1211996046737743580,16090549976699966863,16073026481343763921,15123033521664160913,16114188231393367383,6318079347210787281,6560393416828278037,1153362413082057483,3580606421854270221,96074239713485587,3463285959037267984,4283327941032875283,807086674642448400,3251019996197515749,10511176619581837328,3988234296299691509,6157517055592642001,6561745815278015831,17414608255304424362,14780235157441920285,11574777825410551809,554359542089103899,72582189683931906,1225255149347275008,17830321]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_36 : List (List Nat) := [[w225,w0,w2,w4,w39,w134],[w0,w232,w2,w4,w39,w134],[w268,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_36 : LevelN true s13_T 7 s13_d_7_36 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 220 [150782725120364816,12698751275239504658,15262929004799526163,1563225939591041235,17416494741322731776,1153233057693375005,12754476787937837313,10707658120417203537,2556773126409333913,11051366970197668499,4878652836042871111,11664108294665617729,10729048427907316914,13066430794398945759,8121649821123753904,798890904316326070,13117646879591185249,13971679753978691760,17539565594446257976,10123620723046181133,11308204]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_37 : List (List Nat) := [[w0,w2,w4,w39,w134,w269],[w0,w2,w4,w39,w269],[w63,w0,w2,w39,w134,w74],[w63,w0,w2,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_37 : LevelN true s13_T 7 s13_d_7_37 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 235 [12803933516270875565,2157517864147210000,1960668812329095182,12768567180779527085,16275747608727878423,1223593393301212753,1951096647338537232,863317085524317525,2184440513931709356,4076003117099774971,6044357577403326269,6132515088324967230,16517890462469729881,807108634882585523,15920700439229242203,797448343266201777,1384530138044701498,6564894977731408749,12038532723610067451,16515529853129061093,807108940506947010,16071981605403385851,6493614109239588321,16084275335043166970,47172269793]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_38 : List (List Nat) := [[w0,w298,w2,w4,w39,w134],[w226,w0,w2,w4,w39,w134],[w0,w282,w4,w39,w134],[w0,w2,w4,w39,w134,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_38 : LevelN true s13_T 7 s13_d_7_38 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 291 [8364895781027362679,14637960801177532743,10689104694394387266,7184389382689094601,1475980817388235953,1699089273948566731,14022254272402913095,12817614764510338856,13818587146569340752,832052728086404627,14374276937599279371,16121603196894359839,13239381594029668752,8120184791095123915,1697327030890258193,10007525186768597431,3639490311219804177,1737871018581013112,14852293828741634168,1153393458122925847,76491993176453559,16076510482898360593,12758698961724430241,512021704960836103,8143546134971875344,8336540296245507847,119]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_39 : List (List Nat) := [[w64,w0,w2,w4,w39,w74],[w64,w192,w0,w2,w4,w39],[w70,w0,w2,w4,w39,w134,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_39 : LevelN true s13_T 7 s13_d_7_39 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 245 [10018224244288172304,10055149506965402387,72343124895974677,6130895198446739259,1536009019845554629,18125332634366231893,16507193549340619771,8606787592983154962,15532385113547962171,6727566940075665269,5859520669590611317,2184442895987601783,8764532036852404711,12837704274774676766,1953255286456430936,13065317537086181211,13094498497805398960,1225272737254162677,17371526486519781648,2157590433190317888,4679543543244632542,300927180607249]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_40 : List (List Nat) := [[w70,w0,w2,w4,w39,w134],[w144,w0,w2,w4,w39,w134,w74],[w144,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_40 : LevelN true s13_T 7 s13_d_7_40 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 276 [1091228239955816721,12770866318451718071,13459230450079455635,834596761553320305,1232034361119280955,799700751857949593,15496617010632823057,1266871415341784564,1292003064312172729,5238294053116810255,6598258698222844757,4268169269890757558,475511566373228313,12731975286830534673,14633900655225442737,4711997427725234493,5071529345073386569,5169202472265926865,10713103937888861029,12950458367633241209,10672286564536863564,13171646006088209556,1972854511271633148,10691740409742543636,16660]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_41 : List (List Nat) := [[w112,w0,w4,w39,w134,w74],[w112,w0,w4,w39,w134],[w0,w2,w4,w39,w74,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_41 : LevelN true s13_T 7 s13_d_7_41 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 223 [15171257215595915986,10030112903985308090,1971442984482470702,8426815515631180571,18311056711263067633,17443060532714877187,8426815515631149684,4405421051840889265,2158300141566079954,13308715839461847567,1234473152872124728,2832521772880965938,4544149697180389905,17428667775009334709,12295109561690423553,1277363864255535933,1376043408699756545,5769134216225792272,1256505881669792016,508994788906765883]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_42 : List (List Nat) := [[w146,w0,w2,w4,w39,w74],[w189,w0,w2,w4,w39,w134],[w70,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_42 : LevelN true s13_T 7 s13_d_7_42 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 281 [10017115936567374096,10055149492218229521,6129417093561520208,15371068107272490555,14289657803891266514,1157443796230717361,15830680435353660733,1157724176223686578,18090977368586522545,1991072319289404577,8911444031446875003,13407521047236030810,7871161143385201427,1971341821238799786,1255689631393623210,6602583654724123306,13095850963839621649,17921178690876281119,13309495341703458589,12948195530657100112,18010422654419667440,1969794854953135901,13614908388148120571,17343671604922486960,12734035556982004489,17428667640176511761,18383118492374076189,5556034762673467871,801691258879804127,17372039485736164849,1860017852224]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_43 : List (List Nat) := [[w0,w2,w4,w39,w74,w287],[w251,w0,w2,w4,w39,w74],[w144,w0,w2,w4,w39,w74],[w112,w0,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_43 : LevelN true s13_T 7 s13_d_7_43 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 300 [13117743270792836619,437049369730003296,12804527251707180545,218619792772301077,819943411157119371,92075238586420480,1225264984001327376,16275760633753760027,1238595647994694414,12758811122636721035,12957061535040737537,12733291405914411024,1157443843461812401,1250623751823514429,76842784891408640,12732629472740709904,6213625627315362152,12731876739499733174,6968770590734856383,7039330045510228326,17393195405149255179,17943149516242911277,17776193725709093917,17396282618450915373,12759183252019113245,13208830008108465457,13096994644504296760,12799003259091085489,2318775161678960625,17545212645236465425,1232707528548249117,27]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_44 : List (List Nat) := [[w0,w2,w4,w188,w39,w74],[w0,w2,w4,w39,w74,w152],[w89,w0,w2,w4,w39,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_44 : LevelN true s13_T 7 s13_d_7_44 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 264 [5709983982901452605,18094383532143370004,13885090313459665915,1232610422808440753,17604308241164291867,3314565743720014125,12809113152718109489,13957131409751654895,6896494218071748945,5732270884737106865,13092264313355313076,12024529302218019263,13449353357962516186,1359827683773579285,99411180074893573,11655842618703257857,12793337926911113755,103914780347794184,1365117426195237393,1225278241806287355,3537771576167567371,1227433969126544095,4444227166377734623,18094418702320643389,14110060211603578107,18135199781846507441,18091242350651243292,34845339227904]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_45 : List (List Nat) := [[w189,w0,w2,w4,w39,w74],[w0,w272,w2,w4,w39,w134],[w273,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_45 : LevelN true s13_T 7 s13_d_7_45 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 232 [13092168674705808890,16082840504928770977,13408255497103713729,16122804963114333107,11309038880326867622,6608502465504851071,1954177003017670939,1563235128311652794,13677169399563411361,14651707101485708721,15315972989309047859,4276084434223745864,13003207798456300261,4373528755941182787,6037977118476255711,4012906645886129278,4264444113228358194,13364058107704445755,6149158464554864995,6994487560375049817,1005384369506988517,40841901973410745]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_46 : List (List Nat) := [[w0,w2,w4,w39,w274,w134],[w184,w0,w2,w4,w39,w134],[w299,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_46 : LevelN true s13_T 7 s13_d_7_46 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 232 [12734673079814009613,12758936388505280949,13442151911725342288,3517935531528528689,15628963319521797425,1421481702309109264,8934349750279077137,10445977246880372220,8147358331807939643,2242665727305530172,4364251687921696657,18263800668119876065,18274514372361510908,13914781518426545148,10444904300192807967,4813076146218078524,10900225406620122290,13003040268961952827,5301972661420379315,7832151264376192153,14633351861801647307,4689536255011152228]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_47 : List (List Nat) := [[w147,w0,w2,w4,w39,w134],[w0,w300,w2,w4,w39,w134],[w148,w0,w2,w4,w39,w134],[w0,w284,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_47 : LevelN true s13_T 7 s13_d_7_47 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 289 [1707041477463413008,12698767149653234178,12715756333617448307,18190320455201244115,16139899409688172540,14410670723846622352,1225119565826031647,8176011830444093919,10698096707590474615,14637960801764328567,4879461175086447426,12976018671132982425,8916207777197371747,10691740435513395988,17456787457427588887,3310674972517847618,14102948418078602673,4825955800593601460,1497303774091352265,3439470485929020446,14679407384529337268,2157589790629085460,2467212221195010367,2182974490553684797,5438990982547448611,13038447910695671598,1252]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_48 : List (List Nat) := [[w0,w2,w4,w149,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_48 : LevelN true s13_T 7 s13_d_7_48 := levelStep_fast (nl := 375) (nx := s13_x_6) (decHints s13_P 89 [75955422847098637,13227371244710392080,554241825892826043,13535865529799113474,1153409119506252255,6853899259074380519,12698872307418337296,8144543575981428995,2993]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := (((((s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2)) ++ (s13_d_7_3 ++ (s13_d_7_4 ++ s13_d_7_5))) ++ ((s13_d_7_6 ++ (s13_d_7_7 ++ s13_d_7_8)) ++ (s13_d_7_9 ++ (s13_d_7_10 ++ s13_d_7_11)))) ++ (((s13_d_7_12 ++ (s13_d_7_13 ++ s13_d_7_14)) ++ (s13_d_7_15 ++ (s13_d_7_16 ++ s13_d_7_17))) ++ ((s13_d_7_18 ++ (s13_d_7_19 ++ s13_d_7_20)) ++ (s13_d_7_21 ++ (s13_d_7_22 ++ s13_d_7_23))))) ++ ((((s13_d_7_24 ++ (s13_d_7_25 ++ s13_d_7_26)) ++ (s13_d_7_27 ++ (s13_d_7_28 ++ s13_d_7_29))) ++ ((s13_d_7_30 ++ (s13_d_7_31 ++ s13_d_7_32)) ++ (s13_d_7_33 ++ (s13_d_7_34 ++ s13_d_7_35)))) ++ (((s13_d_7_36 ++ (s13_d_7_37 ++ s13_d_7_38)) ++ (s13_d_7_39 ++ (s13_d_7_40 ++ s13_d_7_41))) ++ ((s13_d_7_42 ++ (s13_d_7_43 ++ s13_d_7_44)) ++ ((s13_d_7_45 ++ s13_d_7_46) ++ (s13_d_7_47 ++ s13_d_7_48))))))
set_option maxRecDepth 16384 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2)) (LevelN_append s13_l_7_3 (LevelN_append s13_l_7_4 s13_l_7_5))) (LevelN_append (LevelN_append s13_l_7_6 (LevelN_append s13_l_7_7 s13_l_7_8)) (LevelN_append s13_l_7_9 (LevelN_append s13_l_7_10 s13_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_12 (LevelN_append s13_l_7_13 s13_l_7_14)) (LevelN_append s13_l_7_15 (LevelN_append s13_l_7_16 s13_l_7_17))) (LevelN_append (LevelN_append s13_l_7_18 (LevelN_append s13_l_7_19 s13_l_7_20)) (LevelN_append s13_l_7_21 (LevelN_append s13_l_7_22 s13_l_7_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_24 (LevelN_append s13_l_7_25 s13_l_7_26)) (LevelN_append s13_l_7_27 (LevelN_append s13_l_7_28 s13_l_7_29))) (LevelN_append (LevelN_append s13_l_7_30 (LevelN_append s13_l_7_31 s13_l_7_32)) (LevelN_append s13_l_7_33 (LevelN_append s13_l_7_34 s13_l_7_35)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_36 (LevelN_append s13_l_7_37 s13_l_7_38)) (LevelN_append s13_l_7_39 (LevelN_append s13_l_7_40 s13_l_7_41))) (LevelN_append (LevelN_append s13_l_7_42 (LevelN_append s13_l_7_43 s13_l_7_44)) (LevelN_append (LevelN_append s13_l_7_45 s13_l_7_46) (LevelN_append s13_l_7_47 s13_l_7_48))))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 176 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w17,w0,w2,w4,w39,w134],[w0,w2,w4,w24,w39,w134],[w18,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 224 [6190494510784991061,13095154195927816117,4268038401345779027,5977092349691114317,13127723812352630539,10439148025393520208,17586413966147718974,8967785595086053234,11389372964426601205,14230272618212988975,8898114444772767671,4574692932790253375,13942146052191482359,1519144509585168599,17928882180945215023,9159547292821172001,13482175532099380991,4291164020921154445,5695781485299962253,8358152145055797016,13478026775568104369,2250422465206358961,17717707756620017844,1653019727142384930,12647502068904692497,17371544318636933621,8858957251987445124,384897391]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w27,w0,w2,w4,w39,w134],[w108,w0,w2,w4,w39,w134],[w0,w2,w4,w39,w32,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 222 [6194998110412291925,13095154207202105269,4268038407505376595,14192288227357046847,5708381927164683513,4053021134833026035,16499252095957398757,13509526814732293743,13527911369885171643,6610078599753332663,13509021088771455927,18215160072710109455,17652910212048097106,1088494044452425403,4592397559956503753,13604169116613344185,17814253221251710145,8840443961272114064,835786729763960603,1583802241511035065,10732273529459022777,4550317118975949375,11047215237152085242,11114766205040807803,11493068651688078347,10426782664328933557,13523343621263903343,268325888263273369]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := [[w73,w0,w2,w4,w39,w134],[w28,w0,w2,w4,w39,w134],[w0,w2,w4,w39,w134,w216],[w259,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 292 [13529353207330639547,17951256558705793735,17563433055509202378,4313698553775054810,9437046439461719996,12781124189799380143,15985235025158981371,18090885696495226812,18139109228504068016,1007607693234388144,18292414357644815439,14834698694589202260,13509524890584996794,13752787849587773371,13526328318667241403,13215242715462874960,13334012586382670747,11221967223597545360,13527529870788128030,13526454629517736941,13236634607756097904,13335452710755031409,16406753210336186257,4542458510691078322,3251100968326918866,1005384297211621755,13370970943555439370,13442986572246225123,1998213258388025827,12758199699726646159,8904074818222088087,11218837984349057361,12717949549568529343,10454595887502955219,4253633233940838683,1005096155724459278,4259026519820033818,5472915547223038750,20027]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := [[w0,w4,w39,w87,w134],[w0,w2,w61,w4,w39,w134],[w0,w2,w4,w39,w62,w134],[w63,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 265 [4592322474857856287,18271028899954501105,8498925040236412763,13763527771315747659,4034203991542834683,17939172738253143883,6898218258739695227,17635271365495141565,3023351266333635500,8426480897258910693,12463003130326462575,12930931273026058741,13487809310263046379,4259935203217462197,501900085244417339,13497593596097601500,17866160121658977452,17370787807364092401,18167452717526291734,14708681349876244247,2288382480226391997,1539023104953294284,17690029322263048635,1996596206789850505,12807095677557086913,8887430919267243347,2246829700434955765,16506570034916965212,12818664228906054577,17345034383342123259,3688199951879179228,3401221431902536159,11481183653253558067,14968747851447105531,13]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := [[w64,w0,w2,w4,w39,w134],[w0,w2,w4,w39,w134,w74],[w0,w2,w4,w39,w74],[w191,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 266 [17004391216579328951,8682704846139930551,2286447313716871099,12806970424004400476,9163151727570966515,13916060982715945309,18136735532157571423,13915418866856329125,5822896737554732383,17388935486232827889,13064827008852119825,12949185091286918065,5697122874354245107,3744154564511608059,4290588538425773707,8867178079076453179,6160666695191989131,17723885225575652255,11464952661773897531,10039565583489153818,15345288928112604446,4746663099853303903,6812758749145734643,11238016117201482815,11461163028582455455,6175593949715979517,6320214891999534581,6128901543796383967,10032704660564176117,1969568576264942381,1005800130151419659,1005110373471573306,13066519172805276474,1312510179]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_5 : List (List Nat) := [[w192,w0,w2,w4,w39],[w0,w2,w4,w39,w134,w203],[w146,w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_5 : LevelN true s13_T 8 s13_d_8_5 := levelStep_fast (nl := 176) (nx := s13_x_7) (decHints s13_P 165 [17662657173023063611,18406113797700300577,13785771207724785073,8282923229075046234,16407100297484062481,6192807868096184257,18069245177744039932,11592033877509491213,8875783680611447220,5336202366641901041,16410940275160695067,16408811456895587600,16121685431093017521,4430267492052202065,12888096016349323195,13507792675947395003,11592033700440587089,7417736583439846901,16073678152932244407,15419117451786024352,8913030360463817517,16409907457810185019,0]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((s13_d_8_0 ++ (s13_d_8_1 ++ s13_d_8_2)) ++ (s13_d_8_3 ++ (s13_d_8_4 ++ s13_d_8_5)))
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append s13_l_8_0 (LevelN_append s13_l_8_1 s13_l_8_2)) (LevelN_append s13_l_8_3 (LevelN_append s13_l_8_4 s13_l_8_5)))
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 21 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w0,w2,w4,w39,w134]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 21) (nx := s13_x_8) (decHints s13_P 33 [15199683862258982523,3403544798696699183,16698818821552308727,17562120727752073460,17562401627636117489,62004994]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 1229783891914530016
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (93823560602965,8,[2,1,3,5],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,10,[3,0,2,1,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(93823560602965,8,[2,1,3,5],false),(281470681808895,10,[3,0,2,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[5,6,10,11,12,20,26,32,33,40,48],[1,4,9,14,16,18,22,36,41,42,49])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,1024,2048,4096,1048576,67108864,4294967296,8589934592,1099511627776,281474976710656]
def stop_QM : List Nat := [2,16,512,16384,65536,262144,4194304,68719476736,2199023255552,4398046511104,562949953421312]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w39,w134,w301]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 25 [16221409371794309376,2166231489549770245,480]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17216960181795021599
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 36) (p3 := 60) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127394__k13

theorem PEqualNP.Outside.V_meta_127394__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960181795021599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960181795021599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127394__k13.upper, PEqualNP.Outside.V_meta_127394__k13.lower⟩
