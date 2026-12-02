import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127794__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12153149036796881064
def w7 : Nat := 18229723555195321596
def w8 : Nat := 868082074056920076
def w9 : Nat := 10127624197330734220
def w10 : Nat := 4919131752989213764
def w11 : Nat := 18388477864458649392
def w12 : Nat := 14916149568230969088
def w13 : Nat := 3472328296227680304
def w14 : Nat := 13889313184910721216
def w15 : Nat := 18374966859414961920
def w16 : Nat := 18432388630850633676
def w17 : Nat := 3674993371882992384
def w18 : Nat := 17294086455919964160
def w19 : Nat := 67555025218437360
def w20 : Nat := 17216961135462248174
def w21 : Nat := 18085043209519168250
def w22 : Nat := 5787213827046133840
def w23 : Nat := 18442521884633399280
def w24 : Nat := 6124988953138320640
def w25 : Nat := 6845575888801652480
def w26 : Nat := 12295014589755599520
def w27 : Nat := 1080880403494997760
def w28 : Nat := 12297641735351828480
def w29 : Nat := 14757170082422194176
def w30 : Nat := 18446462603027742720
def w31 : Nat := 3689292520605548544
def w32 : Nat := 18374686483949813760
def w33 : Nat := 280375465148160
def w34 : Nat := 16204198715729174752
def w35 : Nat := 13455272147882261178
def w36 : Nat := 13474975696904305408
def w37 : Nat := 4539697694678990592
def w38 : Nat := 71776119077928960
def w39 : Nat := 723401728380766730
def w40 : Nat := 17510262536618963712
def w41 : Nat := 18446742978492890880
def w42 : Nat := 13892690936171643084
def w43 : Nat := 13892690884632035520
def w44 : Nat := 18377781652132396810
def w45 : Nat := 792352059624980480
def w46 : Nat := 17654379923751630080
def w47 : Nat := 17365863605790044400
def w48 : Nat := 17294087486712115440
def w49 : Nat := 3038287259199220266
def w50 : Nat := 768438411859724970
def w51 : Nat := 768437724664957450
def w52 : Nat := 3746713415867891712
def w53 : Nat := 14699973487531969536
def w54 : Nat := 1152640029898506240
def w55 : Nat := 12252792698994076170
def w56 : Nat := 14703351238792891404
def w57 : Nat := 17365598692207165440
def w58 : Nat := 14699974363705298124
def w59 : Nat := 57421771435671756
def w60 : Nat := 14757394382794312704
def w61 : Nat := 3689348595698578176
def w62 : Nat := 1085102528146640640
def w63 : Nat := 18446726485818470400
def w64 : Nat := 264913582878960
def w65 : Nat := 14901848220485156864
def w66 : Nat := 14902075604643794638
def w67 : Nat := 227384158637774
def w68 : Nat := 18432951589394120654
def w69 : Nat := 57984729979158734
def w70 : Nat := 6293499005738876928
def w71 : Nat := 18422255377067868072
def w72 : Nat := 17072280789786094828
def w73 : Nat := 17005851681654631424
def w74 : Nat := 1369115177760330496
def w75 : Nat := 18432107379212156928
def w76 : Nat := 281251638476748
def w77 : Nat := 17207128280282169344
def w78 : Nat := 17207390840222969548
def w79 : Nat := 18446648042535757992
def w80 : Nat := 8430867147260982528
def w81 : Nat := 9982943851654580874
def w82 : Nat := 8598779065535889408
def w83 : Nat := 9847833801217706154
def w84 : Nat := 17216698429492559872
def w85 : Nat := 11574427654092267680
def w86 : Nat := 12249977906276641280
def w87 : Nat := 47851476196393130
def w88 : Nat := 14766965554206919918
def w89 : Nat := 18398611856975790080
def w90 : Nat := 12288259087233755784
def w91 : Nat := 48038393173158570
def w92 : Nat := 18422818335611355050
def w93 : Nat := 6148820867675914240
def w94 : Nat := 3689294728218739202
def w95 : Nat := 18374697479066094080
def w96 : Nat := 14757311369666396288
def w97 : Nat := 18446639212082995360
def w98 : Nat := 18446473641093696010
def w99 : Nat := 71776162027601930
def w100 : Nat := 12297783022596030592
def w101 : Nat := 12297643942965019138
def w102 : Nat := 12297818344407081120
def w103 : Nat := 17216958927849057516
def w104 : Nat := 2459563668881416224
def w105 : Nat := 12297652773417781770
def w106 : Nat := 18374967890207113200
def w107 : Nat := 18374702976624234240
def w108 : Nat := 9838122218734225416
def w109 : Nat := 4919273040233415876
def w110 : Nat := 18446612720724707464
def w111 : Nat := 1012762419733073422
def w112 : Nat := 17149969068787297792
def w113 : Nat := 18446500132451983906
def w114 : Nat := 18446727516610621680
def w115 : Nat := 17651002172490708212
def w116 : Nat := 12731870419501494448
def w117 : Nat := 176609055252640
def w118 : Nat := 225176545447116
def w119 : Nat := 11038065953290
def w120 : Nat := 18446687779573189836
def w121 : Nat := 17721934948970067440
def w122 : Nat := 11596945995831746800
def w123 : Nat := 17361553176610775200
def w124 : Nat := 1085097073538173450
def w125 : Nat := 18374873400926579200
def w126 : Nat := 18446674533894045888
def w127 : Nat := 278159262022908
def w128 : Nat := 2497847057451721386
def w129 : Nat := 12297791853048793224
def w130 : Nat := 18374910784321932288
def w131 : Nat := 12297679264776069666
def w132 : Nat := 11577242446809702570
def w133 : Nat := 18446650250148948650
def w134 : Nat := 187647121205930
def w135 : Nat := 3689329904000901632
def w136 : Nat := 14699977885578481664
def w137 : Nat := 18446744069414584320
def w138 : Nat := 14699992179229646080
def w139 : Nat := 14757399811632976112
def w140 : Nat := 18446649520004508160
def w141 : Nat := 3689330050029789730
def w142 : Nat := 14757320200978148010
def w143 : Nat := 18446593444911469824
def w144 : Nat := 18446728684841726464
def w145 : Nat := 4554035472337415970
def w146 : Nat := 13892666600886938282
def w147 : Nat := 3689348813882916864
def w148 : Nat := 18446730002537693184
def w149 : Nat := 14757319616003606528
def w150 : Nat := 18446649519145519104
def w151 : Nat := 3746751529407685290
def w152 : Nat := 18446650249289959560
def w153 : Nat := 3675068137818051840
def w154 : Nat := 17510261437107335680
def w155 : Nat := 18374952565763797504
def w156 : Nat := 4553983649262010368
def w157 : Nat := 17365775344212091050
def w158 : Nat := 14757381188654776320
def w159 : Nat := 3689345297163694080
def w160 : Nat := 14757395255531667456
def w161 : Nat := 18374950366740541440
def w162 : Nat := 18422812838053214890
def w163 : Nat := 18446593444911478528
def w164 : Nat := 67007459837742830
def w165 : Nat := 15924971278159633664
def w166 : Nat := 18446691301446373376
def w167 : Nat := 18446728830870614562
def w168 : Nat := 18374723867345166848
def w169 : Nat := 18374738160996331264
def w170 : Nat := 229591771828432
def w171 : Nat := 17447774138291909154
def w172 : Nat := 266227842871842
def w173 : Nat := 15987162954376007680
def w174 : Nat := 2450224279673958912
def w175 : Nat := 18446649515709562880
def w176 : Nat := 4294945280
def w177 : Nat := 18446744072850558156
def w178 : Nat := 18446744072850540544
def w179 : Nat := 3689424456846934016
def w180 : Nat := 13889330983255199984
def w181 : Nat := 14757319616862595584
def w182 : Nat := 3675143635608845226
def w183 : Nat := 12297679118747181568
def w184 : Nat := 18446518678120772352
def w185 : Nat := 14771675569963632810
def w186 : Nat := 14699898721613621930
def w187 : Nat := 14757320200119158920
def w188 : Nat := 3675068138673698560
def w189 : Nat := 3689423872731381760
def w190 : Nat := 18432388337937189000
def w191 : Nat := 864705422307626240
def w192 : Nat := 17578660895846036210
def w193 : Nat := 18446729724223812338
def w194 : Nat := 267121196069618
def w195 : Nat := 3689330049170800640
def w196 : Nat := 858989090
def w197 : Nat := 14699898720741263360
def w198 : Nat := 3674974680185315840
def w199 : Nat := 18446740556131335372
def w200 : Nat := 14070312864972
def w201 : Nat := 18446650245854003200
def w202 : Nat := 18446725308138441932
def w203 : Nat := 17577816462325773040
def w204 : Nat := 18446499986423095808
def w205 : Nat := 14700010870927322624
def w206 : Nat := 922128439283814126
def w207 : Nat := 18216203169943057476
def w208 : Nat := 12297817657212313600
def w209 : Nat := 11725260720810
def w210 : Nat := 3674990073348108288
def w211 : Nat := 18374966855136706560
def w212 : Nat := 18432385332315749580
def w213 : Nat := 130841883735808
def w214 : Nat := 8574984534393648896
def w215 : Nat := 8608480565726806016
def w216 : Nat := 18446724286795214336
def w217 : Nat := 261683767471616
def w218 : Nat := 18374705175647490304
def w219 : Nat := 262705969688302
def w220 : Nat := 18446479095702163200
def w221 : Nat := 14988208261797302272
def w222 : Nat := 18446705595097537792
def w223 : Nat := 242992069795072
def w224 : Nat := 2459795468266435314
def w225 : Nat := 18446668211702184704
def w226 : Nat := 205608674441984
def w227 : Nat := 12250053549240676044
def w228 : Nat := 18446556061516125440
def w229 : Nat := 6125139362893061580
def w230 : Nat := 3746770585305219072
def w231 : Nat := 9838263506551089834
def w232 : Nat := 18446744072850540680
def w233 : Nat := 18374779942438196480
def w234 : Nat := 14700011601071763114
def w235 : Nat := 14757432788391882478
def w236 : Nat := 3675142905464404736
def w237 : Nat := 3689498931579846656
def w238 : Nat := 14757245141270676548
def w239 : Nat := 6148839559373590784
def w240 : Nat := 18374742559042843392
def w241 : Nat := 13527612320434006698
def w242 : Nat := 18446612720724716202
def w243 : Nat := 18446518897164091392
def w244 : Nat := 6124983455580180480
def w245 : Nat := 18446537661876225092
def w246 : Nat := 18446686903399861248
def w247 : Nat := 18446518892869189632

def s0_T : Nat := 8680820740569200760
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,32,64]
def s0_QM : List Nat := [2,4,128]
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
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 6365935209750747224
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,64]
def s1_QM : List Nat := [1,2,4,32,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w2,w5],[w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w0,w2,w1],[w3,w2,w1],[w2,w1,w7],[w8,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8970181431921507452
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64]
def s2_QM : List Nat := [1,2,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_1 : List (List Nat) := [[w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w4,w1],[w10,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 8391460049216894068
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,64]
def s3_QM : List Nat := [1,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 4 2 4 85 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 15625477333024561368
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [2,4,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 2292367189078974416
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,3,[1,3,0],true)]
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
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[(3,0,1),(3,3,2)]),(2,[]),(3,[]),(1,[]),(0,[]),(0,[(2,0,1)]),(1,[(3,0,1)]),(0,[(1,1,2)]),(1,[(3,0,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[4,6,7,8,9,11,12],[0,2,5,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,64,128,256,512,2048,4096]
def s5_QM : List Nat := [1,4,32,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 10 10 63 7 6 64 69810262081 4398046511103 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[4,2,3,5,0,1,10,11,6,7,12,13,8,9,14,15],[16]]
def s5_d_3 : List (List Nat) := [[w2,w4,w1,w11],[w2,w4,w12,w1],[w13,w2,w1,w11],[w13,w2,w12,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 4 [21588]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w2,w14,w1,w15],[w13,w2,w4,w1,w15],[w13,w2,w1,w15],[w2,w4,w1,w15,w16],[w17,w2,w4,w1,w15],[w2,w4,w18,w1,w15],[w19,w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 23 [1770363761914356241,185138809761]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 7 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 7) (nx := s5_x_4) (decHints s5_P 22 [12038791535448163072,41447696568497]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 1446803456761533460
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,16]
def s6_QM : List Nat := [1,8,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w20,w21],[w10,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w4,w21],[w10,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12306]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1243012464019247424
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[6,8,12],[0,2,4,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [64,256,4096]
def s7_QM : List Nat := [1,4,16,128,512,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 3 8 256 65793 16777215 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2016]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 6301757935793231732
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,4,5,8,9,12],[0,1,3,7,11,13])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32,256,512,4096]
def s8_QM : List Nat := [1,2,8,128,2048,8192]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 63 6 6 64 1090785345 68719476735 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,2,0,4,3]]
def s8_d_4 : List (List Nat) := [[w2,w4,w1,w15,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [2]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 1 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (decHints s8_P 10 [1164562671735264]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 15336116641672254676
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,128]
def s9_QM : List Nat := [1,8,32]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 3 3 8 73 511 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 15312472382845801600
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[7,10,12,14,15],[2,3,4,5,6,8,11,13])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,1024,4096,16384,32768]
def s10_QM : List Nat := [4,8,16,32,64,256,2048,8192]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 3 3 255 5 8 256 4311810305 1099511627775 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,4,6,3,7,8,9,10,5]]
def s10_d_2 : List (List Nat) := [[w24,w9,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w25,w2,w4,w1],[w24,w0,w4,w1],[w9,w2,w1,w15],[w10,w24,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 1) (nx := s10_x_2) (decHints s10_P 2 [53]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w2,w4,w1,w15],[w10,w2,w4,w1,w15],[w24,w2,w4,w1],[w2,w14,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 13 [447789000041312]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 23 [1302845277088395541,538972176]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 8629028554568398784
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,128,512,1024,4096,16384]
def s11_QM : List Nat := [2,4,8,16,2048,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 6 6 64 1090785345 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 6221254864074593878
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16]
def s12_QM : List Nat := [1,8,32]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,3,1,2,5]]
def s12_d_1 : List (List Nat) := [[w2,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w2,w4,w7],[w2,w7],[w8,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 3 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 3) (nx := s12_x_2) (decHints s12_P 5 [274960]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6293876516184414040
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[3,6,9,10,12],[1,2,11,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,512,1024,4096]
def s13_QM : List Nat := [2,4,2048,8192]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 15 5 4 16 69905 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 9 [1093112430468064]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 18253367814021774672
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,6,8,11,13],[0,2,3,5,7,9])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,64,256,2048,8192]
def s14_QM : List Nat := [1,4,8,32,128,512]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 63 5 6 64 17043521 1073741823 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [992]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 6746495185147944352
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,4,[3,1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,7,8,11,12],[0,1,3,4,6,9,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,128,256,2048,4096]
def s15_QM : List Nat := [1,2,8,16,64,512,8192,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 6 6 255 5 8 256 4311810305 1099511627775 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,3,2,6,0,4,5,7,8,9]]
def s15_d_3 : List (List Nat) := [[w26,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [4]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w4,w18,w1,w15],[w2,w4,w1,w15,w23],[w19,w2,w4,w1,w15],[w27,w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 12 [2619932480288]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 18 [144152436147347472,9990942]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 15564677810327967744
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2048,4096,16384]
def s16_QM : List Nat := [8,64,256,512,1024,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 63 3 6 64 4161 262143 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 2301374525774766064
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,5,6,8,9,10,12],[0,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,256,512,1024,4096]
def s17_QM : List Nat := [1,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 7 7 3 8 299593 2097151 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 2296818218307678208
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,20,21),(1,21,23),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (17361641481138401520,6,[0,1,4,3],false) := mkSlice (w := 4) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (18446462603027742720,4,[1,3,0,2],true) := mkSlice (w := 16) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(17361641481138401520,6,[0,1,4,3],false),(12297829382473034410,6,[2,1,3,4],false),(3674993371882992384,4,[0,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(5787213827046133840,4,[1,3,4],false),(6124988953138320640,4,[1,2,4],false),(18446462603027742720,4,[1,3,0,2],true),(18374966859414961920,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(0,1,2),(0,0,2)]),(4,[]),(3,[(2,0,1)]),(5,[]),(6,[]),(3,[(0,0,2)]),(7,[]),(8,[]),(3,[(0,1,2)]),(3,[(3,1,2)]),(9,[]),(4,[(0,2,3)]),(3,[(0,2,3)]),(3,[]),(10,[]),(3,[(3,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[12,13,15,17,18,20,22,23,24,27,28],[1,4,5,7,8,9,21,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4096,8192,32768,131072,262144,1048576,4194304,8388608,16777216,134217728,268435456]
def s18_QM : List Nat := [2,16,32,128,256,512,2097152,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 19 19 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,6,7,4,16,8,17,0,13,9,10,12,3,5,11,2],[15,18,19,20,14,21,22,23,24]]
def s18_d_5 : List (List Nat) := [[w28,w29,w1,w15,w30],[w31,w2,w1,w32,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 12 [12803735626106751751,1]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 2 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w3,w4,w1,w15,w30],[w28,w4,w1,w15,w30],[w2,w29,w1,w15,w30],[w31,w2,w1,w15,w30],[w2,w4,w1,w32,w15,w30],[w33,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 2) (nx := s18_x_5) (decHints s18_P 195 [2823196083011584819,16225079872843554862,4492092169243452081,506461926532002281,16293645105121134519,8105197167451323251,16229583541232657008,13321680759139972017,3315968886263841024,12758892022359326737,10635736577593619424,6596384913278213027,4077590439238780340,4936544494560057907,7717101279585396843,7037411623265]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 6 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 6) (nx := s18_x_6) (decHints s18_P 29 [2177691507035189731,5453895068113314788,1840696190]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 2098096884703686656
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18374966859414961920,6,[0,1,4,2],false) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(18374966859414961920,6,[0,1,4,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[12,15,18,20,24,27],[2,4,7,8,11,21,22,25,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4096,32768,262144,1048576,16777216,134217728]
def s19_QM : List Nat := [4,16,128,256,2048,2097152,4194304,33554432,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 6 9 512 35253226045953 18014398509481983 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [135136]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 3819110759015658752
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[8,10,13],[0,5,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [256,1024,8192]
def s20_QM : List Nat := [1,32,512,2048,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 63 3 6 64 4161 262143 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 16127636353814945744
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s21_B s4_B s4_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,128,256,512]
def s21_QM : List Nat := [1,2,4,32]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 2094205781771558160
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[1,2,0],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,8,11],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,256,2048]
def s22_QM : List Nat := [1,8,32,64,512,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 2 2 63 3 6 64 4161 262143 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[2,0,1,3]]
def s22_d_3 : List (List Nat) := [[w4,w20,w1,w15],[w27,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 2 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 2) (nx := s22_x_3) (decHints s22_P 4 [12816]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 8160647046387233088
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(18374966859414961920,4,[2,0,1],true),(6148914691236517205,3,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,8,12,13,14],[0,2,4,5,7,9,10,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,256,4096,8192,16384]
def s23_QM : List Nat := [1,4,16,32,128,512,1024,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 255 5 8 256 4311810305 1099511627775 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,2,0,3,4,6,8,5,7,10,9]]
def s23_d_2 : List (List Nat) := [[w17,w2,w34],[w17,w35,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w17,w2,w20,w1],[w2,w4,w34,w15],[w2,w36,w4,w1],[w17,w10,w2,w1],[w37,w2,w4,w1],[w17,w2,w14,w1],[w35,w4,w1,w15],[w13,w17,w2,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [17459]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 8 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w2,w4,w20,w1,w15],[w10,w2,w4,w1,w15],[w22,w2,w4,w1,w15],[w2,w14,w4,w1,w15],[w13,w2,w4,w1,w15],[w17,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 19 [3461326822612337219,2405]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 6 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 6) (nx := s23_x_4) (decHints s23_P 23 [9377902904773525809,538993376]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 9182979761359585136
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s24_QM : List Nat := [1,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 3 7 2 4 5461 16383 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 3888635078279378176
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (18446462603027742720,6,[2,1,3,0],true) := mkSlice (w := 16) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (280375465148160,3,[2,1,0],true) := mkSlice (w := 8) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(217020518514230019,3,[0,3,4],false),(18446462603027742720,6,[2,1,3,0],true),(14757395258967641292,5,[0,2,3,4],false),(11574427654092267680,3,[1,3,4],false),(12297829382473034410,6,[1,3,2,4],false),(5787213827046133840,3,[1,3,4],false),(281470681808895,4,[0,1,2,3],false),(18374966859414961920,3,[2,1,0],true),(280375465148160,3,[2,1,0],true),(6148914691236517205,4,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,0,3),(3,0,2)]),(1,[(3,0,3),(0,0,2)]),(2,[(2,0,1)]),(3,[]),(4,[]),(1,[(3,0,3)]),(4,[(3,0,2)]),(1,[(3,0,3),(0,0,1)]),(1,[(3,0,3),(3,0,1)]),(4,[(3,1,2)]),(4,[(3,1,3)]),(5,[]),(1,[(0,0,1),(3,4,3)]),(1,[]),(6,[]),(2,[]),(7,[]),(1,[(3,0,1),(3,4,2)]),(1,[(3,1,2)]),(1,[(0,0,2),(3,4,3)]),(1,[(3,0,2)]),(8,[]),(1,[(3,0,2),(3,4,1)]),(1,[(0,0,2)]),(2,[(3,2,3)]),(9,[]),(4,[(0,0,2)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(4,[(0,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[8,10,12,13,16,17,18,21,23,26,29],[0,1,2,4,5,7,9,11,14,15,19,25,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [256,1024,4096,8192,65536,131072,262144,2097152,8388608,67108864,536870912]
def s25_QM : List Nat := [1,2,4,16,32,128,512,2048,16384,32768,524288,33554432,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 32 32 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,5,16,14,4,11,26,3,15,17,6,35,36,22,32,25],[34,38,41,37,39,33,40,42,44,46,43,45,21,47,24,49],[1,2,12,48,54,7,8,9,10,13,18,19,20,23,27,28],[29,30,31,50,51,52,53,55,56,57]]
def s25_d_3 : List (List Nat) := [[w38,w39,w37,w4],[w39,w4,w40,w41],[w39,w42,w15,w41],[w38,w39,w42,w15],[w38,w39,w43,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 5 = s25_d_3.length := rfl
def s25_d_4_0 : List (List Nat) := [[w38,w39,w4,w1,w44],[w39,w45,w4,w1,w15],[w38,w39,w4,w1,w46],[w39,w37,w4,w15,w30],[w38,w39,w14,w4,w15],[w39,w4,w40,w15,w30],[w38,w39,w8,w4,w15],[w38,w39,w4,w18,w15],[w39,w42,w15,w30],[w38,w39,w27,w4,w15],[w38,w39,w4,w47,w15],[w38,w39,w4,w48,w15],[w38,w49,w4,w1,w15],[w38,w37,w2,w4,w1],[w38,w50,w4,w1,w15],[w38,w2,w42,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_0 : LevelN true s25_T 4 s25_d_4_0 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 12 [13168725102825812912,11776432]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4_1 : List (List Nat) := [[w38,w2,w43,w1,w15],[w38,w51,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4_1 : LevelN true s25_T 4 s25_d_4_1 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 1 [27]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_d_4 : List (List Nat) := (s25_d_4_0 ++ s25_d_4_1)
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := (LevelN_append s25_l_4_0 s25_l_4_1)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 18 = s25_d_4.length := rfl
def s25_d_5_0 : List (List Nat) := [[w39,w4,w1,w15,w44,w30],[w39,w4,w1,w46,w15,w30],[w39,w14,w4,w15,w30],[w39,w8,w4,w15,w30],[w39,w4,w18,w15,w30],[w39,w27,w4,w15,w30],[w38,w39,w4,w1,w15],[w49,w4,w1,w15,w30],[w37,w2,w4,w1,w15,w30],[w27,w2,w14,w4,w15,w30],[w38,w2,w14,w4,w1,w15],[w2,w4,w1,w40,w15,w30],[w38,w8,w2,w4,w1,w15],[w52,w2,w4,w1,w15],[w38,w2,w53,w4,w1,w15],[w50,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_0 : LevelN true s25_T 5 s25_d_5_0 := levelStep_fast (nl := 18) (nx := s25_x_4) (decHints s25_P 107 [14247905159537558640,13530784089454440458,7767707199727497489,4904872357346271452,14662414458974569536,11199074977038314235,829521869412503931,4084985983506301452,14988279520458883016,3761]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5_1 : List (List Nat) := [[w54,w2,w4,w1,w15],[w38,w2,w4,w18,w1,w15],[w55,w4,w1,w15,w30],[w2,w56,w1,w15,w30],[w2,w42,w1,w15,w30],[w2,w4,w1,w57,w15],[w38,w27,w2,w4,w1,w15],[w38,w2,w58,w4,w1,w15],[w38,w2,w4,w1,w47,w15],[w38,w2,w4,w48,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5_1 : LevelN true s25_T 5 s25_d_5_1 := levelStep_fast (nl := 18) (nx := s25_x_4) (decHints s25_P 41 [3098786325480603699,15830223100067184793,13236858531148481218,1079317412044]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_d_5 : List (List Nat) := (s25_d_5_0 ++ s25_d_5_1)
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := (LevelN_append s25_l_5_0 s25_l_5_1)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 26 = s25_d_5.length := rfl
def s25_d_6_0 : List (List Nat) := [[w39,w4,w1,w15,w30],[w2,w14,w4,w1,w15,w30],[w8,w2,w4,w1,w15,w30],[w2,w53,w4,w1,w15,w30],[w59,w2,w4,w1,w15,w30],[w2,w4,w18,w1,w15,w30],[w2,w4,w1,w15,w23,w30],[w19,w2,w4,w1,w15,w30],[w27,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 26) (nx := s25_x_5) (decHints s25_P 293 [7668141681699522166,506381209933667082,12964185509835578119,4395548531019022694,3678227219444008368,14649500411428471336,3529417688484962582,4620730738701238403,16149908401560148829,2450534891997102625,16150015014817570848,10529981077906457121,12717321003301142889,9237780055176905217,4921374721204990092,307373630044509718,10187161119210310032,3676063237985673728,2468079345485950472,9526015086373294146,14028783516044616893,10230849]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w38,w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 26) (nx := s25_x_5) (decHints s25_P 30 [4528613022315020773,15801947117443212595,705258389303454539]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (s25_d_6_0 ++ s25_d_6_1)
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append s25_l_6_0 s25_l_6_1)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 10 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (decHints s25_P 24 [803244557911438817,13518516951816806834,505571]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 3896799038016861716
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (18374966859414961920,4,[1,0,2],false) := mkSlice (w := 8) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,0,2],false),(1085102592571150095,4,[0,3,1],false),(3689348814741910323,3,[0,3,2],false)]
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
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(1,1,2)]),(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(0,[(1,0,2)]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,9,10,12,13],[0,1,3,5,6,7,8,11,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,512,1024,4096,8192]
def s26_QM : List Nat := [1,2,8,32,64,128,256,2048,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 8 8 511 5 9 512 68853957121 35184372088831 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[5,3,1,7,6,4,8,10,9,0,2]]
def s26_d_3 : List (List Nat) := [[w4,w20,w21,w15],[w2,w4,w5,w15],[w3,w4,w21,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 3 [553]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 3 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w2,w4,w20,w1,w15],[w3,w2,w4,w1,w15],[w2,w4,w21,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 3) (nx := s26_x_3) (decHints s26_P 22 [2612095924197413286,2376228]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 26 [3553868971205736547,32989967888432]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 18167798115411754016
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[5,10,12],[1,3,4,7,8])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [32,1024,4096]
def s27_QM : List Nat := [2,8,16,128,256]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 3834592758911677900
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (23925738098196565,4,[2,1,4],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (12297829382473034410,6,[3,1,4,2],false) := mkSlice (w := 1) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (281470681808895,6,[0,2,3,1],false) := mkSlice (w := 0) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (280375465148160,3,[2,1,0],true) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,6,[0,3,1,4],false),(23925738098196565,4,[2,1,4],false),(12297829382473034410,6,[3,1,4,2],false),(71777214294589695,5,[0,2,1,4],false),(18374966859414961920,3,[2,1,0],true),(11574427654092267680,4,[1,3,4],false),(281470681808895,6,[0,2,3,1],false),(18446462603027742720,4,[3,2,0,1],true),(280375465148160,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(1,1,3)]),(1,[]),(2,[(1,0,2),(1,0,1)]),(3,[]),(4,[]),(5,[(1,1,2)]),(6,[]),(7,[]),(0,[(1,1,3)]),(3,[(3,1,3)]),(0,[(1,1,2)]),(2,[]),(2,[(1,0,1)]),(8,[]),(0,[]),(5,[]),(0,[(3,1,2)]),(2,[(1,0,2)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,6,7,8,10,12,13,16,17,18,20,28],[0,1,4,9,11,14,15,19,22,23,25,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,64,128,256,1024,4096,8192,65536,131072,262144,1048576,268435456]
def s28_QM : List Nat := [1,2,16,512,2048,16384,32768,524288,4194304,8388608,33554432,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 18 18 4095 12 12 4096 (ofL [281543712968705,281543712968705,4097]) (ofL [1152921504606846975,1152921504606846975,16777215]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,11,14,6,1,17,8,4,7,0,5,13,18,16,2,10],[19,20,9,12,15,21]]
def s28_d_5 : List (List Nat) := [[w2,w4,w1,w16,w41],[w2,w60,w4,w1,w15,w41],[w61,w2,w4,w1,w15,w41],[w62,w2,w4,w15,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 42 [10912232427107331657,12047277451034339225,38134879458060138]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 4 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w2,w4,w1,w15,w16,w30],[w59,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 4) (nx := s28_x_5) (decHints s28_P 95 [12684829851988911179,698262632409464832,1243987661852553227,3114383181347430404,6223501757771854516,12682671043589984736,1689311709429761,806007526]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 3 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 3) (nx := s28_x_6) (decHints s28_P 21 [410302684615222753,897661861241315]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 375827385292371204
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (280375465148160,3,[2,1,0],true) := mkSlice (w := 8) s29_B s4_B s4_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(4222189076152335,3,[0,1,4],false),(5787213827046133840,4,[1,3,4],false),(281470681808895,5,[0,2,1,3],false),(6148914691236517205,6,[2,1,3,4],false),(11574427654092267680,4,[1,3,4],false),(280375465148160,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,1,2)]),(1,[]),(2,[]),(0,[(1,0,1),(2,1,3)]),(3,[(1,0,1)]),(0,[(1,0,1)]),(4,[]),(5,[]),(0,[]),(0,[(0,1,2)]),(3,[]),(0,[(2,1,2)]),(6,[]),(0,[(2,1,3)]),(4,[(1,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,8,10,12,13,16,17,18,20,21,24],[0,1,3,5,6,9,14,15,22,23,25,28,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,256,1024,4096,8192,65536,131072,262144,1048576,2097152,16777216]
def s29_QM : List Nat := [1,2,8,32,64,512,16384,32768,4194304,8388608,33554432,268435456,536870912]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 17 17 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,1,6,8,10,5,7,17,12,0,4,9,11,3,18,19],[13,15,20,14,16,21,22]]
def s29_d_4 : List (List Nat) := [[w4,w21,w15,w30,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w4,w18,w21,w15,w30],[w64,w4,w21,w15,w30],[w4,w1,w21,w15,w30,w41],[w2,w4,w1,w15,w30,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 30 [1237107811437582617,79404715731845392,7]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 4 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w4,w1,w21,w15,w30],[w2,w4,w18,w1,w15,w30],[w19,w2,w4,w1,w15,w30],[w64,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w30,w41],[w33,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 4) (nx := s29_x_5) (decHints s29_P 169 [505004171592749792,6990326917926763358,77417919499207170,4718435403624919307,1275400504483119360,1950533645261340691,12907879894616113435,12683176551740621589,2933167238141991701,1471331501058262566,3609108565211742465,12790526493931344664,4461641]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 6 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 6) (nx := s29_x_6) (decHints s29_P 19 [337835797675930594,5204078525188]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 9205498103099064256
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,1024,2048,4096,8192,16384]
def s30_QM : List Nat := [4,8,16,32,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 7 5 32 1108378657 34359738367 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2272]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 8610732681077946304
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s31_B s13_B s13_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[6,9,10,12,14,17,18,19,20,21,22],[1,2,4,11,23,27])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,512,1024,4096,16384,131072,262144,524288,1048576,2097152,4194304]
def s31_QM : List Nat := [2,4,16,2048,8388608,134217728]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 11 6 64 1171221845949812801 (ofL [1152921504606846975,63]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_6 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [126944]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 7079766642892235328
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (17361641481138401520,4,[0,3,1],false) := mkSlice (w := 4) s32_B s1_B s1_L (by decide +kernel)
def s32_Z : List SliceD := [(17361641481138401520,4,[0,3,1],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[6,9,13,14],[1,2,4,5,7,8,10,11,12,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [64,512,8192,16384]
def s32_QM : List Nat := [2,4,16,32,128,256,1024,2048,4096,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 1023 4 10 1024 1074791425 1099511627775 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 17285079119224172512
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s33_B s4_B s4_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,64,256,512]
def s33_QM : List Nat := [1,2,8,16]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 15 4 4 16 4369 65535 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 6292750599097440084
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[2,4,8,9],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,16,256,512]
def s34_QM : List Nat := [1,2,8,32]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 15 4 4 16 4369 65535 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 6297177009573597472
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (67555025218437360,4,[1,4,0],false) := mkSlice (w := 4) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (3689348814741910323,6,[0,4,2,3],false) := mkSlice (w := 0) s35_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (2459565876494606882,4,[3,4,2],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (1080880403494997760,4,[4,0,1],true) := mkSlice (w := 8) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s35_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (18446462603027742720,6,[0,2,1,3],false) := mkSlice (w := 16) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (12297829382473034410,5,[1,3,4,2],false) := mkSlice (w := 1) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (71776119077928960,4,[0,2,1],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(67555025218437360,4,[1,4,0],false),(264913582878960,4,[1,0,3],false),(56294136361779,4,[0,2,3],false),(12297641735351828480,4,[1,2,3],false),(5787213827046133840,3,[1,4,3],false),(3689348814741910323,6,[0,4,2,3],false),(2459565876494606882,4,[3,4,2],false),(1080880403494997760,4,[4,0,1],true),(1085102592571150095,6,[0,1,4,3],false),(18446462603027742720,6,[0,2,1,3],false),(17361641481138401520,6,[1,0,3,4],false),(3689292520605548544,4,[0,2,3],false),(12297829382473034410,5,[1,3,4,2],false),(71776119077928960,4,[0,2,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(3,0,2)]),(2,[(2,0,1)]),(2,[(0,0,1)]),(3,[(3,0,2),(3,0,1)]),(1,[]),(4,[]),(5,[(0,0,2)]),(6,[]),(7,[]),(3,[(1,0,2),(1,0,1)]),(8,[]),(0,[]),(9,[(2,0,1),(1,4,2)]),(10,[]),(6,[(2,1,2)]),(3,[(3,0,1)]),(11,[(0,0,1)]),(11,[(2,0,1)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(9,[]),(9,[(0,0,1),(1,4,2)]),(3,[(1,0,1)]),(9,[(0,0,1),(3,2,3)]),(12,[]),(3,[]),(8,[(3,1,3)]),(8,[(3,1,2)]),(10,[(1,0,2)]),(5,[]),(13,[]),(2,[]),(9,[(1,1,2)]),(9,[(3,2,3)]),(9,[(3,2,3),(1,2,3)]),(9,[(1,2,3)]),(5,[(3,1,3)]),(8,[(1,0,1)]),(10,[(1,0,1)]),(8,[(2,0,1)]),(9,[(2,1,2)]),(11,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[5,8,12,18,21,22,24,25,26,28,30],[0,1,2,4,6,7,9,10,11,13,14,16,17,19,20,23,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [32,256,4096,262144,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s35_QM : List Nat := [1,2,4,16,64,128,512,1024,2048,8192,16384,65536,131072,524288,1048576,8388608,134217728,536870912,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 43 43 524287 11 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,536870911]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[8,9,25,30,21,12,26,7,11,3,14,5,32,17,2,27],[13,18,6,31,1,4,46,24,34,0,43,45,16,47,28,36],[44,52,22,48,49,50,29,51,53,54,55,57,58,67,33,56],[37,61,10,15,38,39,40,59,60,62,63,41,19,20,23,35],[64,65,66,68,69,70,71,72,73,42,74]]
def s35_d_4 : List (List Nat) := [[w17,w2,w65,w66],[w67,w17,w2,w66],[w2,w4,w65,w15,w68],[w69,w2,w4,w65,w15],[w70,w2,w4,w15,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 13 [13381015526268705771,3081813689]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 5 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w2,w72,w16,w30],[w2,w4,w73,w72,w15,w30],[w74,w2,w4,w72,w15,w30],[w17,w2,w66,w30],[w2,w4,w66,w15,w68,w30],[w69,w2,w4,w66,w15,w30],[w2,w4,w65,w66,w15],[w67,w2,w4,w66,w15],[w39,w2,w4,w75,w16],[w76,w39,w2,w4,w16],[w2,w4,w77,w78,w1,w15],[w6,w2,w4,w15,w71,w30],[w6,w2,w4,w15,w79],[w70,w6,w2,w4,w15],[w80,w81,w2,w4,w15,w30],[w17,w82,w83,w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 5) (nx := s35_x_4) (decHints s35_P 128 [15553495867403038839,6796459732526948759,6464295743589561824,15256987218729438293,16950207503546422200,796675043015461883,795777098766310158,1419673014543257195,1420523604798976527,5965385762350197521,3110748379673201418,835747111427575675,11064635758645909771,203]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 16 = s35_d_5.length := rfl
def s35_d_6_0 : List (List Nat) := [[w2,w4,w84,w1,w15],[w2,w4,w72,w15,w30],[w85,w86,w2,w4,w15,w30],[w85,w2,w4,w16,w30],[w17,w85,w2,w4,w15,w30],[w17,w85,w2,w4,w30],[w31,w85,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 16) (nx := s35_x_5) (decHints s35_P 194 [8205758524240695266,9837515775779762206,10430642151711512439,2425373219324787836,136834703232786688,8176004748066034210,6773697408306112507,2452229255218491767,4474168009213572880,12762270708056682976,11294105862431315124,5445216210296177840,38628600435311079,8586976456405455394,537748528595169340]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w85,w2,w4,w32,w15,w30],[w2,w4,w66,w15,w30],[w87,w39,w2,w4,w15,w30],[w39,w2,w4,w15,w16,w30],[w39,w2,w4,w16,w30],[w39,w17,w2,w4,w30],[w2,w4,w78,w1,w15,w30],[w13,w86,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 16) (nx := s35_x_5) (decHints s35_P 236 [7360612495844186465,16147144187778799511,13064391296155123844,11244178488213319179,9947138438051158875,6995885801672286632,8142545652774084875,2315659836015056128,797508013077631456,1248588297671151883,12817345558122771900,8408253839360859331,5971806442904814848,5787934968908881488,3470211016939613701,9891183791724830771,216225631955845505,68873300880]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w86,w2,w4,w1,w16,w30],[w2,w4,w88,w1,w15,w30],[w2,w4,w1,w15,w89],[w87,w2,w4,w7,w15,w30],[w87,w17,w2,w4,w1,w30],[w87,w31,w2,w4,w1,w15,w30],[w6,w2,w4,w15,w30],[w81,w2,w4,w15,w30],[w90,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 16) (nx := s35_x_5) (decHints s35_P 220 [3110738305376846593,216173954639994889,9223671177032052227,7607786153963436202,6968918968654239259,783941421309692689,4407635353530347523,1288049147466791185,13335681637587025968,12291608897187222049,3140552570171787130,13105563144826727420,38431415340623618,2025558859723770378,3463580459314700347,5269267845957190400,12949077307162772]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w17,w2,w1,w16,w30],[w2,w4,w1,w15,w75],[w90,w2,w4,w1,w16,w30],[w2,w4,w1,w75,w16],[w76,w2,w4,w1,w16],[w83,w2,w4,w1,w15,w30],[w17,w83,w2,w4,w1,w30],[w91,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 16) (nx := s35_x_5) (decHints s35_P 221 [77094676684951557,16214101058363854929,10583752823195507611,16797122660992092939,2167076052139744785,2162026890761779456,2168794500767489537,1232647200565858764,14029024542512455313,2167569603234153140,7790684977583272219,3482093793129649377,13345012458241819392,7927775707516322888,1536061737437298693,16148661266129139897,2470411875684923027,5973556930645607956,1622481691]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ s35_d_6_1) ++ (s35_d_6_2 ++ s35_d_6_3))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 s35_l_6_1) (LevelN_append s35_l_6_2 s35_l_6_3))
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 32 = s35_d_6.length := rfl
def s35_d_7_0 : List (List Nat) := [[w2,w4,w20,w1,w15,w30],[w3,w2,w4,w1,w15,w30],[w85,w2,w4,w15,w30],[w39,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 32) (nx := s35_x_6) (decHints s35_P 188 [3683423937148166627,9415376052435476018,2468811943575691858,3883982621387858500,9271223472372068894,289357031973847120,2314852408350618416,8916527135542325280,1974295291139685309,896259956369033864,10100584066343658002,14603071420268922727,7089347670143176364,5814253755741035522,2918]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w86,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w92,w30],[w87,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 32) (nx := s35_x_6) (decHints s35_P 190 [11925866431181422865,816387818793370021,1230083397242658848,15060266974676657698,6131138626284705025,2533803166426603873,11710065046794019618,2441268902414688898,2076494027949351974,16222572900313993985,1297614832611365953,2748904285204300065,6984256262339849488,10362832]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_2 : List (List Nat) := [[w24,w2,w4,w1,w15,w30],[w28,w2,w4,w1,w15,w30],[w93,w2,w4,w1,w15,w30],[w2,w4,w7,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_2 : LevelN true s35_T 7 s35_d_7_2 := levelStep_fast (nl := 32) (nx := s35_x_6) (decHints s35_P 196 [12259504287486456290,2604244027415470754,1598247766178520614,51340803250938214,7017001193556306019,7360678509190070854,12685244879681512034,4630177261840695728,2459004055077128990,2461360313973483555,5251762186753483297,4746987720102915650,1126431100893399854,3475935245143187109,3188400625017731]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_3 : List (List Nat) := [[w13,w2,w4,w15,w30],[w2,w4,w1,w15,w16,w30],[w2,w4,w1,w16,w30],[w17,w2,w4,w1,w15,w30],[w17,w2,w4,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_3 : LevelN true s35_T 7 s35_d_7_3 := levelStep_fast (nl := 32) (nx := s35_x_6) (decHints s35_P 234 [15124071076950242024,1981073666676031744,1214863665190207729,1234110478290059293,3687633232291961632,16258418660536819249,12817609650668122929,1288892902403047664,1945846474278158523,14042538316803540160,1949860838481050651,6346438019362332757,13061922526491843162,1154417205539053104,3249315304099741933,1519143201113052387,1080953732660401493,13104160678551432509,121874612820319793,93137632375003]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_4 : List (List Nat) := [[w31,w2,w4,w1,w15,w30],[w2,w4,w1,w32,w15,w30],[w38,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_4 : LevelN true s35_T 7 s35_d_7_4 := levelStep_fast (nl := 32) (nx := s35_x_6) (decHints s35_P 171 [10611572479988203705,1806706065986396856,49733780974220587,3696578995720016011,1975213543565341635,17362826102448761878,1825383584490394918,1274964630560127259,12214225638382416981,2387437003703468513,11637636861640513713,16240462478346322337,6778112129593381041,208312253732217883]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := ((s35_d_7_0 ++ s35_d_7_1) ++ (s35_d_7_2 ++ (s35_d_7_3 ++ s35_d_7_4)))
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append (LevelN_append s35_l_7_0 s35_l_7_1) (LevelN_append s35_l_7_2 (LevelN_append s35_l_7_3 s35_l_7_4)))
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 19 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 19) (nx := s35_x_7) (decHints s35_P 46 [3209864359148113843,15898670152295423116,4836036095609400451,15298123797812120787,6]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 2238323168904224528
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s36_B s3_B s3_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [16,256,512,4096]
def s36_QM : List Nat := [1,32,64,8192,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 31 4 5 32 33825 1048575 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 6179032973313070528
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,128,1024,16384]
def s37_QM : List Nat := [4,16,2048,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 15 4 4 16 4369 65535 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_3 : List (List Nat) := [[w2,w4,w1,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 6139369895218080868
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (868082074056920076,4,[3,0,4],true) := mkSlice (w := 2) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (187647121205930,4,[1,3,2],false) := mkSlice (w := 1) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (18374966859414961920,6,[0,2,4,1],false) := mkSlice (w := 8) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (18446462603027742720,3,[3,0,1],true) := mkSlice (w := 16) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s38_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (281470681808895,6,[0,3,2,1],false) := mkSlice (w := 0) s38_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (3472328296227680304,4,[3,0,4],false) := mkSlice (w := 4) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (1085086035472220160,3,[3,0,1],true) := mkSlice (w := 16) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (12249977906276641280,4,[4,1,2],false) := mkSlice (w := 9) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (67555025218437360,4,[1,0,4],false) := mkSlice (w := 4) s38_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_12 : SliceProp true s38_R s38_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_13 : SliceProp true s38_R s38_T (17361376567555522560,3,[3,0,1],true) := mkSlice (w := 20) s38_B s4_B s4_L (by decide +kernel)
def s38_Z : List SliceD := [(868082074056920076,4,[3,0,4],true),(187647121205930,4,[1,3,2],false),(1095216660735,4,[0,2,1],false),(18374966859414961920,6,[0,2,4,1],false),(18446462603027742720,3,[3,0,1],true),(17294086455919964160,4,[0,1,4],false),(280375465148160,4,[0,2,1],false),(281470681808895,6,[0,3,2,1],false),(3472328296227680304,4,[3,0,4],false),(1085086035472220160,3,[3,0,1],true),(12249977906276641280,4,[4,1,2],false),(67555025218437360,4,[1,0,4],false),(3674993371882992384,4,[0,2,4],false),(17361376567555522560,3,[3,0,1],true)]
set_option maxRecDepth 16384 in
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_13
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[(0,0,1),(1,4,2)]),(2,[(2,0,1)]),(4,[]),(3,[(2,0,1),(1,4,2)]),(5,[]),(6,[(2,0,1)]),(3,[(2,1,2),(3,4,0)]),(3,[(2,0,1),(2,4,2)]),(7,[]),(8,[]),(3,[(1,1,2),(0,4,0)]),(2,[]),(7,[(2,0,2),(1,1,2)]),(3,[(2,1,2)]),(9,[]),(3,[]),(3,[(0,0,1)]),(10,[]),(3,[(1,1,2)]),(6,[(0,0,1)]),(11,[]),(7,[(0,2,3)]),(7,[(1,2,3),(0,4,0)]),(3,[(2,1,2),(1,1,2)]),(7,[(1,1,2)]),(12,[]),(13,[]),(7,[(1,2,3)]),(7,[(3,2,3)]),(7,[(2,2,3)]),(6,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,5,6,11,13,14,16,17,21,24,26,28,30],[0,1,3,4,7,8,9,12,15,18,19,22,23,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,32,64,2048,8192,16384,65536,131072,2097152,16777216,67108864,268435456,1073741824]
def s38_QM : List Nat := [1,2,8,16,128,256,512,4096,32768,262144,524288,4194304,8388608,33554432,134217728,536870912,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 34 34 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0,1,11,12,14,18,4,7,2,20,17,16,23,6,19,21],[13,9,29,3,5,10,34,35,43,47,48,33,36,24,41,42],[44,55,81,37,38,39,40,26,45,46,28,49,50,51,56,57],[58,60,61,64,15,22,25,27,52,53,54,59,62,65,30,31],[32,8,63,66,67,68,69,70,71,72,73,74,75,76,77,78],[79,80,82,83,84,85,86,87,88,89]]
def s38_d_4 : List (List Nat) := [[w94,w2,w4,w95,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 1 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w2,w96,w4,w15,w30,w97],[w33,w2,w4,w15,w97],[w94,w2,w4,w15,w30,w98],[w2,w4,w95,w30,w98],[w99,w2,w4,w30,w98],[w100,w2,w4,w1,w15,w30],[w101,w2,w4,w1,w15,w30],[w102,w2,w4,w103,w15,w30],[w104,w102,w2,w4,w15,w30],[w105,w2,w4,w106,w30],[w105,w2,w4,w107,w30],[w108,w105,w2,w4,w15,w30],[w109,w105,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 1) (nx := s38_x_4) (decHints s38_P 64 [10052035536547287040,8515017965881112251,13382087534371547947,4612589508069819002,2164500612140151476,65407755]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 13 = s38_d_5.length := rfl
def s38_d_6_0 : List (List Nat) := [[w2,w4,w1,w15,w30,w110],[w0,w85,w2,w4,w15,w30],[w64,w0,w2,w4,w15,w30],[w2,w4,w34,w15,w30],[w111,w2,w4,w15,w30],[w2,w4,w112,w1,w30],[w2,w4,w1,w15,w30,w113],[w39,w3,w2,w4,w15,w30],[w3,w2,w4,w15,w30,w114],[w33,w3,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_0 : LevelN true s38_T 6 s38_d_6_0 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 196 [3544915729809801697,6508920427512868881,135533754030743601,1360105886837641217,1315245378349568000,16167377398446161953,2152738343186599951,1288062572735369952,2170137015185694750,144151617470333184,229683943185449218,1179990381387911966,2595392799587237904,299135932760577,1197]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_1 : List (List Nat) := [[w2,w4,w115,w15,w30],[w2,w116,w4,w15,w30],[w2,w4,w1,w15,w30,w97],[w39,w85,w2,w4,w15,w30],[w39,w85,w4,w15,w30],[w27,w85,w2,w4,w15,w30],[w85,w2,w4,w15,w30,w114],[w39,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_1 : LevelN true s38_T 6 s38_d_6_1 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 185 [217021115732594689,1288168108715999491,2168729613732025056,628498580911489296,9323858871980040,9456208881175011602,16145422669350568417,1288924500236276113,1369964623238660403,6125001130112844721,82195859509381128,3315690804277862658,1154295218535018499,8461910478095982]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_2 : List (List Nat) := [[w25,w85,w2,w4,w15,w30],[w85,w2,w4,w15,w30,w97],[w2,w4,w15,w30,w97],[w117,w2,w4,w15,w30],[w85,w2,w53,w4,w15,w30],[w118,w85,w2,w4,w15,w30],[w33,w85,w2,w4,w15,w30],[w2,w4,w1,w15,w30,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_2 : LevelN true s38_T 6 s38_d_6_2 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 205 [6924426530432029448,612493638265503744,5625016690024328705,4507689435141088,13474787681719324385,10054488601487542704,16167379366511121120,9336296836889058837,9800677297856971579,1153065794841481696,1742348291233886209,14635035331228861357,3471767347019219217,1301842739984018272,6292747642981192209,49]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_3 : List (List Nat) := [[w64,w39,w2,w4,w15,w30],[w85,w2,w4,w15,w30],[w39,w2,w4,w15,w30,w98],[w2,w4,w15,w30,w98],[w119,w2,w4,w15,w30],[w39,w2,w4,w15,w30,w120],[w2,w4,w121,w15,w30],[w122,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_3 : LevelN true s38_T 6 s38_d_6_3 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 172 [13114643416158834704,2383038280514797825,6775068939597512960,1252760141622751713,12805425902167921427,4469727756509873,2033853648536808289,3538073069946692065,16226868282544501041,220958260825140074,12709685983546704176,11389654104293945345,567768296323957219,6775068939597513006,481]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_4 : List (List Nat) := [[w2,w4,w123,w15,w30],[w124,w2,w4,w15,w30],[w2,w4,w1,w125,w30],[w49,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w30,w126],[w6,w2,w4,w1,w15,w30],[w127,w2,w4,w1,w15,w30],[w128,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_4 : LevelN true s38_T 6 s38_d_6_4 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 175 [4521055952573920,1144304864414690832,11651298258769556320,3954299088138015204,229123560819736592,16148248837808456448,11673368862546468898,4995618135237481516,13672215092645604002,144163296440954880,16154412161142108194,3676345032669081650,4486591497891763456]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_5 : List (List Nat) := [[w129,w2,w4,w1,w15,w30],[w2,w4,w1,w130,w30],[w131,w2,w4,w1,w15,w30],[w132,w2,w4,w1,w15,w30],[w102,w2,w4,w1,w15,w30],[w64,w2,w4,w15,w114],[w102,w2,w4,w15,w30,w114],[w102,w2,w4,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_5 : LevelN true s38_T 6 s38_d_6_5 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 214 [2383043380683874304,16429613989099475680,3594998422111018501,10226833383620641,5765648761422668082,2176279050620043347,85571774103892452,2306482186265633296,9359343533434285587,2162328970561926579,5531649601531137044,1316375677091648460,3545228002370720032,14106139430543898654,1373881429447260212,423764267701984094]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_6 : List (List Nat) := [[w105,w2,w4,w1,w15,w30],[w2,w4,w1,w107,w30],[w64,w105,w2,w4,w15,w30],[w105,w2,w4,w15,w30],[w64,w2,w4,w106,w30],[w64,w2,w4,w107,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_6 : LevelN true s38_T 6 s38_d_6_6 := levelStep_fast (nl := 13) (nx := s38_x_5) (decHints s38_P 151 [4995655274367886560,3314948397470851346,16429612889571090539,4917931080315297285,988177142200143883,2597181996259105888,13180911154299474449,7712007611371054774,4471426680695558160,14790349705838264331,415140535315858637,6775072032016042846,46148]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6 : List (List Nat) := ((s38_d_6_0 ++ (s38_d_6_1 ++ s38_d_6_2)) ++ ((s38_d_6_3 ++ s38_d_6_4) ++ (s38_d_6_5 ++ s38_d_6_6)))
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := (LevelN_append (LevelN_append s38_l_6_0 (LevelN_append s38_l_6_1 s38_l_6_2)) (LevelN_append (LevelN_append s38_l_6_3 s38_l_6_4) (LevelN_append s38_l_6_5 s38_l_6_6)))
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 56 = s38_d_6.length := rfl
def s38_d_7_0 : List (List Nat) := [[w0,w2,w4,w1,w15,w30],[w2,w4,w20,w1,w15,w30],[w3,w2,w4,w1,w15,w30],[w10,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_0 : LevelN true s38_T 7 s38_d_7_0 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 219 [3760507763324686336,1162267057930384693,1808480237760090112,216225628199968814,72616769012904707,71501108030079294,363318353248575628,4468134879850136912,5790468242709479425,85007642187014208,71497811917552686,3535325835144724556,1286904697692819712,4823424924995921,224623495372406800,16213257932660343043,3]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_1 : List (List Nat) := [[w85,w2,w4,w1,w15,w30],[w85,w2,w4,w15,w30],[w2,w4,w1,w21,w15,w30],[w39,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_1 : LevelN true s38_T 7 s38_d_7_1 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 229 [17006159562522100480,1130661892019200000,265747425721037200,4256183130626460928,15925769383226108698,1805957406737293008,346795016960794939,76578854589027249,4785285561180462,216965740467651331,1230913249085493507,2162625023130611218,3608567704055779635,12748284270554066959,3472325998031208735,3706465796206309424,8723779036659069840,1]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_2 : List (List Nat) := [[w39,w2,w4,w15,w30],[w22,w2,w4,w1,w15,w30],[w86,w2,w4,w1,w15,w30],[w24,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_2 : LevelN true s38_T 7 s38_d_7_2 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 188 [1220884048713219051,1808498445846918927,13335495011923628846,5787126060424429585,1159360382139113536,6133357334980714590,4918845875603653701,10489325612662083920,12772561560515221785,16506890132739176305,1157729553344488465,17302293271930737424,1548695310943196560,1289467066683626213,2084100498718]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_3 : List (List Nat) := [[w2,w4,w1,w15,w30,w133],[w134,w2,w4,w1,w15,w30],[w2,w14,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_3 : LevelN true s38_T 7 s38_d_7_3 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 164 [13415696753284434145,1158289192759109559,11597051881869361169,1446186204951281937,2455065519281478671,2168131505976513298,2387212457758169299,13412319070743775457,2637211496955029431,12697864862379802750,391253286965065585,18303191895968449541,8414293918467]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_4 : List (List Nat) := [[w2,w4,w1,w7,w15,w30],[w8,w2,w4,w1,w15,w30],[w13,w2,w4,w1,w15,w30],[w2,w53,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_4 : LevelN true s38_T 7 s38_d_7_4 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 193 [2193585135717201376,3499261936409228047,144120707177906944,1152974411926609664,3458799699540068064,13237221828154744864,2193253225759523063,4634299537442213888,8192106958912761888,215615397000442295,1460426807877578755,3689521424375222772,3747088700180157520,2162341633251934276,4630828399970223077,1987668]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_5 : List (List Nat) := [[w17,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w30,w120],[w118,w2,w4,w1,w15,w30],[w2,w4,w18,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_5 : LevelN true s38_T 7 s38_d_7_5 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 202 [6188039757738545152,123250992870334544,16153937226007200229,6773947102771813969,2445487724947571215,16285546220496098016,288760744548376066,3675540949293138719,135952560386159073,1153801269689005120,135689360966358224,2459002918235014174,4469542589839851568,16149446331935614215,16510196509360266833,2083059400707]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_6 : List (List Nat) := [[w27,w2,w4,w1,w15,w30],[w2,w4,w1,w15,w30,w114],[w2,w4,w15,w30,w114],[w64,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_6 : LevelN true s38_T 7 s38_d_7_6 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 229 [4746869126026499140,3459647302007791187,3459296807642935504,208578472549700352,14992486588315091012,3594458204127572241,217020510195750431,229687093776134211,135746027766723584,6103579584566798274,2171099044988923938,5425502250774689567,5423657892771470884,16181978819178036258,2251805334091866661,12772216033995923498,792635607242367504,21998762396368896]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7_7 : List (List Nat) := [[w64,w2,w4,w15,w30],[w33,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7_7 : LevelN true s38_T 7 s38_d_7_7 := levelStep_fast (nl := 56) (nx := s38_x_6) (decHints s38_P 88 [805594713614718656,7925017315904799,16285210049583821121,4629775461895771205,18167048451555278915,2442377850961665457,2442391503854074398,48571710]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_d_7 : List (List Nat) := (((s38_d_7_0 ++ s38_d_7_1) ++ (s38_d_7_2 ++ s38_d_7_3)) ++ ((s38_d_7_4 ++ s38_d_7_5) ++ (s38_d_7_6 ++ s38_d_7_7)))
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := (LevelN_append (LevelN_append (LevelN_append s38_l_7_0 s38_l_7_1) (LevelN_append s38_l_7_2 s38_l_7_3)) (LevelN_append (LevelN_append s38_l_7_4 s38_l_7_5) (LevelN_append s38_l_7_6 s38_l_7_7)))
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 29 = s38_d_7.length := rfl
def s38_d_8 : List (List Nat) := [[w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_8 : LevelN true s38_T 8 s38_d_8 := levelStep_fast (nl := 29) (nx := s38_x_7) (decHints s38_P 44 [4376562726262852539,3368343822900452172,15198898725878304251,69192598878496463,5570390293869]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 9 := lowSearch s38_B s38_l_8 (by decide +kernel)

def stop_T : Nat := 57518383289039530
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,8,12),(3,4,12),(4,0,16),(5,9,41)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (225176545447116,4,[2,3,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (280375465148160,6,[5,1,0,2],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14699973487531969536,4,[4,0,2],false) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,3,2,0],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3472328296227680304,6,[5,4,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (723401728380766730,6,[1,3,4,5],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (56294136361779,5,[5,3,2,0],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757395255531667456,6,[3,2,4,0],false) := mkSlice (w := 34) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,4,3],true) := mkSlice (w := 33) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,3,[1,3,5],true) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (281470681743360,6,[3,1,2,0],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681808895,8,[5,1,3,2,0],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,1,3,2,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (361700864190383365,4,[5,3,1,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297641735351828480,3,[1,3,5],true) := mkSlice (w := 17) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71777214294589695,4,[5,1,4,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085102592571150095,8,[5,3,1,4,0],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1080880403494997760,5,[5,1,4,0],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,1,4,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361641481138401520,8,[5,3,1,4,0],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4278255360,6,[1,4,0,2],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14355442858917939,3,[5,4,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18374966859414961920,8,[5,4,1,0,2],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (3435973836,6,[3,2,4,0],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (264913582878960,5,[1,5,0,3],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6148820867675914240,3,[1,3,5],true) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65535,5,[1,2,3,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4294967295,7,[1,3,2,4,0],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (6148914689804861440,5,[3,4,1,2],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1431655765,5,[1,3,2,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,4,1,5],true) := mkSlice (w := 9) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (67555025218437360,4,[5,1,4,0],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3674993371882992384,4,[5,0,4,2],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (17361376567555522560,3,[1,3,5],true) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (18446744069414584320,9,[3,4,2,0,1],false) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,5,4,2],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (187647121205930,4,[1,2,5,3],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (4222189076152335,4,[5,1,4,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (1229782938247303441,4,[5,2,3,4],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (12297829381041378645,9,[3,0,2,1,4],false) := mkEqSlice (src := 0) (dst := 5) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(225176545447116,4,[2,3,0],false),(4919131752989213764,4,[3,2,4],false),(280375465148160,6,[5,1,0,2],false),(14699973487531969536,4,[4,0,2],false),(3689348813882916864,5,[4,3,2,0],false),(3472328296227680304,6,[5,4,0,3],false),(723401728380766730,6,[1,3,4,5],true),(56294136361779,5,[5,3,2,0],false),(14757395255531667456,6,[3,2,4,0],false),(12297829379609722880,5,[1,2,4,3],true),(1085086035472220160,3,[1,3,5],true),(281470681743360,6,[3,1,2,0],false),(281470681808895,8,[5,1,3,2,0],false),(6148914691236517205,7,[5,1,3,2,4],false),(361700864190383365,4,[5,3,1,4],false),(12297641735351828480,3,[1,3,5],true),(71777214294589695,4,[5,1,4,0],false),(1085102592571150095,8,[5,3,1,4,0],false),(1080880403494997760,5,[5,1,4,0],false),(5787213827046133840,6,[5,1,4,3],false),(17361641481138401520,8,[5,3,1,4,0],false),(4278255360,6,[1,4,0,2],false),(14355442858917939,3,[5,4,0],false),(18374966859414961920,8,[5,4,1,0,2],false),(3435973836,6,[3,2,4,0],false),(264913582878960,5,[1,5,0,3],false),(6148820867675914240,3,[1,3,5],true),(65535,5,[1,2,3,0],false),(4294967295,7,[1,3,2,4,0],false),(6148914689804861440,5,[3,4,1,2],false),(1431655765,5,[1,3,2,4],false),(12249977906276641280,4,[2,4,1,5],true),(67555025218437360,4,[5,1,4,0],false),(3674993371882992384,4,[5,0,4,2],false),(17361376567555522560,3,[1,3,5],true),(18446744069414584320,9,[3,4,2,0,1],false),(6124988953138320640,4,[1,5,4,2],false),(187647121205930,4,[1,2,5,3],true),(4222189076152335,4,[5,1,4,0],false),(1229782938247303441,4,[5,2,3,4],false),(12297829381041378645,9,[3,0,2,1,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[(1,1,2),(0,3,0)]),(2,[(3,1,2)]),(1,[]),(1,[(1,1,2)]),(3,[(1,0,1)]),(4,[(1,0,3)]),(5,[(1,1,2),(2,4,0)]),(6,[(3,0,3),(0,0,1)]),(7,[(3,0,3)]),(8,[(1,2,3),(2,0,1)]),(6,[(1,0,3)]),(0,[(3,0,1)]),(9,[(3,1,3)]),(6,[(3,0,3)]),(2,[(3,1,2),(1,4,3)]),(5,[(1,1,2),(1,1,3)]),(10,[]),(5,[(1,1,2)]),(4,[(1,0,1),(1,0,3)]),(6,[(0,0,2),(3,0,3)]),(2,[(2,0,1),(0,1,3)]),(2,[(3,1,3),(2,0,1)]),(11,[(0,0,2)]),(6,[(3,0,3),(3,0,2)]),(5,[(0,1,3)]),(5,[(2,2,3)]),(2,[(0,1,2)]),(12,[(0,1,4),(3,5,2)]),(13,[(2,3,4)]),(14,[]),(5,[(1,1,3)]),(6,[]),(15,[]),(16,[]),(17,[]),(18,[]),(6,[(0,1,2)]),(19,[(0,1,3)]),(19,[]),(8,[(1,1,2),(0,4,0)]),(20,[]),(2,[(1,1,2)]),(21,[(1,1,3)]),(6,[(0,0,1)]),(22,[]),(23,[]),(13,[(2,3,4),(3,5,2)]),(8,[(2,1,2),(3,4,0)]),(19,[(0,2,3)]),(5,[(1,2,3)]),(24,[(0,0,1)]),(8,[(0,0,1),(2,4,2)]),(25,[]),(6,[(0,0,2)]),(26,[]),(24,[(1,2,3),(2,0,1)]),(27,[]),(6,[(1,1,2),(0,4,0)]),(5,[(0,2,3),(1,4,1)]),(13,[(3,1,4),(0,1,4)]),(28,[(2,2,3),(3,5,1)]),(29,[(0,1,2)]),(30,[(0,0,3)]),(31,[]),(13,[(0,0,4),(0,1,4)]),(21,[(1,1,2),(0,4,0)]),(13,[(3,1,4),(3,5,2)]),(32,[]),(19,[(3,1,2)]),(21,[(1,1,2)]),(19,[(2,0,1),(3,4,2)]),(12,[(2,0,1),(0,1,2)]),(21,[(3,1,2),(1,1,2)]),(2,[(1,0,1)]),(0,[]),(12,[(3,1,2),(2,0,1)]),(2,[(2,0,1)]),(12,[]),(33,[(1,1,2)]),(8,[(3,2,3),(1,2,3)]),(2,[(2,1,2)]),(19,[(3,1,3)]),(24,[(3,2,3),(1,2,3)]),(34,[]),(33,[]),(8,[(1,2,3)]),(11,[(0,1,3)]),(2,[(2,0,1),(3,4,2)]),(35,[(2,0,2)]),(35,[(2,0,2),(1,1,3)]),(2,[(2,0,1),(3,1,2)]),(24,[(1,2,3)]),(30,[]),(6,[(3,0,3),(3,0,1)]),(2,[(2,0,1),(0,1,2)]),(5,[(3,1,2)]),(8,[(0,0,1),(1,2,3)]),(9,[]),(24,[(0,0,1),(1,2,3)]),(6,[(3,0,1)]),(12,[(2,2,3),(3,1,4)]),(12,[(2,0,1),(3,5,4)]),(21,[(1,1,2),(1,1,3)]),(2,[(0,1,3)]),(2,[(3,1,3)]),(2,[(1,1,3)]),(20,[(1,3,4),(1,1,3)]),(17,[(1,3,4),(3,2,3)]),(6,[(3,0,2)]),(2,[(1,1,3),(1,0,1)]),(12,[(0,0,4),(2,2,3)]),(23,[(1,1,4),(2,0,2)]),(5,[]),(19,[(3,1,3),(2,0,1)]),(16,[(2,0,1)]),(19,[(2,0,1)]),(19,[(3,0,3)]),(19,[(1,1,3),(1,0,1)]),(36,[]),(21,[(3,1,3)]),(35,[]),(8,[(2,1,2)]),(5,[(3,1,3)]),(17,[(0,2,4),(3,5,1)]),(23,[(3,1,4),(0,2,3)]),(23,[(3,1,4)]),(35,[(3,1,2)]),(17,[(0,2,4),(1,5,3)]),(12,[(2,2,3),(0,1,4)]),(12,[(0,1,4)]),(12,[(0,1,4),(3,5,0)]),(35,[(3,1,2),(3,5,0)]),(12,[(2,0,1),(0,2,4)]),(8,[(3,2,3),(0,0,1)]),(35,[(3,1,3),(2,0,2)]),(37,[]),(8,[(1,1,2)]),(28,[(1,2,3)]),(35,[(1,1,2)]),(8,[(2,0,1)]),(23,[(3,1,4),(3,2,3)]),(35,[(2,0,2),(1,5,1)]),(12,[(1,1,4),(0,2,3)]),(23,[(1,1,4)]),(12,[(3,1,4),(3,5,2)]),(8,[(0,0,1)]),(17,[(3,2,4),(3,5,1)]),(8,[(2,0,2)]),(20,[(3,2,4),(3,5,1)]),(17,[(3,2,4),(1,5,3)]),(35,[(0,0,2)]),(38,[]),(23,[(3,2,3),(1,5,1)]),(6,[(2,0,2),(3,4,1)]),(23,[(3,1,2),(1,1,3)]),(12,[(0,2,4)]),(13,[(0,1,4)]),(35,[(0,0,3),(1,5,1)]),(19,[(0,1,2)]),(4,[]),(17,[(0,1,4),(1,5,3)]),(19,[(0,0,2)]),(2,[(0,0,2)]),(25,[(3,0,1)]),(35,[(0,0,3),(1,1,2)]),(35,[(3,1,2),(0,0,3)]),(21,[(3,1,2)]),(12,[(2,0,1),(2,2,3)]),(35,[(2,0,3),(1,1,2)]),(5,[(3,1,2),(1,1,2)]),(23,[(3,1,3),(1,1,3)]),(12,[(0,1,2)]),(21,[(1,1,2),(2,4,0)]),(3,[]),(6,[(0,0,1),(3,4,3)]),(12,[(0,1,2),(3,5,0)]),(18,[(2,0,1)]),(6,[(3,0,1),(1,4,2)]),(12,[(3,1,2)]),(32,[(2,0,1)]),(12,[(0,1,2),(0,0,4)]),(12,[(3,1,4),(0,1,4)]),(23,[(1,1,3),(1,1,4)]),(12,[(0,2,3)]),(8,[(3,2,3)]),(19,[(1,1,3)]),(36,[(1,0,1)]),(17,[(2,0,2),(3,3,4)]),(17,[(0,1,2),(3,5,0)]),(17,[(2,0,2),(0,1,2)]),(21,[]),(17,[(2,1,2),(2,0,2)]),(12,[(0,2,3),(3,1,2)]),(17,[(2,2,3),(3,5,1)]),(24,[(0,0,1),(0,0,2)]),(8,[(0,0,1),(0,0,2)]),(35,[(0,3,4),(1,1,2)]),(17,[(2,0,2)]),(2,[(0,2,3)]),(8,[(0,0,1),(1,4,2)]),(20,[(1,1,3)]),(2,[(2,2,3)]),(17,[(2,2,3)]),(17,[(1,2,3)]),(2,[(1,2,3)]),(17,[(0,1,3)]),(2,[(3,2,3)]),(23,[(0,2,3)]),(7,[]),(8,[]),(35,[(0,3,4),(0,0,2)]),(35,[(3,1,2),(0,3,4)]),(12,[(3,1,4)]),(35,[(2,0,1),(0,0,4)]),(13,[(2,2,4)]),(12,[(1,1,4)]),(23,[(1,2,3)]),(39,[]),(23,[(3,2,3)]),(20,[(1,3,4)]),(20,[(2,1,3)]),(17,[(2,1,3)]),(35,[(3,3,4),(3,5,0)]),(12,[(2,1,4)]),(35,[(3,3,4),(1,5,1)]),(40,[(2,1,4)]),(23,[(1,1,3)]),(35,[(0,0,3),(1,1,3)]),(13,[(1,1,4)]),(12,[(2,2,4)]),(23,[(1,1,2)]),(5,[(0,2,3)]),(23,[(3,1,2)]),(13,[(2,1,4)]),(23,[(3,1,3)]),(35,[(2,0,3),(1,5,1)]),(35,[(3,1,3),(2,0,3)]),(5,[(3,2,3)]),(35,[(3,1,3),(1,1,3)]),(35,[(1,1,3),(0,5,4)]),(12,[(2,0,1)]),(12,[(2,2,3)]),(35,[(1,1,3),(0,5,0)]),(35,[(0,0,4),(1,1,3)]),(35,[(0,0,2),(1,1,3)]),(12,[(0,0,4)]),(11,[(2,0,3)]),(35,[(3,1,3),(3,5,0)]),(35,[(0,0,2),(3,1,3)]),(17,[(3,3,4)]),(35,[(0,0,4),(1,5,1)]),(17,[(0,1,2)]),(2,[]),(17,[(2,1,2),(1,5,3)]),(17,[(2,1,2)]),(17,[(1,2,3),(0,5,1)]),(35,[(3,1,4),(3,5,0)]),(5,[(1,0,1)]),(17,[(2,1,3),(2,0,2)]),(35,[(0,0,2),(1,5,1)]),(35,[(1,1,2),(0,5,0)]),(40,[]),(23,[(2,2,3)]),(35,[(3,3,4)]),(35,[(0,0,3)]),(35,[(2,0,3)]),(35,[(1,1,3)]),(35,[(3,1,3)]),(35,[(3,1,4)]),(35,[(2,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,7,9,11,12,13,14,16,18,20,21,24,25,28,33,37,39,43,44,46,50,51,55],[0,2,4,8,15,26,27,30,32,36,38,40,41,42,45,47,48,49,53,57,58,59,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,128,512,2048,4096,8192,16384,65536,262144,1048576,2097152,16777216,33554432,268435456,8589934592,137438953472,549755813888,8796093022208,17592186044416,70368744177664,1125899906842624,2251799813685248,36028797018963968]
def stop_QM : List Nat := [1,4,16,256,32768,67108864,134217728,1073741824,4294967296,68719476736,274877906944,1099511627776,2199023255552,4398046511104,35184372088832,140737488355328,281474976710656,562949953421312,9007199254740992,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 271 271 33554431 23 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,1024]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,34359738367]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[32,14,25,77,113,120,18,39,78,122,46,10,116,53,57,29],[35,41,96,2,72,48,11,76,191,17,70,86,42,27,100,5],[121,126,168,34,101,30,172,43,179,133,241,129,12,56,61,167],[81,38,36,75,90,156,31,82,213,23,52,123,130,227,145,210],[45,235,102,144,242,112,16,33,40,3,164,176,28,135,184,230],[0,131,87,51,98,9,85,141,13,64,44,127,231,143,92,125],[134,198,6,146,69,94,105,137,74,139,216,8,114,15,119,22],[68,93,177,233,110,103,106,165,55,162,88,169,89,132,160,185],[59,147,151,193,204,104,138,209,220,253,84,277,215,238,271,7],[276,136,267,275,37,54,289,140,149,155,214,224,272,273,274,20],[50,79,286,287,322,323,324,192,197,203,219,278,281,283,285,290],[166,300,217,232,250,95,279,109,288,111,118,307,321,328,334,339],[344,347,358,249,255,268,21,73,80,280,282,284,158,293,295,301],[302,304,305,306,315,317,327,340,341,360,208,261,24,291,142,292],[296,171,303,308,311,312,313,314,319,320,326,330,331,333,335,337],[338,183,342,343,345,348,354,355,356,357,359,361,205,221,222,234],[97,150,154,294,297,298,299,309,310,316,318]]
def stop_d_3 : List (List Nat) := [[w135,w136,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [1311]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w2,w138,w139,w140,w137],[w135,w2,w136,w140,w137],[w141,w142,w1,w15,w143],[w141,w138,w133,w144,w137],[w141,w145,w146,w15,w137],[w147,w15,w133,w63,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 4 [23068987511341279]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 6 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w2,w149,w1,w15,w30,w150],[w134,w135,w138,w1,w140,w137],[w135,w2,w138,w140,w114,w137],[w151,w142,w1,w15,w30],[w27,w141,w15,w30,w152],[w153,w141,w142,w1,w15,w30],[w27,w141,w142,w15,w30],[w141,w154,w15,w133,w144,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 30 [17920949775897595787,5040870242701429782,5529025112117133375,1011945409864211741,1907985]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w141,w15,w133,w144,w137],[w141,w155,w30,w133,w137],[w145,w138,w15,w30,w133,w137],[w141,w156,w145,w15,w133,w137],[w142,w4,w1,w15,w143,w133],[w27,w142,w4,w157,w15,w30],[w147,w158,w15,w133,w63],[w159,w147,w15,w133,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 56 [5904481598664274495,17662949424783865119,16943666318085712721,6850660239662407454,13329264319556202741,17613371413241461519,18090752944494210374,1130669241766973251,1942493251087847931,58431]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w147,w158,w15,w133,w63,w137],[w159,w160,w15,w133,w63,w137],[w159,w147,w15,w133,w63,w137],[w17,w147,w2,w161,w162,w30],[w147,w2,w15,w30,w63,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 6) (nx := stop_x_4) (decHints stop_P 10 [3376309848776577005,5632144576735]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 21 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w4,w1,w15,w163,w133,w137],[w2,w4,w15,w110,w63,w137],[w2,w4,w112,w161,w30,w137],[w164,w2,w4,w161,w15,w30,w137],[w2,w4,w165,w15,w30,w166,w137],[w2,w4,w15,w113,w63,w137],[w2,w4,w15,w30,w167,w137],[w2,w4,w18,w168,w30,w113,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 106 [1147030264643504911,12415066186346967291,13901207701649432299,10127678284733600450,8563981159252056866,10096062575469727628,16775661760504974476,10019119048778368688,2288105754400067248,13094419103153410549,1135187201133335029,7740492550399545852,13743877484343643151,12163114015082107128,5371167]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w2,w4,w18,w168,w30,w137],[w2,w4,w169,w15,w30,w113,w137],[w170,w38,w2,w4,w15,w113,w137],[w2,w4,w171,w15,w30,w167,w137],[w172,w2,w4,w15,w30,w137],[w2,w4,w173,w15,w30,w137],[w174,w2,w4,w15,w30,w137],[w118,w135,w2,w1,w15,w140,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 64 [5834612395628792972,13314532512010515727,13247057868549646536,3521721577026470134,9363616371702168257,15766746120969726973,14204161897886253023,16337584671048448200,205276664950738]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w118,w2,w4,w1,w15,w175,w140],[w176,w118,w2,w4,w1,w15,w140],[w135,w2,w149,w1,w15,w30,w137],[w2,w149,w1,w15,w30,w140,w177],[w147,w2,w149,w1,w15,w30,w140],[w2,w149,w4,w1,w15,w30,w175],[w2,w149,w1,w15,w30,w140,w178],[w179,w2,w149,w1,w15,w30,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 45 [17494849437458709293,13560583718279450452,5740803162142595770,16210478027009635829,16209543640837847734,6869390995047185935,8012149422073803507,347949]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w2,w149,w1,w15,w30,w175],[w2,w138,w4,w1,w30,w140,w137],[w135,w2,w180,w15,w30,w140,w137],[w135,w2,w138,w1,w30,w140,w137],[w2,w181,w4,w1,w15,w30,w140],[w134,w147,w53,w1,w15,w133],[w182,w4,w1,w15,w133,w137],[w183,w4,w1,w15,w184,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 61 [18311614004798029343,16284488353634526221,18066386996409990159,858959434248175584,12785685226016921903,17572973245528614640,10348035491567112050,4596922892716856060,10221190313204188144,5753616052643519885,3775]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w147,w2,w185,w1,w15,w30],[w17,w2,w142,w1,w15,w30],[w27,w2,w142,w4,w15,w30],[w147,w151,w1,w15,w30,w133,w137],[w147,w151,w1,w15,w30,w133],[w186,w4,w1,w15,w30,w133],[w53,w142,w1,w15,w30,w133],[w187,w1,w15,w184,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 112 [2283871172534861087,15626118181224501451,863560031488954872,2251786618467729403,12757324728993125471,13812909295234137872,3958733677984051967,285526429641258182,13046352821624037196,3671664304221655103,5496069670957743099,14178563059684421452,5497895687665157108,18392696428582403067,12749884869751881715,139245239327181583]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w147,w185,w1,w15,w30,w133],[w17,w142,w1,w15,w30,w133],[w188,w147,w1,w15,w30,w133,w137],[w188,w147,w1,w15,w30,w133],[w187,w1,w15,w163,w133,w137],[w188,w189,w1,w15,w30,w133,w137],[w188,w189,w1,w15,w30,w133],[w187,w1,w15,w190,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 91 [1084354460299349279,17931322158105014462,8213756080213864359,13415956056816727135,14568879760697438384,9180295838980831698,1054677045922021562,14632092899058790246,18090937373362688498,16946178076044962992,17756883480230177822,8284142416476663654,3421344434999061039,406266]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w191,w138,w4,w15,w30,w133,w137],[w147,w138,w1,w15,w30,w133],[w27,w141,w15,w30,w133,w177],[w141,w1,w15,w30,w152],[w141,w142,w1,w15,w30],[w27,w141,w147,w15,w30,w133],[w145,w4,w15,w30,w133,w137],[w141,w154,w192,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 176 [805665139688430832,6967267380674120715,286212535434396870,7049477435317783884,12731882518964384102,796216903134998715,2092850063247915963,5480523455613574411,13526803037693131596,17426912687025795547,15127804268056104081,1228407447808347403,15038030105512558769,2113864726112837137,15064645405007884044,1588395786282799384,1606671936187883985,3203002025446161,13117684660882190198,17649803585540781664,102200372060735]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w141,w154,w15,w30,w133,w137],[w191,w141,w15,w30,w133,w137],[w141,w15,w30,w133,w193,w137],[w194,w141,w15,w30,w133,w137],[w195,w138,w1,w15,w30,w133],[w191,w141,w138,w15,w30,w133,w137],[w27,w195,w141,w15,w30,w133],[w196,w27,w141,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 132 [7261143755958402816,1018938021974312950,14270606375702707260,10590547723217170099,15120455276780981037,13145602014469947057,12683931978844561646,17424944170797507582,5479485596381408035,5477486213550358591,15330323007676452110,15038862548570932216,1216167414103924914,16190754092962852959,12731878867878152976,842696157239039179]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w27,w141,w145,w15,w30,w133,w137],[w141,w145,w15,w30,w133,w137],[w153,w142,w4,w1,w15,w30,w133],[w27,w142,w4,w15,w30,w133],[w147,w4,w15,w133,w63],[w147,w197,w1,w125,w15,w30,w133],[w198,w147,w1,w125,w15,w30,w133],[w158,w4,w15,w133,w63,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 120 [9154522865755945414,3453127248997037665,10590547723794185913,8284106703793556269,1197710385439905119,12763130636116283889,13420625674162429712,1433022795954069051,2283594525508833086,17343891159816173301,3433977395881659554,1127292660332019386,18032328224383823883,18032311731699510704,16983349483712171952,11958041653159858155,44554385999]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w4,w15,w133,w63,w199,w137],[w200,w4,w15,w133,w63,w137],[w159,w4,w15,w133,w63,w137],[w4,w15,w133,w63,w177],[w27,w42,w4,w15,w30,w201,w133],[w27,w4,w15,w30,w133,w202],[w4,w203,w125,w15,w30,w133,w137],[w4,w1,w125,w15,w204,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 147 [16983902052898827243,3112527477253207327,16979681027589607091,3692585260986133485,66346790695264235,13753675222802754539,12750234503761624766,18104240616874119147,18099879983860887474,18090898061984325552,18099865742481178544,12753836871213940658,8049609423862988779,18194480857151948791,17576349982787190704,17412030100806115248,13516423679725779875,18365355198038753261,17210483705940798867,5529063347468629233,13524820614794911005,16165348430000]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w134,w205,w4,w18,w30,w137],[w134,w206,w4,w18,w15,w30,w137],[w134,w4,w18,w207,w15,w30,w137],[w17,w147,w2,w161,w30],[w17,w2,w4,w161,w162,w30,w137],[w147,w208,w2,w4,w15,w30,w63],[w209,w147,w2,w4,w15,w30,w63],[w147,w2,w158,w15,w30,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 67 [2040681620392582253,11600368908673166108,14708423171447581967,3967092100875501470,11599600502298587455,18019147470406381791,15181372373710475591,5114839272415774459,1099992250604818190,89013451116789]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w159,w147,w2,w15,w30,w63],[w147,w2,w4,w161,w15,w162,w30],[w210,w147,w2,w161,w15,w30],[w208,w2,w4,w15,w30,w63,w177],[w209,w2,w4,w15,w30,w63,w177],[w147,w2,w158,w15,w30,w63,w137],[w2,w4,w161,w15,w162,w30,w177],[w2,w4,w161,w211,w162,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 55 [4896854546556382701,12633147946346815421,18234826693509334001,2629916303475866947,17501780887213911311,4896608049742946000,12930080013328596770,5836340138618885115,1531480325760367]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w2,w161,w15,w212,w30,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 21) (nx := stop_x_5) (decHints stop_P 18 [17429656206606595343,17960114318994308499,225180051640144]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 97 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w4,w1,w15,w30,w163,w137],[w213,w2,w4,w1,w15,w30,w137],[w214,w4,w1,w15,w30,w133,w137],[w64,w214,w2,w4,w15,w30,w137],[w2,w4,w18,w15,w30,w110,w137],[w33,w2,w4,w1,w15,w110,w137],[w215,w4,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 271 [13915861110567859007,1292848844840283306,14036554393728494546,17777315995591840242,2283871604228369425,12958480979023647707,12682922403840430090,2283873263479600821,17374625626379895761,67570564144770209,57192273890217100,1294344558673406763,4323522167545394015,13898424448989371707,4340363868190787171,17489081221389730079,770718271639176973,1294822305368654576,4340628846462992671,4692542046765970479,198348013593996318,3099606853433296812,1653595672930305068,1005904159336770604,2497468697379409672,2504778389653544917,3072053982757070095,14564618177918992634,17658333694987669746,5626749736341610320,17430758023124426299,5626718944348937825,24323172722207]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w64,w215,w2,w4,w15,w30],[w0,w2,w4,w15,w30,w63,w137],[w0,w2,w4,w107,w15,w30,w137],[w134,w4,w112,w1,w15,w30,w137],[w2,w4,w1,w15,w30,w216,w137],[w217,w2,w4,w1,w15,w30,w137],[w2,w4,w112,w15,w30,w114,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 255 [1428223113853473085,15060868179353129277,2278281814639721811,53232117330601238,17495308842749645504,13673205353077812246,14757118328319036735,15186912189161918476,2472745643383051259,13991414643902382592,2581321306066843334,936783929365553743,17009324975334760658,14072511885193620589,2054732753577112010,2162768092851320860,17420099975806741869,14547183951033780820,14318551481784059076,16005760029291053505,1063928982533004371,13165910339653151424,6646500381945718261,10127625299250920796,3420439003791367196,13165948175913058796,14650177694209472214,30834871439507905]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w33,w2,w4,w112,w1,w30,w137],[w2,w4,w1,w218,w15,w30,w137],[w219,w27,w2,w4,w15,w30,w137],[w2,w4,w20,w15,w30,w220,w137],[w2,w4,w20,w161,w15,w30,w137],[w4,w165,w1,w15,w30,w133,w137],[w2,w4,w221,w165,w15,w30,w137],[w2,w4,w1,w15,w30,w222,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 300 [13837529791926610688,16282920092342033416,9351889486436485148,2098021613707236848,6853507267675515739,6655262106920445433,2047868433191410749,12160486208926778032,13836488456816036042,2020710790017184193,13976670901578767645,13961917262098187335,17559344421694255793,2482119049870427450,1120303698793396082,9018168863468828413,18234841298705571087,2507608877848865570,11227752112487280384,17434295285352280112,13198644172133024527,9443820786340790962,10032785893532303404,17497285817660223735,13883483574301051696,16127527738254949066,7274737613522555135,7275670170344844172,10102691906590620844,3426267571357220349,3529323107415175416,14069152510691222287,17704511263129253060,17776621884489292595,15221939118715538224,64341443]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w223,w2,w4,w1,w15,w30,w137],[w64,w2,w4,w165,w15,w30,w137],[w33,w2,w4,w165,w1,w30,w137],[w2,w4,w18,w15,w30,w113,w137],[w170,w2,w4,w15,w30,w113,w137],[w2,w4,w1,w168,w15,w30,w113,w137],[w2,w4,w1,w168,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 302 [13313356280722759682,6049942570342462901,14164066281987456907,10168618838503190757,1120042752827755661,6569444970627223443,17748617945089281067,3529731031749821141,3529338524887597839,15578218359152097689,10596901701140022003,9852392437396982815,15861609686886820745,1094650287692509906,3527232789877938387,8847526829466005752,13826007633389727815,2256849368114574008,10055225119742073973,13904213349882056539,9153558308629958491,3426021799110544555,8430691360831787512,7723249566870146965,5425620304310943993,12376155983813980332,1123939516467354027,9061514959784974332,12365398969543142315,8135947550307622041,14522153820408510159,2097925329154793385,10055277101558839468,6565436316956986040,7735869099736383339,10055285124749641679,10064306378248353087,537334060008410]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w223,w2,w4,w1,w15,w30,w113,w137],[w2,w4,w171,w15,w30,w137],[w3,w2,w4,w15,w30,w63,w137],[w224,w2,w4,w15,w30,w137],[w3,w2,w4,w107,w15,w30,w137],[w134,w36,w4,w1,w15,w30,w137],[w2,w4,w1,w15,w30,w225,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 243 [16970119350448820073,10039645138930688783,18255049583637859725,17281842278981162351,8555370550593946352,18068547227974285228,4576495941997182759,9437345787081322978,9046324327375437309,10040204435984714621,6899793079712295819,15906889616708321520,13308289997483069150,13309578710764999672,12962120036297605704,16153178223725163190,11149419414862539666,13378975761096616875,12747397731287310818,3153072547800724154,4405912757617798044,2233801545405439490,17067178995114319660,16970654436998955008,16695884090375911659,17339050699409706241,15734911492944498608,15471472986391174107,15789534488067442133,1079470423235667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w226,w2,w4,w1,w15,w30,w137],[w118,w2,w4,w1,w15,w140,w137],[w2,w149,w4,w1,w15,w30,w140,w137],[w2,w149,w1,w15,w30,w140,w137],[w135,w2,w4,w1,w15,w30,w140,w137],[w135,w2,w1,w15,w30,w140,w137],[w147,w2,w4,w1,w15,w30,w140],[w2,w4,w1,w15,w30,w175,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 282 [7735823766288859372,14111425934332484459,1107219198896231877,12442422526889222398,12370515118242917612,17558746962173334713,18307098363619421012,17635759138438188880,18093768658177677581,17618000322074332972,1005084672792022826,15640424048026856665,13111472881171351084,6121169011274807691,17946267008661249836,18311603051804418546,8286094942982317069,1877428525152203599,18307127188571664364,2282117710526221202,10064187901640433918,3435394092711999791,13695412322593798329,17791673941783409128,2203096640002165650,13267373475828289163,18145846992250331642,13618801571603889644,2012013837915206479,16212610324259531797,12942799606939527922,13984273666301411761,4610554740891275582,6899442335904693950,4183267629306997563,11520758358472718447,18123045785382810323,12893312881116725243,18428236973563662575,23777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w147,w86,w4,w1,w15,w30,w133],[w227,w2,w4,w1,w15,w30,w137],[w64,w147,w86,w2,w4,w15,w30],[w147,w2,w4,w1,w15,w30,w228],[w134,w147,w24,w4,w1,w15,w30],[w229,w2,w4,w1,w15,w30,w137],[w147,w24,w2,w4,w15,w30,w114],[w134,w53,w4,w1,w15,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 274 [1950546800796236571,18360840395209186059,1291436953298869232,6596289906359279301,15607989814385404779,17424939063417619907,4545590052700622672,12331231260096418780,2238268042225193643,5565810655328211281,8949463010396687677,3666267761416020785,1248923923939873203,8868099743651443921,1950972397559399137,6580031736664170779,3527926778952641371,15403933435566795946,13046735645053151411,1175382445441947832,1086242992338775825,1088483187133977119,13912105297966244090,232421025224771290,17298079039951481643,17951297514093100017,3940478097431781329,16211991028157110515,2264732228645355023,61951]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w134,w17,w4,w1,w15,w133,w137],[w134,w147,w4,w1,w15,w133],[w151,w2,w4,w1,w15,w30,w137],[w230,w2,w4,w1,w15,w30,w133],[w147,w2,w53,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 226 [5462211356737392044,194411470439255757,15128633210546408847,14106236053403974943,4386783730544265459,16263027523711679693,12817732589394689041,3927104755339948851,7088122349289011411,7330171940673579144,11144920020081905259,14178955868913714360,10055245735578031557,11592223719378291558,15087590575625889982,18419967921468691379,4540173915807671860,10548008678844203510,139645894532476818,17302639909986576191,18110940008263928931,3883849935123865525,11198193533856750366,16069958539097716238,8354867775125274272,1118981607504306]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w2,w4,w1,w15,w184,w133,w137],[w2,w4,w185,w1,w15,w30,w137],[w17,w147,w2,w1,w15,w30,w133],[w27,w141,w2,w15,w30,w137],[w147,w231,w4,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 230 [18397182148016651023,11505823980911062004,14639810358521024181,12752803455962918347,16197964286425816267,10208723110591391216,14430360810872319756,199218049881713539,13901238957986848828,3072118412740885232,4340727167094277304,13884809555528657964,12824295345899740000,13812742022126837675,18425909838949859248,2178105487654297506,1066193112713382859,5991827267046329139,17781892685632621395,15423531204541942674,16845908713464540674,53021796668403889,12732469898456898654,8138219691935646416,16220577259781871375,1112669552062968242,1923353424034525431,25353578814233]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w2,w142,w4,w1,w15,w30],[w27,w147,w2,w4,w15,w30,w133],[w147,w2,w4,w1,w125,w15,w30],[w151,w4,w1,w15,w30,w133,w137],[w230,w4,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 231 [8141066718854492641,17501371271379010017,16221527098156383090,7633829790647010801,8138311974075361039,1274834319318249745,12759180700815968193,13231329075661203921,2238026347785034513,1590088578469272444,4448425136467557471,1238790282740973051,16117022636727202540,5841709907831919792,39128796213144812,16889537731147267,4268089075060671247,10044869107060133021,10018530734587294182,3907770905253546854,4259844435948223281,2248193549200305966,16149695178329711072,17302581492943101539,409345]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w141,w53,w1,w15,w30,w133,w137],[w147,w53,w1,w15,w30,w133],[w53,w4,w1,w15,w30,w201,w133],[w4,w1,w15,w184,w133,w137],[w4,w185,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 244 [14297162671332924428,4350589457683955636,821496815932574620,16768705381360559628,3667895339549979121,18108125258482359070,16581862175868349647,11177481180576680178,18157220644934247230,16950207786749256688,2274877597663575019,16077570233911719117,12911638772161953714,12911804737429750991,1008734982946815935,858857118669688155,12750599908595121999,14965726465734986716,12736374019398217917,18396980065745289392,15865349204929866725,3662529575110044636,3263960791388173067,12911588328193330061,14052286626303885488,17501203384378835682,3175583120878645402,12952555161844643720,14106051128935963091,3821192130]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w17,w187,w1,w15,w30,w133,w137],[w17,w147,w1,w15,w30,w133],[w188,w4,w1,w15,w30,w133,w137],[w189,w4,w1,w15,w30,w133],[w141,w187,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 226 [13889336959626380893,16902848829512946,14642060909545983036,7367039262881203915,4166026687181237308,922054416969524747,12613468802727481035,2219143417466085561,4484089871773465355,2218983993287589579,14641977411080335843,7419792547866738748,4361755966416744735,7117441809239456768,12662704221260222966,2250739961535882188,4277881139698394049,18425042454666682142,5626718944080502369,7124718933672846879,821450362757099520,49751461013272187,27831312392119838,12745023178256895494,805349433824616950,11531]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w187,w1,w15,w30,w133,w177],[w147,w187,w1,w15,w30,w133,w137],[w147,w187,w1,w15,w30,w133],[w188,w187,w1,w15,w30,w133,w137],[w187,w1,w15,w30,w133,w232]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 196 [6803732262571195366,2242435403912505019,13509597605480354295,17807182336730724127,864990664293530481,1215618616170327084,15696840666378559744,13889997550731204201,2237176798418544624,3390117701790080535,8210281125582663879,16240295183419074529,9198592477753643363,4325192972432929274,11092681884177948732,4323521669027197215,7117432323847615279,17074947446735311350,4340363868189739679,2240184291007119647,16654151355931736935,2292891996805786545,15129596047589358519,1103596669238559]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w189,w187,w1,w15,w30,w133,w137],[w189,w187,w1,w15,w30,w133],[w27,w187,w15,w30,w133,w137],[w187,w1,w211,w15,w30,w133,w137],[w138,w4,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 201 [17492758509309160735,1153217693975776626,8213755818725406310,8210958420612702566,1289752523161401119,8283015945936565790,16608732155856745263,1602742783521565170,17501303033007530481,2162819430027780449,16200545198057510374,2165387889694481921,17497279702980584416,15128121963446480753,17296389985329220908,10516682266109684881,39295935575960620,3160104926535694512,7507767826787119147,12949186939126527488,17514271286316544179,16929247348612337649,3281982774668397451,214610690117421]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w195,w4,w1,w15,w30,w133],[w141,w1,w15,w30,w133,w177],[w141,w147,w1,w15,w30,w133],[w27,w141,w4,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 220 [16406913862885653307,13024620905440033557,4256459710445895600,6967415167573538017,13024608862231836172,12732715232818934224,1798709080335891376,7761597079204976157,13483088217467041467,13496174326475176780,872866044855565197,16983268505292684219,1207265544257609232,13740284599534881553,13024606803426587088,882162165045310656,16252666107706582769,12793932770616590804,16585458583355722594,13309034856446541826,16118577337976080834,13886299011106328761,1797136774760260073,42067757926]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w141,w192,w15,w30,w133,w137],[w141,w138,w1,w15,w30,w133,w137],[w195,w141,w1,w15,w30,w133],[w196,w141,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 235 [5695659395727273984,13884791992822554815,10331890226619412656,864497151054902514,17729558353671953926,3251038454724644643,12732468426043099915,796025027613819600,2237216935392250763,1089603155872761039,4326554682039328608,15613987175999410076,3671230570324604098,3281982774668397451,13884812261873356589,814037800570657712,8003108868322036556,814038874317701402,869705665188314956,13967036340377482209,1207159920056719572,5479679783645002507,796043167425891084,12734332270529940509,13885935463630418123,16983298159385104564,10212788710571033792,10181544875403361211,13514663995043003165]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w27,w141,w15,w30,w133,w137],[w147,w142,w4,w1,w15,w30,w133],[w142,w4,w1,w15,w30,w133],[w147,w4,w18,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 163 [50260189707713526,12886499898769185792,794324487883503792,2205650256688886463,13878971246989988320,1666063834982253033,12819232436050934558,3321925690841971475,17802572092805952507,869389478000671728,17348676589787873201,13833927151518326129,17608843730152747252,2193528648273492940,1567021886415619041,17501303097432043761,1577137399039050096,10318047447134757758,21226028490260]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w27,w147,w4,w15,w30,w133],[w147,w4,w1,w125,w15,w30,w133],[w4,w15,w133,w63,w137],[w27,w4,w15,w30,w201,w133],[w197,w4,w1,w125,w15,w30,w133,w137],[w198,w4,w1,w125,w15,w30,w133,w137],[w4,w1,w125,w15,w30,w133,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 241 [8002737174939135759,9002968123811361041,2177100531593445135,1295642447376273167,17854466912108789755,14397743812213565168,18094192800732279031,14552839016635120571,9084658533031174326,17365544601893543619,7778257726943849491,10343633369937919795,17124126138566679541,7778615904908671551,15726426976962178035,7562338576300768990,18320616889419821056,206356144512204775,17500565037472676638,1131198293373496807,3301698312182102846,14991989490890428896,16284938322726108169,2261041337751030262,18311366897492631039,12807035622899727577,3446082659577195455,17563246704892898237,17951239939806543763,17960280253292949458,52842056337308626]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w4,w1,w15,w30,w133,w202],[w147,w2,w4,w1,w233,w15,w30],[w2,w234,w4,w1,w15,w30,w137],[w134,w147,w2,w53,w1,w15,w30],[w182,w2,w4,w1,w15,w30,w137],[w134,w147,w2,w4,w18,w15,w30],[w134,w53,w235,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 294 [814038053889444795,13478072722661378875,14180634232153160459,13527561741036944308,5493189826615098171,814109999977151373,796076910860520459,11316151260774407483,17641678171754417595,1959542459478061552,1302449256289907483,3823941744640858930,7889019547452730755,7735964503907310620,14112030028202597227,14327869907570775493,5488121809264791777,17533981468537385548,3884281213968292611,11212670019370457886,17332328697271929723,6587476919260971090,4421510353381763746,5329408545154454831,14829612167004671437,18301820861922202973,12759173915907661330,1275329150877155025,13922809198599581979,4969917656384068298,11183418068373917051,1016807931272580507]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w134,w205,w4,w1,w15,w30,w137],[w134,w4,w235,w18,w15,w30,w137],[w134,w236,w4,w1,w15,w30,w137],[w134,w237,w4,w1,w15,w30],[w134,w17,w238,w1,w15,w30,w137],[w134,w238,w4,w18,w15,w30,w137],[w134,w4,w1,w233,w15,w30,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 233 [5447979091249360364,14469312369281139628,2034256980477706689,17662539149960860975,8627427577966628461,3394619747078436731,16092188653343679218,14120225130922573921,16056690224883942193,14762450136272958686,3099809923415010522,17562046143743373355,15912855651465961249,17560013990856340956,1972078756050508577,1967258428887682334,14820409719610096478,7889087248665595259,8897791026483424235,14391074272780832077,2157414077980919738,12682899419405777686,13030276776811017426,15408916281134331351,17868383330840318965,16208973741435189567,15110095425931017101,2221118490326596532,17562839182428602239,18244032604118261216,864224]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w134,w147,w4,w1,w233,w15,w30],[w134,w234,w4,w1,w15,w30,w137],[w134,w230,w4,w1,w15,w30],[w134,w147,w53,w1,w15,w30],[w134,w182,w4,w1,w15,w30,w137],[w134,w17,w147,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 215 [15201006699821511451,2124324064649235771,3580841026168877363,7868897892882181147,12906310601000316283,12415136656132159940,4260952938425354445,4255369954219293563,17743903195276409630,2178396155991536385,3467523752231825891,15555467464922898227,13150399991000838628,12818122284027139289,2205580172506673641,15361588099925259235,3678677790952381660,7902774790014021707,10176765106763563016,17929181263655951757,4547813140917591315,4376953253229703905,1436999150735400243,1437160570766209933,3683605077583778111,139411169685823]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w134,w147,w4,w18,w15,w30],[w134,w27,w147,w4,w15,w30],[w64,w230,w2,w4,w15,w30],[w64,w147,w2,w53,w15,w30],[w33,w147,w2,w53,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 219 [1968620272350874907,1959542045811798395,3553890759707791635,1953293614382707038,1953419793672647036,17363559883460427535,13767253307556826907,14920281465014923489,17429812306641809655,14920212531065421040,17363566580489844679,4601286799858160957,2586516713652293111,4396345830015319330,6040801905456533551,2442426550992577602,4605790399487693860,2586516713653341687,2184883698779022626,11177463839401000603,11210319956844819285,15199910107696485347,18023295043365461429,16839486839460990720,13380211681109451251,1855652089]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w183,w2,w4,w1,w15,w30,w184,w137],[w239,w2,w4,w1,w15,w30,w184,w137],[w17,w147,w2,w15,w30,w114],[w64,w17,w147,w2,w15,w30],[w17,w2,w4,w161,w30,w137],[w2,w4,w18,w240,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 251 [14636516204720426941,18071463926693411002,1089058693975124749,18018870209551507706,4766006790521495234,2219091742050872516,2469077269609398820,4768114955306265780,17430526447405712670,4917469476892209011,12365394751204291924,12686611128028714073,1120500168934708204,14009333621551330429,14776258669357027576,2612875912736210120,3596211407829122956,3246887303804424140,4775014970136216132,9293397800190213316,1139688662197145484,16081243731495496909,4092399308006539968,16104014377273911375,4774451407316907200,12837143381285155876,14088659073533016262,17925101533249932792,4260278468526443652,139409487]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w147,w2,w241,w4,w15,w30,w114],[w147,w2,w4,w1,w15,w30,w242],[w64,w147,w231,w2,w4,w15,w30],[w147,w22,w2,w4,w1,w15,w30,w243],[w147,w2,w4,w15,w30,w63],[w147,w2,w4,w15,w30,w220]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 227 [14049910450348432207,14708245187848679697,2385522082595315953,12759186759413976257,17802513208280593329,12785984586787011952,1977346004956017072,18428642930770513685,912852697872403568,17802478023924105145,18113407019261174128,1285480090517074165,4412807409963356477,1148683871100797681,6156686407878275319,1066246779954729393,2241620452389294061,10318049223925960469,11597309939465392948,18146444878040654654,1126168525388365649,3163008964411133738,17361912914987864644,2586738505706372879,16569009608907092604,2346416678132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w147,w2,w4,w161,w15,w30],[w147,w2,w4,w107,w15,w30],[w208,w2,w4,w15,w30,w63,w137],[w209,w2,w4,w15,w30,w63,w137],[w2,w158,w4,w15,w30,w63,w137],[w2,w4,w15,w30,w63,w199,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 275 [2219233121550519323,4764469887726569999,1953243862610680612,1959940640899971599,4775014128322626099,1090473797548482804,17523120158001832186,6039575930640350624,2683393128304727357,1519146009178872497,6535474167733296911,2473972706637951550,18162943681703166693,54310067033325011,922920013401165403,7052368800050319104,33707692553919482,13673201975967943695,14712707756653903147,17360002230883511789,1008454155484790976,954494634132508588,5727446571125915581,5745957220162446586,3124191009520662490,14686501012924739517,16995476398726773964,2670442128253263346,10086725888404050162,13622279517366385471,2288104793223977999,12969539767585690101,4593952922336222015,16058934516486488315,3278]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w200,w2,w4,w15,w30,w63,w137],[w159,w2,w4,w15,w30,w63,w137],[w2,w4,w161,w15,w162,w30,w137],[w244,w2,w4,w161,w15,w30,w137],[w2,w4,w161,w15,w212,w30,w137],[w210,w2,w4,w161,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 97) (nx := stop_x_6) (decHints stop_P 257 [13631170098802655421,16112768942134005629,12969198488506849728,1138509918189239756,16992340947186024124,2472745643383046384,1140519070342378767,13262957635301258236,3124191009935915986,15275311492716187581,16946935425959198015,10091999484545399763,3457630646201087263,6980576892639228667,1048344258475953276,14695755031478499679,16860740193856180466,9037454977755251175,2089214888037699447,18235017901788192555,10099547629350079696,10100305042108233502,10127602465873906959,17925750732263757303,18162436792773840720,12744994529864551564,3116407332271886202,5243545633029393444,12966393587991182607,17858657546164595709,15056304379880869811,14757468944231216399,17488289105246459384,14469238272510782477,4795255187109107916,18436381322864561982,56095444146]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)))) ++ (((stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15)) ++ (stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18))) ++ ((stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21)) ++ ((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ stop_d_7_25)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15)) (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18))) (LevelN_append (LevelN_append stop_l_7_19 (LevelN_append stop_l_7_20 stop_l_7_21)) (LevelN_append (LevelN_append stop_l_7_22 stop_l_7_23) (LevelN_append stop_l_7_24 stop_l_7_25)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 155 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w214,w2,w4,w1,w15,w30,w137],[w2,w4,w1,w15,w30,w110,w137],[w215,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 297 [165308978174294347,12856411016327898159,6895565260441410374,17682249317935436787,4910526637819255985,12983669869503586882,2266632703293125572,2607371032615699633,4910122138618577474,8017573103635986932,3399165422134895651,1293711743552322036,2603612912514888527,12817542564940303170,1222742764753981684,16317868884782191800,2364620856650515010,2612665580727582784,4909501122022339652,2716914284891345140,6192696942395663467,8053837103835520781,2459740289228579521,890058033979264781,1490996398657375324,4264435310103647684,17388762297531523573,5913825644617527649,4761467392327041605,103033613715441]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w4,w1,w15,w30,w133,w137],[w0,w2,w4,w18,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 154 [15163469635316398304,8408344202880028544,428888112527940983,1220773522723201504,280983428774497549,1220713955885844270,13889878807898280207,1220705361590292226,4781466031394669792,9652413542680405039,4788724223622394946,7928514593902409028,4909702203796767474,1102831598843200578,4824779356051030773,1005085771788645647,61]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w64,w0,w2,w4,w15,w30,w137],[w33,w0,w2,w4,w1,w15,w30,w137],[w134,w4,w20,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 250 [65582434149729712,2793409629894487554,955344713298670700,4624950728617903400,76418274836905812,15047160576797241902,17370175889911989280,955600136926453570,3184822438039974105,3080473974050058255,2307267023548369196,17595355876527580431,6701635315576904065,17882855328436661117,9804601436954234624,13042704756205486325,17370120914528572925,1081127858003061921,17595296635574767861,16172469466881002818,8410273292632159410,17667370771849022928,5978442949367639842,107925900295633805,580734554134807296,504531664256368699,14285174964775694158,17451434203070354161,242]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w2,w4,w112,w1,w15,w30,w137],[w219,w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 168 [16147654130159100640,17429099478074947570,11043100187535645047,481985233128341753,10367840616326738027,14508380841748419583,33765866128497813,17422033442216738975,17983367858641378359,10317610271722631297,7712045316943573481,2063143957932406192,14508380284559255034,71503098058595477,10533798347989192495,292621005017969401,2518885425620741934,3394757002523515932,15923602]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w27,w2,w4,w20,w15,w30,w137],[w2,w4,w20,w15,w30,w114,w137],[w33,w2,w4,w20,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 237 [15018097411121619424,4774453517165395975,4774383219431571968,11562974743753802306,2373845649457312,14038249728262471685,2306636584713306289,2604246205590437088,174840640450084,580734554134808591,3183086274636548,4769061437579464239,17293856391773170527,12847362684733365954,227419209261132474,2026621769819881920,12885293048642334786,1087038832663186106,17392863398726792656,9019350496985291776,14601173808540061919,16268670832587054209,2401358324465]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w2,w4,w165,w1,w15,w30,w137],[w2,w4,w1,w15,w30,w113,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 257 [8379980781412915531,13021683153085883642,9183701059185394164,12641456358618526900,11339947652951056137,17514386534265126767,10668914477883259184,6871185896562966777,6585659819751241405,6049652837207570841,14509636484928172703,2288390939581186549,17748542505159742972,3530082795357298572,8052985475288726559,1150383967533236735,8410043044874811795,12821143164181329739,13320959218222398932,7600237346445444900,11284276675825224041,10438510016009455772,2194853306425753849,13216786962907585948,8761589753445309302,18291877695864167836,10027817073469280172,11374343995210170874,11364144824092450204,24804279495752028]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w1,w15,w30,w133,w137],[w3,w2,w4,w18,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 162 [3996016547611046880,11249672502995023691,4284976710149670664,15986030181853389280,13886337095792445901,16203107527734070112,805332935826594248,15968882041065319691,332992618505979104,13977697662990506782,8623367405471494010,431636135756520131,15861609668184370692,3458000077639748431,405042766501903688,17883725919363763022,9439509465953992129]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w64,w3,w2,w4,w15,w30,w137],[w33,w3,w2,w4,w1,w15,w30,w137],[w2,w36,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 250 [409927654659065264,12817318070410715118,13317028420552236954,12347384311140178314,12539153494553833519,14540641191122362589,13454974115302296249,13454998657810013338,11148865024525386234,11147299619338926259,10064307910351782060,11284899339115203394,1093719036216343583,3104659998406283504,13309209459956036303,15985590617642085032,6851646356920915341,14540064979158892785,18000287208551536857,18305443678514847681,2496300560178192130,14988079644176745904,6703877698587664261,17710721492594283512,4774451277924795825,5621618522095625282,6727693903392087645,1086860941599]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w2,w4,w1,w15,w30,w245,w137],[w134,w10,w4,w1,w15,w30,w137],[w33,w10,w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 231 [16176929891527180768,4765974059353665409,4774985769527944226,7711765513646648836,11669360799069701552,18040585562077125711,6701362675619536397,14492401215208806687,8408344046071489013,32852630552679609,4098294284007732400,9223379666872168448,16085483488544944608,32335256058987232,10517548071374376455,26287080394939741,12682990802748388819,17438026760060186628,10961582672690815568,9011966802053363161,15409169111342459691,71740247175656837,14992225805327728053,1081127859354990037,1046302965]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w2,w4,w1,w15,w30,w140,w137],[w86,w4,w1,w15,w30,w133,w137],[w86,w2,w4,w1,w15,w30,w120,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 268 [3984406625933113163,5425621135912630091,5443401339935573933,2374214264844512378,17044700631287336755,3323548907309313231,16257989436333070767,16051364675706355632,6591825967446470010,12532425358296446647,2376402015589895950,1029971980630077120,15806702287653219820,13098087980356455967,10233998367461428063,8110642993957624044,2162773958029964464,17054478593598632463,10517278280648733664,10235221832408604667,1125910905929706988,17054546868802031410,10732829613495673005,9520431551394818859,13699751750553611693,14193692231028419738,1005201220768082747,17054299186568998238,1368548795556481151,18019736668681720111,6647247034337909266]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w118,w86,w2,w4,w1,w15,w30,w137],[w147,w86,w2,w4,w1,w15,w30],[w64,w86,w2,w4,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 239 [2246961833548131010,14609689031253458734,17888203728590671566,9795588947138948487,3110833897255157173,18074299370912415343,4556403928990592394,15600447864915686200,15352578706847629002,5886685601967987418,16507129768693406481,13338291784102206898,3319745706844101521,14898384461973126380,17010471090597335479,12761823729367620081,1144194464956636605,12804045018735779534,409919232752131857,16196052596952161024,4952179019956881090,17026892676501258240,5777933536037696856,7795173175635762693,1033565036379761694,6160739526628911605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w2,w4,w1,w15,w30,w228,w137],[w134,w24,w4,w1,w15,w30,w137],[w24,w2,w4,w1,w15,w30,w120,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 244 [11565244126368643552,3895435599879993344,2764986005083873523,2255624323739915071,16212101972005621241,12707783776604807410,3693500479707306758,3798240530435880463,4752142046317469946,14492403907857039859,2163781110523253973,5437164166241298251,13249725343726501895,2233794211337930756,1095325726346510338,16109926530262769462,517366053766036960,3895391641257959536,3078969228480692723,15411563755681790287,4542477294483283850,5738134852334557875,17536469339488302012,17314938364021043986,18307098345424155457,17800200584501997330,5715735614059641362,328944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w118,w24,w2,w4,w1,w15,w30,w137],[w147,w24,w2,w4,w1,w15,w30],[w24,w2,w4,w15,w30,w114,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 209 [2734506254224715778,8084888220690556402,4751965577279979271,4446501923583895029,18333920075606825251,11041564181214571852,4752457833221771067,1091544975417484787,2139510272943935733,12890742566249512469,1981040750736839517,1566715838369427729,15804780201744641822,2140020379427599323,3404164094353283313,4751439185909514252,31642873858392064,16174643654449750768,2252348601000190065,10361672257255892788,9291462047329845489,2196845144437686302]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w134,w4,w1,w15,w133,w137],[w2,w53,w4,w1,w15,w30,w133,w137],[w17,w2,w4,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 251 [9749014125697349451,12652566149477125000,18437982332010851062,18437982692610989969,2305295426123915446,6950825804665164281,3684214863481496752,11211425153860485647,12875848487984233230,443086404424287746,7184721210632437792,3684225623270006173,1148973335085431222,13983431633101612644,2376717264551926731,11364255277291020538,272252321831821087,12875847906900313024,14826571098523158018,48132481195096205,11357299342641974047,4332729901534922299,14674695453228123075,3607161458061487374,10649520717516950475,2374453359337540859,4369071252212366556,12338926037579845066,89]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w2,w187,w1,w15,w30,w137],[w141,w2,w1,w15,w30,w137],[w147,w2,w4,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 175 [2605015798013510112,4818926523804099620,941517369070453760,1084571953181815007,1080935322454388945,11374337905166712836,15699711095730141596,11262954905133874701,11081310946161647069,15871211950822251932,18193692792123691241,1391381514944609532,11094865123969733311,13186470541745271057,8938502606756472545,17407223179591351548,14475127828245569856,1526179035184353223,508]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w27,w2,w4,w15,w30,w133,w137],[w2,w4,w1,w125,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 199 [2018096536486576,12694399346835139371,516632716065308678,2163698176040042503,8070577940188823595,17946610460613807872,17349540184477150096,17488479684258289179,2817013260554128,3101026324533420282,2165586009871530255,11565385305889763663,17789409009966385155,17965970390884938323,13748041462775231264,13833811157302874623,6775296594426223363,16923098575889498639,2259841598708696240,1147325737416504777,48955402707144498]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w53,w4,w1,w15,w30,w133,w137],[w17,w4,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 213 [2373505538175558451,7379318545761025478,11341817996455665760,1094909398313199261,13599916066419454770,18425605258071153563,2373976665848155976,16990311071281495195,17519269873314757041,11222015444272268064,5696473814550969276,4335667600160928763,15856290885068529904,13887005361494150559,4254630546929091520,7366828011536751883,13597247928872865596,14107736306482007500,13886299746645098675,1097807450189922224,14689683003870486770,14689858850686119484,3607156867421422095,15982357864629918940,66022425768690]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w187,w4,w1,w15,w30,w133,w137],[w187,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 129 [9284662540391311584,7366587583088943375,16187377368152055197,940561787582703205,10305992970508296463,2157759322746986086,1220482293895913429,2161957683776772320,937046701968114479,17738667244360093967,17297500371325678877,2158919797140578408,1220489514268213014,2161957683776772320,14992747233197346239,68174268403952]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w141,w4,w1,w15,w30,w133,w137],[w141,w1,w15,w30,w133,w137],[w147,w4,w1,w15,w30,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 210 [867855580079899616,15963517674130027403,10320856212535024670,12734448911976616119,13309978629643853315,705308043965481152,13889295616032804614,16857185339079850992,15693040141365736160,3245700244855967197,17717404599878159824,2159679090599175709,13864596009387924662,14799355093363072496,10236066288273141248,10030345267114270108,15968882041065343756,3691565992248988640,1697640992548355323,7018315150578294257,18229582113127216271,2206495613432755836,18163705451360907743,18229581860379279868,8069601920050913148,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w4,w18,w15,w30,w133,w137],[w27,w4,w15,w30,w133,w137],[w4,w1,w125,w15,w30,w133,w137],[w4,w1,w15,w30,w201,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 220 [17518776116358214112,12746859165125575473,2233795375206440447,17573078979924401651,3599223958930518816,5704887491859853811,10444613960625487885,3158416133581712171,10444606264177655119,16072485107719649551,2818683641966456417,3459344143564214059,13227345949246829071,6277448166282072306,2262621066164296144,1084372580869206222,16207520121502102322,18127543143108837299,779125002707628511,12695804313077345470,13815312061746508735,2374309661658242755,16053888740833304819,4265752996041686538,17951131766174380847,17933466704367556381,4291375126533920541,13816959766245728251,31259047365385731,157]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w2,w4,w1,w233,w15,w30,w137],[w134,w2,w53,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 208 [8668150238398429003,12931159143065602874,13219388853434414260,17956962658937162612,3895388694292853299,16104606137667679263,8823078668932610288,8507148751011755867,2279681552444301150,6643923589098200836,2248456419291809375,17528558638211665716,16103584888285535041,7863890594385021809,15551536246812131577,12419122083972315814,12703367759559412589,3688005521748225287,11222010379617547791,3110583493106880365,17848812868956178352,3702229645139840545,16090652813177887611,33794637757553]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w134,w17,w2,w4,w1,w15,w30,w137],[w134,w147,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 217 [14803859405687860140,15189458033690590426,9016907129821043388,12370072901809842893,373517590258699477,12694287267443428560,2243342064712190919,3372487817761182642,4370459505804578611,1096543894850489803,1102693121810746166,17416857769336463614,1955038222745476064,1304673561450615225,12042046738808234417,1962195112720183569,3724788169873432347,1275002272694650067,1274829958092102541,12615059413881958683,8940127944879622093,15221166045261836721,2157643122496823544,13978324496376994791,8589125601231]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w134,w2,w4,w18,w15,w30,w137],[w134,w4,w235,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 190 [321915576874877040,8839624314366124123,8847127359808079375,8070583437595013207,17573168893279629312,17524054940451812192,8205427674228714888,16379032326481440782,2248174944518365425,13220236765185750195,17831804214260233399,16666658162165107698,17667370773928343473,17848380083194179396,3130134598042488146,3585008099321213623,17507781984101004060,4274751825521930992,13055691181711815983,3350448730464706419,17421681627846787631,17506107422034304082]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w134,w238,w4,w1,w15,w30,w137],[w134,w4,w1,w233,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 184 [8409548402077694839,13148105967725229899,13188528676967762804,8878762065159203698,554065330514854367,2243346457773455483,9358263952232019890,13237348000306241139,16670106969259575031,6729488237609813749,13132317589199246415,5419931842528103284,5422887518067177291,5707177515461538999,3895408027653321716,16090574352519749875,17642834907562375152,17810452789366061085,3523137514824394592,3743534555887190520,17524549389591638559,3702226491422143297,69153823]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w134,w53,w4,w1,w15,w30,w137],[w134,w17,w4,w1,w15,w30,w137],[w134,w147,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 273 [13021833424900148077,8894036547208665015,10879507093429054843,8877497387767000508,13118712703706379984,13031336078110997959,2447620769282766771,15481046211556506445,13237784867326867382,13030279013632559545,1128184644084486375,16990311246604755190,16990312106833533361,13531543784392817073,15817168853558680521,5715908865880683708,3688110854487129300,15361723201562199567,14784135623924200668,10140918570704719659,2257134321322893020,15913385397537690354,12925598332992157628,17641968343513418940,9358283819984850258,14654991171538870524,13606834407989780188,12925598528436030924,4259245201484987852,17416314879536237851,1018376239984703517,15218715033658399547,12804217215684429764,9358353803702564791,16125998248724776908,14397587853983989121,2198816153911791]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w134,w4,w18,w15,w30,w137],[w134,w27,w4,w15,w30,w137],[w2,w4,w1,w15,w30,w246,w137],[w230,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 286 [10948347579860524535,17865058443777750791,17525211533428650120,18363584930332668768,1114597056033320328,17078549119618981641,3702226491399182320,6805703690169561887,8266123050941905167,1093126706622046071,1095325749083288249,3324204876620165814,17490027743092310495,1093126706633438048,3401082983350944809,5713838646053554609,13766924214327856908,2607069547831030607,9557943096900338212,1365791509527102626,12851939337996354114,16990307066955586374,13335996387798225648,14533716542118506409,2259739342622411195,14149665557909403082,17670768502611532885,15804779544447304193,9358308453543243807,12989017140800651769,17507776486323791197,341249]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w147,w2,w53,w1,w15,w30],[w64,w2,w53,w4,w15,w30,w137],[w33,w2,w53,w4,w1,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 265 [16520651823755517365,15799230180924022194,8205357291644115797,3293329669044575740,16088023636201128996,5877724444828049553,9065479933134954365,17617284758341071963,15141733531865960205,4756446895849962903,10780243928446561316,4808797833461132377,212235363048248708,4910118131480786245,10511212767616539458,17697267361943512768,17923354324308915172,4107556860763683072,11745651776442794227,17298222762643676074,2234049365108465408,15824275511101489402,1126456993561050975,13839487479483179504,2234049366074313147,18023125308021996986,15824412950616840960,71417811430281179,13380735219394535387,14536434038808183037,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w2,w4,w1,w15,w30,w184,w137],[w17,w147,w2,w1,w15,w30],[w17,w2,w4,w15,w30,w114,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 303 [18148344249546807741,15909955189260414733,15910052949724611215,5454405270827602399,13655469976914727391,13599108605516028889,12235027554877950364,17984016364717381852,13276538255466577728,13644762339402182092,11061393446403776363,5606058217141226429,10635674909162592988,15805620523613408153,6161475994966267337,10668908836915287497,6681442961517735748,6752404849538479579,8017752025311436213,17694374641104412092,6186757301920194528,18189837812982283700,3421661851978848541,2630370996586819340,12845546732993956642,3441589385412504358,2612849731712303870,2471545930419136527,1099490514518080708,2460140448665190952,13011426866859623460,10511199285855243724,13000838689256129062,2483796360652]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w64,w17,w2,w4,w15,w30,w137],[w2,w4,w18,w15,w30,w120,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 193 [15184648894752054141,17617407431666029511,6330574348528544920,4748699156136106411,13067363282234944364,12370057012202636026,6679099672599062212,13597544217517075371,17696238991778097994,15301747972080687389,3401082973805563871,15059324873092570929,9439509463586844543,4847277618275110868,15313082969883492308,3594751257501532927,3412599881743054895,16393946930451813624,3544330363334497009,16128309749358596858,5763891740259725823,24535]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w27,w2,w4,w15,w30,w120,w137],[w2,w4,w1,w130,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 210 [2252963862217405483,12878341289232478899,4807544683997513394,12767479625085625387,12685369523606294770,4768479723083554672,16335278170587474754,13335036393748055074,11801103081074050546,17488199702409163565,12776443109203454864,8429513890010352,887010810503749410,3401082968313478223,2276993996044356017,10563519043545476648,10538697085642447657,6612681398788682767,12767462094049310386,11066068321212218409,10773167327849204379,12820562545646881116,3317886724150009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w2,w4,w1,w240,w15,w30,w137],[w2,w4,w1,w15,w30,w247],[w118,w2,w4,w18,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 275 [12823073322327876674,17525827241681596912,17366407701606484867,11854285728042405684,12980572877830136962,6577140410878149676,4911054307848373938,12817880344380580930,2257780799267855532,15909910298865497547,15909871952794209054,6186611236118125771,6754754560826047707,6648856969447035618,18169706886414490706,14115966060964499982,2612778285838522319,11836627176783279195,17602198057778432554,4918622348577624625,16644863666260553141,16365857910289397007,4774521486626529073,2612725651718947394,2256570728620200178,2179301663357341491,3599275447836161295]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w147,w2,w241,w4,w1,w15,w30],[w147,w231,w2,w4,w1,w15,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 171 [2169536248072626513,18077894074325775077,15820606461216690656,2165968739509555473,1122449335852456766,1263574091876721044,5841543723545744305,3337538623116242833,13066474100301739791,1955039294734584097,1142536747502121234,1088494079386433479,5844315628920485831,1232609452145864945,8141867479767650745,12761823749768560889,6273357027441840561,1499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w147,w2,w4,w1,w15,w30,w243],[w147,w2,w4,w18,w15,w30],[w27,w147,w2,w4,w15,w30],[w147,w2,w4,w15,w30,w114]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 273 [6031798691461551029,4680057797558396219,16209020069923262361,17278004674275545567,4259062828380698561,10762967287842029809,2868731182919220443,6186779705537971657,12770937640866077659,4278355307990694691,17127492735813244219,6751710671398860016,1375037915356393795,2126226682828386783,13669935272000709361,17385635513545273165,6008635535068880738,7129728459312612691,15805317117279945230,8961515531250123189,17550383554353636418,6064042480466863901,5716008867532561221,1072685448063163899,14972160659802880847,11597246521189484495,2470156156228701979,14050145146423624740,5174582953768002599,17307160694229995999,98]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w64,w147,w2,w4,w15,w30],[w33,w147,w2,w4,w1,w15,w30],[w2,w4,w15,w30,w63,w137],[w2,w4,w15,w30,w220,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 273 [7129588480406020849,3456827132172657393,18055457646792631030,1807206101215940098,17586820159171271327,18193514579941984541,12912758426424868092,3616868870261519709,2536149115976431929,17128837681026416948,13065881344590336752,1120706917581585501,134827544891366896,69737554840343859,10511172897241829261,3710118354392134993,16505266156886307669,17330115635203012545,2253803068556587136,11664042255143940595,2247832840405306369,17555558194451001843,2161407612566850077,5656798835432549696,12891570887747702635,16058935510025683173,17488012559649819854,17666351939839532688,10446397488531003194,12626674072424360747,7807920608382940483,1092983188070620012,35232188690657977]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w2,w4,w161,w15,w30,w137],[w2,w4,w107,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 155) (nx := stop_x_7) (decHints stop_P 123 [2159311223282710004,3600488227465557882,5532402724078842655,17874586405641429471,4836662117153174656,16797860104089153347,12907135666542808683,1138296834675736821,17343222492922245608,1049281758149484160,486507540569065119,2661667993231093803,17488012552038765232,10511170791531941776,14317707061499061695,10444382756757033654,40799273283694188]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))))) ++ ((((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25)))) ++ (((stop_d_8_26 ++ stop_d_8_27) ++ (stop_d_8_28 ++ stop_d_8_29)) ++ ((stop_d_8_30 ++ stop_d_8_31) ++ (stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_26 stop_l_8_27) (LevelN_append stop_l_8_28 stop_l_8_29)) (LevelN_append (LevelN_append stop_l_8_30 stop_l_8_31) (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 94 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w2,w4,w1,w15,w30,w137],[w2,w4,w20,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 184 [12712296920658085700,8018698028706317349,6639930672375415841,12961434769281768260,525574186223028996,2604241814942052427,6846670193889854020,144772628417355816,7201553797580001522,18261833704095022447,571992200683339734,5280832617072063456,481985233128014073,2825794259103851,414571993368559624,5624871690173735004,10961747141377654575,142909117528057]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w3,w2,w4,w1,w15,w30,w137],[w10,w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 188 [13000602896824140868,11491667237592741638,14517790830837594256,2162886724877376661,525644558391095371,15945356496049573963,292615507583818057,349011877273028719,9366884005212705796,4818994510381936537,11529315130356204976,9223419249287491744,16130486885591400928,7927654337289782785,16160081229910262338,8078877667413459010,1099150995998831263,17586346471311023604,32797]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w86,w2,w4,w1,w15,w30,w137],[w24,w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 164 [321808640778746538,13405627325181507419,17819489007911630724,12703488472912977091,5420627831495994884,2206894662582553351,18176488159799783341,282228132449062941,16893217640741138551,48041770076076757,12712260627729498352,1828522365180678,11952794228789870600,2208699275467042464,5754265480950576159,16891310811121720816,17590882731766181891,229658372]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w2,w4,w1,w15,w30,w133,w137],[w4,w1,w15,w30,w133,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 153 [4177335455823443696,9941698273366568960,17573218369448903400,4620280553482096392,6907660090222890224,16184520200945007063,6559123812265798386,723864587847206576,9809114669010778624,6630989562313186944,959219372916497408,17431351622652460207,8502145172439212012,10308369518335319965,16158503626458846449,46990828441228530,9809114669010776591,18001088884168886431,117]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w134,w2,w4,w1,w15,w30,w137],[w134,w4,w1,w15,w30,w137],[w2,w53,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 270 [321808640778745992,8596064398126528347,8410481461487445178,9153368173599569351,8102099357235442864,9820644846519387979,2445582933575727112,1151497048815503179,2447212847946490102,2157269259596724879,2199734656360187796,8207916913907529279,16102074209861071039,12175237464652221505,1108152413035395455,12173827553209366774,5899601110027006495,8754784940500324208,2447160665809908255,4756491718094652943,12612607566728537124,1099157291946474236,2788408928951250356,2901485563413154395,10365954129884726340,3153685506092047908,2611714636499919940,8931176976999096132,241601590575850]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w17,w2,w4,w1,w15,w30,w137],[w2,w4,w1,w15,w30,w120,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 186 [11144847835806306169,11864092819008697435,11014750229180452745,17625204075208755675,17919783466582361240,15823920504638250905,15894502450819015140,10365950406656236980,16111902266886143653,11368750434854324817,17964652845153734073,1098462277389070170,17985159214203996532,4821175868280988801,5084446280278884601,5024133989342855471,16737990095550134635,17586445070379204849,16737770056561326610,3862981998402449]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w118,w2,w4,w1,w15,w30,w137],[w147,w2,w4,w1,w15,w30],[w2,w4,w18,w15,w30,w137],[w27,w2,w4,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 250 [12851910528158794818,16089719090913110822,14005170389458914897,2604280105064576069,16751974715638796098,134897930825899507,4794227525203275309,16736011759301968932,9510760045877543491,1593708783711024143,3405956004985946075,17653226308601245110,14943775095846604608,16931757772720946618,7130401281943532175,18430294559232346612,5057346390955377728,18155751144333442751,17331540003915562236,10305114588779491462,17355465940645715441,7562422415710859380,12747245073149747679,14941636705384127485,2266703828531602864,17777591079737408947,16881488066276730397,1102246761645183217,17946596718266109817,5710932753903580331,10444216494868589553,335]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w2,w4,w15,w30,w114,w137],[w64,w2,w4,w15,w30,w137],[w33,w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 164 [16751692422257834228,17618350155767080627,10317433324937799835,17430825436818644615,12819128999588077282,6587459329683487461,7785544037712617246,14816561500938780288,3315478257203017414,7783054411334324159,17811988246631346664,17596707120064967908,18324983287220424676,15789242773240769508,431698350857110491,17496270090116919935,17725521517927976748,14928573836721766239,17725519318904979363,4516723243372904927,12154581388212679656,125038]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ stop_d_9_7)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 stop_l_9_7)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w15,w30,w137]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 63 [7735837199812719455,430188299468888939,6565787074119069823,17940364687163747179,17704634397220708135,17777317892796935030,13093852763058559959,6668244065408514694,1480]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18389225690420512085
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 41) (p3 := 43) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127794__k13

theorem PEqualNP.Outside.V_meta_127794__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389225690420512085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389225690420512085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127794__k13.upper, PEqualNP.Outside.V_meta_127794__k13.lower⟩
