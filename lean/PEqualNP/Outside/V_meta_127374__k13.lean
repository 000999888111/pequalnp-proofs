import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127374__k13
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
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def w0 := 12297829382473034410
def w1 := 14178673876263027908
def w2 := 11719107999768421026
def w3 := 14757395258967641292
def w4 := 11574427654092267680
def w5 := 723401728380766730
def w6 := 13889313184910721216
def w7 := 868082074056920076
def w8 := 17361641481138401520
def w9 := 16204198715729174752
def w10 := 15914838024376868060
def w11 := 17216961135462248174
def w12 := 2459565876494606882
def w13 := 5787213827046133840
def w14 := 3472328296227680304
def w15 := 9838263505978427528
def w16 := 12249977906276641280
def w17 := 18374966859414961920
def w18 := 4957412933946328268
def w19 := 3038287259199220266
def w20 := 12898506148373639936
def w21 := 5497853135693827148
def w22 := 2497847057451721386
def w23 := 768438411859724970
def w24 := 913681716079365294
def w25 := 922126094231669964
def w26 := 15010726603536781392
def w27 := 9259542123273814144
def w28 := 8102099357864587376
def w29 := 9799982325021313024
def w30 := 8574984534393648896
def w31 := 11529390970613309440
def w32 := 6845575888801652480
def w33 := 5832250510525092080
def w34 := 14699973487531969536
def w35 := 17294086455919964160
def w36 := 47851476196393130
def w37 := 13835269164735971328
def w38 := 4539697694678990592
def w39 := 3526372316402430192
def w40 := 3617008641903833650
def w41 := 6076574518398440532
def w42 := 18085043209519168250
def w43 := 18229723555195321596
def w44 := 4919131752989213764
def w45 := 17940362863843014904
def w46 := 9847833801217706154
def w47 := 11577242446809702570
def w48 := 18413248040372076424
def w49 := 1080880403494997760
def w50 := 17654379923751630080
def w51 := 18082228416801733360
def w52 := 17510262536618963712
def w53 := 18226345803934399728
def w54 := 17506321826814554866
def w55 := 15046755950319947984
def w56 := 17651002172490708212
def w57 := 12731870419501494448
def w58 := 17072280789786094828
def w59 := 14468034567615334600
def w60 := 16927600444109941482
def w61 := 12153149036796881064
def w62 := 70369817935872250
def w63 := 6147507294877799760
def w64 := 67555025218437360
def w65 := 18422818335611355050
def w66 := 18442521884633399280
def w67 := 3674993371882992384
def w68 := 14916149568230969088
def w69 := 57421771435671756
def w70 := 18389305796714557488
def w71 := 18446462603027742720
def w72 := 18374686483949813760
def w73 := 18446727516610621680
def w74 := 1085086035472220160
def w75 := 264913582878960
def w76 := 1152640029898506240
def w77 := 67818908009165040
def w78 := 17361376567555522560
def w79 := 18062524867779689130
def w80 := 17293822573129236480
def w81 := 17365598692207165440
def w82 := 1081144286285725440
def w83 := 17294102948594384640
def w84 := 6144129543616877892
def w85 := 12288259087233755784
def w86 := 18432388630850633676
def w87 := 18384537154654240546
def w88 := 12252792698994076170
def w89 := 15924971278159633664
def w90 := 18420003542893920160
def w91 := 17316604797659443280
def w92 := 9982943851654580874
def w93 := 18388477864458649392
def w94 := 17348130476094714048
def w95 := 10091594850547567628
def w96 := 17197820544983690922
def w97 := 1012762419733073422
def w98 := 3074316605982386858
def w99 := 4557361348983324672
def w100 := 15408221703705526272
def w101 := 3038428546443422378
def w102 := 2315037856128608938
def w103 := 14974187289516638208
def w104 := 2459715994191571626
def w105 := 3472540227093983472
def w106 := 2459574706947369514
def w107 := 13889101254044418048
def w108 := 14757170082422194176
def w109 := 13889366167627297008
def w110 := 14757382013288497344
def w111 := 18446687779573189836
def w112 := 225176545447116
def w113 := 3689292520605548544
def w114 := 16915778314696714944
def w115 := 3026465129785993728
def w116 := 15348501729628968192
def w117 := 12297641735351828480
def w118 := 18062513142518968320
def w119 := 6917247554274918400
def w120 := 18419722480234004480
def w121 := 11600991167830753280
def w122 := 11574251045037015040
def w123 := 6196671613727866880
def w124 := 18419899089289257120
def w125 := 11601167776886005920
def w126 := 5832161518802698240
def w127 := 11529479962335703280
def w128 := 18082139425079339520
def w129 := 17316340571271331840
def w130 := 18398611856975790080
def w131 := 45300909867069680
def w132 := 17364192047467724970
def w133 := 5787390436101386480
def w134 := 18422817605466914560
def w135 := 6125175870115086080
def w136 := 18378908608601456640
def w137 := 48038393173158570
def w138 := 71776119077928960
def w139 := 17678035916428738560
def w140 := 768614333720210090
def w141 := 6193856863960104960
def w142 := 723578337436019370
def w143 := 18442520853841248000
def w144 := 6872211557990727680
def w145 := 12249790989299875840
def w146 := 67553994426286080
def w147 := 12249978636421081770
def w148 := 17294087486712115440
def w149 := 6124988953138320640
def w150 := 12610095452247822080
def w151 := 18085032171453214960
def w152 := 768438414544120490
def w153 := 18446462598732840960
def w154 := 723401731075648170
def w155 := 6196747256691901644
def w156 := 71776995251257548
def w157 := 5787213829741015280
def w158 := 17654379921067234560
def w159 := 6845575891486048000
def w160 := 11574427651397386240
def w161 := 5836383643454341120
def w162 := 12610271374108307200
def w163 := 12610360211211878348
def w164 := 18446744069414584320
def w165 := 12659530243715891200
def w166 := 17294086451893370880
def w167 := 17361641477096079360
def w168 := 1080880407521591040
def w169 := 11529496300391301068
def w170 := 12250072242377785292
def w171 := 6182410724573992396
def w172 := 6196766165990113280
def w173 := 71777214277877760
def w174 := 6196671616579993600
def w175 := 12250072238086225868
def w176 := 12249977903424471040
def w177 := 18446649518561733120
def w178 := 12297829379609722880
def w179 := 720586938347727360
def w180 := 11596945993147351280
def w181 := 1152654100211371212
def w182 := 6196671612301803520
def w183 := 12249977907702726400
def w184 := 12250072242364415948
def w185 := 17365810670586495180
def w186 := 11577242444125307050
def w187 := 11529493001856416972
def w188 := 17063273453090303180
def w189 := 6917353101485670400
def w190 := 18446638524888227840
def w191 := 16140844769822624972
def w192 := 6917331993331977420
def w193 := 71776999529499852
def w194 := 18374966855136706560
def w195 := 17279449533789302732
def w196 := 5836472698242334720
def w197 := 18446655017562648320
def w198 := 15924671987658509516
def w199 := 5836454888371863756
def w200 := 17207390840222969548
def w201 := 6196671612285091840
def w202 := 12250072457129492480
def w203 := 18446649520004508160
def w204 := 17726062584341176320
def w205 := 15996729581713214668
def w206 := 18446742978476179200
def w207 := 12250072240938352588
def w208 := 17726150545271418880
def w209 := 15996729582283640012
def w210 := 6182410727426162636
def w211 := 6196747259544063180
def w212 := 17207390839652535500
def w213 := 11529408768957788208
def w214 := 18082228415443806720
def w215 := 12614488002559715840
def w216 := 17364456269824000170
def w217 := 12321755117702348800
def w218 := 12321717518132545740
def w219 := 12307399674860142796
def w220 := 12321717515280384204
def w221 := 6124988955990490880
def w222 := 17207390840508186572
def w223 := 15996729581428001996
def w224 := 6196747255265820876
def w225 := 17365598688180633600
def w226 := 1152654104237952204
def w227 := 12249978052305529378
def w228 := 6196671613716725760
def w229 := 12249977906287782570
def w230 := 18216212550151634124
def w231 := 14973571340471959500
def w232 := 17365598688163921920
def w233 := 18230514996603768012
def w234 := 18432388629994982604
def w235 := 17316604794975047760
def w236 := 11529390967928913920
def w237 := 6845751810662137600
def w238 := 72057589742960640
def w239 := 18374967950353367040
def w240 := 12610271371172249600
def w241 := 5764695488242712320
def w242 := 1152657617521213440
def w243 := 5836471947981967440
def w244 := 5836472699589775440
def w245 := 5832250509167165440
def w246 := 12614493560247418880
def w247 := 6196953082966835200
def w248 := 5832426432385577200
def w249 := 12250071364765024000
def w250 := 5832250513209487600
def w251 := 18446649520004464640
def w252 := 12249790990742650880
def w253 := 11529390971971236080
def w254 := 6148820870539182080
def w255 := 1085367505901322240
def w256 := 1085086039514480640
def w257 := 12321755120554519040
def w258 := 280379743338240
def w259 := 18422818331321958400
def w260 := 18398892593229332480
def w261 := 12659353634660679680
def w262 := 11596770073971261680
def w263 := 12321568200725626880
def w264 := 5787390438796226800
def w265 := 6125175872967212800
def w266 := 12297641732488560640
def w267 := 6149102336926023680
def w268 := 12250071361912832000
def w269 := 6196672707501752320
def w270 := 6196672708933386240
def w271 := 5764695487991050240
def w272 := 12610271371423911680
def w273 := 18422818335600213760
def w274 := 15982393050165739468
def w275 := 11574515955925053680
def w276 := 12250071361912897280
def w277 := 17361376563513262080
def w278 := 12321754752646840320
def w279 := 12249978633568911360
def w280 := 264917625139440
def w281 := 18398892597507587840
def w282 := 18446649520004529920
def w283 := 6148914689804861440
def w284 := 6196765435862384640
def w285 := 12321755047556786926
def w286 := 17678305657733775360
def w287 := 1152921500311879680
def w288 := 11529402695874030250
def w289 := 1152640033925038080
def w290 := 18216212549346315468
def w291 := 11529390970792225450
def w292 := 17654204001891144960
def w293 := 17723165732147036160
def w294 := 11577066524949217450
def w295 := 17365599783380582400
def w296 := 723578340130859690
def w297 := 1081144290312257280
def w298 := 18442521884617670400
def w299 := 18446479095702224640
def w300 := 11574438689463380650
def w301 := 17294102944567852800
def w302 := 17365863601763450880
def w303 := 18374686483966525440
def w304 := 187649984473770
def w305 := 17316428875798958160
def w306 := 18398705676252610560
def w307 := 12252616777133591050
def w308 := 18378925161421209600
def w309 := 48038396025285290
def w310 := 67818912035696880
def w311 := 6196765435845672960
def w312 := 47851479048563370
def w313 := 12252792696309680650
def w314 := 67555029245030640
def w315 := 12249978633568955050
def w316 := 17294087482685583600
def w317 := 17361464869388308560
def w318 := 18374779939586069760
def w319 := 12297652770722941450
def w320 := 18374702972597702400
def w321 := 12297642462644142250
def w322 := 17361377594321142000
def w323 := 12659337080509235200
def w324 := 18422537230001766400
def w325 := 12321567108377804800
def w326 := 18398892232440938240
def w327 := 12297923203170304000
def w328 := 6148820867675914240
def w329 := 47851476185251840
def w330 := 12297641736783462400
def w331 := 18374686479671623680
def w332 := 6124988951712235520
def w333 := 71776123356119040
def s0_T := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w6,w3],[w7,w0,w3]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w3,w9],[w10,w8]]
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w11,w8],[w12,w3,w8],[w4,w3,w8],[w13,w3,w8]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T := 7668058320836127338
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64]
def s3_QM : List Nat := [1,4,16,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_1 : List (List Nat) := [[w0,w6]]
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w6,w3],[w0,w6,w8],[w0,w6],[w7,w0,w3],[w14,w0,w8]]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 5 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 5) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 7694517372380015304
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (61680,4,[1,0,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(43690,4,[1,3,2],false),(61680,4,[1,0,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[]),(3,[(0,1,2)]),(1,[]),(0,[(0,0,2)]),(3,[]),(2,[(0,0,2)]),(1,[(2,1,2)]),(3,[(2,1,2)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(2,[(0,2,1)]),(0,[(0,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s4_QM : List Nat := [1,2,4,16,32,256,1024,4096,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3,4,6,5,7,8,14,16,23,20,9,17,18],[21,22,28,15,19,25,24,26,29,43,27,30,31,36,37,38],[39,40,41,45,32,33,34,35,10,42,44,46,47,48,49,11],[50,51,52,12,53,13]]
def s4_d_3 : List (List Nat) := [[w15,w16,w6,w17],[w18,w15,w16,w8],[w15,w16,w6,w8],[w15,w16,w6],[w19,w15,w6,w17],[w0,w20,w3,w8],[w21,w0,w6,w17],[w18,w0,w6,w17],[w22,w16,w3,w8],[w23,w16,w3,w8],[w18,w16,w0,w6],[w19,w16,w3,w8],[w19,w16,w6,w3],[w24,w0,w3],[w25,w0,w6,w17],[w0,w3,w26,w17]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 12 [55191187632416]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 16 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w27,w0,w3,w8,w17],[w28,w0,w3,w8,w17],[w29,w0,w3,w8,w17],[w30,w0,w3,w8,w17],[w15,w16,w3,w8,w17],[w15,w16,w3,w8],[w15,w0,w6,w8,w17],[w15,w0,w6,w17],[w21,w0,w3,w8,w17],[w31,w0,w3,w8,w17],[w32,w0,w3,w8,w17],[w4,w0,w6,w3,w17],[w18,w0,w3,w8,w17],[w33,w0,w3,w8,w17],[w16,w0,w6,w3,w17],[w7,w16,w0,w3,w17],[w16,w0,w34,w3,w8],[w16,w0,w3,w35,w8],[w29,w16,w0,w3,w8],[w18,w16,w0,w3,w8],[w31,w16,w0,w3,w8],[w33,w16,w0,w3,w8],[w16,w0,w6,w3,w8],[w16,w0,w6,w3],[w7,w16,w0,w3],[w36,w0,w6,w3,w8],[w36,w0,w6,w3],[w36,w7,w0,w3],[w19,w0,w3,w8,w17],[w0,w37,w3,w8,w17],[w38,w0,w3,w8,w17],[w0,w6,w3,w35,w17],[w27,w0,w6,w3,w17],[w19,w0,w6,w3,w17],[w0,w37,w6,w3,w17],[w38,w0,w6,w3,w17],[w22,w0,w3,w8,w17],[w39,w0,w3,w8,w17],[w23,w0,w3,w8,w17],[w25,w0,w3,w8,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 16) (nx := s4_x_3) (decHints s4_P 135 [4298276152513022240,10901932818972684646,12759172851930527547,1634815521651884325,3511603405458714801,8914349956935652145,7388266116536821707,12878186858867221035,12745233881443274383,2317028017541946151,554787944250137394]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 40 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w15,w0,w3,w8,w17],[w4,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w16,w0,w3,w8],[w36,w0,w3,w8],[w0,w6,w3,w8,w17],[w0,w6,w3,w17],[w7,w0,w3,w17],[w0,w34,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 40) (nx := s4_x_4) (decHints s4_P 237 [16157546196078493952,25643914420859152,1995693529840486675,13596378417698234673,2387243242423825200,3761005159406861076,2072565995618812225,7260703935809577371,6779116199530996033,17012871493227080796,16156033399653073329,13979264563217051312,2163329199007158824,2462630100678622331,5982193406030503997,15548823732484068661,16934168748101344772,5871867837863193907,15301191514780343437,13456257578]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 10 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 10) (nx := s4_x_5) (decHints s4_P 28 [5422680990374629385,12700268621440596401,21568]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w40,w0],[w41,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w3,w42],[w13,w0,w3],[w0,w3,w43],[w14,w0,w3]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T := 9404222468949967490
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128]
def s7_QM : List Nat := [1,4,8,16,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w5,w15],[w12,w4]]
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w15,w0,w8],[w12,w0,w8],[w4,w0,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [272]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T := 13599952493558414524
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w28,w3],[w21,w8]]
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w15,w3,w8],[w44,w3,w8],[w4,w3,w8],[w13,w3,w8]]
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T := 9773523273477425058
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[3,1,2],true) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (61455,4,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (42405,4,[1,0,3],false) := mkEqSlice (src := 0) (dst := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(65280,4,[2,0,1],true),(43690,4,[3,1,2],true),(52428,4,[0,2,3],false),(13107,3,[0,3,2],false),(3855,3,[3,0,1],false),(61455,4,[0,1,2],false),(42405,4,[1,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_6
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[(3,0,2)]),(1,[(3,1,0)]),(3,[]),(0,[(2,1,2)]),(1,[(0,2,0)]),(2,[(3,1,2)]),(4,[]),(0,[]),(2,[]),(5,[]),(6,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,32,128,256,512,1024,32768]
def s9_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 13 13 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,4,2,8,10,9,6,7,13,5,15,16,3,14,21],[22,23,11,17,18,19,20,24,26,12,29,30,32,36,39,40],[25,27,28,31,33,34,35,37,38,41,42,43,44]]
def s9_d_3 : List (List Nat) := [[w30,w0,w8,w45],[w30,w15,w46,w8],[w23,w15,w8,w17],[w15,w47,w8,w17]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [1]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w3,w8,w45,w17],[w30,w0,w3,w8,w17],[w30,w0,w3,w8],[w15,w0,w8,w45,w17],[w28,w15,w0,w8,w17],[w15,w0,w8,w48],[w30,w15,w0,w8,w17],[w30,w15,w0,w8],[w15,w0,w35,w8,w17],[w49,w15,w0,w8,w17],[w12,w0,w35,w8,w17],[w49,w12,w0,w8,w17],[w32,w0,w3,w8,w17],[w49,w4,w0,w3,w17],[w0,w3,w8,w50,w17],[w0,w3,w8,w50],[w5,w0,w3,w35,w17],[w5,w49,w0,w3,w17],[w0,w3,w8,w51,w17],[w49,w16,w0,w3,w8],[w19,w0,w3,w8,w17],[w38,w0,w3,w8,w17],[w38,w0,w3,w8],[w49,w0,w6,w3,w17],[w2,w0,w3,w8,w17],[w0,w3,w8,w52,w17],[w7,w0,w3,w35,w17],[w7,w49,w0,w3,w17],[w22,w0,w3,w8,w17],[w0,w3,w8,w53,w17],[w23,w0,w3,w8,w17],[w47,w0,w3,w8,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 49 [2491109804388593168,1202506400529257146,1335354673203712432,1858498232608]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 32 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w15,w0,w3,w8,w17],[w15,w0,w8,w17],[w12,w0,w8,w17],[w4,w0,w3,w8,w17],[w5,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w0,w6,w3,w8,w17],[w7,w0,w3,w8,w17],[w0,w34,w3,w8,w17],[w0,w3,w35,w8,w17],[w49,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 32) (nx := s9_x_4) (decHints s9_P 243 [4260793522242850307,1320207873827987467,1851305667250376785,12760017287459683243,13105566876590867717,1242995915762743974,2536094879885418588,560362464901561088,4770192786403156032,152102114326510476,13985385635220103324,3224579722325539786,5927636866010522418,18167825602932001852,318430872806437698,1424318574498627597,3684454701670155841,7043856027593490706,86243822636]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 11 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 11) (nx := s9_x_5) (decHints s9_P 26 [11171372505714983865,6581558637143699552,27494]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T := 1736164148113840152
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16]
def s10_QM : List Nat := [1,2,4,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 63 2 6 64 65 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s10_d_2 : List (List Nat) := [[w15,w11,w8],[w0,w3,w54],[w0,w3,w55],[w0,w3,w56],[w0,w57,w3],[w0,w58,w8],[w21,w0,w8],[w0,w59,w8],[w40,w0,w8],[w5,w13,w3],[w3,w60,w8],[w19,w3,w8],[w61,w3,w8],[w41,w3,w8],[w7,w14,w0]]
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 15 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w15,w0,w3,w8],[w0,w3,w11,w8],[w12,w0,w3,w8],[w44,w0,w3,w8],[w4,w0,w3,w8],[w0,w3,w8,w42],[w5,w0,w3,w8],[w13,w0,w3,w8],[w0,w6,w3,w8],[w0,w3,w8,w43],[w7,w0,w3,w8],[w14,w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 15) (nx := s10_x_2) (decHints s10_P 18 [12734510242861429248,28423090]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 12 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 12) (nx := s10_x_3) (decHints s10_P 12 [204618808509216]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T := 255020220199601034
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (42405,5,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(42405,5,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,128,256,512]
def s11_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [480]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T := 2893606913523066920
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32]
def s12_QM : List Nat := [1,2,4,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w15,w4],[w5,w12]]
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w15,w0,w8],[w12,w0,w8],[w4,w0,w3],[w5,w0,w3]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 4 [4112]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T := 1880844493789993498
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16]
def s13_QM : List Nat := [1,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w0,w57],[w60,w8]]
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w0,w11,w8],[w44,w0,w8],[w0,w6,w8],[w14,w0,w8]]
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T := 770127287490185904
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[0,2,3],false),(43605,4,[0,1,2],false)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,512,2048]
def s14_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,4,12,9,10,11,2,3,5,6,7,8,13,14,15],[16,17,18]]
def s14_d_3 : List (List Nat) := [[w62,w0,w3,w8],[w23,w3,w8,w17],[w63,w3,w8,w17],[w64,w49,w0,w3]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w4,w0,w3,w8,w17],[w0,w3,w8,w42,w17],[w5,w0,w3,w8,w17],[w13,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w0,w3,w8,w17,w65],[w0,w3,w35,w8,w17],[w0,w3,w8,w17,w66],[w64,w0,w3,w8,w17],[w49,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 34 [1153388866875524880,72446891250424587,12547]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 10 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 10) (nx := s14_x_4) (decHints s14_P 21 [1162556710596121312,2171216373749216]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T := 10272304543006887566
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,128]
def s15_QM : List Nat := [1,16,32,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T := 3154819677701024712
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(61680,4,[0,1,3],false),(21845,5,[1,2,3],false),(3855,3,[0,3,1],false),(43690,4,[1,3,2],false),(65280,4,[1,2,0],true),(52428,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,6,7,8,9,11,13],[0,1,2,4,5,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,256,512,2048,8192]
def s16_QM : List Nat := [1,2,4,16,32,1024,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 7 7 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,3,1,5,4,6,7,2,9,8,10,11]]
def s16_d_3 : List (List Nat) := [[w25,w67,w0,w8]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w38,w0,w3,w8,w17],[w0,w3,w68,w8,w17],[w67,w0,w3,w35,w8],[w25,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 4 [24672]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 4 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w6,w3,w8,w17],[w14,w0,w3,w8,w17],[w0,w34,w3,w8,w17],[w67,w0,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 4) (nx := s16_x_4) (decHints s16_P 88 [3531104065791607154,72094161407369313,86485669320429873,5403292819404048,1225300308526322513,20753687777701]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 5 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 5) (nx := s16_x_5) (decHints s16_P 18 [11761308783096103650,12299]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T := 3082760984134691528
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(43690,4,[1,3,2],false),(61680,4,[0,1,3],false),(52428,3,[0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[1,0,2,5,3,4,6]]
def s17_d_3 : List (List Nat) := [[w19,w6,w3,w17],[w69,w0,w6,w17]]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w0,w6,w3,w17],[w0,w34,w3,w8,w17],[w69,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 9 [13723767121]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 22 [16163441139034100244,503472689]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T := 9870352142957185274
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s18_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T := 773476399909171376
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (572662306,4,[2,4,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1347440720,3,[4,1,3],true) := mkSlice (w := 4) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (1431655765,5,[2,3,1,4],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4278190335,6,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (3284386755,7,[0,1,3,4],false) := mkEqSlice (src := 1) (dst := 2) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (2290649224,4,[2,4,3],false) := mkSlice (w := 3) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (4294901760,4,[3,2,1,0],true) := mkSlice (w := 16) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(572662306,4,[2,4,3],false),(1347440720,3,[4,1,3],true),(1431655765,5,[2,3,1,4],false),(4278190335,6,[0,1,2,3],false),(855651072,4,[0,2,4],false),(3284386755,7,[0,1,3,4],false),(2290649224,4,[2,4,3],false),(3435973836,6,[0,2,3,4],false),(4294901760,4,[3,2,1,0],true)]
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
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,3)]),(2,[(2,2,1)]),(3,[(2,1,3)]),(4,[]),(0,[(0,2,1)]),(3,[(1,1,3)]),(5,[(0,1,2),(1,0,4)]),(6,[(0,0,2)]),(5,[(0,1,2),(2,0,4)]),(4,[(2,0,1)]),(7,[(0,1,2),(2,0,4)]),(7,[(0,1,2),(1,1,3)]),(7,[(0,1,2),(2,1,3)]),(7,[(3,1,3),(3,4,2)]),(2,[]),(7,[(0,1,2)]),(3,[]),(7,[(0,1,3)]),(8,[]),(7,[(1,1,3)]),(7,[(2,1,3)]),(7,[(3,1,3)]),(3,[(3,2,3)]),(7,[(0,2,3)]),(7,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,5,7,12,13,14,15,16,17,19,20,21,23,25,27],[0,1,2,3,6,8,9,10,11,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,32,128,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,33554432,134217728]
def s19_QM : List Nat := [1,2,4,8,64,256,512,1024,2048,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 27 27 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,5,4,17,20,9,16,28,29,31,18,30,32,2,27],[8,19,6,33,36,34,35,38,39,40,42,44,22,46,25,26],[3,7,10,11,12,13,14,15,37,41,43,21,45,23,24,47]]
def s19_d_4 : List (List Nat) := [[w0,w8,w17,w70,w71],[w69,w0,w8,w72,w73],[w69,w74,w0,w8,w72],[w75,w76,w0,w3,w17],[w0,w3,w35,w72,w73],[w77,w74,w0,w3,w17]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 6 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w44,w0,w78,w8,w17,w71],[w75,w44,w0,w8,w17,w71],[w69,w0,w78,w8,w17,w71],[w69,w0,w8,w17,w71,w73],[w75,w69,w0,w8,w17,w71],[w69,w74,w0,w8,w17,w71],[w69,w0,w8,w72,w71],[w3,w35,w8,w79,w17,w71],[w23,w3,w35,w8,w17,w71],[w0,w3,w80,w8,w17,w71],[w76,w0,w3,w8,w17,w71],[w0,w3,w35,w17,w71,w73],[w75,w0,w3,w35,w17,w71],[w0,w3,w35,w8,w72,w71],[w0,w3,w8,w81,w17,w71],[w75,w49,w0,w3,w17,w71],[w82,w0,w3,w8,w17,w71],[w0,w3,w8,w72,w17,w73],[w0,w3,w83,w8,w17,w71],[w74,w0,w3,w8,w72,w17],[w77,w0,w3,w8,w17,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 6) (nx := s19_x_4) (decHints s19_P 66 [2465727138313736208,6943199980263996307,1959165964810222593,7096296133113326273,10649893885326680481,176939]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 21 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w44,w0,w8,w17,w71],[w69,w0,w8,w17,w71],[w0,w3,w35,w8,w17,w71],[w49,w0,w3,w8,w17,w71],[w0,w3,w78,w8,w17,w71],[w0,w3,w8,w17,w71,w73],[w75,w0,w3,w8,w17,w71],[w74,w0,w3,w8,w17,w71],[w0,w3,w8,w72,w17,w71]]
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 21) (nx := s19_x_5) (decHints s19_P 248 [517353208245397216,16149382152991150622,12838532979197075497,8912916888879686440,16303279149370443296,14632795368874160401,77723381752064987,1306359181377408528,6917811926063583758,16283945995402130864,1949215317650445648,2167658360321609744,1248079911144437004,802263834738163968,18148276985325427729,2369176391070601493,5827986865359884753,2340499684746607916,5555674693773689916,230283790529605297]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 9 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 9) (nx := s19_x_6) (decHints s19_P 44 [146093240817306624,180227686495422215,13454700399158268932,133931]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T := 11076772301649779128
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (255,3,[0,2,1],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(3855,4,[0,1,3],false),(61680,4,[3,1,0],true),(43605,4,[0,1,2],false),(255,3,[0,2,1],false),(13107,3,[2,3,0],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(3,0,3)]),(1,[(1,1,0),(0,2,3)]),(0,[(1,0,2)]),(2,[]),(3,[]),(1,[(1,1,0)]),(0,[(1,1,2)]),(1,[(3,1,0)]),(0,[(3,1,2)]),(4,[]),(1,[]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s20_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 12 12 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[4,5,2,3,6,9,0,12,13,14,10,11,1,7,8,15],[16,17]]
def s20_d_3 : List (List Nat) := [[w84,w3,w8,w17],[w85,w3,w8,w86],[w84,w3,w8,w86]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 3 [25014]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w3,w11,w8,w17],[w12,w0,w3,w8,w17],[w0,w3,w8,w17,w65],[w0,w3,w8,w17,w86],[w0,w3,w8,w86],[w67,w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 22 [4683815734114060082,992673808]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 6 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 6) (nx := s20_x_4) (decHints s20_P 30 [1878620688690075765,3031603169924415666,11]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T := 4385447053763558620
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (61680,4,[1,3,0],true) := mkSlice (w := 4) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (52275,4,[1,0,2],false) := mkEqSlice (src := 1) (dst := 3) s21_B s13_B s13_L (by decide +kernel)
def s21_Z : List SliceD := [(43690,4,[1,2,3],false),(21845,4,[1,2,3],false),(61680,4,[1,3,0],true),(52275,4,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,0,2)]),(2,[]),(3,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,64,128,1024,2048,4096,8192]
def s21_QM : List Nat := [1,2,32,256,512,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,4,2,5,6]]
def s21_d_4 : List (List Nat) := [[w0,w34,w3,w8,w17],[w0,w3,w8,w17,w86]]
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 5 [132128]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 2 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 2) (nx := s21_x_4) (decHints s21_P 18 [5899999589615804896,4068150]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T := 860453542122549744
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (4278255360,6,[4,2,1,0],true) := mkSlice (w := 8) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1431633920,4,[2,1,3],false) := mkSlice (w := 16) s22_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (251662080,3,[1,0,4],true) := mkSlice (w := 8) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(572662306,4,[2,3,4],false),(286331153,4,[2,3,4],false),(4278255360,6,[4,2,1,0],true),(1431633920,4,[2,1,3],false),(2290649224,4,[2,3,4],false),(251662080,3,[1,0,4],true),(3435921408,4,[0,2,3],false),(858993459,6,[0,2,3,4],false)]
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
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,3,1),(1,2,1)]),(2,[(1,3,2)]),(3,[]),(4,[]),(2,[(1,3,1)]),(5,[]),(2,[(2,3,1)]),(2,[(1,2,1)]),(3,[(1,1,0)]),(6,[]),(2,[(3,1,0)]),(7,[(3,1,3)]),(7,[]),(2,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,8,12,13,14,15,20,21,22,23,24,25,27],[0,1,2,3,9,10,11,16,17,18,19,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,256,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s22_QM : List Nat := [1,2,4,8,512,1024,2048,65536,131072,262144,524288,67108864,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 16 16 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,4,7,5,2,3,6,15,9,12,16,8,17,11,14],[10,13,18,19,20,21]]
def s22_d_5 : List (List Nat) := [[w74,w3,w8,w42,w17,w71],[w5,w8,w43,w17,w71]]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 9 [2083064451296]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 2 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w11,w8,w17,w71],[w3,w8,w42,w17,w71],[w5,w3,w8,w17,w71],[w0,w8,w43,w17,w71],[w0,w3,w78,w8,w17,w71],[w74,w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 2) (nx := s22_x_5) (decHints s22_P 199 [98517538945635552,17559072356556816,2464004463401418244,16215054497211248651,1161385213885808896,1157454860052926507,4617634727227176275,4616349047509287601,4266513263612526849,1307619876833351060,3747596469668024368,2537025371093861124,11682412204485915422,7726947846974487125,11289113530]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 6 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 6) (nx := s22_x_6) (decHints s22_P 52 [554271513696537344,12721331945502412929,7387031523257790532,1832235375405496]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T := 11140386617063807642
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,128]
def s23_QM : List Nat := [1,4,32,64]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 15 4 4 16 4369 65535 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3,4]]
def s23_d_1 : List (List Nat) := [[w14,w0]]
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w0,w6,w8],[w0,w3,w43],[w14,w0,w3],[w14,w0,w8],[w14,w0]]
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 2 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 5 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 5) (nx := s23_x_2) (decHints s23_P 5 [274960]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T := 3087264652482587352
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (61680,4,[3,1,0],true) := mkSlice (w := 4) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (43690,4,[1,3,2],false) := mkSlice (w := 1) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (255,3,[1,2,0],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (43605,4,[0,2,1],false) := mkEqSlice (src := 0) (dst := 3) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s24_B s10_B s10_L (by decide +kernel)
def s24_Z : List SliceD := [(61680,4,[3,1,0],true),(43690,4,[1,3,2],false),(13107,4,[0,3,2],false),(52428,3,[0,2,3],false),(255,3,[1,2,0],false),(43605,4,[0,2,1],false),(52275,5,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,1)]),(1,[(0,0,2)]),(2,[(3,0,2)]),(3,[]),(0,[(0,2,1)]),(1,[(0,2,1)]),(2,[(2,2,1)]),(2,[]),(1,[]),(0,[]),(4,[]),(5,[]),(6,[(2,2,1)]),(6,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,6,7,9,11,13],[0,1,2,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,64,128,512,2048,8192]
def s24_QM : List Nat := [1,2,4,32,256,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,3,2,7,8,10,9,4,14,5,11,15,16,17,6],[18,19,20,21,22,23,24,25,27,29,32,33,37,38,26,28],[30,31,34,35,36,39,40,41,12,13]]
def s24_d_3 : List (List Nat) := [[w0,w55,w17,w87],[w12,w19,w55,w17],[w23,w12,w8,w17],[w12,w88,w8,w17]]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 4 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w15,w0,w35,w8,w17],[w64,w15,w0,w8,w17],[w0,w3,w55,w8,w17],[w0,w3,w55,w17],[w0,w3,w8,w17,w87],[w12,w0,w54,w17],[w12,w0,w55,w8,w17],[w12,w0,w55,w17],[w12,w0,w8,w17,w87],[w12,w0,w89,w8,w17],[w12,w0,w35,w8,w17],[w64,w12,w0,w8,w17],[w0,w3,w8,w17,w90],[w64,w4,w0,w3,w17],[w33,w0,w3,w8,w17],[w64,w16,w0,w3,w8],[w0,w3,w91,w8,w17],[w0,w3,w91,w17],[w36,w0,w3,w35,w8],[w36,w64,w0,w3,w8],[w92,w0,w3,w8,w17],[w0,w3,w8,w17,w93],[w85,w0,w3,w8,w17],[w0,w3,w35,w8,w86],[w64,w0,w3,w8,w86],[w0,w3,w94,w8,w17],[w23,w0,w3,w8,w17],[w88,w0,w3,w8,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 46 [108670369489031648,3103703278999835518,12691461511643675408,3877796]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 28 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w15,w0,w8,w17],[w12,w0,w3,w8,w17],[w12,w0,w8,w17],[w4,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w36,w0,w3,w8,w17],[w14,w0,w3,w8,w17],[w0,w3,w8,w17,w86],[w0,w3,w35,w8,w17],[w64,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 28) (nx := s24_x_4) (decHints s24_P 232 [5873067972258968900,8080039594373452113,1243915049802345248,148128690092392451,16166430191872618603,2525970394193925393,1153296853404881202,1246371622650473911,12907938231614853461,6129799710405755056,3460947121928884502,2612654045858532387,13961407558657843612,1999998152698104514,16174222598442301098,8516909204677265008,13020133811789961984,30071964356]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 10 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 10) (nx := s24_x_5) (decHints s24_P 26 [6175971361390966164,11235435110382126443,31415]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T := 3239263459224071412
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (61455,5,[0,2,1],false) := mkEqSlice (src := 2) (dst := 3) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(52428,4,[2,3,0],true),(61455,5,[0,2,1],false),(65280,4,[0,1,2],false),(43690,4,[2,1,3],false),(21845,3,[1,2,3],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,2,0)]),(4,[]),(0,[(2,2,1)]),(1,[(0,2,1),(2,0,3)]),(3,[(0,1,2)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,4,5,6,7,10,11,13],[0,1,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,16,32,64,128,1024,2048,8192]
def s25_QM : List Nat := [1,2,8,256,512,4096,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,3,5,1,2,10,12,4,11,13,22,9,23,14,15,16],[18,25,8,30,6,7,17,19,20,21,24,26,27,28,29,31]]
def s25_d_3 : List (List Nat) := [[w95,w0,w8,w17],[w7,w19,w8,w17],[w7,w22,w8,w17],[w7,w39,w0,w17],[w22,w3,w35,w8]]
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 5 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w0,w3,w8,w45,w17],[w28,w0,w3,w8,w17],[w30,w0,w3,w8,w17],[w7,w15,w0,w8,w17],[w21,w0,w3,w8,w17],[w32,w0,w3,w8,w17],[w0,w1,w3,w8,w17],[w18,w0,w3,w8,w17],[w33,w0,w3,w8,w17],[w16,w0,w3,w35,w8],[w6,w3,w60,w8,w17],[w19,w6,w3,w8,w17],[w19,w3,w8,w17],[w7,w0,w6,w8,w17],[w0,w37,w3,w8,w17],[w38,w0,w3,w8,w17],[w7,w0,w34,w8,w17],[w34,w3,w96,w8,w17],[w22,w34,w3,w8,w17],[w22,w3,w8,w17],[w39,w0,w3,w8,w17],[w0,w34,w3,w35,w8],[w25,w0,w3,w8,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 5) (nx := s25_x_3) (decHints s25_P 36 [8437265960300254256,9921960022759314693,815151801]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 23 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w15,w0,w3,w8,w17],[w4,w0,w3,w8,w17],[w5,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w0,w6,w3,w8,w17],[w7,w0,w3,w8,w17],[w0,w34,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 23) (nx := s25_x_4) (decHints s25_P 158 [1011133042597691648,2384937620040917281,149218099085847347,2369217842675520432,2601870238324630593,2435060114056430097,1131302567152839643,7152895849521029280,2026914578854633632,14065216933271896364,2388186551716351491,6788203390873322929]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 8 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 8) (nx := s25_x_5) (decHints s25_P 24 [12723025607870447627,56370107792130]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T := 7523377975159973992
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,5,6],[0,1,2,4,7])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,64]
def s26_QM : List Nat := [1,2,4,16,128]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 31 3 5 32 1057 32767 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,6,4,5,7,8,9,10,11]]
def s26_d_1 : List (List Nat) := [[w15,w9],[w4,w59],[w61,w6]]
set_option maxHeartbeats 0 in
theorem s26_l_1 : LevelN true s26_T 1 s26_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 0) rfl rfl (by decide +kernel)
def s26_x_1 := toC16 s26_d_1
theorem s26_n_1 : 3 = s26_d_1.length := rfl
def s26_d_2 : List (List Nat) := [[w15,w11,w8],[w0,w3,w9],[w97,w0,w3],[w4,w3,w42],[w0,w59,w8],[w40,w0,w8],[w0,w6,w43],[w61,w3,w8],[w41,w3,w8]]
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 3) (nx := s26_x_1) (decHints s26_P 6 [2232576]) s26_cfg s26_l_1 s26_n_1 rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 9 = s26_d_2.length := rfl
def s26_d_3 : List (List Nat) := [[w15,w0,w3,w8],[w0,w3,w11,w8],[w12,w0,w3,w8],[w44,w0,w3,w8],[w4,w0,w3,w8],[w0,w3,w8,w42],[w5,w0,w3,w8],[w13,w0,w3,w8],[w0,w6,w3,w8],[w0,w3,w8,w43],[w7,w0,w3,w8],[w14,w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 9) (nx := s26_x_2) (decHints s26_P 12 [79664751255808]) s26_cfg s26_l_2 s26_n_2 rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 12 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w3,w8]]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 12) (nx := s26_x_3) (decHints s26_P 12 [205163950584336]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T := 3225752454180383940
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (52428,4,[2,3,0],true) := mkSlice (w := 2) s27_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (61455,5,[0,2,1],false) := mkEqSlice (src := 2) (dst := 3) s27_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (39321,4,[0,2,3],false) := mkEqSlice (src := 0) (dst := 1) s27_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(52428,4,[2,3,0],true),(61455,5,[0,2,1],false),(39321,4,[0,2,3],false),(43690,5,[1,2,3],false),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(0,2,1),(2,0,3)]),(2,[]),(1,[]),(3,[(0,0,1)]),(4,[]),(3,[(0,0,2)]),(5,[]),(3,[(0,1,2)]),(3,[]),(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,6,7,10,11,13],[0,1,3,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,64,128,1024,2048,8192]
def s27_QM : List Nat := [1,2,8,16,32,256,512,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[3,4,0,5,7,13,6,11,2,8,9,12,1,15,19,10],[14,16,17,18,20]]
def s27_d_3 : List (List Nat) := [[w19,w3,w35,w17],[w98,w3,w8,w17],[w22,w3,w35,w8]]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 3 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w19,w6,w3,w8,w17],[w19,w3,w8,w17],[w0,w37,w3,w8,w17],[w38,w0,w3,w8,w17],[w0,w6,w3,w35,w17],[w22,w34,w3,w8,w17],[w22,w3,w8,w17],[w39,w0,w3,w8,w17],[w0,w34,w3,w35,w8],[w25,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 3) (nx := s27_x_3) (decHints s27_P 14 [2673827571278814066,0]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 10 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w0,w6,w3,w8,w17],[w0,w34,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 10) (nx := s27_x_4) (decHints s27_P 62 [23119641854046945,7737572713352606299,4675452196694157435,12850057890216819492,7560278256425]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 3 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 3) (nx := s27_x_5) (decHints s27_P 24 [12913812558730369562,14306001076]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T := 1851007690985183664
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (39321,4,[2,3,0],false) := mkEqSlice (src := 0) (dst := 1) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s28_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (50115,5,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s28_B s10_B s10_L (by decide +kernel)
def s28_Z : List SliceD := [(61680,3,[3,1,0],true),(3855,4,[3,0,1],false),(43605,5,[0,1,2],false),(39321,4,[2,3,0],false),(13107,3,[2,3,0],false),(43690,4,[1,2,3],false),(52428,4,[0,2,3],false),(65280,4,[2,0,1],true),(50115,5,[0,1,3],false)]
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
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,1,0)]),(6,[(0,0,2)]),(7,[]),(8,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,7,8,11,12],[0,1,2,3,6,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,128,256,2048,4096]
def s28_QM : List Nat := [1,2,4,8,64,512,1024,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2,4,6,3,5,9,12,14,11,13,8,15,7,16],[10]]
def s28_d_4 : List (List Nat) := [[w30,w0,w3,w8,w17],[w15,w16,w3,w8,w17],[w0,w3,w8,w50,w17],[w49,w16,w0,w3,w8],[w22,w0,w3,w8,w17],[w47,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 10 [228187984400]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 6 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w15,w0,w3,w8,w17],[w5,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w0,w34,w3,w8,w17],[w49,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 6) (nx := s28_x_4) (decHints s28_P 92 [9607139125194920421,3098483947208966,1153261542034116609,10888326340402702370,3760787236363316003,16154482554278458420,283146512]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 5 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 5) (nx := s28_x_5) (decHints s28_P 24 [12975475305503351914,2961132964117]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T := 3228225255831827908
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (4042260480,4,[0,1,3],false) := mkSlice (w := 20) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (3422604288,4,[2,4,0],true) := mkSlice (w := 10) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (251662080,3,[0,4,1],true) := mkSlice (w := 8) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (4278255360,7,[4,1,2,0],true) := mkSlice (w := 8) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (855651072,3,[4,0,2],true) := mkSlice (w := 8) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (2576980377,7,[0,2,3,4],false) := mkEqSlice (src := 0) (dst := 1) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (4027576335,7,[0,1,2,4],false) := mkEqSlice (src := 2) (dst := 3) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (4278190335,7,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (4042264335,7,[2,0,1,3],false) := mkEqSlice (src := 2) (dst := 4) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(2863311530,7,[1,2,3,4],false),(4042260480,4,[0,1,3],false),(1347440720,3,[1,3,4],false),(4278190080,4,[0,1,2],false),(3422604288,4,[2,4,0],true),(251662080,3,[0,4,1],true),(4278255360,7,[4,1,2,0],true),(855651072,3,[4,0,2],true),(2576980377,7,[0,2,3,4],false),(4027576335,7,[0,1,2,4],false),(4278190335,7,[0,1,2,3],false),(4042264335,7,[2,0,1,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,3),(0,0,4)]),(1,[(2,0,1)]),(2,[]),(3,[(2,0,1)]),(0,[(0,0,1)]),(4,[(2,2,0)]),(5,[]),(6,[(0,1,2),(2,3,4)]),(7,[]),(1,[]),(0,[(0,0,1),(3,4,3)]),(6,[(0,1,2),(3,4,0)]),(0,[(3,0,1),(3,4,3)]),(8,[(2,0,3)]),(6,[(3,1,2),(3,4,0)]),(0,[(0,0,3)]),(4,[(2,2,1)]),(6,[(0,1,0),(2,3,4)]),(0,[(0,0,3),(3,4,1)]),(8,[(2,0,1)]),(4,[]),(6,[(0,1,2)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(6,[(2,1,2)]),(9,[]),(0,[(3,0,1)]),(6,[(0,1,0)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(6,[(2,1,0)]),(10,[]),(0,[(3,0,3)]),(0,[(0,1,3)]),(6,[(0,2,0)]),(0,[(1,1,3)]),(6,[(1,2,0)]),(6,[]),(11,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,6,7,8,10,12,13,14,15,18,19,22,23,26,27,29],[0,1,3,4,5,9,11,16,17,20,21,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,64,128,256,1024,4096,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912]
def s29_QM : List Nat := [1,2,8,16,32,512,2048,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 40 40 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,10,6,7,9,21,0,4,3,5,8,1,16,22,14,34],[13,18,28,42,33,40,44,30,37,38,41,12,43,15,17,45],[24,26,35,11,25,27,46,47,48,49,31,32,39,19,20,23],[29,50,36,51]]
def s29_d_5 : List (List Nat) := [[w19,w99,w3,w8,w17,w71],[w19,w3,w100,w8,w17,w71],[w101,w3,w8,w17,w71],[w102,w3,w103,w8,w17,w71],[w104,w105,w3,w8,w17,w71],[w106,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 9 [483049648310]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 6 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w19,w6,w3,w8,w17,w71],[w19,w3,w8,w17,w71],[w0,w107,w3,w8,w17,w71],[w99,w0,w6,w3,w8,w17,w71],[w99,w0,w3,w8,w17,w71],[w0,w3,w103,w8,w17,w71],[w104,w108,w3,w8,w17,w71],[w104,w3,w8,w17,w71],[w105,w0,w108,w3,w8,w17,w71],[w105,w0,w3,w8,w17,w71],[w0,w109,w3,w8,w17,w71],[w0,w110,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 6) (nx := s29_x_5) (decHints s29_P 293 [14392822493423257,9225791581768909483,4819415237093009448,2308690787313529344,1022318449188692840,9685047810541564791,3514902017018577408,7329187332991752387,3611889399503237576,3184926935854362635,13474840461113181105,64176601574950772,12720057025238157371,4933486408791440129,30244130792356864,37832286991615851,3760787929265398594,2959819140253516046,3612169145857286656,13135945363752005902,19271423777308848,129923248130]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 12 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w6,w3,w8,w17,w71],[w0,w3,w8,w43,w17,w71],[w7,w0,w3,w8,w17,w71],[w14,w0,w3,w8,w17,w71],[w0,w108,w3,w8,w17,w71],[w0,w3,w8,w17,w71,w111],[w112,w0,w3,w8,w17,w71],[w113,w0,w3,w8,w17,w71],[w0,w3,w78,w8,w17,w71],[w0,w3,w8,w17,w71,w73]]
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 12) (nx := s29_x_6) (decHints s29_P 723 [16819250997823627497,11791315757412990991,5889331805941346995,3113466478570320193,2896151771991945443,9692034490959923288,5913806943356487042,16149923726169808417,72340172991759650,1467194941108256785,13927947795820450057,9549180426220799689,4683890707721683036,702860621449072897,7328397006628323588,3036878960478307682,12836750224220562730,6562215639473393973,2531345276897137235,7039605747005723442,1965342725405521435,12804931871956907035,1780066726569909009,13016709672517615937,5094815019675422295,8876054213811061073,5836688354262586491,6994196174139823479,2387190725548843009,8142790706109808917,1157718059826640640,72340930022170721,18165163731274760449,14632196579642118157,4683827935575133047,3316620840572896375,13070120373315440583,2677061302095057193,1852424555988331050,1322282689581177265,2672060805906845922,338647705010384402,3696101796519227654,3832845894744539467,1225260675680944896,217035903208130499,13261837564031074576,828864690979343232,99273831322845360,635306622599027472,76579270563270913,7815733329416749313,4574351520]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 10 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 10) (nx := s29_x_7) (decHints s29_P 26 [12879927460094459366,12879939567692267186,15185770508484200130,688]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T := 2936391762828077248
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
def s30_Z : List SliceD := [(43690,5,[1,2,3],false),(52428,4,[0,2,3],false),(65280,4,[0,1,2],false),(61680,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[(0,0,1)]),(0,[(3,1,2)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(3,[(0,0,2)]),(1,[(2,0,1)]),(2,[]),(0,[(0,0,1)]),(3,[]),(0,[(0,0,2)]),(0,[(0,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,7,11,13],[0,1,2,3,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,2048,8192]
def s30_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 14 14 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,3,9,7,6,10,14,15,18,17,19,20,25,23,11],[16,21,22,12,13,4,24,26,28,2,5,8,27,29]]
def s30_d_2 : List (List Nat) := [[w34,w114,w8],[w3,w114,w35]]
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 2 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w18,w16,w34,w8],[w33,w16,w3,w35],[w3,w114,w8,w17],[w115,w3,w8,w17],[w16,w37,w3,w8],[w16,w6,w34,w8],[w16,w6,w3,w35],[w39,w16,w3,w8],[w25,w16,w3,w8],[w3,w116,w8,w17],[w98,w3,w8,w17],[w0,w6,w34,w35]]
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 2) (nx := s30_x_2) (decHints s30_P 7 [25626631]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 12 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w29,w16,w3,w8,w17],[w18,w16,w3,w8,w17],[w31,w16,w3,w8,w17],[w33,w16,w3,w8,w17],[w16,w6,w3,w8,w17],[w16,w34,w3,w8],[w16,w3,w35,w8],[w19,w6,w3,w8,w17],[w19,w3,w8,w17],[w0,w37,w3,w8,w17],[w38,w0,w3,w8,w17],[w0,w6,w34,w8,w17],[w0,w6,w3,w35,w17],[w39,w0,w3,w8,w17],[w0,w34,w3,w35,w8],[w25,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 12) (nx := s30_x_3) (decHints s30_P 58 [11941330677258126059,7751301133237269801,154278504886699275,12979568369115314700,34668798622634418]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 16 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w16,w3,w8,w17],[w0,w6,w3,w8,w17],[w0,w34,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 16) (nx := s30_x_4) (decHints s30_P 104 [6077904609372505431,451241887919120563,1470818998117905926,1346929101811890958,3509301404089666507,1014067555977113891,1961793292625763090,2583742146792209203,1109699394]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 4 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 4) (nx := s30_x_5) (decHints s30_P 17 [3556459083359876832,4928417]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T := 110339874523447688
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s31_B s10_B s10_L (by decide +kernel)
def s31_Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,128,256]
def s31_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8191 3 13 8192 67117057 549755813887 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [53216]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T := 770379487969865744
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,5,13),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (3435973836,7,[0,2,3,4],false) := mkSlice (w := 2) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (855651072,4,[0,2,4],false) := mkSlice (w := 8) s32_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (4042322160,6,[4,3,1,0],true) := mkSlice (w := 4) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (572662306,5,[2,3,4],false) := mkSlice (w := 1) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (1347440720,3,[4,1,3],true) := mkSlice (w := 4) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (15728880,3,[1,0,4],true) := mkSlice (w := 4) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s32_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (4278190335,6,[0,3,1,2],false) := mkEqSlice (src := 3) (dst := 4) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s32_B s14_B s14_L (by decide +kernel)
def s32_Z : List SliceD := [(3435973836,7,[0,2,3,4],false),(855651072,4,[0,2,4],false),(4042322160,6,[4,3,1,0],true),(572662306,5,[2,3,4],false),(1347440720,3,[4,1,3],true),(15728880,3,[1,0,4],true),(858993459,7,[0,2,3,4],false),(4278190335,6,[0,3,1,2],false),(4294901760,6,[0,1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3),(0,1,2),(1,4,5),(0,2,3)]),(0,[(0,0,1),(1,4,2),(0,5,3)]),(1,[]),(0,[(0,0,3),(0,2,3)]),(2,[]),(3,[]),(4,[]),(0,[(0,0,3),(1,4,2),(0,2,3)]),(0,[(0,0,3),(3,4,2),(0,2,3)]),(0,[(0,0,3),(0,1,2),(1,4,5)]),(0,[(0,0,3),(0,1,2),(0,5,3)]),(0,[(0,0,3),(0,1,2),(0,2,3)]),(0,[(0,0,3),(2,1,2),(3,5,3)]),(0,[(0,0,3),(2,1,2),(0,2,3)]),(0,[(0,0,3),(0,1,3),(3,5,2)]),(0,[(0,0,3),(0,2,3),(2,1,5)]),(0,[(0,1,2),(2,0,4),(3,5,3)]),(1,[(2,0,1)]),(0,[(0,1,2),(0,4,3),(2,0,5)]),(5,[]),(6,[(0,1,3),(2,0,4),(0,2,3)]),(7,[(2,1,3)]),(2,[(2,3,1)]),(7,[]),(0,[(0,0,1),(1,4,2)]),(8,[(0,0,2)]),(0,[(0,0,1),(3,4,2)]),(6,[(0,0,1),(3,4,2)]),(0,[(0,0,1),(0,4,3)]),(3,[(0,0,2)]),(0,[(0,0,1),(3,4,3)]),(6,[(0,0,1),(3,4,3)]),(2,[(3,3,0)]),(1,[(0,0,2)]),(0,[(0,0,1),(0,0,3)]),(0,[(3,2,3)]),(8,[(0,0,3)]),(1,[(3,0,2)]),(0,[(0,0,2),(3,4,3)]),(3,[(3,1,2)]),(0,[(0,1,3)]),(3,[(0,0,1)]),(3,[(0,1,2)]),(0,[(2,0,2),(3,4,3)]),(8,[(2,0,3)]),(2,[(1,1,3)]),(0,[(2,0,2),(0,1,2)]),(0,[(0,0,3),(3,4,1)]),(6,[(0,0,3),(3,4,1)]),(8,[(3,0,2)]),(0,[(0,0,3),(1,4,2)]),(0,[(0,0,3),(3,4,2)]),(6,[(0,0,3),(3,4,2)]),(8,[(3,0,3)]),(0,[(0,0,3),(0,1,2)]),(0,[(2,1,2)]),(0,[(0,0,3),(2,1,2)]),(0,[(0,0,3),(0,1,3)]),(0,[(0,1,2),(1,0,4)]),(8,[(0,2,3),(1,0,4)]),(0,[(0,1,2),(2,0,4)]),(6,[(0,1,2),(2,0,4)]),(8,[(0,2,3),(2,0,4)]),(0,[(0,1,2),(0,4,3)]),(6,[(0,1,2),(0,4,3)]),(8,[(0,2,3)]),(0,[(0,1,2),(3,4,3)]),(6,[(0,1,2),(3,4,3)]),(2,[(3,1,0)]),(0,[(0,1,2),(0,2,3)]),(6,[(0,1,2),(0,2,3)]),(2,[(1,0,1)]),(0,[(0,1,2),(3,2,3)]),(0,[(2,1,2),(3,4,3)]),(8,[(2,2,3)]),(0,[(2,1,2),(0,2,3)]),(6,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(8,[(2,0,2)]),(0,[(0,1,3),(3,4,2)]),(6,[(0,1,3),(3,4,2)]),(8,[(3,2,3)]),(0,[(0,1,3),(0,2,3)]),(6,[(0,1,3),(0,2,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(2,1,4)]),(6,[(0,2,3),(2,1,4)]),(0,[(3,2,3),(3,4,1)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(8,[]),(0,[(0,1,2)]),(6,[(0,1,2)]),(3,[(2,0,1)]),(6,[(0,1,3)]),(0,[(0,2,3)]),(6,[(0,2,3)]),(0,[]),(6,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,12,13,14,15,20,21,23,25,27],[0,1,2,3,5,6,7,8,9,10,11,16,17,18,19,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,4096,8192,16384,32768,1048576,2097152,8388608,33554432,134217728]
def s32_QM : List Nat := [1,2,4,8,32,64,128,256,512,1024,2048,65536,131072,262144,524288,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 101 101 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[2,6,5,19,4,3,25,1,29,41,92,17,35,42,40,23],[16,65,101,22,39,60,21,74,104,105,33,46,61,68,102,106],[108,110,36,113,125,128,24,30,31,109,38,115,116,117,121,122],[123,126,129,130,131,137,66,67,140,91,97,98,103,107,37,111],[112,118,119,49,51,127,132,133,135,136,141,142,143,89,93,94],[99,100,7,14,20,26,27,32,114,44,120,50,52,124,55,57],[134,62,138,72,139,76,84,88,144,96,153,0,8,9,10,11],[12,13,15,18,28,34,43,45,47,48,53,54,56,58,59,63],[64,69,70,71,73,75,77,78,79,80,81,82,83,85,86,87],[90,95,145,146,147,148,149,150,151,152,154,155,156,157,158]]
def s32_d_4 : List (List Nat) := [[w77,w4,w117,w3,w17],[w0,w3,w8,w118,w72]]
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [63]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 2 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w119,w0,w3,w8,w17,w71],[w4,w0,w3,w8,w17,w120],[w121,w0,w3,w8,w17,w71],[w122,w0,w3,w8,w72,w17],[w123,w4,w3,w8,w17,w71],[w4,w117,w3,w8,w72,w17],[w0,w3,w8,w17,w124,w71],[w77,w4,w0,w3,w17,w71],[w125,w0,w3,w8,w17,w71],[w126,w0,w3,w8,w17,w71],[w127,w0,w3,w8,w17,w71],[w123,w0,w3,w35,w8,w71],[w64,w123,w0,w3,w8,w71],[w0,w3,w8,w128,w17,w71],[w0,w3,w129,w8,w17,w71],[w0,w3,w91,w78,w17,w71],[w0,w3,w35,w8,w130,w71],[w131,w0,w3,w8,w17,w71],[w0,w3,w78,w8,w17,w130],[w0,w3,w8,w132,w17,w71],[w133,w0,w3,w8,w72,w17],[w117,w0,w3,w8,w72,w134],[w135,w117,w0,w3,w8,w72],[w0,w3,w8,w118,w17,w71],[w117,w0,w3,w80,w8,w17],[w117,w0,w3,w35,w8,w72],[w117,w0,w3,w8,w17,w136],[w64,w117,w0,w3,w8,w72],[w82,w117,w0,w3,w8,w17],[w137,w117,w3,w8,w72,w17],[w77,w117,w0,w3,w8,w17],[w76,w3,w8,w79,w17,w71],[w138,w3,w35,w8,w79,w71],[w0,w3,w8,w139,w17,w71],[w23,w76,w3,w8,w17,w71],[w138,w23,w3,w35,w8,w71],[w23,w3,w8,w139,w17,w71],[w140,w3,w8,w17,w71],[w141,w0,w3,w8,w17,w71],[w142,w0,w3,w8,w72,w17],[w140,w3,w78,w8,w17,w71],[w0,w3,w80,w8,w143,w71],[w0,w3,w78,w8,w72,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 2) (nx := s32_x_4) (decHints s32_P 54 [4934580728935810823,1436773558648889361,14069003078140502591,9363656459108238323,2167833071439279093,50350471231]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 43 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w31,w0,w3,w8,w17,w71],[w4,w0,w3,w8,w17,w90,w71],[w32,w4,w0,w3,w8,w17,w71],[w32,w0,w3,w8,w17,w71],[w122,w0,w3,w8,w17,w71],[w144,w4,w0,w3,w8,w17,w71],[w144,w0,w3,w8,w17,w71],[w4,w16,w3,w8,w17,w71],[w4,w117,w3,w8,w17,w71],[w4,w0,w3,w8,w72,w17,w71],[w138,w4,w0,w3,w8,w17,w71],[w33,w0,w3,w8,w17,w71],[w145,w0,w3,w8,w17,w71],[w123,w16,w0,w3,w8,w17,w71],[w123,w0,w3,w8,w17,w71],[w16,w0,w3,w35,w8,w71],[w64,w16,w0,w3,w8,w71],[w16,w0,w3,w78,w8,w17,w71],[w0,w3,w91,w8,w17,w71],[w0,w3,w8,w17,w130,w71],[w36,w117,w3,w8,w17,w71],[w36,w0,w3,w35,w8,w71],[w36,w0,w3,w78,w8,w17,w71],[w133,w0,w3,w8,w17,w71],[w117,w0,w3,w8,w17,w134,w71],[w135,w117,w0,w3,w8,w17,w71],[w135,w0,w3,w8,w17,w71],[w117,w0,w3,w35,w8,w17,w71],[w64,w117,w0,w3,w8,w17,w71],[w117,w0,w3,w78,w8,w17],[w117,w0,w3,w8,w72,w17],[w3,w35,w8,w79,w17,w71],[w23,w0,w3,w35,w8,w17,w71],[w23,w0,w3,w8,w17,w71],[w23,w3,w35,w8,w17,w71],[w23,w3,w8,w17,w71],[w0,w3,w80,w8,w17,w71],[w76,w0,w3,w35,w8,w17,w71],[w76,w0,w3,w8,w17,w71],[w0,w3,w35,w8,w72,w71],[w138,w0,w3,w35,w8,w71],[w88,w0,w3,w8,w17,w71],[w0,w3,w8,w17,w136,w71],[w64,w0,w3,w8,w72,w71],[w122,w0,w3,w78,w8,w17,w71],[w142,w0,w3,w78,w8,w17,w71],[w142,w0,w3,w8,w17,w71],[w0,w3,w80,w78,w8,w17,w71],[w0,w3,w78,w8,w17,w143,w71],[w146,w0,w3,w78,w8,w17,w71],[w82,w0,w3,w78,w8,w17,w71],[w82,w0,w3,w8,w17,w71],[w0,w3,w78,w8,w72,w17],[w137,w0,w3,w8,w72,w17,w71],[w137,w0,w3,w8,w17,w71],[w77,w0,w3,w8,w17,w71],[w147,w0,w3,w8,w17,w71],[w0,w3,w148,w8,w17,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 43) (nx := s32_x_5) (decHints s32_P 1284 [3522096483825388305,846873756763362481,13997297329898787585,288301714249490219,5418131618449814899,1433008562537173235,1369109748627370241,14709995375985368598,4909054453472092636,14826164213530165298,2396161596268072140,12763786563881533710,1031677538164945198,1459483906613948642,6218364058636182065,13568256532399918864,4612162248943623234,2306424674242789636,8142755577418834284,16247882520523178357,14055535554589679921,5098205620637604287,16977440370784878836,18229615889826910107,16438437720902406043,1378406115406922016,3315213435357311250,1157708280357720065,4683991466926610491,1011357191582036193,99375364174059271,4539929768156139984,6986223227807141387,16234088377448624372,1301001609476705872,13813069127072228142,84724295465304335,4504463151862418,1108400135863207995,392217792495018279,15272798307186901777,13371108585700927,442709909277176577,1085669846087247122,6282604025161538841,1089873382738165815,14933758454755693305,1234073164437451008,7287405851736185893,1927845136787765775,17379691008740966942,16249288825372946305,3122797576578417392,6705302195425918427,12865987138528915941,11356999994550960063,3616994079283784813,3814799072987158798,919001567903068403,11146712066690843680,289427607266988049,1273211449626419520,1808497687807466507,12731977658056546993,801136821316332341,12732187365308829963,2020738225481511696,841353096827286241,840865860575498635,798081663304948508,4967667249646868657,13385387430806426959,5434558557905565446,1217042539458793220,3747065550782005538,12883914371349928915,13173331513311556406,3696105318002998838,325649028349117236,589937449397399344,8462560618362176192,10588350980422897888,2380520739743731969,375784500169936673,217173351455799054,3678520334025551875,2270080859602367552,16249448087616205196,4859910138720512,1270851956647404099,10110543278866792728,17510543787141873423,13475732377902723073,3463867603694651451,4612827517705795415,13496794743923080527,7197616274029277279,4842548280707571779,13488154652203569635,1244136995512451346,1237103611203420928,3963221694957665071,2733759753490411607,4374090126762296159,16146602092538564832,1153221534118846993,2379131016909426812,12989329116178182177,112635910]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 58 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w4,w0,w3,w8,w17,w71],[w16,w0,w3,w8,w17,w71],[w36,w0,w3,w8,w17,w71],[w117,w0,w3,w8,w17,w71],[w0,w3,w35,w8,w17,w71],[w64,w0,w3,w8,w17,w71],[w0,w3,w78,w8,w17,w71],[w0,w3,w8,w72,w17,w71],[w138,w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 58) (nx := s32_x_6) (decHints s32_P 592 [2473069228121399524,1220493350966404128,16294292583443509723,2174889947530673731,7808754544630965220,2428884898074070886,5832514741914960389,15933536566611022050,144645548387918336,17294419741926220302,3242623832325890081,148059149568139505,17356944295287855918,144381204934942832,4404558781719110158,16162730791425409506,154848483652605393,2211584223844458197,14992655284930810900,16309202563409027318,5900387185640484544,14205801431550848338,7627437925195676954,8877754889807661734,18234884658786144041,14072904535993754592,122476046548822938,17295019129898680816,1009017474307452977,17811537748380430564,220064221140893842,1008840461555470095,16169013660727586306,136249295564182000,16169607924611670061,16200274822323560514,10283793702560446593,9659972996854416882,9600276421189412957,16354887173597844400,18075864809793284155,10254238774041374901,6905437313588765766,2501964183318036720,7627461708936052575,5769063865152187302,14989477098752688085,3763552780514496271,18031620163819024751,3904063101124371442,5251239981508386891,16148501588413444320,7395439020191990000,2165967048376770715,804199253610]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
def s32_x_7 := toC16 s32_d_7
theorem s32_n_7 : 9 = s32_d_7.length := rfl
def s32_d_8 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 9) (nx := s32_x_7) (decHints s32_P 46 [13998449202378907426,5052795389789409059,7057793664563671476,1100220723036795419,1016470456898]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T := 9766046594406807458
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s33_B s9_B s9_L (by decide +kernel)
def s33_Z : List SliceD := [(16711935,7,[0,1,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,16,17,18,23,24,25,26,31],[0,2,3,4,6,11,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,65536,131072,262144,8388608,16777216,33554432,67108864,2147483648]
def s33_QM : List Nat := [1,4,8,16,64,2048,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T := 11092535140867414512
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (61680,4,[3,0,1],true) := mkSlice (w := 4) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
def s34_Z : List SliceD := [(61680,4,[3,0,1],true),(3855,4,[3,0,1],false),(21845,3,[2,3,1],false),(13107,3,[2,3,0],false),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,0),(0,2,0)]),(1,[(0,1,0),(3,2,0)]),(1,[(3,1,0),(0,2,0)]),(0,[(3,1,0),(3,2,0)]),(0,[(0,1,0)]),(1,[(0,1,0)]),(2,[]),(0,[(3,1,0)]),(1,[(3,1,0)]),(0,[(0,2,0)]),(1,[(0,2,0)]),(3,[]),(0,[(3,2,0)]),(1,[(3,2,0)]),(4,[]),(5,[]),(0,[]),(1,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[4,5,6,7,8,11,12,15],[0,1,2,3,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [16,32,64,128,256,2048,4096,32768]
def s34_QM : List Nat := [1,2,4,8,512,1024,8192,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 18 18 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[4,5,6,11,7,18,19,20,21,9,12,14,8,10,13,15],[0,1,2,3,16,17]]
def s34_d_3 : List (List Nat) := [[w16,w34,w8,w17],[w67,w16,w8,w17],[w149,w34,w8,w17],[w67,w149,w8,w17]]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 4 [2340121435]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 4 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w16,w3,w8,w17],[w149,w3,w8,w17],[w0,w34,w8,w17],[w67,w0,w8,w17]]
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 4) (nx := s34_x_3) (decHints s34_P 32 [5219709025375306256,3727339582878479643,3909737]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 4 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 4) (nx := s34_x_4) (decHints s34_P 30 [801839887011750066,12688974639900196886,43801]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T := 7705213584706267886
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (52428,4,[3,0,2],true) := mkSlice (w := 2) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (61680,4,[0,1,3],false) := mkSlice (w := 4) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s35_B s3_B s3_L (by decide +kernel)
def s35_Z : List SliceD := [(52428,4,[3,0,2],true),(61680,4,[0,1,3],false),(65280,4,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14],[0,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,32,64,128,512,2048,8192,16384]
def s35_QM : List Nat := [1,16,256,1024,4096,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 63 10 6 64 18300341342965825 1152921504606846975 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,1,2]]
def s35_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 12 [16222421063691014624,1]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T := 1995125078117850032
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (42405,4,[0,1,3],false) := mkEqSlice (src := 0) (dst := 2) s36_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (43605,4,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s36_B s13_B s13_L (by decide +kernel)
def s36_Z : List SliceD := [(52428,4,[0,2,3],false),(13107,4,[2,3,0],false),(61680,3,[3,1,0],true),(42405,4,[0,1,3],false),(65280,3,[2,1,0],true),(43605,4,[0,1,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(0,2,0)]),(1,[(0,2,1)]),(2,[]),(3,[]),(4,[]),(5,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [16,32,128,256,512,2048,4096]
def s36_QM : List Nat := [1,2,4,8,64,1024,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 8 8 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,4,1,6,2,3,8,5,9,7,10]]
def s36_d_4 : List (List Nat) := [[w4,w0,w3,w8,w17],[w16,w0,w3,w8,w17],[w0,w3,w35,w8,w17]]
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 7 [22152224]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 3 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 3) (nx := s36_x_4) (decHints s36_P 17 [11952715281666024160,305]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 6 := lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T := 1995290004862054832
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (855651072,4,[0,2,4],true) := mkSlice (w := 8) s37_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (3422604288,4,[0,2,4],false) := mkSlice (w := 10) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (3435921408,4,[0,2,3],false) := mkSlice (w := 18) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (251662080,3,[1,0,4],true) := mkSlice (w := 8) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (65280,3,[1,0,2],true) := mkSlice (w := 8) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (4042260480,3,[3,1,0],true) := mkSlice (w := 20) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (4026593280,3,[4,1,0],true) := mkSlice (w := 12) s37_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_9 : SliceProp true s37_R s37_T (4278255360,6,[2,4,1,0],true) := mkSlice (w := 8) s37_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_10 : SliceProp true s37_R s37_T (858993459,6,[2,3,4,0],false) := mkSlice (w := 0) s37_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_11 : SliceProp true s37_R s37_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s37_B s36_B s36_L (by decide +kernel)
def s37_Z : List SliceD := [(855651072,4,[0,2,4],true),(572662306,4,[2,3,4],false),(3422604288,4,[0,2,4],false),(3435921408,4,[0,2,3],false),(251662080,3,[1,0,4],true),(65280,3,[1,0,2],true),(2290649224,4,[2,3,4],false),(4042260480,3,[3,1,0],true),(4026593280,3,[4,1,0],true),(4278255360,6,[2,4,1,0],true),(858993459,6,[2,3,4,0],false),(4294901760,6,[0,1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_11
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(0,3,1)]),(10,[]),(9,[]),(11,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[4,5,7,8,12,13,15,20,21,23,24,25,27,28],[0,1,2,3,6,9,10,11,14,16,17,18,19,22,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,32,128,256,4096,8192,32768,1048576,2097152,8388608,16777216,33554432,134217728,268435456]
def s37_QM : List Nat := [1,2,4,8,64,512,1024,2048,16384,65536,131072,262144,524288,4194304,67108864,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 14 14 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[2,1,0,4,5,3,6,12,10,13,14,8,9,7,15,11],[16,17]]
def s37_d_4 : List (List Nat) := [[w117,w0,w150,w3,w8]]
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 1 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w117,w0,w3,w8,w151,w17],[w133,w117,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 1) (nx := s37_x_4) (decHints s37_P 2 [162]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 2 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w0,w11,w8,w17,w71],[w4,w0,w3,w8,w17,w71],[w5,w0,w3,w8,w17,w71],[w117,w0,w3,w8,w17]]
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 2) (nx := s37_x_5) (decHints s37_P 119 [5620802260086685921,2324232432756412693,3694115252642776324,12827065574991601158,7039725107838715138,12804209506493924915,4281340087045849856,2467411905040753286,143108815724576]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 4 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 4) (nx := s37_x_6) (decHints s37_P 43 [1256604367510899201,5972143989358357392,1671248410938775377]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T := 110807682361436928
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s38_B s28_B s28_L (by decide +kernel)
def s38_Z : List SliceD := [(252645135,7,[0,1,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[8,9,11,13,15,16,19,23,24],[0,1,2,3,4,5,6,7,10,12,14,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [256,512,2048,8192,32768,65536,524288,8388608,16777216]
def s38_QM : List Nat := [1,2,4,8,16,32,64,128,1024,4096,16384,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_7 : List (List Nat) := [[w0,w3,w8,w17,w71]]
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [110560]) s38_cfg (LevelN_nil true s38_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def stop_T := 6555563420307991090
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17),(5,13,45)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (9838113388281462784,4,[3,5,2],false) := mkSlice (w := 19) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14699973484109365248,4,[4,0,2],false) := mkSlice (w := 42) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757170078986272768,4,[0,2,3],false) := mkSlice (w := 50) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (176609055252640,3,[5,1,3],true) := mkSlice (w := 5) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689292520605548544,7,[0,5,2,3],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3674937296789962752,4,[0,2,5],false) := mkSlice (w := 24) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3472328296227680304,7,[3,0,5,4],true) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681743360,5,[0,3,1,2],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2814792717434890,3,[1,4,5],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (56294136348672,3,[0,2,3],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (61680,3,[1,3,0],true) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],true) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3458817291183992832,4,[4,0,5],false) := mkSlice (w := 12) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,1,0,3,2],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,4,5],true) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,7,[0,5,2,3],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3472275313511104512,4,[5,0,3],false) := mkSlice (w := 20) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (9259542123273814144,4,[4,3,5],false) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12273903644374837845,8,[4,1,0,2,5],false) := mkEqSlice (src := 0) (dst := 3) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689348814741910323,9,[4,0,5,2,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (13835269164735971328,4,[4,0,5],false) := mkSlice (w := 14) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3674993371027341312,4,[4,0,2],false) := mkSlice (w := 40) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (11574427654092267680,6,[5,3,1,4],true) := mkSlice (w := 5) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (22518341739479120,3,[1,4,5],true) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17298308644996116495,9,[4,1,0,2,5],false) := mkEqSlice (src := 2) (dst := 3) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (9838263503687778304,3,[4,3,2],false) := mkSlice (w := 35) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,5,4],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,0,5,1,4],true) := mkSlice (w := 4) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,0,1,4],true) := mkSlice (w := 36) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374687579166474495,8,[3,1,0,2,5],false) := mkEqSlice (src := 3) (dst := 4) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (18374966855153418495,8,[3,4,1,0,2],false) := mkEqSlice (src := 3) (dst := 5) stop_B s38_B s38_L (by decide +kernel)
def stop_Z : List SliceD := [(9838113388281462784,4,[3,5,2],false),(14699973484109365248,4,[4,0,2],false),(14757170078986272768,4,[0,2,3],false),(176609055252640,3,[5,1,3],true),(3689292520605548544,7,[0,5,2,3],false),(3674937296789962752,4,[0,2,5],false),(3472328296227680304,7,[3,0,5,4],true),(281470681743360,5,[0,3,1,2],false),(2814792717434890,3,[1,4,5],true),(56294136348672,3,[0,2,3],false),(61680,3,[1,3,0],true),(187647121162240,3,[2,1,3],true),(3458817291183992832,4,[4,0,5],false),(18446744069414584320,8,[4,1,0,3,2],false),(1157442765409226768,3,[3,4,5],true),(14757170082422194176,7,[0,5,2,3],false),(3472275313511104512,4,[5,0,3],false),(9259542123273814144,4,[4,3,5],false),(12273903644374837845,8,[4,1,0,2,5],false),(3689348814741910323,9,[4,0,5,2,3],false),(13835269164735971328,4,[4,0,5],false),(3674993371027341312,4,[4,0,2],false),(11574427654092267680,6,[5,3,1,4],true),(22518341739479120,3,[1,4,5],true),(17298308644996116495,9,[4,1,0,2,5],false),(9838263503687778304,3,[4,3,2],false),(2314885530818453536,4,[3,5,4],true),(17361641481138401520,8,[3,0,5,1,4],true),(17361641477096079360,4,[3,0,1,4],true),(18374687579166474495,8,[3,1,0,2,5],false),(18374966855153418495,8,[3,4,1,0,2],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,0)]),(2,[(0,0,2)]),(3,[]),(4,[(0,0,3),(0,2,1),(2,0,5)]),(5,[(0,1,2)]),(4,[(0,0,2),(0,4,3)]),(6,[(0,1,0),(3,4,3)]),(7,[(1,2,1)]),(8,[]),(9,[]),(10,[]),(4,[(0,0,2),(0,4,1)]),(11,[]),(0,[(2,0,2)]),(6,[(1,0,3)]),(0,[(0,2,0)]),(12,[]),(4,[(3,0,2),(0,2,1)]),(6,[(0,0,2),(2,1,4)]),(13,[(3,2,4),(0,4,3),(2,2,6)]),(14,[]),(4,[(0,0,3),(0,4,2)]),(15,[(0,0,3),(0,4,2)]),(6,[(0,1,0),(3,4,2)]),(16,[]),(17,[(1,0,1)]),(13,[(0,2,3),(3,5,4),(2,2,4)]),(4,[(0,0,3),(3,4,1)]),(4,[(0,0,3),(0,4,1)]),(18,[(3,2,0),(1,1,2),(3,5,6)]),(4,[(0,0,3)]),(13,[(0,2,3),(3,5,0),(1,1,3),(3,6,7)]),(6,[(0,1,0),(3,4,3),(3,5,0)]),(12,[(3,1,0)]),(15,[(0,0,3),(0,4,1)]),(2,[]),(15,[(0,0,3),(0,2,1),(2,0,5)]),(4,[(0,0,3),(0,2,3)]),(2,[(0,1,2)]),(6,[(0,1,0),(0,3,2)]),(4,[(0,0,3),(0,2,1)]),(4,[(0,0,1),(3,4,2)]),(19,[(3,1,2),(3,5,4),(3,6,0)]),(17,[]),(12,[(0,0,2)]),(13,[(1,1,0),(2,2,4)]),(4,[(0,2,1),(2,0,4)]),(4,[(0,2,1),(3,4,3)]),(20,[(0,0,2)]),(20,[]),(21,[]),(19,[(0,3,2),(3,5,4),(3,6,0)]),(2,[(2,0,2),(3,3,1)]),(7,[]),(22,[(3,1,0)]),(6,[(2,0,1)]),(19,[(0,1,3),(0,5,2),(3,6,4)]),(13,[(0,2,4),(3,5,3)]),(15,[(0,0,2),(0,4,1)]),(4,[(0,0,2)]),(13,[(0,2,4),(1,1,0)]),(18,[(2,1,2)]),(13,[(3,2,4),(3,5,3),(1,1,3)]),(19,[(3,1,3),(3,5,2),(0,0,2)]),(15,[(3,0,2),(0,2,1)]),(19,[(3,1,3),(0,3,4),(0,6,2)]),(13,[(3,2,4),(0,4,3)]),(19,[(3,1,3),(0,3,2),(2,1,6)]),(13,[(3,2,4),(2,2,4)]),(19,[(3,1,3),(0,3,2),(3,6,4)]),(13,[(3,2,4),(3,4,3)]),(13,[(3,2,4),(3,5,3)]),(15,[(0,0,3)]),(19,[(0,1,4),(3,5,0)]),(15,[(0,0,3),(3,4,1)]),(22,[(1,0,1)]),(22,[(3,1,2)]),(6,[(0,1,0)]),(5,[]),(4,[(0,0,3),(3,4,2)]),(23,[]),(13,[(0,2,3),(3,5,4)]),(6,[(0,1,0),(1,4,3)]),(24,[(0,2,3),(3,5,0),(1,1,0)]),(24,[(0,2,3),(3,5,0),(1,6,1)]),(19,[(0,1,4),(3,5,0),(3,5,2)]),(18,[(3,2,0)]),(18,[(1,2,1),(3,2,0)]),(13,[(0,2,3),(3,5,0),(1,1,3)]),(20,[(3,1,0)]),(22,[(3,1,3)]),(19,[(0,1,4),(0,5,2),(3,6,0)]),(19,[(0,1,2),(3,5,4)]),(13,[(0,2,3),(1,1,3)]),(13,[(0,2,3),(1,1,3),(3,5,6)]),(4,[(0,0,3),(0,3,1)]),(15,[(0,0,3),(0,3,1)]),(25,[]),(26,[]),(15,[(0,0,3),(0,2,1)]),(24,[(0,2,3),(1,1,0),(3,5,6)]),(15,[(0,0,3),(2,0,2)]),(4,[(0,0,3),(3,2,3)]),(15,[(0,0,3),(3,2,1)]),(19,[(0,1,4),(0,3,2),(1,5,6)]),(13,[(0,2,3),(2,5,4)]),(13,[(0,2,3),(2,2,4)]),(24,[(0,2,3),(0,3,4),(0,0,4)]),(19,[(0,1,4),(0,0,2),(1,5,6)]),(24,[(0,2,4),(3,5,0)]),(24,[(0,2,4),(0,0,4)]),(15,[(2,0,3),(0,2,1)]),(24,[(0,3,0),(3,5,3)]),(24,[(0,3,0),(3,5,4)]),(15,[(2,0,3),(3,2,1)]),(24,[(0,3,4),(3,5,0)]),(24,[(0,3,4),(0,0,4)]),(24,[(0,0,4),(2,3,5)]),(19,[(3,1,4),(3,5,2),(0,0,2)]),(19,[(0,1,0),(3,5,4),(3,6,2)]),(15,[(0,0,3),(3,3,1)]),(15,[(0,0,1),(3,4,2)]),(19,[(0,1,2),(3,5,3),(0,3,4)]),(18,[(2,2,4)]),(19,[(0,1,2),(3,5,4),(3,6,3)]),(13,[(3,2,3),(3,5,4)]),(19,[(0,1,4),(0,5,2)]),(4,[(0,0,1),(3,4,3)]),(15,[(0,0,1),(3,4,3)]),(15,[(0,0,1)]),(4,[(0,0,1)]),(19,[(0,1,2),(3,5,0),(0,3,4)]),(15,[(0,0,1),(0,2,1)]),(4,[(0,0,1),(0,2,1)]),(19,[(0,1,2),(3,5,0),(0,3,2)]),(24,[(0,2,4),(3,5,0),(0,3,4)]),(13,[(3,0,1)]),(13,[(0,2,3),(1,5,0)]),(19,[(0,3,2),(3,5,4)]),(4,[(0,2,3),(0,4,1)]),(15,[(0,2,3),(0,4,1)]),(15,[(0,2,1),(2,0,4)]),(19,[(0,3,4),(0,5,2)]),(15,[(0,2,1),(3,4,3)]),(4,[(0,2,3)]),(4,[(0,2,1)]),(6,[(0,3,2)]),(15,[(0,2,3),(3,4,1)]),(27,[(3,2,0),(0,4,2)]),(13,[(0,4,3),(2,2,5)]),(15,[(3,2,3),(3,4,1)]),(19,[(0,3,2),(2,1,5),(3,6,4)]),(13,[(2,2,4),(3,5,3)]),(13,[(2,2,4)]),(28,[]),(24,[(0,3,4),(3,5,3),(0,0,4)]),(13,[(3,4,3),(3,5,2)]),(27,[(3,2,0),(3,5,4)]),(13,[(3,4,3)]),(15,[(0,2,1)]),(24,[(0,3,4),(3,5,0),(0,0,4)]),(2,[(2,0,2)]),(13,[(0,2,4),(0,5,3)]),(22,[]),(15,[(0,0,2)]),(19,[(0,1,3),(0,5,2)]),(13,[(0,2,4)]),(24,[(0,2,3)]),(19,[(0,1,3),(0,4,2)]),(4,[(3,0,2)]),(19,[(3,1,3),(3,5,2)]),(13,[(3,2,4)]),(24,[(1,1,3)]),(19,[(3,1,3),(0,3,4)]),(19,[(3,1,3),(0,3,2)]),(24,[(3,2,3)]),(19,[(3,1,3),(0,4,2)]),(24,[(0,2,3),(1,5,1)]),(24,[(0,2,3),(1,5,0)]),(24,[(0,2,3),(3,5,0)]),(13,[(0,2,3),(3,5,0)]),(13,[(0,2,3)]),(19,[(0,1,4),(3,5,2)]),(24,[(0,2,3),(3,5,4)]),(18,[]),(19,[(3,1,4)]),(18,[(1,1,2)]),(24,[(0,2,3),(1,1,3)]),(24,[(0,2,3),(1,1,0)]),(13,[(0,2,3),(0,4,3)]),(24,[(0,2,3),(0,3,4)]),(4,[(0,3,1)]),(13,[(3,2,3)]),(24,[(0,2,3),(0,0,4)]),(24,[(0,3,4)]),(24,[(0,2,0)]),(24,[(0,2,4)]),(27,[(1,3,0)]),(15,[(2,0,3)]),(27,[(1,3,4)]),(24,[(1,1,0)]),(24,[(0,3,0)]),(24,[(0,0,4)]),(4,[(3,0,3)]),(19,[(3,1,4),(3,5,2)]),(19,[(0,1,4)]),(19,[(0,1,0),(3,5,2)]),(24,[(0,2,0),(3,5,4)]),(15,[]),(4,[]),(24,[(0,2,0),(0,3,4)]),(4,[(2,0,3)]),(29,[(0,0,2)]),(19,[(0,1,2),(3,5,3)]),(19,[(0,1,2),(3,5,0)]),(13,[(1,1,3)]),(13,[(1,1,0)]),(19,[(0,1,2),(0,3,4)]),(13,[(0,4,3)]),(19,[(0,1,2),(0,3,2)]),(24,[(0,2,4),(0,3,4)]),(19,[(3,1,2),(3,5,4)]),(19,[(3,1,2),(3,5,0)]),(15,[(0,2,3)]),(19,[(3,2,4)]),(15,[(0,3,1)]),(24,[(1,1,0),(3,3,5)]),(4,[(0,2,3),(2,0,4)]),(24,[(2,3,4)]),(27,[(0,0,2)]),(15,[(2,0,2)]),(15,[(3,2,3)]),(15,[(3,2,1)]),(19,[(0,3,2),(2,1,5)]),(24,[(0,3,4),(3,5,3)]),(27,[(3,2,0)]),(27,[(3,2,4)]),(27,[(0,0,4)]),(19,[(3,4,2),(3,5,1)]),(19,[(3,4,2),(3,5,0)]),(19,[(0,0,2),(2,1,5)]),(19,[(0,0,2),(2,4,5)]),(19,[(0,1,3)]),(24,[]),(19,[(3,1,3)]),(19,[(1,1,4)]),(27,[]),(19,[(2,1,4)]),(24,[(2,2,3)]),(19,[(0,1,2)]),(13,[]),(19,[(3,1,2)]),(19,[(0,3,4)]),(19,[(0,3,2)]),(29,[]),(19,[(0,4,2)]),(30,[]),(19,[(3,4,2)]),(19,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,9,11,13,15,25,27,29,31,33,36,37,41,43,49,51,52,53,54,55,57,59,60,62],[0,2,3,6,7,8,10,12,14,16,17,18,19,20,21,22,23,24,26,28,30,32,34,35,38,39,40,42,44,45,46,47,48,50,56,58,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,32,512,2048,8192,32768,33554432,134217728,536870912,2147483648,8589934592,68719476736,137438953472,2199023255552,8796093022208,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,4,8,64,128,256,1024,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,4294967296,17179869184,34359738368,274877906944,549755813888,1099511627776,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,1125899906842624,72057594037927936,288230376151711744,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 261 261 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,10,4,12,8,18,55,32,16,2,9,22,165,7,45],[3,6,74,14,37,11,26,80,5,210,138,82,51,131,79,19],[52,17,147,252,183,29,94,161,30,56,76,49,187,23,146,75],[25,13,39,186,193,148,169,262,36,50,128,61,200,264,24,46],[63,218,248,267,275,43,261,279,57,81,92,188,196,211,263,265],[266,270,272,274,276,278,295,134,156,173,27,277,288,291,294,44],[300,48,303,220,268,269,271,281,282,299,302,305,100,404,144,155],[194,201,245,285,40,297,301,53,310,88,95,393,403,405,199,217],[225,227,256,273,35,280,283,41,293,296,298,47,304,307,332,344],[372,383,385,387,132,418,423,425,431,20,287,289,42,292,59,306],[308,312,324,327,331,334,335,336,337,341,343,347,366,99,374,381],[384,388,401,408,140,142,145,419,420,430,160,177,284,286,290,309],[311,313,314,316,318,321,323,325,326,328,333,346,91,351,354,356],[360,362,369,370,371,373,375,382,386,390,391,395,396,398,410,412],[421,424,427,433,434,435,150,440,443,168,184,207,258,31,68,315],[317,319,320,322,329,338,339,340,342,348,349,355,358,361,363,368],[376,378,379,380,389,113,392,394,125,406,407]]
def stop_d_4 : List (List Nat) := [[w152,w13,w17,w153,w111],[w154,w33,w17,w153,w111],[w154,w155,w8,w17,w153],[w156,w157,w0,w35,w153],[w156,w0,w8,w158,w153]]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 5 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[w159,w0,w8,w17,w153,w111],[w156,w160,w0,w8,w17,w153],[w161,w0,w162,w163,w8,w164],[w156,w0,w165,w8,w17,w153],[w152,w13,w17,w71,w111,w164],[w13,w0,w166,w17,w153,w111],[w156,w13,w0,w35,w153,w164],[w154,w13,w167,w17,w153,w111],[w168,w13,w0,w17,w153,w111],[w156,w13,w0,w167,w17,w153],[w152,w13,w3,w17,w153,w71],[w119,w169,w16,w0,w8,w164],[w33,w155,w0,w35,w71,w164],[w154,w33,w17,w71,w111,w164],[w33,w0,w167,w17,w153,w111],[w154,w33,w3,w17,w153,w71],[w123,w16,w170,w0,w8,w164],[w171,w123,w172,w0,w8,w164],[w173,w171,w123,w0,w8,w164],[w174,w16,w175,w0,w8,w164],[w155,w176,w0,w8,w17,w153],[w176,w0,w8,w17,w177,w111],[w155,w178,w0,w8,w17,w153],[w155,w0,w8,w17,w177,w164],[w155,w0,w35,w8,w153,w164],[w154,w155,w8,w17,w71,w164],[w155,w0,w167,w8,w17,w153],[w179,w0,w8,w17,w153,w111],[w154,w16,w8,w17,w153,w111],[w156,w157,w0,w35,w71,w164],[w157,w0,w35,w17,w153,w111],[w156,w157,w0,w8,w17,w153],[w180,w0,w8,w17,w153,w111],[w181,w178,w0,w8,w17,w153],[w156,w178,w0,w35,w8,w153],[w182,w183,w184,w0,w8,w164],[w152,w0,w8,w17,w153,w111],[w156,w0,w8,w158,w71,w164],[w0,w8,w158,w17,w153,w111],[w156,w154,w0,w8,w17,w153],[w0,w167,w8,w185,w17,w153],[w186,w0,w8,w17,w153,w111],[w168,w0,w8,w185,w17,w153],[w119,w187,w0,w8,w17,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 5) (nx := stop_x_4) (decHints stop_P 35 [15117934076254859504,1377874919397792988,1161402027912150225,12759857815531682575,6]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 44 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w119,w0,w188,w8,w17,w164],[w189,w0,w188,w8,w17,w71,w164],[w33,w189,w0,w3,w17,w71,w164],[w33,w31,w0,w17,w71,w111,w164],[w189,w0,w3,w8,w17,w190,w164],[w119,w31,w0,w8,w17,w111,w164],[w119,w31,w0,w191,w8,w17,w164],[w119,w0,w8,w17,w86,w164],[w189,w0,w8,w17,w86,w71,w164],[w192,w31,w0,w8,w17,w71,w164],[w192,w0,w8,w17,w71,w164],[w31,w0,w8,w17,w153,w111,w164],[w159,w0,w8,w17,w71,w111,w164],[w159,w0,w3,w8,w17,w153,w71],[w156,w160,w0,w8,w17,w71,w164],[w160,w0,w8,w17,w153,w111],[w156,w4,w0,w8,w17,w153,w164],[w193,w4,w0,w8,w17,w71,w164],[w4,w0,w8,w194,w17,w153,w111],[w161,w0,w195,w8,w17,w164],[w196,w0,w195,w8,w17,w71,w164],[w196,w0,w3,w8,w17,w197,w164],[w161,w0,w162,w8,w17,w111,w164],[w161,w0,w162,w198,w8,w17,w164],[w161,w0,w162,w8,w86,w164],[w161,w0,w8,w17,w86,w164],[w196,w0,w162,w8,w86,w71,w164],[w196,w0,w8,w17,w86,w71,w164],[w199,w0,w162,w8,w17,w71,w164],[w199,w0,w8,w17,w71,w164],[w0,w162,w8,w17,w153,w111,w164],[w156,w0,w165,w8,w17,w71,w164],[w0,w165,w8,w17,w153,w111],[w13,w0,w166,w17,w71,w111,w164],[w156,w13,w0,w35,w71,w164],[w13,w0,w35,w17,w153,w111,w164],[w154,w13,w167,w17,w71,w111,w164],[w168,w13,w0,w17,w71,w111,w164],[w156,w13,w0,w167,w17,w71,w164],[w13,w0,w167,w17,w153,w111],[w156,w13,w0,w8,w17,w153,w164],[w193,w13,w0,w8,w17,w71,w164],[w13,w0,w8,w194,w17,w153,w111],[w152,w13,w3,w17,w71,w164],[w13,w0,w3,w166,w17,w153,w71],[w154,w13,w3,w167,w17,w153,w71],[w168,w13,w0,w3,w17,w153,w71],[w119,w0,w200,w8,w17,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 178 [13059037295455982907,5766079785003536563,1489287792154051504,3761857748597275312,15479942213093339380,1010214038775272476,12817285281608572421,5827747941722378240,17299640099537596421,3607117257092825120,7826975636545871632,5904619887605322092,16384642601524066319,1022622460493893136,14078803059351353647,5905369335952707348,1215887230002917858,4297270976099069717,15189]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w189,w0,w200,w8,w17,w71,w164],[w123,w172,w0,w200,w8,w17,w164],[w201,w123,w0,w200,w8,w17,w164],[w123,w202,w0,w200,w8,w17,w164],[w174,w0,w200,w8,w17,w164],[w119,w16,w0,w8,w17,w111,w164],[w119,w16,w0,w191,w8,w17,w164],[w119,w16,w0,w8,w86,w164],[w189,w0,w3,w8,w17,w203,w164],[w189,w16,w0,w8,w86,w71,w164],[w123,w31,w0,w8,w17,w111,w164],[w123,w0,w3,w8,w204,w17,w164],[w123,w31,w0,w205,w8,w17,w164],[w192,w16,w0,w8,w17,w71,w164],[w155,w31,w0,w8,w17,w71,w164],[w33,w123,w0,w8,w17,w111,w164],[w33,w123,w0,w205,w8,w17,w164],[w33,w155,w0,w8,w17,w71,w164],[w33,w16,w0,w35,w71,w111,w164],[w33,w0,w167,w17,w71,w111,w164],[w33,w0,w8,w17,w153,w111,w164],[w154,w33,w3,w17,w71,w164],[w33,w0,w3,w167,w17,w153,w71],[w201,w16,w0,w8,w17,w111,w164],[w16,w202,w0,w8,w17,w111,w164],[w123,w16,w0,w35,w8,w111,w164],[w156,w123,w16,w0,w8,w17,w164],[w123,w0,w3,w8,w17,w177,w164],[w123,w16,w0,w3,w8,w206,w164],[w201,w16,w0,w205,w8,w17,w164],[w16,w202,w0,w205,w8,w17,w164],[w123,w16,w0,w205,w35,w8,w164],[w201,w123,w16,w0,w8,w86,w164],[w123,w16,w202,w0,w8,w86,w164],[w123,w172,w16,w0,w8,w86,w164],[w123,w172,w0,w8,w17,w86,w164],[w123,w16,w207,w0,w8,w17,w164],[w171,w123,w0,w8,w17,w164],[w173,w123,w16,w0,w8,w86,w164],[w123,w16,w207,w0,w8,w164],[w171,w123,w16,w0,w8,w164],[w123,w16,w0,w3,w8,w208,w164],[w156,w123,w0,w8,w17,w164],[w123,w207,w0,w8,w17,w164],[w154,w123,w3,w8,w17,w164],[w174,w16,w0,w8,w17,w111,w164],[w174,w16,w0,w209,w8,w17,w164],[w174,w16,w0,w8,w86,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 218 [6030331590623234640,8210853781235761197,2256509422848241890,16163685119755821503,6363324221694366640,10444992750114773071,13911048736018133986,14576668045705449969,2163224103097180170,11939231318610915419,6756713056814539947,11672708735985627216,16285756088651829728,3318044346814735009,17491699555273613535,2453883594983864363,670792948461481480,12200157567489739087,13799040303477007072,13402750094260060706,5754475371644849610,584919722]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w210,w16,w0,w8,w71,w164],[w211,w16,w0,w8,w17,w71,w164],[w155,w176,w0,w8,w17,w71,w164],[w176,w16,w0,w8,w17,w153,w111],[w176,w0,w3,w8,w17,w71,w177],[w174,w0,w212,w8,w17,w164],[w174,w0,w8,w17,w86,w164],[w210,w0,w8,w17,w71,w164],[w211,w0,w8,w17,w71,w164],[w176,w0,w8,w17,w153,w111],[w171,w172,w0,w8,w17,w71,w164],[w171,w172,w16,w0,w8,w71,w164],[w155,w172,w0,w8,w17,w71,w164],[w154,w172,w3,w8,w17,w71],[w155,w178,w0,w8,w17,w71,w164],[w16,w178,w0,w8,w17,w153,w111],[w173,w171,w16,w0,w8,w71,w164],[w154,w16,w8,w86,w71,w164],[w155,w16,w0,w35,w8,w71,w164],[w155,w16,w0,w8,w17,w153,w164],[w155,w213,w0,w8,w17,w71,w164],[w155,w0,w35,w8,w71,w164],[w155,w0,w167,w8,w17,w71,w164],[w155,w0,w8,w17,w153,w164],[w16,w0,w35,w8,w153,w111,w164],[w0,w8,w214,w17,w71,w111,w164],[w179,w0,w8,w17,w71,w111,w164],[w154,w16,w8,w17,w71,w111,w164],[w16,w0,w167,w8,w17,w153,w111],[w16,w0,w8,w17,w177,w111,w164],[w179,w0,w3,w8,w17,w153,w71],[w154,w16,w3,w8,w17,w153,w71],[w0,w215,w3,w8,w17,w71,w164],[w0,w3,w8,w216,w17,w153,w71],[w0,w217,w8,w17,w153,w111],[w0,w218,w8,w17,w153,w164],[w157,w0,w35,w17,w71,w111,w164],[w156,w157,w0,w8,w17,w71,w164],[w157,w0,w8,w17,w153,w111],[w157,w0,w3,w35,w17,w153,w71],[w180,w0,w8,w17,w71,w111,w164],[w180,w0,w3,w8,w17,w153,w71],[w0,w219,w8,w17,w71,w164],[w0,w220,w8,w17,w71,w164],[w221,w0,w8,w17,w153,w111],[w181,w178,w0,w8,w17,w71,w164],[w156,w178,w0,w35,w8,w71,w164],[w178,w0,w35,w8,w17,w153,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 285 [13898352392365216224,17332967119992658621,15201250446479922386,2161985247265835611,2166419483156143378,1250615397892493540,4765707946587975700,629183449853441268,7065569343381249039,2368719741251334626,1796942126170198118,7634152224475328427,9044336364157461805,13455261454407117040,1747145209429736117,17960089236798512991,1365623141414227843,17584020745337733617,504226221107770130,15200087841065344079,17526073591086472027,72298445879075341,12687168126572368688,10314073892406223157,3870197964761802483,18018676089155691251,134015131437035554,6582878185270141214,17740507461705054385,17523227078345563960,177]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w156,w178,w0,w167,w8,w17,w71],[w156,w178,w0,w8,w17,w153],[w182,w0,w222,w8,w17,w164],[w182,w183,w0,w8,w17,w111,w164],[w182,w183,w0,w223,w8,w17,w164],[w182,w183,w0,w8,w86,w164],[w182,w0,w8,w17,w86,w164],[w224,w183,w0,w8,w17,w71,w164],[w224,w0,w8,w17,w71,w164],[w0,w8,w225,w17,w86,w164],[w181,w0,w8,w17,w153,w164],[w152,w0,w8,w17,w71,w111,w164],[w226,w0,w8,w17,w71,w164],[w0,w166,w8,w17,w153,w111],[w156,w0,w35,w8,w153,w164],[w154,w0,w167,w8,w17,w153,w111],[w0,w8,w158,w17,w71,w111,w164],[w156,w154,w0,w8,w17,w71,w164],[w154,w0,w8,w17,w153,w111],[w0,w167,w8,w185,w17,w71,w164],[w168,w0,w167,w8,w17,w153,w111],[w186,w0,w8,w17,w71,w111,w164],[w168,w0,w8,w225,w17,w111,w164],[w168,w0,w8,w185,w17,w71,w164],[w0,w8,w185,w17,w71,w164],[w168,w0,w8,w17,w153,w111],[w156,w0,w167,w8,w17,w153],[w156,w123,w227,w0,w8,w17,w164],[w228,w229,w0,w8,w17,w111,w164],[w119,w0,w8,w230,w17,w164],[w189,w0,w8,w230,w17,w71,w164],[w168,w0,w3,w35,w8,w153,w71],[w152,w0,w3,w8,w17,w153,w71],[w0,w3,w8,w158,w17,w153,w71],[w186,w0,w3,w8,w17,w153,w71],[w0,w231,w8,w225,w17,w164],[w168,w0,w3,w8,w232,w17,w71],[w168,w0,w3,w8,w225,w17,w153],[w168,w0,w8,w225,w233,w17,w164],[w168,w0,w3,w8,w232,w225,w17],[w174,w0,w8,w17,w234,w164],[w0,w3,w235,w8,w17,w153,w71],[w0,w3,w235,w17,w153,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 44) (nx := stop_x_5) (decHints stop_P 279 [2809349934959046160,698369239787702289,12325800981358838831,3129218697589216,5408271961613344266,1201089668899147777,1243258698410842971,16187049899977281963,90376691657949457,4592283216241366032,1016440779613081113,3583479983496977243,2175226502584660801,1226653737619027185,16359028653744648495,1598554870379668208,17371707511260912447,937291033800084466,12730268848049036459,12773019926720876810,11745061475609589174,18217512727365214701,4679382817848954706,17559781903873716705,11816089856784016661,7719376740316020271,12740695537901890923,11581830437349879098,1004608110039146010,123235]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 187 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w31,w0,w188,w8,w17,w71,w164],[w33,w31,w0,w3,w17,w71,w164],[w31,w0,w3,w8,w17,w190,w164],[w119,w31,w0,w3,w8,w17,w71,w164],[w119,w31,w0,w3,w8,w17,w164],[w119,w0,w3,w8,w17,w164],[w236,w0,w3,w8,w17,w71,w164],[w189,w31,w0,w3,w8,w17,w71,w164],[w189,w0,w3,w8,w17,w71,w164],[w31,w0,w8,w17,w86,w71,w164],[w31,w0,w8,w17,w71,w111,w164],[w31,w0,w3,w8,w17,w153,w71,w164],[w237,w0,w3,w8,w17,w71,w164],[w154,w160,w3,w8,w17,w71,w164],[w157,w160,w0,w3,w17,w71,w164],[w159,w0,w3,w8,w17,w71,w164],[w160,w0,w8,w17,w86,w71,w164],[w160,w0,w8,w17,w71,w111,w164],[w160,w0,w3,w8,w17,w153,w71],[w156,w4,w0,w8,w17,w71,w164],[w4,w0,w8,w194,w17,w71,w111,w164],[w4,w0,w8,w17,w153,w111,w164],[w238,w4,w0,w3,w8,w17,w71,w164],[w4,w0,w3,w8,w17,w239,w71,w164],[w4,w0,w3,w8,w194,w17,w153,w71],[w0,w162,w195,w8,w17,w71,w164],[w0,w162,w3,w8,w17,w197,w164],[w161,w0,w162,w3,w8,w17,w71,w164],[w161,w0,w162,w3,w8,w17,w164],[w161,w0,w3,w8,w17,w164],[w0,w240,w3,w8,w17,w71,w164],[w196,w0,w162,w3,w8,w17,w71,w164],[w196,w0,w3,w8,w17,w71,w164],[w0,w162,w8,w17,w86,w71,w164],[w0,w162,w8,w86,w71,w164],[w0,w162,w8,w17,w71,w111,w164],[w0,w162,w3,w8,w17,w153,w71,w164],[w241,w0,w3,w8,w17,w71,w164],[w0,w165,w8,w17,w86,w71,w164],[w0,w165,w8,w17,w71,w111,w164],[w0,w165,w3,w8,w17,w153,w71],[w13,w0,w35,w17,w86,w71,w164],[w13,w0,w167,w17,w86,w71,w164],[w13,w0,w35,w17,w71,w111,w164],[w13,w0,w167,w17,w71,w111,w164],[w156,w13,w0,w8,w17,w71,w164],[w13,w0,w8,w194,w17,w71,w111,w164],[w13,w0,w8,w17,w153,w111,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1158 [3526896868024793890,16407217430022138639,17447824076735265616,15797235523361315616,2259499853523575355,1097524742320762404,4268098664489759667,6174704622786412784,1032462357037917499,12890238588694705442,3329624333521465907,4274817315384865333,3842614173514830581,15790254371162633525,16150785827535982082,15911532226794386208,15807639237288735221,3459645304793651968,2613735054614905890,17343940516908168846,6128877179749077650,4255396637278871099,17356938090409750752,14219768452023794529,4252443817933497270,17560395951430284723,12830195528583226993,1234830783765611453,5629537137230028324,2616063764457464868,12830195528583224898,1239334532408222653,4675478643559841316,12682735865617119263,7867277409801732276,4950796355220070158,12685148113968501006,4858619903613813562,9364166924986235167,14055154869845822980,16387811321018397549,6995779509757023760,7351195212970655915,221028289935836768,3537330118051559967,10517087107782391219,17298077886116466993,268156517748482,868935454094472043,5621074129891362110,364242016154570498,12947889473800118798,17705253568086419123,377741758968160466,10317190071045862670,17304237508347109457,795764965865574564,229687244695532036,808153201204483335,288798836600471731,5788577908657246219,795768599948251216,4313077215348658196,4788206975857860882,2653453456505955362,1358680653448738290,17416583248552726561,2163185781647367442,157077395113779474,16164867261970064015,2689403266642880034,292156199395152112,143557895229863410,814955839635042309,12975226282897780231,4251436462529971380,2518919653291832755,15789866780408680486,1166435731424485947,628450235008541185,12837475695485588062,9081703349141933569,6777160154319614020,90317198102934579,16285913673117265923,2749896044692246032,1013909017088935625,2646394819331862802,16078991914543753513,1255497203897176640,3415632007437622892,17986004087275438531,12761144026904947940,11813479144890635701,3408156145157639051,12921663731123996862,454307622167295176,16577189954181793281,810366931191640560,517899595635703824,16154511928314626830,17294682444359794963,18104192554018485220,235113330]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w13,w0,w35,w230,w17,w71,w164],[w13,w0,w3,w166,w17,w71,w164],[w242,w13,w0,w3,w17,w71,w164],[w13,w0,w3,w35,w17,w153,w71,w164],[w154,w13,w3,w167,w17,w71,w164],[w168,w13,w0,w3,w17,w71,w164],[w173,w13,w0,w3,w167,w17,w71],[w13,w0,w3,w167,w17,w153,w71],[w243,w0,w3,w8,w17,w71,w164],[w13,w0,w3,w8,w194,w17,w153,w71],[w244,w0,w3,w8,w17,w71,w164],[w31,w0,w200,w8,w17,w71,w164],[w33,w0,w200,w8,w17,w71,w164],[w123,w16,w0,w200,w8,w17,w164],[w123,w0,w200,w8,w17,w164],[w176,w0,w200,w8,w17,w71,w164],[w172,w16,w0,w200,w8,w17,w71,w164],[w172,w0,w200,w8,w17,w71,w164],[w16,w0,w200,w35,w8,w71,w164],[w119,w16,w0,w3,w8,w17,w71,w164],[w119,w16,w0,w3,w8,w17,w164],[w189,w16,w0,w3,w8,w17,w71,w164],[w31,w0,w3,w8,w17,w203,w164],[w123,w31,w0,w3,w8,w17,w71,w164],[w123,w31,w0,w3,w8,w17,w164],[w172,w31,w0,w3,w8,w17,w71,w164],[w31,w16,w0,w8,w86,w71,w164],[w31,w16,w0,w8,w17,w71,w111,w164],[w33,w0,w3,w8,w17,w203,w164],[w33,w123,w0,w3,w8,w17,w71,w164],[w33,w123,w0,w3,w8,w17,w164],[w33,w172,w0,w3,w8,w17,w71,w164],[w33,w16,w0,w8,w86,w71,w164],[w33,w16,w0,w8,w17,w71,w111,w164],[w33,w16,w0,w3,w35,w71,w164],[w245,w0,w3,w8,w17,w71,w164],[w0,w246,w3,w8,w17,w71,w164],[w33,w0,w8,w17,w86,w71,w164],[w33,w0,w8,w17,w71,w111,w164],[w33,w0,w3,w167,w17,w71,w164],[w33,w0,w3,w8,w17,w153,w71,w164],[w123,w16,w0,w3,w8,w17,w164],[w247,w16,w0,w3,w8,w17,w71,w164],[w248,w0,w3,w8,w17,w71,w164],[w123,w0,w3,w8,w17,w164],[w176,w0,w3,w8,w17,w203,w164],[w172,w16,w0,w3,w8,w17,w203,w164],[w172,w0,w3,w8,w17,w203,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1223 [16327204587315269858,1300995907024331360,1005198948289158689,1962426216600363572,2046342064679099238,16312108103005639206,2457573574825714682,11034445681515164783,16317682740065603874,2775358605002804720,16222585057623746094,3683423447442437811,11194595256865239825,17524754156826768219,3698285752628290573,3801991689458282559,361165393642250254,216279298112295710,72127356991439755,76597558532692752,2746182315570114563,279801872840736991,2634343159511970318,5841732014784062037,2427442402741590784,13021350947380665105,12258828426032123425,6719276223514878181,45634507247757829,16151406129753621787,2163539448425853600,5773790760281441538,6530793447801467040,6135522415140821666,1326589168880591138,3260602131901389598,168076845265199041,2166707714385756177,2328396557567791532,167131402989527637,12682981049081070850,3725518383571141891,3459805900942406415,5925345277506220261,12840698451066180975,6381360094278664368,17518797854734357278,205796248330052699,2682828035137944334,13487783003409046363,6250767598601089807,16297782199890460461,11687775679389827664,6709590347751679306,3526567419391845548,10318012888285855967,1090527579092226344,3905415627674029603,17560114714215741680,10892663248075627,7711203640670407458,2429047350598049899,17416012456504725310,5417834006747942880,11746863438678139477,2713987381918060549,16511006515319600298,2684447817248089376,63679461698377042,1018289682082963888,12843230744701248805,1085385368926886689,2078680296724690098,5972359292397074543,12759260836489786338,2522068640936603661,15780853891668909604,874314067661168914,2382967501867861019,3201786452186370,6128876984291365387,13836498481639204386,3459610107973792017,6103867612862283947,11237983435866721052,1234233830054125071,3044960212295506779,10876797084771454750,5422674480840528095,394924795846695925,374676525011851938,6319113957388102176,2358420279791781200,63895761116724235,3612136563892301841,5796188798255686435,52534127108300341,363107161037013790,12272485595157826051,1009610206073825875,2498415720441036210,2642764552837274588,3292146384421437378,13838084372370168603,2170993198421357098,44204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w16,w0,w3,w35,w8,w203,w164],[w201,w16,w0,w3,w8,w17,w71,w164],[w16,w202,w0,w3,w8,w17,w71,w164],[w123,w16,w0,w8,w17,w111,w164],[w123,w16,w0,w3,w35,w8,w71,w164],[w138,w123,w16,w0,w3,w8,w17,w164],[w123,w16,w0,w3,w8,w17,w153,w164],[w123,w16,w0,w205,w8,w17,w164],[w123,w16,w249,w0,w3,w8,w164],[w201,w123,w16,w0,w3,w8,w17,w164],[w123,w16,w202,w0,w3,w8,w17,w164],[w123,w176,w0,w3,w8,w17,w164],[w123,w172,w16,w0,w3,w8,w17,w164],[w123,w172,w0,w3,w8,w17,w164],[w123,w16,w3,w8,w17,w65,w164],[w123,w16,w0,w8,w17,w86,w164],[w123,w16,w0,w8,w86,w164],[w123,w16,w0,w3,w35,w8,w164],[w173,w123,w16,w0,w3,w8,w17,w164],[w127,w0,w3,w8,w17,w71,w164],[w123,w0,w8,w17,w111,w164],[w123,w0,w3,w35,w8,w17,w71,w164],[w123,w147,w0,w3,w8,w17,w164],[w123,w0,w205,w8,w17,w164],[w123,w127,w0,w3,w8,w17,w164],[w123,w249,w0,w3,w8,w17,w164],[w123,w249,w0,w3,w8,w164],[w123,w178,w0,w3,w8,w17,w164],[w123,w0,w8,w17,w86,w164],[w123,w0,w3,w35,w8,w17,w164],[w123,w0,w3,w167,w8,w17,w164],[w123,w0,w3,w8,w194,w17,w164],[w173,w123,w0,w3,w8,w17,w164],[w221,w16,w0,w3,w8,w71,w164],[w174,w16,w0,w3,w8,w17,w71,w164],[w174,w16,w0,w3,w8,w17,w164],[w172,w176,w0,w3,w8,w17,w71],[w176,w16,w0,w8,w86,w71,w164],[w176,w16,w0,w8,w17,w71,w111,w164],[w176,w16,w0,w3,w8,w17,w153,w71],[w176,w0,w212,w8,w17,w71,w164],[w250,w0,w3,w8,w17,w71,w164],[w221,w176,w0,w3,w8,w71,w164],[w176,w0,w3,w8,w17,w251,w164],[w174,w176,w0,w3,w8,w17,w164],[w174,w0,w3,w8,w17,w164],[w176,w0,w8,w17,w86,w71,w164],[w176,w0,w8,w17,w71,w111,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1369 [4574902827616436706,154337206515933225,9042383773319889410,811682212524150875,14609061533846822908,16203099328410071229,13811124931441400705,5550696071274361654,8001383976162053547,6105595800121052666,12745286378338452774,13236361912527749207,17688867249729597242,13811405018975044310,10326097867966012075,11553222487337136954,5827600677563039754,553975877096648198,162323865726519986,6322050220825444896,12346894127142284655,805523933274501300,12848135596689223434,2340467019675209289,4587692630810505813,4657917661159951869,158511095188818494,8434666366451114666,18023408634945339874,17881457523497691875,17848328433523397917,16114618704791773705,11893428334279919952,6134377688764254194,16133862813457713074,5827426743971871312,13816897582025477625,1031376469165661991,2676545691433677536,16094949346037663669,3697512353333390929,2330527054355767810,3459617706115250357,3993442084651227,2585975632065275187,9845115274410996659,9236943358980753323,12946188600101494944,3024738939759243274,5774653281100497642,720739711780723189,5972617920105276163,13237005784646828042,8794969197010682017,12695702189591144247,9268461544294058503,4875738067859679738,3997518851384234,16404963119058845779,406201412981302560,158511446134629792,12356505324971403808,1009944358899884162,805643690554109955,2930444435600711859,217050209757897267,2308950985795439364,12264216777701601459,11592312316715225093,5816311001340644362,8865336655454724133,2328396993282466271,11532643363335413883,6171525940274113056,2563938321231905514,12827699954512636239,11687872436443811415,2604526731586609994,99606007943135795,11721271870367272485,11550081829594346282,12085983588112411178,11746635377302741082,4821712782335023872,5081947820960330,4963548431250415650,15933823511305292578,15860334275047834539,13956883004434472098,16117022321836993069,3613199869200772432,4616504235668911018,2473921921222058260,18289696439084900317,2382653642250371657,17332967235473169422,1684873016298500153,18288502957531594180,2386280667979564076,11475750202802840497,61660616720507174,4688862952043897563,2450258243942105570,1009610206335918609,16438774657150336434,3056248848937533474,2468502780207226795,3072268012074180154,4224990229933636259,16114951553443576484,16877980926237125968,2358691177912672529,14114599144837030112,16159782166804176349,15428753159380628288,8463486796697108]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w176,w0,w3,w8,w17,w153,w71],[w252,w16,w0,w3,w8,w17,w71,w164],[w172,w16,w0,w8,w17,w86,w71,w164],[w172,w16,w0,w8,w86,w71,w164],[w172,w16,w0,w8,w17,w71,w111,w164],[w172,w16,w0,w3,w35,w8,w71,w164],[w253,w0,w3,w8,w17,w71,w164],[w172,w178,w0,w3,w8,w17,w71],[w172,w0,w8,w17,w86,w71,w164],[w172,w0,w8,w17,w71,w111,w164],[w172,w0,w3,w35,w8,w17,w71,w164],[w172,w0,w3,w167,w8,w17,w71],[w172,w0,w3,w8,w194,w17,w71],[w254,w16,w0,w3,w8,w17,w71,w164],[w16,w178,w0,w8,w86,w71,w164],[w16,w178,w0,w8,w17,w71,w111,w164],[w16,w178,w0,w3,w8,w17,w153,w71],[w171,w16,w0,w8,w17,w71,w164],[w16,w0,w35,w8,w86,w71,w164],[w16,w0,w8,w194,w86,w71,w164],[w173,w16,w0,w8,w86,w71,w164],[w171,w16,w0,w8,w71,w164],[w16,w0,w167,w8,w86,w71,w164],[w155,w16,w0,w8,w17,w71,w164],[w155,w0,w8,w17,w71,w164],[w16,w0,w35,w8,w71,w111,w164],[w16,w0,w167,w8,w17,w71,w111,w164],[w156,w16,w0,w8,w17,w71,w164],[w16,w0,w8,w17,w153,w111,w164],[w16,w0,w35,w8,w230,w71,w164],[w16,w0,w3,w35,w8,w153,w71,w164],[w142,w16,w3,w8,w17,w71,w164],[w82,w16,w0,w3,w8,w71,w164],[w255,w16,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w214,w17,w71,w164],[w179,w0,w3,w8,w17,w71,w164],[w154,w16,w3,w8,w17,w71,w164],[w256,w16,w0,w3,w8,w17,w71,w164],[w16,w0,w3,w167,w8,w17,w153,w71],[w16,w0,w3,w8,w194,w17,w153,w71],[w16,w0,w257,w3,w8,w17,w71,w164],[w16,w0,w3,w8,w17,w71,w177,w164],[w16,w0,w3,w8,w71,w206,w164],[w258,w16,w0,w3,w8,w71,w164],[w0,w3,w8,w17,w259,w153,w71],[w178,w0,w3,w8,w17,w260,w71],[w0,w3,w8,w17,w260,w153,w71],[w36,w254,w0,w3,w8,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1282 [4612883250370765841,13092317606554426589,13840976382794931733,76596106183232191,1306345458767978975,18158790934779330574,14971318733794705660,1953257517711816447,13850242297921055778,3442391325737611594,3679737959928410624,90709976184595200,1018116096835719694,6134184254456775236,797138237648855298,6778498814489791232,76635084551152044,1446798977579353908,6706462790079753748,3535945016894824722,1459765591096106531,2369211167458529825,1240374327923053124,1954591938156962128,5909019695215476961,16150472579532513317,626353952597745169,10029579841432536415,1013311133211516672,11491814586854670818,17375171239900811552,436271349022728272,6133996159591623154,7286932087201736226,15447648400422801701,16222548603515707671,2383830407403544096,1324303576263155968,5089715292284913,18208521624776015889,1009119338351169799,16175559533712310299,436269037774960561,8863895853955227967,5544500748227442608,3318661302716522242,12833888602953986075,16306212779742398385,2683109652977287682,6980298105019306254,1654247497946699093,9312897844149875055,977093896969408589,2158590591544363696,13398227606069776758,13258624090421747935,13294927231280084314,12326822406102320346,1196254220207018059,12346161939669119424,16221414680633865472,3499316152198036146,15553866848003110064,6251108462227208695,6152163793927849244,10323488381518468223,2042365120095536334,136815934229649137,1341980016187050672,17429212127407662622,13095798320134042481,6696870313033332153,5705517015446293745,1476922700584764668,6633257443469104991,2689217769188167681,1235504862542700606,4541834461634888277,6582934399183769385,135724897794056496,16069536222678295088,157872415037306720,3810608372182286880,2909571126133924642,1004509127557297163,986886521864904598,1376519150397169883,2526892126203085347,3684291782501215666,1312572852149559570,6855071707475105057,2472513639265209848,16087670013425934865,4031314895769051489,7493353927781744418,2383814025075777759,5520100386189126555,9166166214625691124,1004432413656335606,11189669662329075414,13598089179268439828,8024260108721749768,6579998704926904124,8024107278403702273,410109479390246333,16166533979444478209,6561187985025775024,12745850025511227995,16166615489204397493,2167129927940321298,1157463454015414288,4697575529141830720,16231325868220291905,2441232546260967747,7711300603670819633,110625]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w36,w178,w0,w8,w86,w71,w164],[w36,w178,w0,w3,w8,w17,w153,w71],[w36,w0,w167,w8,w86,w71,w164],[w36,w0,w3,w35,w8,w153,w71,w164],[w36,w82,w0,w3,w8,w71,w164],[w36,w255,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w216,w17,w71,w164],[w36,w256,w0,w3,w8,w17,w71,w164],[w36,w0,w3,w167,w8,w17,w153,w71],[w258,w36,w0,w3,w8,w71,w164],[w0,w217,w8,w17,w86,w71,w164],[w0,w217,w8,w17,w71,w111,w164],[w0,w217,w3,w8,w194,w17,w71],[w0,w217,w3,w8,w17,w153,w71],[w0,w218,w8,w17,w71,w164],[w156,w149,w0,w8,w17,w71,w164],[w149,w0,w8,w17,w153,w111,w164],[w149,w0,w3,w8,w194,w17,w153,w71],[w0,w150,w3,w8,w17,w71,w164],[w0,w261,w3,w8,w17,w71,w164],[w133,w0,w3,w35,w17,w71,w164],[w133,w0,w3,w167,w17,w71,w164],[w262,w0,w3,w8,w17,w71,w164],[w0,w263,w3,w8,w17,w71,w164],[w264,w0,w3,w8,w17,w71,w164],[w265,w0,w3,w8,w17,w71,w164],[w266,w0,w3,w167,w8,w17,w71],[w267,w0,w3,w35,w8,w17,w71,w164],[w154,w117,w3,w8,w17,w71,w164],[w268,w0,w3,w8,w17,w71,w164],[w269,w249,w0,w3,w8,w17,w71,w164],[w269,w0,w3,w8,w17,w71,w164],[w249,w0,w3,w8,w194,w71,w164],[w173,w249,w0,w3,w8,w71,w164],[w268,w249,w0,w3,w8,w71,w164],[w269,w249,w0,w3,w8,w71,w164],[w270,w0,w3,w8,w17,w71,w164],[w157,w178,w0,w3,w167,w17,w71],[w271,w0,w3,w8,w17,w71,w164],[w0,w272,w3,w8,w17,w71,w164],[w157,w0,w8,w17,w86,w71,w164],[w157,w0,w8,w17,w71,w111,w164],[w157,w0,w3,w35,w17,w71,w164],[w157,w0,w3,w8,w17,w153,w71],[w174,w178,w0,w3,w8,w17,w164],[w176,w0,w3,w8,w273,w71,w164],[w221,w0,w274,w8,w17,w71,w164],[w180,w0,w3,w8,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1191 [2765774087527662305,16083633130231045088,9084341059411189872,2377933666197307906,1015199636826803968,1589790673026600722,230370635071828006,1593183561146490912,17613823570196308235,2166813071021065997,7714123338319007760,1518328814088806763,6272937248331571006,16083737432673031856,85815790232737392,1563048142392320016,414578768285135374,77262690156106334,5179172643584729105,1360361901183262977,3320351453445361665,627182452073357604,18009898244642898782,75433099300758272,221040448990432142,576775263346614558,432628336301573710,3472803138682052878,14919863775216906256,1009667917303844875,6634048751654744065,3954178139268356929,1239900906004231088,1382907992519737860,16227123873021485089,2177146023085937456,13092266542913103170,2441833099997417781,16150210964492256050,868666971326255393,16090800791521273312,987133134671710576,76613983931600432,25669259433812531,2536155352498449842,2842301334041919715,2175291740682199858,3580574669230629649,49551704231981235,4908925909929427627,2469128235203306562,13669003224450859315,8295641717855630115,91298341710996034,12464875572779811931,3664523662662378156,2463472295798485027,2716420589415627892,1308860132075037275,3255451760818520609,4772142192122864704,12686005457283386126,12037543611172270893,169829613685525195,3684751201951472416,6570228657142235698,13744990853151998555,13989025083149889549,4932667709340699343,2536330336884752674,2307021698567837104,4781516215661415371,4912903980781277474,2368943642230669794,2310631383189568475,1009610063844641566,1009423013992709554,2469136162805131058,12682735857024631108,5426309858426093748,8133396447910110386,3751933089018882043,5237705104232723200,3581712978032869455,2369212643350350580,16341045098713063698,13009549334653546304,4183763849392948661,1094848818189672691,12369755462877974074,11593156741645380522,14921622801069313082,2571873146425642573,2166795541281775918,15790198645829865867,1310550932116921088,3346420642444730929,1112634483481414414]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w221,w0,w8,w17,w86,w71,w164],[w221,w0,w8,w17,w71,w111,w164],[w221,w0,w3,w8,w17,w153,w71],[w254,w178,w0,w3,w8,w17,w153],[w275,w0,w3,w8,w17,w71,w164],[w276,w0,w3,w8,w17,w71,w164],[w254,w0,w3,w35,w8,w17,w71,w164],[w254,w0,w3,w167,w8,w17,w71],[w178,w0,w167,w8,w17,w86,w71],[w178,w0,w35,w8,w17,w71,w111,w164],[w178,w0,w167,w8,w17,w71,w111],[w156,w178,w0,w8,w17,w71,w164],[w178,w0,w8,w17,w153,w111],[w178,w0,w3,w35,w8,w17,w153,w71],[w178,w0,w3,w277,w8,w17,w71],[w154,w178,w3,w167,w8,w17,w71],[w256,w178,w0,w3,w8,w17,w71],[w0,w278,w3,w8,w17,w71,w164],[w279,w0,w3,w8,w17,w71,w164],[w147,w178,w3,w8,w17,w71,w164],[w138,w178,w0,w3,w8,w17,w153],[w280,w178,w0,w3,w8,w17,w71],[w0,w8,w281,w86,w71,w164],[w183,w0,w222,w8,w17,w71,w164],[w183,w0,w3,w8,w17,w282,w164],[w182,w183,w0,w3,w8,w17,w71,w164],[w182,w183,w0,w3,w8,w17,w164],[w182,w0,w3,w8,w17,w164],[w183,w0,w8,w17,w86,w71,w164],[w183,w0,w8,w86,w71,w164],[w183,w0,w8,w17,w71,w111,w164],[w156,w283,w0,w8,w17,w71,w164],[w284,w0,w3,w8,w17,w71,w164],[w283,w147,w3,w8,w17,w71,w164],[w0,w166,w8,w17,w86,w71,w164],[w154,w0,w8,w17,w86,w71,w164],[w168,w0,w8,w17,w86,w71,w164],[w229,w0,w8,w17,w86,w71,w164],[w181,w0,w8,w17,w71,w164],[w0,w166,w8,w17,w71,w111,w164],[w156,w0,w35,w8,w71,w164],[w0,w35,w8,w17,w153,w111,w164],[w154,w0,w167,w8,w17,w71,w111,w164],[w154,w0,w8,w17,w71,w111,w164],[w168,w0,w167,w8,w17,w71,w111,w164],[w168,w0,w8,w17,w71,w111,w164],[w156,w0,w167,w8,w17,w71,w164],[w0,w167,w8,w17,w153,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1418 [863866572669849601,9286209203709414144,17525952563758239217,12745205843366303773,3321598312256233240,2200903521352069515,10019955797476524719,10055157041216937742,13848572021895067825,4085906364222739202,12898324972361478960,157629496249167885,5386653009063472,2536155352498449841,2171861088642048227,7156601730252397788,1022651745139601443,3329301628472069684,17517651766311395227,17526181121011451917,1321044550583653313,2382934176623096001,2254925873874344991,10511120397170412364,3747843717549987058,10034094756775268675,17631896285884986129,10444148665660584996,16189034020457992038,3170554268470935824,12629000586505874673,595451485749346112,1177110967527408654,1235097769320493104,13840013636598416099,17920998276378456322,219321937934877210,2730063401608807171,1018064359661642019,1383133006377574980,16123435370401624291,3607384405351217024,16213257931906351395,5122766411797312,16227628426209526833,3765872466059151539,1445989736723308800,1382852681894379566,1022564519234274113,2475672687037391665,6773942726099673571,144394472107409889,2170681154221498939,7926634416181351136,12845093107475299074,9585551733343669,12745260552083213810,16081795921577304122,17303568649302505873,2306462189678698748,4675301815356359850,2176416931530354698,224617833021219040,721422607350104579,11676155997007352287,2689244921067119162,10511122451982647808,1360106952257969691,17573134738227847198,1234109309855535674,16162068084981370655,2157306628518479860,1014400720545374681,12710530407688306944,1490988349865918724,3387584338172182784,16154413023050669572,1238509551568879632,1216537057191723024,2355383401815609870,2387499888847746529,801645896510018048,12836243336457423616,7130519488646220836,16221969122198520031,12830194635564458276,1216694424053554672,1016545835754860050,1153203945952978258,16220670701827981323,12760575069121667363,12324868621384919914,13119318225279695536,5409149836186074042,12349176578644336918,12326907562245153121,1239321131033232445,2157577027592389396,3322072214983808026,16240368802151327254,17634895147049119329,7351570454895333652,12762215345659569681,18325126056676291547,6582909366337532231,16109902619325038867,10660335686128394014,4619480851791999457,12773571888852255025,6553043530364088328,5422337984339587075,13021107968950373259,17517625318170735684,1014634485670174469,14264044903925224524,3550210527037752927,17356892151567409165,1279552096071436829,1211862891778863561,16071393298482077311,12343823762988598945,16243194258005601024,4692010942418174304,4238137620137195807,1259932784137294579,16716340446295756307,2170409294706526275,3683412003452989667,13383958196315363761,1999]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w156,w0,w285,w8,w17,w71,w164],[w156,w227,w0,w8,w17,w71,w164],[w156,w0,w8,w17,w153,w164],[w193,w0,w8,w17,w71,w164],[w0,w8,w194,w17,w153,w111],[w229,w0,w8,w17,w71,w111,w164],[w119,w0,w3,w35,w8,w17,w71,w164],[w119,w0,w3,w35,w8,w17,w164],[w189,w0,w3,w35,w8,w17,w71,w164],[w31,w0,w8,w230,w17,w71,w164],[w0,w3,w8,w286,w17,w71,w164],[w23,w0,w3,w8,w17,w153,w71,w164],[w0,w166,w8,w230,w17,w71,w164],[w287,w0,w3,w35,w8,w17,w71,w164],[w140,w0,w3,w8,w17,w71,w164],[w288,w0,w3,w8,w17,w71,w164],[w289,w0,w3,w35,w8,w17,w71,w164],[w0,w3,w166,w35,w8,w17,w153,w71],[w152,w0,w3,w8,w17,w71,w164],[w0,w166,w8,w290,w17,w71,w164],[w168,w0,w3,w166,w8,w71,w164],[w0,w3,w166,w8,w17,w153,w71],[w291,w0,w3,w8,w17,w71,w164],[w0,w3,w35,w8,w194,w17,w153,w71],[w258,w0,w3,w35,w8,w71,w164],[w0,w3,w8,w292,w17,w71,w164],[w0,w3,w8,w293,w17,w71,w164],[w173,w142,w0,w3,w8,w17,w71,w164],[w294,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w295,w17,w71,w164],[w296,w0,w3,w8,w17,w71,w164],[w297,w0,w3,w8,w17,w71,w164],[w147,w0,w3,w78,w8,w17,w164],[w229,w0,w3,w78,w8,w17,w71,w164],[w154,w0,w3,w167,w8,w17,w153,w71],[w0,w3,w8,w158,w17,w71,w164],[w138,w154,w0,w3,w8,w17,w71,w164],[w154,w0,w3,w8,w17,w153,w71],[w0,w3,w167,w8,w17,w298,w153,w71],[w0,w3,w167,w8,w225,w17,w164],[w173,w168,w0,w3,w167,w8,w71],[w168,w0,w3,w167,w8,w17,w153,w71],[w186,w0,w3,w8,w17,w71,w164],[w168,w0,w231,w8,w17,w71,w164],[w168,w0,w3,w8,w17,w299,w164],[w168,w0,w3,w8,w225,w17,w71,w164],[w168,w0,w3,w8,w225,w17,w164],[w0,w3,w8,w225,w17,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1216 [6922033754127011329,99096865056755808,1237933613632249872,2157365554657169894,12326745934437264139,7933579893144949163,12817723875282448431,9164296166600980922,15416291684285881884,3319309160681158113,16281344202085634064,4948152084474739377,1670629582229725611,17501350688882299263,13321938935707197861,126999918980914713,104579983527850001,1013804564388774160,17560396118930824726,4266344754464896281,12620558561499559203,12732295525186819001,2727685080866771776,3526896859447621198,5828314509584968111,15790185446330219301,2306407064116792752,6582909449034412035,16285581568739947539,12101174476621876752,119329024167067154,6417060701799385873,3459661774149693963,3606874314344968194,3459661774127833614,3536543073031094331,9156663915285034574,2224075489074625210,12837022620257270513,2306424788339240973,4765194532444975107,2161269368241054274,2383002475307261787,1244085466821632945,2383608039531946516,9170459089268765156,16233892540742897146,1014436108358126912,1598127015691739460,9851843518798606,1307763967352587364,3323904231674560860,17960159743208207189,16357921854383657363,63932219011040000,217088757709611779,409843174553092323,121932829553795347,2369211003957879323,12889884062951538736,12743907121175863739,1563070453311921933,2646746795616572194,25667058280085170,2369738116693168419,3292694428726280419,1022899148910436576,15123722047516254210,31019572940382416,2453956162815783155,6997446144396681984,13654707839616891315,12691384689039041073,1842217829296782125,2158350271744450576,12804326455136804715,3764781913755095476,2175766845665599387,3702802772617213567,1216925121132836399,17090636269767191309,2607778463406506667,3508500983039860259,2369190427361550862,5520123875868021038,2262150561593211313,2511602158371671549,1243838136833679585,2157824256927284771,1418952741775007611,14626423993991828046,1300711338467729889,1009610197005205326,11172910291727138226,2717278829095735522,12856405642505796539,13254323351484853030,17847590715890076587,3661983613888212931,14121795486573465123,2531586844393681419,15776724743899712267,16303308491966000191,3761124087889636160,14121801527483114251,3188456078919864099,2531904677223271339,806341297294225587,4239538]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w168,w0,w3,w8,w17,w153,w71],[w300,w0,w3,w167,w8,w17,w71,w164],[w256,w0,w3,w167,w8,w17,w153],[w300,w0,w3,w8,w17,w71,w164],[w0,w3,w301,w8,w17,w71,w164],[w77,w0,w3,w167,w17,w71,w164],[w238,w0,w3,w167,w8,w17,w71],[w147,w0,w3,w167,w8,w17,w71,w164],[w0,w3,w8,w302,w17,w71,w164],[w138,w0,w3,w167,w8,w17,w153],[w229,w0,w3,w167,w8,w17,w71],[w0,w3,w167,w8,w303,w17,w71],[w304,w0,w3,w167,w8,w17,w71],[w0,w3,w305,w8,w17,w71,w164],[w0,w3,w8,w17,w306,w71,w164],[w307,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w308,w71,w164],[w309,w0,w3,w8,w17,w71,w164],[w310,w0,w3,w8,w17,w71,w164],[w311,w0,w3,w8,w17,w71,w164],[w280,w138,w0,w3,w8,w17,w164],[w174,w0,w3,w8,w194,w17,w164],[w176,w0,w8,w17,w234,w71,w164],[w0,w3,w235,w8,w17,w71,w164],[w0,w3,w235,w17,w71,w164],[w312,w0,w3,w8,w17,w153,w71],[w0,w166,w8,w17,w234,w71,w164],[w313,w0,w3,w8,w17,w71,w164],[w314,w0,w3,w8,w17,w153,w71],[w315,w0,w3,w8,w17,w71,w164],[w0,w3,w316,w8,w17,w71,w164],[w228,w229,w0,w3,w8,w17,w71,w164],[w0,w3,w317,w8,w17,w71,w164],[w0,w3,w8,w318,w17,w71,w164],[w319,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w320,w17,w71,w164],[w321,w0,w3,w8,w17,w71,w164],[w0,w3,w322,w8,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 187) (nx := stop_x_6) (decHints stop_P 1006 [17370625103340894303,12635793695788735479,6898101421129728219,9154992152429574130,3624865188977512670,3588264038568633600,14756522342403355459,1004553207788122935,1310550996487889706,3521549033018491697,2367523421134141148,3530847886792928688,2355579641036734478,3870194150193434987,2191878851908477713,12913706023200647987,12759232867505212950,12907622980931237558,10034657802541409585,4473215792037501700,4828435216090530082,1445124153760014673,224638120004621118,1312014390688559889,16240475182043374385,7740336533180692145,3942535796244048691,12746099622537279155,6582906067803657009,13092178913905548187,16366659045621248053,1022951616032219138,3520410979139781426,1024202846591365198,3459610107787336448,1022919777476354323,1216831374904569904,5419429916631827,410640108861221681,4675619322843889968,1022332177864340003,2463775420614644059,76562508765082163,3545177538114478864,3617235144988111329,5346021467892682288,2157481759068138147,4224955537975913179,798246683784844778,4472878301571059202,16213241362410119492,85571760189203956,17429464864303230480,2427969193679907613,1956498873408950811,1454134578509648306,16145962245345632014,1004608110039150097,2387209206670418234,16232202388537084753,1369149129695039489,1243346527441723934,3320294304576962907,3679442124744449556,3522129579384189696,1373052597622026270,3522096465188028430,4084513343394611475,6571633723447324720,3620897605151691611,216422384191822683,1564354233690731483,12683081423800774912,1225823738611826749,3462760301038084912,1022915504176640048,1373038328172196145,15806327589291745587,3459644136598199040,2309820740324688144,11212593139466051104,4688862952044059483,2378109246242]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 374 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w31,w0,w3,w8,w17,w71,w164],[w122,w0,w3,w8,w17,w71,w164],[w160,w0,w3,w8,w17,w71,w164],[w4,w0,w8,w17,w86,w71,w164],[w4,w0,w8,w17,w71,w111,w164],[w4,w0,w3,w8,w72,w17,w71,w164],[w138,w4,w0,w3,w8,w17,w71,w164],[w4,w0,w3,w8,w194,w17,w71,w164],[w173,w4,w0,w3,w8,w17,w71,w164],[w4,w0,w3,w8,w17,w153,w71,w164],[w0,w162,w3,w8,w17,w71,w164],[w0,w323,w3,w8,w17,w71,w164],[w0,w165,w3,w8,w17,w71,w164],[w13,w0,w8,w17,w86,w71,w164],[w13,w0,w8,w17,w71,w111,w164],[w13,w0,w3,w35,w17,w71,w164],[w13,w0,w3,w167,w17,w71,w164],[w13,w0,w3,w8,w72,w17,w71,w164],[w138,w13,w0,w3,w8,w17,w71,w164],[w13,w0,w3,w8,w194,w17,w71,w164],[w173,w13,w0,w3,w8,w17,w71,w164],[w13,w0,w3,w8,w17,w153,w71,w164],[w16,w0,w200,w8,w17,w71,w164],[w31,w16,w0,w3,w8,w17,w71,w164],[w33,w16,w0,w3,w8,w17,w71,w164],[w33,w0,w3,w8,w17,w71,w164],[w145,w16,w0,w3,w8,w17,w71,w164],[w145,w0,w3,w8,w17,w71,w164],[w16,w0,w3,w8,w17,w203,w164],[w123,w16,w0,w3,w8,w17,w71,w164],[w123,w16,w0,w3,w8,w17,w164],[w123,w0,w3,w8,w17,w71,w164],[w123,w0,w3,w8,w17,w164],[w176,w16,w0,w3,w8,w17,w71,w164],[w176,w0,w3,w8,w17,w71,w164],[w172,w16,w0,w3,w8,w17,w71,w164],[w172,w0,w3,w8,w17,w71,w164],[w16,w3,w8,w17,w65,w71,w164],[w16,w117,w0,w3,w8,w17,w71,w164],[w16,w178,w0,w3,w8,w17,w71,w164],[w16,w0,w8,w17,w86,w71,w164],[w16,w0,w8,w86,w71,w164],[w16,w0,w8,w17,w71,w111,w164],[w16,w0,w3,w35,w8,w17,w71,w164],[w16,w0,w3,w35,w8,w71,w164],[w16,w0,w3,w78,w8,w17,w71,w164],[w16,w0,w3,w167,w8,w17,w71,w164],[w16,w0,w3,w8,w72,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 374) (nx := stop_x_7) (decHints stop_P 4027 [2859980315528771170,5414396381822698416,1081910659047453259,11592125744120545778,12804362261719093780,1954037436465268003,4274956300903922491,4268044395344782261,4265176800260504367,2676610678753927951,4283475364316658469,266763215645745375,3521977323781913351,8307816642832838951,2319408648128901387,12695712223700639776,8133501973772164867,14393845148266608,4661421533610160931,1962201917831643907,1090637534451912736,4620771459623625000,3102454243526396743,1955730822675966754,1006220468306461730,8794957064015004282,2604246265125227332,13903810753359670564,7057719000315113284,17433962245870719506,5472420968386130507,342026259395445490,7927656977314910864,10377014833471336523,27692712209584786,1004385200408424523,12745355378675282026,16173353361902646004,13020783953393437489,4107365535246950900,5405646527198965769,3462057552006296752,337852641637086027,14857620485318528843,5404583645332871425,8300137413577213104,3535971343263812403,217020712560504835,280105024744633091,1369141905885957680,16839231859798803,8507175677395171,30174004760735971,5130453200407715843,2318850657780695825,1089350014563520304,2454783619639677240,4251964168968749723,16123715837646031648,2748040412964006560,3896210366810694511,4258998335700021579,2463472733383703296,5048929822853655364,7416377882949479275,266613355417839132,6572737785174622256,3674995240306324379,217070231388012788,12899154816980169475,7943557201208619956,233817211922346790,4467887524600311566,122688042946323714,5766771537746808859,270872477287660348,17379110040928023054,1819699590643382022,17295235466591891218,13899500295359766322,167691276136023299,17736906092775101008,554276870746402979,1010792056240933166,11592122508870368769,4746917361981623819,2162865864022438067,288709626196659140,4614131350239293467,6058514968581627963,5731697047060300468,288706329195710287,1012360896357527579,13874187529330033967,3117664413109455936,810441824077611076,1004617197426893300,143564466749038826,71504806215093761,8282821223300395762,16168593562072824105,1031058237384077343,665975494553960958,6774736875004316638,8029360354829025099,6265034969853928948,7111792008021747168,12831338844627538621,2957778359171574818,3108155211129758316,13772221430261492514,2520342305789362723,17782796971642138476,7824662872491686165,17737097220432079250,7811201247429968472,2959450662442025919,2387518173994791602,13308853007984144929,3108129333035340306,12865427503659557554,10714664640126356264,10025207244887378722,10058984041443508044,14013215097572445067,10027460610379844388,13299001383150628383,3593930641665816760,85007646405550283,3459328096979848708,10031964995437343262,72440156184916192,40266559884166046,72987818247008304,1009933318111653894,232129115510410755,2314888008758854414,12835560354282999825,2328396389896234025,2499743147259630160,2453351466856076274,2276835868241178627,27410188985565214,2754292179660812294,12988982759148531855,13165254359686492438,7045429051690914886,12865418699793887758,6565696572468973064,4614414173184581787,3666120647249890111,12962317333571767817,13370958811618314488,2992671699602956344,1011778454070962111,10085723437591627698,18198797705225670523,1216002830672978136,1160523532324823054,1189093102870821632,2466580550063693840,3319680835658062592,8863741720887562363,17440191913618736416,12838146114094481384,14205412819595107107,4293887240084202067,8008702917807650290,3129757318230820138,5840696120545363698,3981333009408080,1950377153461993761,2466937038635214114,15491836390324643277,17452871267131244322,8007877197674205899,1022157832723362350,4332498391279734555,14781857422183216398,123606831209972284,1950641054993029890,1032083328575558111,12833888611966264636,5427466817903977761,17459141518059917439,6827216401561101576,18428556374920281170,12835506194765373408,16151406370363212380,12690618866559408160,577023853428650503,9572503035520818,14660061358511368114,10644445737842574259,3521821634309870451,16172621086091070855,49613126280163377,580410934573531906,3459664129092004616,4661421541613046578,554007817496953603,12868739632801185915,15586255588566416171,17992614676108910372,2616836583688806156,4471145115255328991,8863119367035007003,12689745206003112827,2643858319833166337,9358517074518978562,80511191483100338,6136251282341188016,17370892984870051330,9258001936379770397,9741849682475442053,14629191370993566336,611217423414177995,16081501381266634885,11493230264497546672,2428258695599635702,5573130192441528754,15428754435395954002,2159107544991003007,10084040457062707958,17459704606256500603,16428637947816961528,17843106102764326130,17361976781520446857,1955052891823614367,15396106591585119826,2681878714688830244,7714088172138115295,8087119342737799666,6004269806504642480,4067628428698868979,217050222643318967,12702130104592026376,360434733601195264,396402000993050504,4036640560041611013,3494934600016245573,8648943212977392455,8418767910961926008,8529758284246450005,17362888457897620766,8599621563848789837,8884853707472002831,17679740111748052341,4474835816521495941,17357529545502601253,14032371597889774313,3445731003632591129,13917476631454145630,2428021901475398169,17499899751598009551,15572868322774064154,9291651433284769712,13616666399294509650,8643536333762851954,1232750468106100215,2454815956231328738,4545292906783629633,4774414916933112242,1235380676515217682,5931246322771170460,2516650182353948709,16118134091878980881,17072244537536019189,17616387139835792628,6727705019758363273,18433228993213501932,18424112954720890759,1309081576976473914,72404257118109710,2158442842344930141,4631744107362976953,14254198346621077312,12442406461786473550,16231357103373332292,2157578242542345712,2274844675991887337,1461911831237836353,1448401036650680748,17369822884616274241,11095937967897768272,94013608605844193,166915773065920774,1157953067652866400,1950080493594611728,5620970836056978400,554752272567136283,12889320688335202318,13105504602917044481,18249164042266152449,3171011007384095515,4612165687820005808,1275741300389494811,2666220128684847611,16857689293912220245,122073347367305243,9154692215580307473,17294421672975073724,2965943744737680474,15543789145130139807,6880093384148548385,18226596647028520885,17370630475893019103,17438220090611986689,165276049009324469,8874485319653655136,17434544024101523936,72347899480371699,13023124853424656507,556118283405485812,4608304812570161275,7927396045406570495,8884195012296772735,21378855632587520,554078027122411528,17963615070378717409,36170118857785307,9259551016497994232,12671473455940368384,10511288409197192176,1013556328282195134,1290265625483540448,17870432857214595295,9259419654559568341,17359126829765357824,13917548919476195466,64618451945738769,12817817325555491330,16073678707812869083,2694595557969637265,5801295692108796434,5842888506469998374,6616105981122576421,8006087743138587234,2316356074504176936,2159426504412255173,3436491859234189910,171805436309296047,12833899002441579602,8906695530226260769,4350054465711121349,442421292479853949,17664565954914690562,2572162178880601514,3148622187665164208,12691988326030453682,3107523372736000523,2450556696766045986,9234545276203020805,6565670058495975432,5766052741376971349,10746094564924327938,12619784474392530722,17001692865732407852,1308400429490815458,2500062985619513851,1234641353973636594,2859544631305064674,17294421880538453490,17348111033341160221,15776358082907558422,2912457296718795164,159280230966698547,13164037258873352712,8872179299877874476,5931953203437373477,1153426254013194274]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w138,w16,w0,w3,w8,w17,w71,w164],[w16,w0,w3,w8,w194,w17,w71,w164],[w173,w16,w0,w3,w8,w17,w71,w164],[w16,w0,w3,w8,w17,w153,w71,w164],[w0,w8,w17,w65,w86,w71,w164],[w0,w8,w17,w65,w71,w111,w164],[w0,w3,w8,w17,w324,w71,w164],[w0,w3,w8,w17,w259,w71,w164],[w0,w3,w8,w17,w65,w153,w71,w164],[w0,w3,w8,w17,w130,w71,w164],[w0,w3,w8,w17,w260,w71,w164],[w36,w117,w0,w3,w8,w17,w71,w164],[w36,w178,w0,w3,w8,w17,w71,w164],[w36,w0,w8,w17,w86,w71,w164],[w36,w0,w8,w86,w71,w164],[w36,w0,w8,w17,w71,w111,w164],[w36,w0,w3,w35,w8,w71,w164],[w36,w0,w3,w78,w8,w17,w71,w164],[w36,w0,w3,w167,w8,w17,w71,w164],[w36,w0,w3,w8,w17,w153,w71,w164],[w0,w325,w3,w8,w17,w71,w164],[w0,w217,w3,w8,w17,w71,w164],[w149,w0,w8,w17,w86,w71,w164],[w149,w0,w8,w17,w71,w111,w164],[w149,w0,w3,w8,w72,w17,w71,w164],[w138,w149,w0,w3,w8,w17,w71,w164],[w149,w0,w3,w8,w194,w17,w71,w164],[w173,w149,w0,w3,w8,w17,w71,w164],[w149,w0,w3,w8,w17,w153,w71,w164],[w133,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w134,w71,w164],[w135,w0,w3,w8,w17,w71,w164],[w266,w0,w3,w8,w17,w71,w164],[w267,w0,w3,w8,w17,w71,w164],[w117,w178,w0,w3,w8,w17,w71,w164],[w117,w0,w3,w35,w8,w17,w71,w164],[w117,w0,w3,w78,w8,w17,w164],[w117,w0,w3,w167,w8,w17,w71,w164],[w117,w0,w3,w8,w194,w17,w71,w164],[w173,w117,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w326,w71,w164],[w0,w3,w8,w326,w71,w164],[w249,w0,w3,w8,w17,w71,w164],[w249,w0,w3,w8,w71,w164],[w0,w327,w3,w8,w17,w71,w164],[w138,w328,w0,w3,w8,w17,w164],[w328,w0,w3,w8,w194,w17,w71,w164],[w173,w328,w0,w3,w8,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 374) (nx := stop_x_7) (decHints stop_P 3293 [1227143010995671264,73712501006669080,11459418254199711254,1162492823759361846,16213241379426468219,1170407936445759782,1621087138390090016,3319168462984516142,1227250118706728464,1013962005407471279,2067679024185741314,79657509674753521,7934410161343516944,13167597454792877590,1612818205812324028,2406626565892992014,9267009126643387153,8295647827492730939,14959650821942194655,1943078728519661361,5747987971420792052,11266581416603816204,9824523080025225136,4327390446910896144,2158826389496615506,1188969045365732091,16145701536990540255,10583564806558572564,16145406794697414112,5755618878556216850,3315968868817559568,207585600627367433,2089108642963784174,1629750071018119371,1243521745162367025,2162538358795798531,1157495797214940679,72079447116790800,1153220632168632336,3319170587821153793,12543282800688816427,17369821989106475264,16147902823278844957,1432989312610076214,12817370987108622593,12754225059642345909,144963109129158921,12684122323217842945,2067170029102760972,8338053756733829323,3535889761363762697,1234830951481299827,16145460602506123315,73032525331787280,1013344906738803169,1072186693402800704,1233843454834966753,1697312311974569262,1165891076930539536,3580839854340056032,2657224995107877675,6980600176791565424,1160571911042893314,2427916150709813680,18249115635569004768,1950387671280914865,18090418743695294687,7066148782452109537,17294312741249671462,1153220640505875485,81376071317307871,17950811213209017840,1228935832424014132,2729686126798180832,80501976753704992,16240262835584699905,915885901707477346,72353019337367838,2261223736170447105,5014874967111184,16141446448111804875,6922133910950252784,1259914938157168128,17298343833663238150,1603160390086168592,16145701578448247838,433673641633322769,2022133918828978193,16158370111143657953,6934998072929878289,1424861585486184673,2405574853006877214,2315414129376092449,1232615971859669602,1590335156298055970,2738758283159804950,10096496493149431313,2391757749288618769,2466057414887218098,4854916008416887007,12745750033389980427,148884871168332294,13969922012955543068,3987661833446953,13969926217980207138,17442886732330704411,1589231981334421777,72358937820791298,2585454182653620705,13164550718381743872,1286936514748616214,13897846410635706392,1852582401671958012,1016037672168289054,17301424253196026335,16213241305785003037,10096491317309760960,1005395477345478177,207448162158370618,661474652863861006,4467867733085982215,10236049594207243783,3509220966863254315,2163702591454830704,12700233678862683076,266838346711302402,3117974469817895710,4746922360385183700,18166940424471252487,17297514664202866161,306546797030992909,17370388447253148736,3251022878120942877,21126056379760400,16147902805827419003,16146777275021139440,15055640285814067497,12745345480756433632,4403943056854777860,12817258961742860512,6774277280966462980,2167588078225658187,1010982114165649888,590499879911097096,217299811832434178,15056428561563693870,12759543269288837632,15055558707776654856,85007508862677297,9286545581285770766,75999403403444480,6634451031979724848,18235638944463127010,15122826062849487378,135424708568944161,1235605745602334977,1255692808690348307,1373879493395061996,4928651504224570898,14294954386079882950,16184580275788201502,699660894907412608,12754318254250423070,76001554357764105,16199715238776463182,1158011019383873008,2296856563655561695,16176118356973248624,17352334785979146264,3619154531962632717,3112614965532680235,4467881983621931488,16167955758750687355,1504219996876726354,12691108638037041182,15122821488606522887,14780234397380542475,2173234055937576928,14638708558974624224,8865058461446779360,17533449530148104960,17086084222683438365,121626889693300595,13883193620737754158,770239166386928306,16087702513145397259,12732854836849754065,508349318349128512,936194010405273870,16087106219243786463,2162865864022442448,1233431340347601076,289361481793979872,16144012686932577793,301187796604040002,4901042410450804231,5818963051901860608,7791262978621338169,16289847308544558485,121626937384833216,4263707845869661292,4398904164738597056,12732854826863151933,845463016156476224,216264698712490096,217024036092269392,217018011204191022,552658730928570882,12322446353681744642,806341296793714864,4903024864462516786,4643837199194867020,16079074787470636080,18239002556708760273,2158379825483460913,266191920819814430,795805061960384571,1005444216182820020,5129794260505346637,4781806915993318451,1297600823769375524,4908953298919493153,4665940888114168754,4827912336002204430,1154068367780023156,4251463035392570368,7729355650102936372,12759511824052655118,14647595768518610508,2315378023185310923,1225120935929981712,1153220640758567904,76567588318875919,1179962758572112656,2679103112850313232,16221410676896044544,338579283713843320,432630006490868486,1010443347897024774,6995780174990999823,8277898097177878535,8864124282478272528,5920871470683129776,9286563727707124306,1303561323301145759,2315378309559738847,8073896423417972768,15544086165052379168,15000654764797625042,165263960489243138,36170094113763968,2843427088326528504,17296083201216609463,13020671976223550800,9087690513141760692,337852564422909815,9286471921748159278,12878043684976906368,1202474037084179316,3315405974495605728,801081884070162436,16088840650563433531,16172627520096613089,770303598685876401,12323826662190852908,792645915535671472,12694522224635327156,507507127920669808,3490424334718957360,16157290908923654391,3965138478101962400,15050873856888606512,2319408648128866054,12587737087066783904,4225003868054487583,2172360239794233834,3323078319591727136,1315717523854909730,12691208899785785921,795784950633859107,12732426298914300067,4728249593668650016,2571559505028710465,16623387658301780531,4675086360355332416,7729321613491036107,12874140163664210924,2848]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w160,w178,w0,w3,w8,w17,w71,w164],[w157,w178,w0,w3,w8,w17,w71,w164],[w157,w0,w3,w8,w17,w71,w164],[w176,w178,w0,w3,w8,w17,w71,w164],[w178,w0,w3,w8,w17,w273,w71,w164],[w0,w3,w8,w17,w273,w71,w164],[w329,w178,w0,w3,w8,w17,w71,w164],[w221,w178,w0,w3,w8,w17,w71,w164],[w221,w0,w3,w8,w17,w71,w164],[w266,w178,w0,w3,w8,w17,w71,w164],[w254,w178,w0,w3,w8,w17,w71,w164],[w254,w0,w3,w8,w17,w71,w164],[w178,w0,w8,w17,w86,w71,w164],[w178,w0,w8,w17,w71,w111,w164],[w178,w0,w3,w35,w8,w17,w71,w164],[w178,w0,w3,w78,w8,w17,w71,w164],[w178,w0,w3,w167,w8,w17,w71],[w178,w0,w3,w8,w72,w17,w71,w164],[w138,w178,w0,w3,w8,w17,w71,w164],[w178,w0,w3,w8,w17,w153,w71],[w0,w3,w8,w17,w281,w71,w164],[w183,w0,w3,w8,w17,w71,w164],[w330,w0,w3,w8,w17,w71,w164],[w283,w0,w8,w17,w86,w71,w164],[w283,w0,w8,w17,w71,w111,w164],[w283,w0,w3,w8,w72,w17,w71,w164],[w138,w283,w0,w3,w8,w17,w71,w164],[w0,w35,w8,w17,w86,w71,w164],[w0,w167,w8,w17,w86,w71,w164],[w0,w8,w194,w17,w86,w71,w164],[w173,w0,w8,w17,w86,w71,w164],[w0,w35,w8,w17,w71,w111,w164],[w0,w167,w8,w17,w71,w111,w164],[w156,w0,w8,w17,w71,w164],[w0,w8,w194,w17,w71,w111,w164],[w173,w0,w8,w17,w71,w111,w164],[w0,w8,w17,w153,w111,w164],[w31,w0,w3,w35,w8,w17,w71,w164],[w23,w0,w3,w8,w17,w71,w164],[w0,w35,w8,w230,w17,w71,w164],[w0,w3,w80,w35,w8,w17,w71,w164],[w0,w3,w80,w8,w17,w71,w164],[w76,w0,w3,w8,w17,w71,w164],[w0,w3,w166,w35,w8,w17,w71,w164],[w0,w3,w166,w8,w17,w71,w164],[w242,w0,w3,w8,w17,w71,w164],[w0,w3,w35,w8,w72,w17,w71,w164],[w0,w3,w35,w8,w194,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 374) (nx := stop_x_7) (decHints stop_P 3604 [16436731558135285060,1964889830743654672,10444485438447894964,4911373452277072066,5944243935883458,19159587353528500,10036470023962296356,10025770216210974900,874897107610362916,4804810786864907291,304889841362014734,16275765756558554114,2325877081182904619,12833899121853081408,10026189396985950753,2158545990215840322,16114147918576819166,10055205896930311905,4774425894899015460,2605911976112873970,5629292890954154635,16482078698699506657,2242216745953937586,2612680494748577604,5729105547021639444,2469128234614186526,16074626251750629700,13166479950554731249,16213249692146383030,1228509699470399664,1778954906949783748,18099431240714729006,16252201789934330113,16242198391637991694,1144303031759375186,18249396059719663984,1237153857756840369,16073698917588143604,14921584527577846465,4675090323958623053,198174373770564628,64189783231699851,12865395847638093888,14921586108040224968,13984003091689760957,1781371848869064896,17428670742385401870,16080449624686557955,16079242510322707425,2849373425698332545,17573627783518297616,10027460881179152873,1581290195771269649,2001224351568409020,13912335171713045038,13060172928812917024,1011257398825786872,13554498061296318644,795745170590077668,10036469970334580907,49734073953823748,12682433432536750860,1361419812599497800,12732850507102830785,13009566935676881584,12721331952997659464,17589728180434829488,10312667226666470669,505444585592329027,6004269806493827195,2159215537792425459,2163710322710901679,8071789595850638083,12695835369002773504,13866706438235827210,16069037719091732338,17595567314879593457,8287397591481831197,13898513278436421812,16275741411243655920,6853898923423363277,3173960387462704140,5405639929611416032,10233798892072726720,12683461123165389025,2157751183743124164,1153145580588582129,11169209662181212206,10710109730101792812,12817565549347075220,3190591293297204728,17311919491160519136,17428649143493988567,16087984092070822174,13839843423570436081,13599747040634335490,198440970430247620,5842594795108876588,17477175231531978532,2157800749210451485,17428855494983881470,12803945671933669931,872339382905999649,15051011391567741116,1244138380817482011,12731878659119247908,13494116286174834691,3459649118743504692,49733708030870528,10804910370803860484,3311329078746021956,3180174674138050864,2428596128392000308,6076116897433752244,16087531185666661874,1955051460270903249,2450591713323581666,12835736409019720235,12880842818012193204,12983262957442899444,12848154968623881716,16087494498534174655,4768978712210318594,1243769693511035935,7730204611179118699,225481742762816715,4629719110966837296,2586205331894049580,1382886646768275458,206956544119403550,1730190995228393751,1154069513949424641,4836325260208918036,1157711574265446528,206905002916176910,17621178283665699097,10026407016197796800,16179230329735608500,16181184915914801201,3489196729460338737,219004291006044928,13848733755393182223,3310922809728170418,16082920376832802832,206940389904691312,3171442032336962362,2441000455539711792,76570058494578720,16073348173908738366,2162026892864068354,16240791012996351489,2162024697353470546,585486153929487841,8866464923248627998,3110082975722909440,3310271130617664082,17306768231339426000,11284927888299732471,882143677061800416,1359805682331688976,17429208794245705201,2310365287887679789,12759343158239367467,11284910270059765796,1010786734670864400,1010844815619198469,3138446956138921473,16154608958897664691,1011478159919090497,16077299826719580235,198175838908051730,17371050075691747070,16149366070905270513,1009103204817866799,5755648706552730335,16154715732365626128,436600682301173238,8295081527105225678,3665953050106798096,3463270187919212863,1359806772148044817,16168254646419197973,16213240344787283986,16172427365744594433,1166433408067371136,2316574406431740128,7088977384085332578,16222265761582858769,2765245790697023776,2369334746751111903,11031867630702629161,17501337135606534674,3310710887757320532,17470292137988981377,13984040952090530170,17374308878701992748,2441356915159994948,14757171186218111711,2371651855366864066,11180671136173269473,16222293038080071961,16248032512955519328,17374370303112432050,14258795478566109460,3321143999969008416,3318581047832239641,1860092066093163761,1359823274704785214,1157493368680943130,17374430935332687918,11393182053306851781,2067240058383414966,12703278374369303694,2197506023805754516,1492023791416816065,10439707951619765425,14902910395452169230,12767126352983229969,1806442758174596892,14488567753738000654,1590264468118212881,15053596339682090081,4747143355893362163,157062018543958559,6846584914141530884,12760021884037542173,1014542404804534084,16073960536936623604,107038832431940130,16437595247426173953,1807102454820259008,17372566161481569294,4677300547811881517,14158210304482611068,1523024890193607703,1765842157347152607,16088817655282015417,16972073912193061041,3311906241551270623,17764144598711472593,3319408135383364141,5489865410459394027,16213206053548008948,2022924846527912769,1159569228750002478,9380418448066100752,2512755502899806177,1016163007368052249,16244766447075331609,2166728682463363328,1471387668322891444,15202148345962372142,15122825362254310829,6989218417213152117,3311851485013279455,1291259556729262561,15424566224703852461,2512746818347577722,13380582556519554839,2022769488106000063,5413899538067002657,3313280292608654114,7072378550941192898,2512769152178283810,6134573123489244094,7084766268294935474,7066775775535674940,10525477833506432288,17444150437875155558,3108154866525467181,2428032980708369958,2046360352989782555,2748926567847437542,17839003328763536934,3324464828732373261,1253283974153774624,13982586962303364898,5704251063018791184,2166568829744848997,2965937982782116454,15447735473884696873,17371878196941827603,2026991339240088231,2581313917768833317,13484563581226064910,7076036974019154530,2531643162571977254,3665701635341695666,807321026330243123,10897492270012644147,2583576688803918339,12324957635230792371,825115563477093235,806758076382228785,807282375719544371,3761314036868067507,10643882800774032187,10813994085465129747,4230862551450531683,8304372791607963190,12350747470785088308,12734688167174255462,12917277240670251696,13201188550728377136,10543421600754502448,2392522326343098657,12857229319824564674,6981157860653850411,17357454769854485058,2886563344325501741,9083182243386679072,1450372669025107746,13149247770362884641,3310393395944961011,17780543318039720305,8257342438694576435,4765337435745026564,6995794541945098818,460572428895202804,6922054294089627140,10817106746544349499,1252914822014829668,17025314569215829094,1014460284833992927,16240791034925422102,1590159089753013825,7736656532285243745,2674048908420414240,8295936299133968921,6926786173859960498,7721821037126640416,14632513026084910539,13996644625207661153,2384126145749327381,4783405894729806833,1301000698697163489,496077126050081]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w3,w35,w8,w17,w153,w71,w164],[w142,w0,w3,w8,w17,w71,w164],[w82,w0,w3,w8,w17,w71,w164],[w0,w3,w277,w8,w17,w71,w164],[w255,w0,w3,w8,w17,w71,w164],[w138,w0,w3,w78,w8,w17,w164],[w0,w3,w78,w8,w194,w17,w71,w164],[w173,w0,w3,w78,w8,w17,w71,w164],[w160,w0,w3,w167,w8,w17,w71,w164],[w154,w0,w3,w167,w8,w17,w71,w164],[w154,w0,w3,w8,w17,w71,w164],[w0,w3,w166,w167,w8,w17,w71,w164],[w0,w3,w167,w8,w17,w298,w71,w164],[w168,w0,w3,w167,w8,w17,w71,w164],[w168,w0,w3,w8,w17,w71,w164],[w0,w3,w277,w167,w8,w17,w71,w164],[w256,w0,w3,w167,w8,w17,w71,w164],[w256,w0,w3,w8,w17,w71,w164],[w0,w3,w167,w8,w72,w17,w71,w164],[w138,w0,w3,w167,w8,w17,w71,w164],[w173,w0,w3,w167,w8,w17,w71],[w0,w3,w167,w8,w17,w153,w71],[w137,w0,w3,w8,w17,w71,w164],[w77,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w331,w17,w71,w164],[w238,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w72,w194,w17,w71,w164],[w147,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w239,w71,w164],[w138,w0,w3,w8,w17,w153,w164],[w176,w0,w3,w8,w194,w17,w71,w164],[w312,w0,w3,w8,w17,w71,w164],[w332,w0,w3,w8,w194,w17,w71,w164],[w0,w8,w194,w17,w234,w71,w164],[w0,w3,w166,w8,w194,w17,w71,w164],[w314,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w331,w194,w17,w71,w164],[w333,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w194,w17,w153,w71],[w229,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w303,w17,w71,w164],[w304,w0,w3,w8,w17,w71,w164],[w280,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w71,w206,w164],[w258,w0,w3,w8,w17,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 374) (nx := stop_x_7) (decHints stop_P 3695 [17757602072110237471,3310722011017371562,15256424563663712032,5892202640126046339,16230376219593480509,7617190494689502000,16101284494467724131,11175734264889034290,17377942721148424500,17357386633271256723,12758956890188137261,266589804160334651,17515083595410264862,4303393067820639021,13488809694003927217,3099044655584227376,146561102074743728,1012097948879618563,3616963003192946875,2932459097656799235,144883884951093983,8866386671870160370,12849352489119233538,13527408132227578667,4818775812758811289,17448547903695729250,2819467475881729053,7114396450903172706,3149911060777450427,2748926567789568699,16984805013859755707,4818623139956865713,3311322419148238899,8894797534811173680,14533717645193591723,12337518247684852412,3541863101696248587,13527418512343228193,806765296652005938,3750103377694706739,8120060547279401739,304849540308745131,4687045770970743051,10425845235028029617,5456880300593756939,13457282951450327220,12973475524175769784,13466008882970864458,13527330841264110522,13023086012672293552,795935645862509376,12732925951654016187,7137003690614524736,7688606307295555811,3834079742248195635,16385127933854060774,3761123744164344048,2536149648711299851,4229074366004639330,3510334611939025768,12732292642476599051,2743273685904450112,2452530743952519516,12835561377374609988,2531907071551607083,8295836131697668644,17294073398157173314,12988716929789944877,3508500042492417051,12988454854845408000,12990177259117876924,7729321613477365430,5917925671289627755,2454793983143060753,9363584723771991076,16304172099421123554,4747429680162947652,2708107044028764708,1536330839637438386,2499746840910691090,4624620820355256094,1022177336267944162,7130573415940821727,6855150374898291186,9363621304514584096,1313679016682265387,17508864245579776690,2817991324720042698,10525387477562294704,3108094120856498715,17416177196306657835,2611836180961041949,17632192538192638491,5411967622031573293,1966874629376058079,12833888615306828619,17479646572797106977,6891683856840389125,2403200790811313648,4909502031742969292,1301931873673290721,2604251782995644703,5630696773814206740,1233724688956465681,3251435563986653726,16243194489045377313,1015031828985405728,2071978114911841781,5484873838360402258,2405245200507347580,2512764560991511188,1304129501031143409,1324852077933289695,2171036427723267858,17497045590487608820,1419465310746051274,4294171255940076255,17508865018673901081,1526140655548470061,17813194419929547392,16127936591381546285,16000709904862648032,13982868435938807586,1806751652121813264,1837295074901629311,7930259369874027054,17370966920850989601,3314508553729958391,2531918134235828565,12365514114380993822,1340702706666365506,4819426696254079521,12732560300817195644,6220279373601301040,6436787654167219220,1375096581381094180,12354652801185563899,811911051053673371,4775841807186654219,8953791950829663100,3986494100226486451,4267251765473195828,1410673053422782379,1689971342584251587,51007940348213011,2158037427308530451,206957654031856555,11217265127486589749,4011434804929932236,16086542170265947051,4849387464830432624,4661423753060888755,13106040075105536883,1812078868552510214,12883508975111324706,1022320555991444662,1250402966077795154,1635388453238827883,12764357286622048763,1016778733913323190,2112996649240420812,1293115374942941726,16069993620120346849,1157444080082618690,1384859115347383342,16226717381905789454,2742162564393931072,5879840937765691233,13120781639289815394,2788034591147911958,13165183973178091070,16243095632681724710,2168038039009452385,13164704794736157026,1635966010125062726,16085748752101720427,17526550575996335938,2158136549323943816,14534292687078503421,11190490402538081348,14180931099927792844,5495005037577159479,11758323151296512892,6137841430343402207,290416433711122755,7425867147658997235,6024472376328483039,7177446649550294067,18103998670692664515,3725354318064808955,12817286518294139851,4374885512877671190,3472803310983124657,8133624944324037408,14629574161560285323,482108415496211307,3617006241092673643,3472335452632194563,4281593033910322123,1370984842123045635,13166045019183264107,14081443415255855420,12930752499634286129,7767420503755268918,7718161769914218163,8134472668594555684,12969819314799848946,3941611912825105254,3310993947313154923,1310851155165840230,10897492270002713363,12353709803607888129,6014044875500236311,1853708645467828498,1239581854633757454,13189643286866520843,13598253722111054774,7718624864998091600,13218266576633990680,1282271646127141142,7728480474823854987,8172657498735384241,13164219699320199019,1636056926810751158,1660446252804740785,6639116195157142385,16303278075850461201,16221983716649677074,5625013608674694837,12906757662813990418,1736991922449530163,9786094256086261249,3311023235228732237,16213434074372628614,16108125786816413696,1166544534725789698,72347899702810544,16084606430701891862,1167242772461198418,16081818481859698192,13310582968890169090,16238887410695466512,16216129698703413751,16245575675291427080,2179146265483157177,206909619735572961,17525536816474684953,11204426264223127085,85046954461070817,3311309684839104274,1013941111562900134,1235145319807410911,2292579896282652946,3310675232201641998,1174894205598883782,4472604798579775248,7932457630556074523,16586188850807891442,13920574969357609185,72652558428283945,4675019258567131617,16290731582783828242,6777932901534326545,3323483760712915748,5699725428384981323,17573499882924150806,13992140957821296996,16227578999451098645,4774651170047267137,1013892786476160530,8277352301540417046,10237595776294325776,2602537299679318032,2605580169703723532,1360683097709866516,1253392546531565873,2310963515969626525,10237295603732257201,2166920673091395092,1014732791814821808,1015348479671890655,3719185071520046608,15219693807260990999,9508718487425507641,16586178063617331012,11188861080255012340,1014459750233621659,1860379106820822607,18001191286835924756,11758322558630072877,4691680846270357265,1226254606384345454,1218699873923367188,72404377777410369,644495668895921078,12739400975637157915,1225538867981115137,12804268220858408092,2012013834422459921,16072808406509687196,2512751379112466962,16096170930307391338,1293991018744211010,12761445294162097820,273365216210785980,1375483622926258635,114625648339719091,8533038589480651537,4373931417266155743,8147120436952633701,104442680039053363,2067400078929652497,6591496851992031601,13058668377989570619,6562759898615903061,13092491975602659121,3472803652490173961,13380441449244066224,1946401360993520056,698304434944457136,3678368598373806235,11194641449578246912,412560632990335027,3310996405488037979,4277018526121417591,16082735884085721523,11194547553760032882,6610023874880188507,4853573298612790107,3869218482465407711,12746799773218353755,11183320932481086905,12924024277647448923,12868523508494981945,17374432031946786229,1852586630890781469,16239997715354812813,1598232617559765249,7012915378203768350,63333638717682401,6557974822614303969,12725786843286789920,5952452022534254615,2168372352220341595,1178812373232453040,13969952881012923166,2717282128304664848,17409524288039555483,16256688001565933325,2483469048746270498,1268653560533048155,6600885182358294875,23313]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 189 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w4,w0,w3,w8,w17,w71,w164],[w13,w0,w3,w8,w17,w71,w164],[w16,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w65,w71,w164],[w36,w0,w3,w8,w17,w71,w164],[w149,w0,w3,w8,w17,w71,w164],[w117,w0,w3,w8,w17,w71,w164],[w328,w0,w3,w8,w17,w71,w164],[w178,w0,w3,w8,w17,w71,w164],[w283,w0,w3,w8,w17,w71,w164],[w0,w8,w17,w86,w71,w164],[w0,w8,w17,w71,w111,w164],[w0,w3,w35,w8,w17,w71,w164],[w0,w3,w78,w8,w17,w71,w164],[w0,w3,w167,w8,w17,w71,w164],[w0,w3,w8,w72,w17,w71,w164],[w138,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w194,w17,w71,w164],[w173,w0,w3,w8,w17,w71,w164],[w0,w3,w8,w17,w153,w71,w164]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 189) (nx := stop_x_8) (decHints stop_P 2044 [13022606599950480105,5457565788396384482,13022159388965415723,5475018130297320114,5408421528280021291,1102022135671106347,5417430897029985456,2255059543285273103,13022522899581427604,13342916717575744402,3422999664032817042,69277629188926201,12716767909486067375,4551779138976135431,9259448160909732615,3169144022961779184,10572640115847202895,649274995796783147,1010760009511799049,3101019743836899599,3139011906911312159,1081041974429716527,15203079089773585660,13040095209387516400,17426973394938358651,10341383207945703192,9254757802259309234,15344449076310542571,5763372752630313775,2178664181643387902,17488243544632004139,9419774179058354402,17508657775918954619,13801051846333893624,4324565459602487424,2734749869871513021,17622337425369766972,9928298583400684755,2256069402120466912,194182734963453995,17356616292362487297,10304371226137628679,6995780175106465543,13114530038869983926,3319166887116497170,616732223252483056,10160408552943890939,1808108917672165261,4579431943872501437,1786676788629435383,2283882570067803320,15623750592379315903,14684967284536978200,17357261515368599339,17410650016279215888,3321951042466158096,7894646254570948854,12758447837667587787,12739295663152500988,554201668402086578,13022450015967238443,13765261068694450402,2157997938312948489,15056867326407336100,2161979674446705328,940976002362945579,15003162579018250607,3119634501971283713,5416505626157132619,4563267304417136527,612495317688895221,10529142910261914377,3421256914347808541,12876015568678534913,990527725910257522,558180473888582430,9255168756450099888,16937477583148187776,1005063987106680496,17864372987348069212,17829891043893147401,8875197422776027115,5416425009084608747,18428463778115139849,7052401656057619741,9201130508730968832,3099796280210186719,195953897195438768,16150463427063056391,13020663538646716080,8410273478451688626,5329852719349305008,14389785568944523015,3112538618201884594,17698994931572380345,2159708909113364401,9425593218959007686,13898870205299161132,3121823447836181195,18098608099151755919,13559419471697738539,13766936470729047084,13766936475024014380,17490185642354457644,14029489942173543437,14087026043961190904,10127746719865762498,18157109384175601103,10714820598053712016,10889126323325455248,578715508882453168,12817454606123710415,12876600759938992900,337853514199595778,1004547993775309119,89805845755625230,12186073315344703,17297375417510603595,1130558043620871269,18104331909058589199,16976032439366750194,11523439843726818171,3816096502637348087,8897964879290212575,17825024088700007247,8929246204797407028,9652427059093302139,8929366937518701435,17590914920859007979,8032441719082860387,16972074592592672247,17761994577518065823,4578167835863342947,1109004602394054326,10284229145947497462,14943214112094461931,13324885003241069963,14769867362088488638,17946328891197713167,7350984409571572080,11469328209404935311,1943222533209911993,16824148443124439531,17422578614281797474,2058647630791965031,3097774913723554774,656962053929975174,10511242892175697791,15668297551335127442,4422903824106590099,3403917534539686902,3151338285922227160,8010664772900933563,13516742804052177588,13517883548072668091,13524822189138504571,13365313676433370775,10067719424504995515,18139328817308807032,18122409826648648188,13550761117446430651,8753151568082862313,8904143382645566395,11298627372237409015,10511167519828316639,13362453933670866430,11469409252961878770,18157293208558094272,8920673718906727308,17975551431370460313,1007008579750526733,16073060976403512575,2266420715038699681,14447503609101155281,1051205543713602695,1121711944211863311,17983136855193713815,13317065786645052597,13815532788423981263,16091916152808655055,12767557746443550688,14652165307552805564,11490714510545620939,13742654795418205068,16968305241586006414,8687084052990861816,11664265433786054584,8917373328572086652,1049304488591357832,9203064185803207927,8428221233797527547,5732264806480051551,10451480308265718455,15646052091560443569,8683349059388751121,2283882563583784783,18162848526278682799,4176964102388650312,16937499534042405791,7125234946131698161,1634646927984260625,8205996919142807393,3412621708425763247,12656513398012251641,2158545693066768890,15023928028625316699,13933165354169465305,10514615531480387861,2134443968674464223,16095013983342363103,10482119001053729025,1292834632259062513,10123544379128517087,12817240120375697169,12816990129287208441,13914383240669544218,2139082399676047288,3103738529475844289,8869753230865592767,18092999748614869393,2160804337863160315,7651441041393578459,13744923326509204214,1591613525318040764,14922135314097528590,12637406416521518955,13153908153622383460,13313198027122527004,7059563508285905103,16786533635148721581,2159954007134535023,11195096309607610347,13382617308540472475,13742656994474598286,16971951101884627342,13302382849245073387,9185897110920045817,9834031663277644216,12505541358177351879,17992093677481762295,12644114920858131485,11208488172580960457,616915906964552699]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w3,w8,w17,w71,w164]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 64 [1112665150305594141,17662908771463199959,10127648853183949696,18352694812038256159,18352694821218360754,16046851812004666737,17816086155855462065,14343842728996760449,2234628460232274168,13316785999883847882,14]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11891180653401560525
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 20) (p3 := 52) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127374__k13

theorem PEqualNP.Outside.V_meta_127374__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11891180653401560525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11891180653401560525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127374__k13.upper, PEqualNP.Outside.V_meta_127374__k13.lower⟩
