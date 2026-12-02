import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127594__k13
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
def w0 : Nat := 17216961135462248174
def w1 : Nat := 18085043209519168250
def w2 : Nat := 4919131752989213764
def w3 : Nat := 5787213827046133840
def w4 : Nat := 12297829382473034410
def w5 : Nat := 14757395258967641292
def w6 : Nat := 17361641481138401520
def w7 : Nat := 9838263505978427528
def w8 : Nat := 17506321826814554866
def w9 : Nat := 12731870419501494448
def w10 : Nat := 17072280789786094828
def w11 : Nat := 3038287259199220266
def w12 : Nat := 12153149036796881064
def w13 : Nat := 3617008641903833650
def w14 : Nat := 723401728380766730
def w15 : Nat := 2459565876494606882
def w16 : Nat := 11574427654092267680
def w17 : Nat := 3472328296227680304
def w18 : Nat := 18229723555195321596
def w19 : Nat := 868082074056920076
def w20 : Nat := 11596945995831746800
def w21 : Nat := 18394107449893519172
def w22 : Nat := 13474975696904305408
def w23 : Nat := 18374966859414961920
def w24 : Nat := 12749885092893077744
def w25 : Nat := 6124988953138320640
def w26 : Nat := 17312101129311547456
def w27 : Nat := 19140590478557252
def w28 : Nat := 5764695485306654720
def w29 : Nat := 12610271374108307200
def w30 : Nat := 17294086455919964160
def w31 : Nat := 17721934948970067440
def w32 : Nat := 12320347724212513530
def w33 : Nat := 4629771061636907072
def w34 : Nat := 4899991162510656512
def w35 : Nat := 67555025218437360
def w36 : Nat := 17339123139398922400
def w37 : Nat := 18062524867779689130
def w38 : Nat := 18422818335611355050
def w39 : Nat := 18446462603027742720
def w40 : Nat := 1012762419733073422
def w41 : Nat := 5497853135693827148
def w42 : Nat := 13889313184910721216
def w43 : Nat := 5832250510525092080
def w44 : Nat := 14766965554206919918
def w45 : Nat := 12249977906276641280
def w46 : Nat := 47851476196393130
def w47 : Nat := 3674993371882992384
def w48 : Nat := 15914838024376868060
def w49 : Nat := 12250071364765024000
def w50 : Nat := 17361447211177623616
def w51 : Nat := 18446537661876225092
def w52 : Nat := 280375465148160
def w53 : Nat := 6148895926524396612
def w54 : Nat := 1085090450698601476
def w55 : Nat := 18446462895085518916
def w56 : Nat := 1085086035472220160
def w57 : Nat := 18446649520004508160
def w58 : Nat := 922126094231669964
def w59 : Nat := 17361464872083148880
def w60 : Nat := 11592457780776185582
def w61 : Nat := 12297642465496268970
def w62 : Nat := 12605204747216924398
def w63 : Nat := 5642463112625786446
def w64 : Nat := 17216890766718054126
def w65 : Nat := 4919337361663655748
def w66 : Nat := 205608674441984
def w67 : Nat := 18446650250148948650
def w68 : Nat := 18446742978492890880
def w69 : Nat := 18374873400926579200
def w70 : Nat := 12297716794200310852
def w71 : Nat := 6148820867675914240
def w72 : Nat := 18374686483949813760
def w73 : Nat := 18374761250740519936
def w74 : Nat := 186916976765440
def w75 : Nat := 12297922840961417130
def w76 : Nat := 93458488382720
def w77 : Nat := 12297641735351828480
def w78 : Nat := 17723336826295808240
def w79 : Nat := 18446556061516125440
def w80 : Nat := 18394095355265610820
def w81 : Nat := 4919318669965979204
def w82 : Nat := 17216774218485482734
def w83 : Nat := 18446546492328987724
def w84 : Nat := 18446538245991777484
def w85 : Nat := 6196671613727866880
def w86 : Nat := 1085090485058339852
def w87 : Nat := 4957412933946328268
def w88 : Nat := 17361652519204354810
def w89 : Nat := 225176545447116
def w90 : Nat := 75642964034764
def w91 : Nat := 18446726485818470400
def w92 : Nat := 18446476673340607692
def w93 : Nat := 12614488001201809920
def w94 : Nat := 17361464528485765120
def w95 : Nat := 1085091533030360320
def w96 : Nat := 4919281286570626116
def w97 : Nat := 6125175870115086080
def w98 : Nat := 6149008514797120170
def w99 : Nat := 11574339349564641360
def w100 : Nat := 14757245725386228940
def w101 : Nat := 187647121205930
def w102 : Nat := 18446687779573189836
def w103 : Nat := 922304361144299246
def w104 : Nat := 192337225494254
def w105 : Nat := 11574438692158220970
def w106 : Nat := 17361465559277916400
def w107 : Nat := 12297735923984651690
def w108 : Nat := 11574515615022510240
def w109 : Nat := 17216886368671541998
def w110 : Nat := 14757184152735059148
def w111 : Nat := 6149045460105808964
def w112 : Nat := 17216714844857569006
def w113 : Nat := 75058848482372
def w114 : Nat := 4900196771185098496
def w115 : Nat := 13527405908887011328
def w116 : Nat := 18014673391583296000
def w117 : Nat := 17654379923751630080
def w118 : Nat := 18374779942438196480
def w119 : Nat := 12297818344407081120
def w120 : Nat := 18374950366740541440
def w121 : Nat := 5714861512335508548
def w122 : Nat := 17294102948594384640
def w123 : Nat := 18393901841219077188
def w124 : Nat := 48038393173158570
def w125 : Nat := 18446639212082995360
def w126 : Nat := 6510615555426900570
def w127 : Nat := 6872299862518354000
def w128 : Nat := 11574532107696930720
def w129 : Nat := 345656545701004492
def w130 : Nat := 5787406241581039440
def w131 : Nat := 18082228416801733360
def w132 : Nat := 18446727516610621680
def w133 : Nat := 12250053549240676044
def w134 : Nat := 12297904441321516782
def w135 : Nat := 6849787018337015040
def w136 : Nat := 768438411859724970
def w137 : Nat := 1152651755159227050
def w138 : Nat := 14757245141270676548
def w139 : Nat := 14757253971723439180
def w140 : Nat := 723578337436019370
def w141 : Nat := 17294098181180684970
def w142 : Nat := 11725260720810
def w143 : Nat := 275608051448490
def w144 : Nat := 18446474328288463530
def w145 : Nat := 47862471312673450
def w146 : Nat := 5497844305241064516
def w147 : Nat := 768427416743444650
def w148 : Nat := 18062530365337829290
def w149 : Nat := 14718964544429114436
def w150 : Nat := 14757170958595522764
def w151 : Nat := 17361377598347673840
def w152 : Nat := 723407225938906890
def w153 : Nat := 224300372118528
def w154 : Nat := 263882790727680
def w155 : Nat := 17216923752066895086
def w156 : Nat := 12297917343403276970
def w157 : Nat := 12297653460612549290
def w158 : Nat := 18084955248588925690
def w159 : Nat := 723577650241251850
def w160 : Nat := 1080880403494997760
def w161 : Nat := 14178673876263027908
def w162 : Nat := 18446550907555369040
def w163 : Nat := 12321567108377804800
def w164 : Nat := 4919281870686178508
def w165 : Nat := 17361553176610775200
def w166 : Nat := 176609055252640
def w167 : Nat := 9838338564826909900
def w168 : Nat := 11574515958619894000
def w169 : Nat := 18084954904991541930
def w170 : Nat := 868294004923223244
def w171 : Nat := 1081144286285725440
def w172 : Nat := 6148909172203540560
def w173 : Nat := 12659524727630441130
def w174 : Nat := 13889326430589865164
def w175 : Nat := 18422724877122972330
def w176 : Nat := 57646071807790284
def w177 : Nat := 17361376567555522560
def w178 : Nat := 264913582878960
def w179 : Nat := 15914873346187918588
def w180 : Nat := 16126510436727971788
def w181 : Nat := 18229670572478745804
def w182 : Nat := 18445864245363793868
def w183 : Nat := 3688468986396152576
def w184 : Nat := 3689292520605548544
def w185 : Nat := 6872211557990727680
def w186 : Nat := 12943542831852598176
def w187 : Nat := 17577605424812667648
def w188 : Nat := 14973624116224786380
def w189 : Nat := 11790621326977315744
def w190 : Nat := 3399936244479623168
def w191 : Nat := 12943401407169442560
def w192 : Nat := 5787390436101386480
def w193 : Nat := 14757432788391882478
def w194 : Nat := 18229688233384271068
def w195 : Nat := 17072020291429597184
def w196 : Nat := 1369115177760330496
def w197 : Nat := 260498356497644
def w198 : Nat := 18442344931980762880
def w199 : Nat := 6845575888801652480
def w200 : Nat := 17072245467975044300
def w201 : Nat := 6872388167045980320
def w202 : Nat := 11574251045037015040
def w203 : Nat := 3689327842416599072
def w204 : Nat := 1085262644527472800
def w205 : Nat := 14757430580778691820
def w206 : Nat := 3674958187510895360
def w207 : Nat := 3675134796566148000
def w208 : Nat := 3472275313511104512
def w209 : Nat := 216228857257145088
def w210 : Nat := 16131612394020339712
def w211 : Nat := 15046755950319947984
def w212 : Nat := 18446500132451983906
def w213 : Nat := 15986934255957377024
def w214 : Nat := 1374442311598145536
def w215 : Nat := 16131837570565786828
def w216 : Nat := 17216923606038006988
def w217 : Nat := 6872295447291972684
def w218 : Nat := 18446723101384240364
def w219 : Nat := 18446497924838793248
def w220 : Nat := 2314885530818453536
def w221 : Nat := 17361588498421825728
def w222 : Nat := 12948869965690413216
def w223 : Nat := 2459528347070365696
def w224 : Nat := 12297652773417781770
def w225 : Nat := 14757448241684217084
def w226 : Nat := 37529424241186
def w227 : Nat := 52982716575792
def w228 : Nat := 12297791853048793224
def w229 : Nat := 9838301035402668714
def w230 : Nat := 13889366167627297008
def w231 : Nat := 18432388630850633676
def w232 : Nat := 17940362863843014904
def w233 : Nat := 18410996206198128512
def w234 : Nat := 8608349214746279936
def w235 : Nat := 9187061766998130688
def w236 : Nat := 9259542123273814144
def w237 : Nat := 17867750050775891968
def w238 : Nat := 8102099357864587376
def w239 : Nat := 18420003542893920160
def w240 : Nat := 3978648796731473920
def w241 : Nat := 578721382704613384
def w242 : Nat := 14468034567615334600
def w243 : Nat := 18084767257870336000
def w244 : Nat := 10127624197330734220
def w245 : Nat := 12659337080509235200
def w246 : Nat := 45036683478958240
def w247 : Nat := 4557361348983324672
def w248 : Nat := 11719107999768421026
def w249 : Nat := 12295014589755599520
def w250 : Nat := 18442521884633399280
def w251 : Nat := 17866052336102733808
def w252 : Nat := 8606510212828919664
def w253 : Nat := 10342674360942759816
def w254 : Nat := 18446612720724707464
def w255 : Nat := 1083132237668945672
def w256 : Nat := 8574984534393648896
def w257 : Nat := 18413248040372076424
def w258 : Nat := 18446473641093696010
def w259 : Nat := 4539697694678990592
def w260 : Nat := 18226345803934399728
def w261 : Nat := 18446479095702163200
def w262 : Nat := 11577242446809702570
def w263 : Nat := 17365598692207165440
def w264 : Nat := 18374702976624234240
def w265 : Nat := 14699973487531969536
def w266 : Nat := 8319119874441871360
def w267 : Nat := 12610359335038549760
def w268 : Nat := 14757395255531667456
def w269 : Nat := 17279467124888239872
def w270 : Nat := 18446744069414584320
def w271 : Nat := 12659530243715891200
def w272 : Nat := 8319119875789312080
def w273 : Nat := 10127624194972712960
def w274 : Nat := 12649766707951369984
def w275 : Nat := 13816973008855629824
def w276 : Nat := 15914838022018846800
def w277 : Nat := 18432388630837264128
def w278 : Nat := 3674993375305596672
def w279 : Nat := 5787406993200271440
def w280 : Nat := 3689348813882916864
def w281 : Nat := 5787125522518507520
def w282 : Nat := 14757395256609620032
def w283 : Nat := 8319147471543700620
def w284 : Nat := 8286749762477162240
def w285 : Nat := 8319119876799892620
def w286 : Nat := 17216961131453612032
def w287 : Nat := 1157442766487179344
def w288 : Nat := 14757395255545037004
def w289 : Nat := 12659530246663372800
def w290 : Nat := 8319119876378787840
def w291 : Nat := 8319049230819786752
def w292 : Nat := 18446518897164091392
def w293 : Nat := 12659618548243496960
def w294 : Nat := 15914820361113305088
def w295 : Nat := 8319049232167206912
def w296 : Nat := 8309197391875079936
def w297 : Nat := 193166154137600
def w298 : Nat := 18446655764886978560
def w299 : Nat := 14757412916437209168
def w300 : Nat := 14757324611909582848
def w301 : Nat := 12297917687000660730
def w302 : Nat := 17289262673991499776
def w303 : Nat := 18446687779573137408
def w304 : Nat := 13816818475932319744
def w305 : Nat := 5787406991852830720
def w306 : Nat := 13816818478879801344
def w307 : Nat := 4629925593482264576
def w308 : Nat := 5787368359969479900
def w309 : Nat := 12659375710792581120
def w310 : Nat := 12659337829181030400
def w311 : Nat := 17578520708315611136
def w312 : Nat := 10344486871501832192
def w313 : Nat := 281470681743360
def w314 : Nat := 4629925594560253132
def w315 : Nat := 18446617135951088780
def w316 : Nat := 18446744070762025040
def w317 : Nat := 10127469664407388160
def w318 : Nat := 154532923346060
def w319 : Nat := 8318992938620354560
def w320 : Nat := 18446744071772605580
def w321 : Nat := 18414373957449875200
def w322 : Nat := 5787213829404155100
def w323 : Nat := 2358021260
def w324 : Nat := 3435973836
def w325 : Nat := 18374966855136706560
def w326 : Nat := 4278255360
def w327 : Nat := 8319119875014533666
def w328 : Nat := 14757395257822316680
def w329 : Nat := 18446744073709486080
def w330 : Nat := 10127624197330698240
def w331 : Nat := 6148914691236495360
def w332 : Nat := 14757395258967588864
def w333 : Nat := 10127624199267650700
def w334 : Nat := 10127624194972748940
def w335 : Nat := 14757395255531719884
def w336 : Nat := 10127694838594797568
def w337 : Nat := 10127694840952835276
def w338 : Nat := 5787313169639713450
def w339 : Nat := 12649766707960545228
def w340 : Nat := 12649678472152395660
def w341 : Nat := 5826532895440502988
def w342 : Nat := 71777214277877760
def w343 : Nat := 14757240726044295232
def w344 : Nat := 3689292524041469952
def w345 : Nat := 14757240722608357376
def w346 : Nat := 3689310184947011664
def w347 : Nat := 14757324615345540236
def w348 : Nat := 88304527626320
def w349 : Nat := 18397485201154441040
def w350 : Nat := 10127624198408686796
def w351 : Nat := 5787213825698693120
def w352 : Nat := 4629771063994928332
def w353 : Nat := 5782903174528565196
def w354 : Nat := 12677352355196240076
def w355 : Nat := 4629771060558954496
def w356 : Nat := 4629771061906395216
def w357 : Nat := 14757320200119158920
def w358 : Nat := 15914683491453522000
def w359 : Nat := 17216886076613765802
def w360 : Nat := 5787368358622003200
def w361 : Nat := 18397292786619535440
def w362 : Nat := 4629924993264831552
def w363 : Nat := 10127470265702809740
def w364 : Nat := 5787406240233553920
def w365 : Nat := 4919281869540818944
def w366 : Nat := 6149102336926023680
def w367 : Nat := 18394108034004614912
def w368 : Nat := 13474826164463795968
def w369 : Nat := 868223361098973184
def w370 : Nat := 868223361301122188
def w371 : Nat := 18446744072277895850
def w372 : Nat := 6148914689804861440
def w373 : Nat := 18446462598732840960
def w374 : Nat := 4294901760
def w375 : Nat := 57421771435671756
def w376 : Nat := 18446550903260446720
def w377 : Nat := 12297679264776069666
def w378 : Nat := 1229820467385204736
def w379 : Nat := 1081056325355482880
def w380 : Nat := 15046614663075745872
def w381 : Nat := 5787355114290335952
def w382 : Nat := 17316428875798958160
def w383 : Nat := 5787389748906618960
def w384 : Nat := 4919056694140731392
def w385 : Nat := 14757170082422194176
def w386 : Nat := 2459715994191571626

def s0_T : Nat := 1446803456761533460
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16]
def s0_QM : List Nat := [1,8,32,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 2 4 16 17 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w5,w1],[w2,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12306]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1736164148113840152
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16]
def s1_QM : List Nat := [1,2,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s1_d_2 : List (List Nat) := [[w7,w0,w6],[w4,w5,w8],[w4,w9,w5],[w4,w10,w6],[w11,w5,w6],[w12,w5,w6],[w13,w4,w6],[w14,w3,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 8 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w7,w4,w5,w6],[w4,w5,w0,w6],[w15,w4,w5,w6],[w16,w4,w5,w6],[w4,w5,w6,w1],[w14,w4,w5,w6],[w17,w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 8) (nx := s1_x_2) (decHints s1_P 10 [581519483136]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 7 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 7) (nx := s1_x_3) (decHints s1_P 12 [451118976617130256]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 6365935209750747224
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64]
def s2_QM : List Nat := [1,2,4,32,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w4,w8],[w12,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w4,w6],[w15,w4,w6],[w4,w6,w18],[w19,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1963599399682579264
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,5,[0,3,2],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,3,[0,2,1],true) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(14757395258967641292,5,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[0,2,1],true)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,0,2)]),(1,[(3,0,1),(3,3,2)]),(2,[]),(2,[(2,1,2)]),(1,[(1,0,2)]),(2,[(0,0,1)]),(1,[]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(0,[]),(0,[(3,0,2)]),(1,[(0,1,2),(1,3,0)]),(1,[(3,0,2)]),(3,[]),(0,[(1,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[6,8,9,11,12],[0,1,2,3,4,7,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,256,512,2048,4096]
def s4_QM : List Nat := [1,2,4,8,16,128,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 18 18 1023 5 10 1024 1100586419201 1125899906842623 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,6,10,14,1,8,0,18,24,19,3,26,28,11,20,9],[22,23,25,27,30,31,16,7,21,29,13,17,4,5,12,15],[32,33,34,35,36,37,38]]
def s4_d_2 : List (List Nat) := [[w2,w20,w21],[w2,w20,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [6]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w3,w9,w23],[w2,w4,w24,w23],[w2,w25,w6,w21],[w2,w4,w26,w23],[w27,w4,w22,w6],[w2,w25,w22,w6],[w2,w28,w6,w23],[w2,w29,w6,w23],[w2,w3,w30,w23],[w2,w25,w31,w23],[w2,w25,w20,w23],[w2,w20,w6,w23],[w2,w20,w23],[w2,w32,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 12 [81816812013927]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 14 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w33,w2,w4,w6,w23],[w2,w4,w9,w6,w23],[w34,w2,w4,w6,w23],[w2,w4,w6,w23,w21],[w27,w2,w4,w6,w23],[w2,w4,w22,w6,w23],[w2,w3,w6,w23],[w2,w25,w6,w23],[w2,w4,w30,w6,w23],[w35,w2,w4,w6,w23],[w28,w4,w5,w6,w23],[w4,w29,w5,w6,w23],[w3,w25,w5,w6,w23],[w3,w4,w5,w30,w23],[w4,w5,w36,w6,w23],[w25,w4,w5,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 58 [12755242377502796828,8435641295038008157,13288780071041480704,12733934955940196792,12970560626223499786,8]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w25,w20,w4,w5,w23],[w20,w4,w5,w6,w23],[w20,w4,w5,w23],[w4,w5,w6,w37,w23],[w4,w32,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 14) (nx := s4_x_3) (decHints s4_P 15 [13016610372288446898,4895689]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w2,w4,w6,w23],[w3,w4,w5,w6,w23],[w4,w5,w6,w23,w38],[w25,w4,w5,w6,w23],[w4,w5,w30,w6,w23],[w35,w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 128 [483501114618376465,169084046942275630,66202810600591867,16152927179085221808,2721514602848006194,7789902518112419875,8884245309476553250,52832301171804592,13482565329051824300,13912467779903218226,153741037385425456]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 6 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 6) (nx := s4_x_5) (decHints s4_P 17 [16274605735300592353,40576437]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 18012249002803223816
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,7,[2,1,4,0],true) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,7,[2,1,4,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[3,10,12,20,23,24,30],[1,2,4,7,13,16,25,26])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,1024,4096,1048576,8388608,16777216,1073741824]
def s5_QM : List Nat := [2,4,16,128,8192,65536,33554432,67108864]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 255 7 8 256 282578800148737 72057594037927935 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_7 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [110560]) s5_cfg (LevelN_nil true s5_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 14033993530586874562
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,64,128]
def s6_QM : List Nat := [1,4,8,16,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,2,1]]
def s6_d_1 : List (List Nat) := [[w40,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w5,w0,w6],[w14,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12816]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 15866423589636987952
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,5,10,12,14,15],[0,1,2,6,8,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,1024,4096,16384,32768]
def s7_QM : List Nat := [1,2,4,64,256,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 6 6 64 1090785345 68719476735 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1504]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 13599952493558414524
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,128]
def s8_QM : List Nat := [1,2,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1]]
def s8_d_1 : List (List Nat) := [[w41,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w7,w5,w6],[w2,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 6944656592455360608
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [32,64]
def s9_QM : List Nat := [2,4,16,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 2 4 16 17 255 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,3,2]]
def s9_d_1 : List (List Nat) := [[w16,w42],[w17,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w16,w5,w6],[w17,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [4896]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 15897949268072258720
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,1,2],false) := mkSlice (w := 1) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(3689348814741910323,4,[0,3,2],false),(12297829382473034410,3,[3,1,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,7,10,11,12,14,15],[1,2,3,4,6,8,13])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,128,1024,2048,4096,16384,32768]
def s10_QM : List Nat := [2,4,8,16,64,256,8192]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 7 7 128 4432676798593 562949953421311 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,4,5,2,3,6]]
def s10_d_3 : List (List Nat) := [[w43,w4,w5,w23],[w4,w44,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w45,w4,w5,w6,w23],[w46,w4,w5,w6,w23],[w47,w4,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [1140851489]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 13 [16241915754624979424,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 10772774688166811008
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[7,10,12,15],[2,3,4,5,6,11,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,1024,4096,32768]
def s11_QM : List Nat := [4,8,16,32,64,2048,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 4 8 256 16843009 4294967295 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1248]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 14984267551992893426
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,5,[2,3,1],true) := mkSlice (w := 1) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,5,[2,3,1],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[1,4,7,8,11,14],[0,3,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,16,128,256,2048,16384]
def s12_QM : List Nat := [1,8,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 7 6 3 8 37449 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 15970007961638591904
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[5,7,8,11,12,15],[1,3,4,6,9,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,128,256,2048,4096,32768]
def s13_QM : List Nat := [2,8,16,64,512,8192]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 6 6 64 1090785345 68719476735 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 8536140394893047414
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,32,64]
def s14_QM : List Nat := [1,8,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3]]
def s14_d_1 : List (List Nat) := [[w4,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w4,w5,w1],[w17,w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 15947489619899112784
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [16,64,256,32768]
def s15_QM : List Nat := [1,4,32,128,512]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 4 5 32 33825 1048575 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 17723263519793983044
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (264913582878960,4,[1,0,3],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (225176545447116,4,[3,2,0],true) := mkSlice (w := 2) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,6,[1,2,0,4],false) := mkSlice (w := 8) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (9838263505978427528,3,[4,2,3],false) := mkSlice (w := 3) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (14699973487531969536,5,[0,4,2],true) := mkSlice (w := 10) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (14757395258967641292,7,[4,3,2,0],true) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (1080880403494997760,4,[0,4,1],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (2459565876494606882,3,[4,2,3],false) := mkSlice (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(264913582878960,4,[1,0,3],false),(217020518514230019,4,[0,3,4],false),(225176545447116,4,[3,2,0],true),(18374966859414961920,6,[1,2,0,4],false),(3674993371882992384,4,[2,0,4],false),(9838263505978427528,3,[4,2,3],false),(3689348814741910323,5,[0,2,3,4],false),(14699973487531969536,5,[0,4,2],true),(14757395258967641292,7,[4,3,2,0],true),(1080880403494997760,4,[0,4,1],false),(2459565876494606882,3,[4,2,3],false),(71777214294589695,4,[0,2,1,4],false),(16557098929935,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1)]),(1,[(2,1,2)]),(2,[]),(3,[(1,0,2),(1,4,3)]),(1,[]),(2,[(2,1,2)]),(4,[(3,0,2)]),(5,[]),(0,[]),(6,[]),(0,[(2,0,2)]),(7,[(1,0,1)]),(7,[(2,0,1)]),(4,[]),(0,[(1,0,1)]),(3,[(2,0,2),(2,4,3)]),(8,[(0,1,3)]),(8,[]),(8,[(3,0,3),(3,4,2)]),(8,[(3,0,1),(3,0,3)]),(7,[(1,0,2)]),(1,[(0,0,1)]),(7,[(0,0,1)]),(8,[(3,0,3),(1,4,2)]),(9,[(3,0,2)]),(10,[]),(3,[(0,1,2),(3,4,3)]),(11,[]),(12,[]),(3,[]),(3,[(2,2,3),(3,4,1)]),(3,[(2,2,3)]),(3,[(0,2,3),(1,2,3)]),(1,[(1,1,2)]),(3,[(2,2,3),(1,4,1)]),(7,[(2,0,1),(3,3,2)]),(3,[(2,0,3)]),(7,[(1,1,2)]),(3,[(3,2,3),(3,4,1)]),(8,[(3,0,3)]),(8,[(0,2,3)]),(8,[(3,0,1)]),(8,[(0,2,3),(1,4,0)]),(9,[]),(8,[(3,0,1),(0,2,3)]),(8,[(0,2,3),(1,0,2)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(8,[(1,2,3),(0,4,1)]),(8,[(3,2,3),(3,4,1)]),(8,[(3,2,3),(0,1,2)]),(8,[(2,2,3),(1,4,0)]),(8,[(3,0,1),(2,2,3)]),(3,[(0,2,3)]),(3,[(3,2,3)]),(8,[(0,1,3),(0,1,2)]),(8,[(3,0,1),(0,1,3)]),(8,[(3,0,1),(2,1,3)]),(8,[(1,0,3),(0,4,2)]),(8,[(3,0,2),(0,4,3)]),(3,[(3,2,3),(1,4,1)]),(3,[(2,0,3),(1,4,2)]),(8,[(0,1,2),(3,4,3)]),(8,[(2,0,2),(0,1,2)]),(8,[(3,0,1),(0,1,2)]),(8,[(1,0,2),(0,4,3)]),(3,[(0,1,3)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(8,[(2,2,3)]),(8,[(2,1,3)]),(8,[(1,0,3)]),(8,[(0,1,2)]),(8,[(2,1,2)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(8,[(1,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,6,9,10,11,13,15,16,18,20,21,23,24,26,28,29,30],[0,1,3,4,5,7,8,12,14,17,19,25,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,64,512,1024,2048,8192,32768,65536,262144,1048576,2097152,8388608,16777216,67108864,268435456,536870912,1073741824]
def s16_QM : List Nat := [1,2,8,16,32,128,256,4096,16384,131072,524288,33554432,134217728]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 77 77 8191 17 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,268468228]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,4,8,29,9,7,13,17,27,0,1,43,25,15,11,36],[31,28,16,39,21,23,18,14,53,10,12,41,5,79,84,19],[81,83,96,119,80,82,108,30,3,6,85,86,97,107,117,131],[148,149,37,54,77,87,88,89,91,92,93,100,105,106,22,110],[111,113,114,121,122,124,126,127,129,34,152,78,90,94,95,98],[99,101,102,103,109,112,115,120,123,125,128,132,136,137,139,147],[154,155,157,201,202,104,116,118,130,133,135,138,140,141,142,143],[144,145,146,150,153,156,46,50,173,174,176,71,24,134,151,158],[159,160,161,162,163,47,164,165,167,170,171,172,181,182,183,184],[185,191,192,195,200,203,204,280,20,32,40,44,166,168,175,177],[178,180,188,189,190,194,197,198,199,205,206,207,208,209,210,212],[213,214,215,216,217,234,240,62,261,270,272,66,33,38,48,169],[179,55,186,56,187,193,196,57,211,218,219,220,221,222,224,225],[226,227,229,230,231,232,233,237,241,242,243,244,245,246,61,247],[248,249,250,251,252,254,256,259,260,262,263,275,277,286,291,292],[68,69,70,72,76,26,35,42,45,49,51,52,58,223,59,228],[235,236,238,239,60,253,255,257,258,63,64]]
def s16_d_3 : List (List Nat) := [[w49,w4,w50,w51],[w52,w53,w4,w50],[w52,w54,w4,w55],[w56,w5,w37,w57],[w58,w56,w4,w57],[w52,w53,w4,w59],[w60,w4,w23,w39],[w61,w62,w6,w39],[w52,w63,w4,w39],[w61,w64,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 10 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w52,w54,w2,w4,w51],[w52,w65,w4,w6,w51],[w66,w52,w4,w6,w51],[w4,w6,w23,w51,w57],[w52,w45,w4,w6,w51],[w52,w25,w4,w6,w51],[w4,w6,w51,w67,w68],[w52,w4,w6,w51,w67],[w4,w50,w23,w51,w67],[w54,w4,w23,w51,w67],[w4,w6,w69,w23,w51],[w49,w4,w6,w23,w51],[w49,w4,w6,w51],[w70,w4,w6,w23,w51],[w71,w4,w50,w23,w51],[w4,w50,w72,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 10 [2987448688558249]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w4,w50,w39,w51,w68],[w52,w4,w50,w23,w51],[w52,w4,w50,w39,w51],[w52,w4,w50,w51],[w52,w54,w4,w23,w51],[w52,w54,w4,w51],[w52,w4,w6,w73,w51],[w74,w52,w4,w6,w51],[w52,w4,w75,w6,w51],[w76,w52,w4,w6,w51],[w52,w61,w4,w6,w51],[w52,w4,w6,w55,w51],[w2,w77,w6,w23,w57],[w52,w2,w4,w6,w57],[w2,w45,w78,w23,w39],[w52,w2,w4,w6,w79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 22 [14528262310850579114,991576616240583374]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w4,w6,w23,w80,w39],[w52,w81,w4,w6,w39],[w74,w2,w75,w6,w39],[w52,w4,w82,w6,w39],[w52,w4,w6,w83],[w4,w6,w23,w84,w57],[w85,w4,w6,w23,w84],[w86,w4,w23,w39,w84],[w52,w4,w6,w39,w84],[w87,w4,w88,w23,w39],[w4,w5,w6,w79,w57],[w4,w5,w88,w23,w57],[w89,w52,w4,w6,w57],[w90,w52,w4,w6,w57],[w5,w6,w37,w39,w57],[w58,w4,w6,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 5 [1553767132]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w4,w5,w6,w57,w91],[w56,w4,w5,w30,w57],[w56,w45,w5,w37,w39],[w45,w4,w6,w39,w92],[w58,w56,w45,w4,w39],[w4,w93,w5,w30,w39],[w89,w52,w4,w6,w79],[w52,w4,w5,w94,w79],[w74,w4,w5,w94,w39],[w52,w95,w4,w5,w79],[w96,w97,w4,w6,w39],[w98,w99,w4,w5,w23],[w52,w4,w5,w59,w67],[w4,w100,w88,w23,w39],[w98,w4,w5,w59,w23],[w101,w52,w4,w59,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 9 [728488188281904284]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w52,w4,w59,w102],[w103,w4,w6,w23,w39],[w101,w4,w6,w23,w92],[w101,w52,w75,w6,w102],[w101,w52,w61,w6,w102],[w104,w4,w6,w23,w39],[w56,w4,w62,w23,w39],[w52,w4,w62,w6,w39],[w58,w105,w4,w23,w39],[w58,w61,w4,w6,w39],[w52,w4,w0,w106,w39],[w107,w4,w5,w6,w39],[w74,w108,w4,w5,w39],[w74,w52,w53,w6,w39],[w108,w61,w4,w5,w39],[w52,w108,w4,w0,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 14 [14322268432797277218,264483779]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w76,w61,w0,w6,w39],[w76,w52,w53,w6,w39],[w61,w5,w109,w6,w39],[w61,w4,w110,w6,w39],[w52,w111,w4,w6,w39],[w52,w4,w64,w6,w39],[w52,w4,w112,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 10) (nx := s16_x_3) (decHints s16_P 4 [14028283]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4 : List (List Nat) := ((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ (s16_d_4_3 ++ (s16_d_4_4 ++ s16_d_4_5)))
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append s16_l_4_3 (LevelN_append s16_l_4_4 s16_l_4_5)))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 87 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w54,w2,w4,w23,w39,w51],[w54,w2,w4,w23,w39],[w52,w2,w4,w6,w39,w51],[w52,w2,w4,w6,w51],[w45,w4,w6,w23,w39,w51],[w25,w4,w6,w23,w39,w51],[w4,w6,w23,w39,w51,w67],[w4,w6,w23,w51,w67],[w71,w4,w6,w23,w51],[w4,w50,w23,w39,w51],[w54,w4,w23,w39,w51],[w4,w6,w72,w23,w51],[w4,w6,w39,w51,w68],[w52,w4,w6,w23,w39,w51],[w52,w4,w6,w23,w51],[w52,w4,w6,w39,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 188 [2219343405527964945,7115721949768096025,11285352207838348843,3031698706730432,1007680762726005868,4785096150592785,18163472293656583120,2305259791607118813,941561942311186930,17072092825653976249,14268747265350829329,434150951858077702,6648439024346596550,5904731619568823398,11033261375891071686,101265904]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w52,w4,w6,w51],[w4,w6,w73,w23,w39,w51],[w66,w4,w6,w23,w39,w51],[w113,w101,w4,w6,w23,w39],[w113,w52,w4,w6,w39],[w114,w2,w4,w6,w39],[w52,w2,w4,w115,w6],[w2,w45,w6,w1,w23,w39],[w2,w4,w6,w116,w23,w39],[w2,w4,w6,w116,w39],[w2,w4,w6,w117,w23,w39],[w14,w2,w45,w6,w23,w39],[w14,w2,w25,w6,w23,w39],[w2,w4,w6,w23,w39,w57],[w74,w2,w4,w6,w23,w39],[w2,w45,w77,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 81 [12221223437206679567,14177343282063813734,10745377888034978980,3119875239350578273,4878160084733027552,2203761694695840949,2374154632865368497,1164659208432]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w2,w71,w45,w6,w23,w39],[w52,w2,w45,w4,w6,w39],[w2,w4,w6,w23,w39,w79],[w2,w25,w77,w6,w23,w39],[w52,w2,w25,w4,w6,w39],[w2,w97,w4,w6,w23,w39],[w2,w97,w4,w6,w39],[w2,w4,w6,w39,w67,w68],[w52,w2,w4,w6,w39,w67],[w2,w4,w6,w69,w23,w39],[w101,w2,w4,w88,w23,w39],[w2,w4,w88,w23,w39],[w101,w2,w4,w59,w23,w39],[w2,w4,w6,w118,w23,w39],[w101,w2,w4,w6,w39,w68],[w101,w52,w2,w4,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 44 [5913046245578583419,14114488679144668305,2070201020091990022,94453072929606571,19625]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w2,w4,w78,w23,w39],[w2,w49,w4,w6,w23,w39],[w2,w49,w4,w6,w39],[w2,w119,w4,w6,w23,w39],[w2,w4,w6,w120,w23,w39],[w121,w4,w6,w23,w39],[w2,w105,w4,w6,w23,w39],[w2,w4,w122,w6,w23,w39],[w2,w4,w122,w6,w39],[w4,w6,w23,w123,w39],[w124,w2,w4,w6,w23,w39],[w2,w61,w4,w6,w23,w39],[w52,w2,w65,w4,w6,w39],[w66,w52,w2,w4,w6,w39],[w74,w52,w2,w4,w6,w39],[w52,w2,w4,w75,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 61 [15010510554065457632,4940861422151867916,8592315163539968281,12178489989816927232,1103648057783808710,41441775856]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w76,w52,w2,w4,w6,w39],[w52,w2,w61,w4,w6,w39],[w4,w6,w23,w39,w83],[w101,w41,w4,w6,w23,w39],[w52,w41,w4,w6,w39],[w101,w4,w5,w6,w23,w125],[w126,w4,w5,w23,w39],[w16,w4,w5,w116,w39],[w127,w4,w5,w23,w39],[w52,w128,w4,w5,w6,w39],[w129,w4,w6,w116,w39],[w14,w45,w4,w5,w30,w39],[w14,w58,w4,w23,w39],[w3,w105,w4,w5,w23,w39],[w52,w130,w4,w5,w6,w39],[w45,w4,w6,w23,w39,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 88 [7572653375703424956,28738211440294246,5900298345198784406,2385815032724529691,1016664656504943137,12805311715556957030,16263038206640591134,13238245304347717296,7]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w87,w4,w6,w131,w23,w39],[w87,w4,w6,w23,w39,w57],[w87,w85,w4,w6,w23,w39],[w4,w6,w23,w39,w84],[w87,w77,w4,w6,w23,w39],[w101,w87,w4,w6,w23,w39],[w52,w87,w4,w6,w39],[w45,w4,w5,w6,w39,w79],[w25,w4,w5,w6,w39,w57],[w77,w4,w5,w6,w23,w57],[w101,w4,w5,w6,w23,w57],[w89,w4,w6,w23,w39,w57],[w90,w4,w6,w23,w39,w57],[w4,w5,w30,w6,w39,w57],[w4,w5,w6,w23,w57,w132],[w56,w4,w5,w6,w23,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 61 [12823009465866850075,4888291194007132971,12876287162993823668,17886267693093605378,8579084676880932624,17501544572792256783,2969047728]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w52,w4,w5,w6,w39,w57],[w52,w4,w5,w6,w57],[w76,w4,w5,w6,w39,w57],[w74,w89,w4,w6,w23,w39],[w45,w4,w5,w88,w23,w39],[w45,w4,w5,w78,w23,w39],[w45,w133,w4,w6,w23,w39],[w45,w4,w134,w6,w23,w39],[w89,w52,w45,w4,w6,w39],[w45,w5,w6,w37,w39],[w58,w45,w4,w6,w39],[w45,w4,w5,w6,w39,w91],[w56,w45,w4,w5,w30,w39],[w4,w93,w5,w6,w23,w39],[w95,w25,w4,w5,w23,w39],[w89,w4,w6,w23,w39,w79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 77 [1097527595022480307,18064259659057918898,6929705920010919874,6149896143547760880,17434936485833561371,15058262205954848358,13905724961176563231,1356922694696207]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w4,w5,w94,w23,w39,w79],[w95,w4,w5,w23,w39,w79],[w52,w4,w5,w6,w39,w79],[w52,w4,w5,w6,w79],[w74,w4,w5,w6,w39,w79],[w25,w4,w5,w88,w23,w39],[w89,w52,w25,w4,w6,w39],[w135,w4,w5,w6,w23,w39],[w25,w61,w4,w5,w6,w39],[w97,w61,w4,w5,w6,w39],[w98,w4,w5,w6,w23],[w4,w5,w59,w23,w39,w67],[w101,w4,w5,w6,w67,w68],[w101,w52,w4,w5,w6,w67],[w101,w4,w5,w88,w23,w67],[w101,w4,w5,w59,w23,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 48 [12907966473066775282,214993775884412127,6571399529604104783,5769940270647804687,1297919545224393147]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w89,w4,w6,w69,w23,w39],[w113,w4,w6,w39,w67,w68],[w113,w52,w4,w6,w39,w67],[w113,w4,w6,w69,w23,w39],[w136,w5,w6,w23,w39,w67],[w4,w5,w6,w23,w67,w91],[w137,w4,w5,w6,w23,w39],[w61,w5,w6,w23,w39,w67],[w52,w75,w5,w6,w39,w67],[w52,w61,w5,w6,w39,w67],[w101,w4,w138,w88,w23,w39],[w4,w138,w88,w23,w39],[w101,w4,w138,w59,w23,w39],[w74,w4,w138,w6,w23,w39],[w4,w138,w6,w118,w23,w39],[w101,w4,w138,w6,w39,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 32 [3088836283377041472,14635782205132371057,112466953756194025]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w101,w52,w4,w138,w6,w39],[w52,w4,w138,w6,w39],[w101,w4,w139,w6,w23,w39],[w74,w4,w5,w88,w23,w39],[w4,w5,w88,w118,w23,w39],[w74,w4,w5,w59,w23,w39],[w4,w5,w59,w118,w23,w39],[w101,w140,w5,w59,w23,w39],[w101,w71,w4,w5,w59,w23],[w101,w89,w4,w59,w23,w39],[w101,w4,w5,w59,w39,w68],[w101,w52,w4,w5,w59,w39],[w52,w4,w5,w59,w39],[w101,w61,w5,w6,w23,w39],[w101,w4,w100,w6,w23,w39],[w101,w4,w5,w106,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 62 [8071787950710770320,1998507295746208148,2027107134777445903,1437263088991702812,4551487959251141324,1304846593555919394]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w89,w4,w6,w118,w23,w39],[w101,w98,w4,w5,w6,w23],[w4,w5,w141,w6,w23,w39],[w142,w4,w5,w6,w23,w39],[w101,w5,w6,w37,w23,w39],[w101,w136,w5,w6,w23,w39],[w101,w58,w4,w6,w23,w39],[w101,w75,w5,w6,w23,w39],[w101,w52,w75,w5,w6,w39],[w101,w52,w61,w5,w6,w39],[w89,w61,w4,w6,w23,w39],[w74,w89,w52,w4,w6,w39],[w89,w52,w4,w75,w6,w39],[w76,w89,w52,w4,w6,w39],[w89,w52,w61,w4,w6,w39],[w56,w4,w5,w37,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 45 [1379352886759072176,16952664460210945800,11700356256785317666,13906569514244548623,33]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w143,w4,w5,w6,w23,w39],[w52,w4,w5,w6,w37,w39],[w4,w5,w6,w23,w39,w144],[w52,w136,w4,w5,w6,w39],[w4,w62,w6,w23,w39],[w4,w6,w23,w39,w92],[w58,w56,w4,w23,w39],[w52,w58,w4,w6,w39],[w52,w4,w5,w6,w91],[w105,w4,w5,w30,w23,w39],[w61,w4,w5,w30,w6,w39],[w145,w4,w5,w6,w23,w39],[w146,w105,w4,w6,w23,w39],[w147,w4,w5,w6,w23,w39],[w4,w5,w122,w6,w148,w39],[w147,w4,w5,w122,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 101 [4927016289639408199,7219014287557219665,6144025582267969885,3393097585079817905,17372282373843020564,7397307490941856976,3720654640357226077,7871745874549975677,45082194979616831]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w124,w4,w149,w6,w23,w39],[w52,w4,w75,w5,w6,w39],[w96,w61,w4,w6,w23,w39],[w52,w61,w4,w5,w6,w39],[w52,w4,w100,w6,w39],[w52,w4,w5,w106,w39],[w74,w4,w75,w5,w6,w39],[w74,w4,w150,w5,w6,w39],[w74,w4,w5,w151,w6,w39],[w74,w52,w4,w0,w6,w39],[w74,w52,w4,w6,w39,w102],[w61,w4,w75,w5,w6,w39],[w52,w4,w75,w0,w6,w39],[w52,w108,w4,w75,w5,w39],[w52,w108,w4,w5,w39],[w52,w152,w4,w75,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 51 [7192255640321880743,5836400850858474696,2572487548172634431,4567480509710482283,2951598918261210298,187379394521707]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w52,w4,w75,w6,w39,w102],[w76,w61,w4,w5,w6,w39],[w76,w52,w4,w0,w6,w39],[w76,w52,w4,w6,w39,w102],[w153,w61,w4,w5,w6,w39],[w61,w4,w150,w5,w6,w39],[w154,w61,w4,w5,w6,w39],[w61,w4,w5,w151,w6,w39],[w52,w61,w4,w155,w6,w39],[w52,w96,w61,w4,w6,w39],[w52,w96,w4,w6,w39],[w52,w61,w4,w0,w6,w39],[w52,w61,w4,w6,w39,w102],[w52,w4,w156,w5,w6,w39],[w52,w157,w4,w5,w6,w39],[w52,w4,w110,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 56 [13200033962269259071,5716457728352416511,4268110652411676198,17820468865037170251,7675910052017875043,30300804953310454]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w154,w52,w4,w0,w6,w39],[w52,w4,w0,w151,w6,w39],[w52,w4,w5,w6,w158,w39],[w52,w159,w4,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 87) (nx := s16_x_4) (decHints s16_P 11 [721625289515177200]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ ((s16_d_5_3 ++ s16_d_5_4) ++ (s16_d_5_5 ++ s16_d_5_6))) ++ (((s16_d_5_7 ++ s16_d_5_8) ++ (s16_d_5_9 ++ s16_d_5_10)) ++ ((s16_d_5_11 ++ s16_d_5_12) ++ (s16_d_5_13 ++ s16_d_5_14))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append (LevelN_append s16_l_5_3 s16_l_5_4) (LevelN_append s16_l_5_5 s16_l_5_6))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_7 s16_l_5_8) (LevelN_append s16_l_5_9 s16_l_5_10)) (LevelN_append (LevelN_append s16_l_5_11 s16_l_5_12) (LevelN_append s16_l_5_13 s16_l_5_14))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 228 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w2,w4,w6,w23,w39,w51],[w4,w6,w23,w39,w51],[w113,w4,w6,w23,w39],[w2,w4,w115,w6,w23,w39],[w2,w4,w6,w1,w23,w39],[w14,w2,w4,w6,w23,w39],[w2,w45,w4,w6,w23,w39],[w2,w25,w4,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 285 [289044445932033028,6926427779366613077,10467539136886352998,627063303963040793,1193842547352862972,7768900197925585177,7070387389873594317,2168685410507842335,1225507997107956566,5237757010747206400,4521215313511488,6917815193248466475,1267560165107913200,6419064696765223249,671131088595318303,3110739745234164121,5843721555344427039,11032008848821595921,12877581706724619190,1081657822477916434,13339587684666286832,6539760422248052329,17655606907594182997,436679435114337552]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w2,w77,w4,w6,w23,w39],[w2,w4,w6,w23,w39,w67],[w101,w2,w4,w6,w23,w39],[w2,w71,w4,w6,w23,w39],[w160,w2,w4,w6,w23,w39],[w2,w4,w6,w23,w39,w132],[w56,w2,w4,w6,w23,w39],[w2,w4,w6,w72,w23,w39],[w2,w4,w6,w39,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 296 [4662527074545803,18140511528715028011,523917044837385633,1517713419520132423,6391370228726346489,1261282507174449888,14461064283551378221,525249700896770455,360305288840429639,27778066328461200,360385959881145103,1237105566640313344,12795035580548290817,4702198984014893330,10376311226357643537,3391282068081856761,3098494466613592077,4818120871178246,2661737528524050713,1094181198575830020,7196799483745665424,17738319250370420766,6976633477077637396,12877586394865906358,101475938]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w52,w2,w4,w6,w23,w39],[w52,w2,w4,w6,w39],[w41,w4,w6,w23,w39],[w4,w5,w6,w23,w39,w125],[w16,w4,w5,w1,w23,w39],[w16,w4,w5,w6,w23,w39,w67],[w101,w16,w4,w5,w6,w23,w39],[w16,w4,w5,w23,w39,w132],[w52,w16,w4,w5,w6,w39],[w45,w4,w5,w6,w1,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 245 [115142160464823908,7913140304306418352,3101122681830260982,3672126884879018854,7379879865818018111,18297452574043365376,1098045539164815830,4579676242492100618,6048819314677597252,1282389428037639705,8554377623447748385,2355957654008984596,4823936920160797570,5631136372324439329,7998957065260179888,1301667789471355408,1235430901405585409,3073851855733174817,7203120578673388351,3072055968272621610,990664176112942]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w4,w5,w6,w116,w23,w39],[w4,w5,w6,w116,w39],[w4,w161,w6,w23,w39],[w4,w5,w6,w117,w23,w39],[w14,w3,w4,w5,w23,w39],[w14,w45,w4,w5,w6,w23,w39],[w14,w25,w4,w5,w6,w23,w39],[w14,w4,w5,w30,w23,w39],[w4,w5,w6,w23,w39,w162],[w101,w3,w4,w5,w6,w23,w39],[w56,w3,w4,w5,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 254 [13078788883869728095,5887642275109434448,5900280800118776610,9359145398240098549,17416421765078470837,16245688113299334452,16232172066988760673,13272444011232050725,2450769852460648256,2387490617806627360,2459284398011363601,3391804528476533043,1221063030141415610,2035383155578507793,2972127342295453461,5845973565100335633,1301847362089648642,5913569599456022545,2388367021153853729,2385801741339857170,545]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w52,w3,w4,w5,w6,w39],[w87,w45,w4,w6,w23,w39],[w87,w4,w6,w23,w39],[w45,w4,w5,w6,w131,w23,w39],[w25,w45,w4,w5,w6,w39],[w45,w4,w5,w6,w23,w39,w57],[w4,w5,w6,w23,w39,w57],[w74,w4,w5,w6,w23,w39],[w85,w45,w4,w5,w6,w23,w39],[w45,w77,w4,w5,w6,w23,w39],[w45,w4,w5,w6,w23,w39,w67],[w101,w45,w4,w5,w6,w23,w39],[w71,w45,w4,w5,w6,w23,w39],[w89,w45,w4,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 287 [441962234955457274,5632491094934563424,12877660463189161910,17889696718296395538,4937750253386511956,7052993560212031303,1276857473704536875,18257359333172098654,6148318609421707378,6396503131325943707,12720633701088303957,18180815233431713895,2805992913714892566,4315846216761424756,4576704098766028623,9814310416236995581,2461239497832549816,9825497569097711896,12950201177307347803,253055351336764263,12735198327656085327,17760793095918041297,4255144655324384070,10516380681764271739,13143314627176009476,5411939311422241636,11176542615791150832,23022411]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w45,w4,w5,w30,w6,w39],[w45,w4,w5,w6,w23,w39,w132],[w56,w45,w4,w5,w6,w23,w39],[w52,w45,w4,w5,w6,w39],[w25,w4,w5,w6,w31,w23,w39],[w25,w4,w5,w6,w23,w39,w79],[w4,w5,w6,w23,w39,w79],[w76,w4,w5,w6,w23,w39],[w25,w4,w163,w5,w6,w23,w39],[w25,w77,w4,w5,w6,w23,w39],[w101,w25,w4,w5,w6,w23,w39],[w89,w25,w4,w6,w23,w39],[w25,w4,w5,w6,w23,w39,w132],[w56,w25,w4,w5,w6,w23,w39],[w52,w25,w4,w5,w6,w39],[w164,w4,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 281 [17992487794530433075,11179616208408869092,17536906352347118005,6195186946767297384,10305228472088219408,26759984920901639,7387407544425153887,5721823362576259995,616500378628399785,17376318894578399375,18426540104910656948,18425073821950889808,8007718475901727862,6573133357172242473,2455718821726162819,6594309661310802001,11671138176126379344,5782696141706454491,17314962957037947678,1334738829121166198,1744675413785227813,16408575555512860802,6874173128665596001,9654749347892365447,7052996864094193476,8659158556702]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w97,w4,w5,w6,w23,w39],[w97,w4,w5,w6,w39],[w77,w4,w5,w6,w23,w67],[w101,w4,w5,w6,w23,w39,w67],[w101,w4,w5,w6,w23,w67],[w89,w4,w6,w23,w39,w67],[w113,w4,w6,w23,w39,w67],[w4,w5,w30,w6,w23,w39,w67],[w4,w5,w165,w6,w23,w39,w67],[w4,w5,w6,w39,w67,w68],[w52,w4,w5,w6,w23,w39,w67],[w52,w4,w5,w6,w39,w67],[w4,w5,w6,w69,w23,w39,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 262 [318946272981816,4470064366075445299,2165228175328412130,16335105467656176098,5825112746051632641,10804728144171427317,661891670838300672,2690620083966778192,8103101651021549570,1301540408276448340,121679770548629506,361859653405426944,5872421232784265472,4259000243252085429,252797029457082353,12893825666590552098,266750319188246562,160755335033745230,5185115637210089519,17689919675500082488,9637234508577639,3323658520003217711,383676728682255088]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w4,w5,w6,w69,w23,w39],[w101,w4,w138,w6,w23,w39],[w4,w138,w6,w23,w39],[w166,w101,w4,w5,w6,w23,w39],[w101,w4,w5,w88,w23,w39],[w4,w5,w88,w23,w39],[w101,w4,w5,w59,w6,w23,w39],[w101,w4,w5,w59,w23,w39],[w4,w5,w59,w23,w39],[w74,w101,w4,w5,w6,w23,w39],[w101,w4,w5,w6,w118,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 225 [5154164509257772859,2387443211815728968,2164044733649081272,17373057330510790423,11063938772500440808,1869169202615660976,12803767146357475140,1225508257015522312,12884519396096501248,3362819007799325691,17554770469163022207,10136241975079079904,13975490660596576802,3057910053790478818,1304830374196456286,1837220961798193698,6875304262576841249,6855832303734330875,12247996076592888315,2358985432909331217,14019173166621636959,14918876571462840508,4178935816018906917,11477986119195669919,374838]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w4,w5,w6,w118,w23,w39],[w101,w71,w4,w5,w6,w23],[w101,w89,w4,w6,w23,w39],[w101,w4,w5,w30,w6,w23,w39],[w101,w4,w5,w6,w39,w68],[w101,w52,w4,w5,w6,w23,w39],[w101,w52,w4,w5,w6,w39],[w167,w4,w6,w23,w39],[w4,w5,w78,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 201 [8391432623947845627,3844728838191620091,2427441122310420571,8968760625895638943,17577857892288102468,34935889920478027,10155920289387184672,209977717931776895,11470147085073780639,17319493258055715625,25714280635572945,9273580493253313115,3712572249644660787,11470143367281593864,12875539480235974442,13970327604174057477,2167485391832367108,16284136772418426454,215616003849515490,8258018]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w168,w4,w5,w23,w39],[w49,w4,w5,w6,w23,w39],[w49,w4,w5,w6,w39],[w4,w134,w6,w23,w39],[w89,w4,w6,w39,w68],[w89,w52,w4,w6,w23,w39],[w89,w52,w4,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 154 [5814549548262883809,8593806179403059855,10020227914966049300,6161452185275095253,4468418554322083981,12773404880058330127,16164456155340283068,13694516052639117359,16149427906049908230,524463404348492577,2398995497248308742,6866664614454296594,132821326836538920,16324132132143607646,6460136246017]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w4,w5,w6,w37,w23,w39],[w136,w4,w5,w6,w23,w39],[w58,w4,w6,w23,w39],[w4,w5,w6,w23,w39,w91],[w56,w4,w5,w30,w23,w39],[w52,w4,w5,w30,w6,w39],[w4,w5,w6,w169,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 261 [6148081466436030741,3544710319598685599,159088498936205617,14408160533745282293,17303729379645593463,9189613853737713596,17603356030765361650,4548094959688541388,18010377260019086873,15481952642589450523,6247117170675753239,1675699063192968063,9162610963528102446,1363167992902525741,11164965471364788754,2383190293043959281,2315415370245612050,13473274384155359778,3612127670048940714,1360124480214477315,4746882745752366608,5996575958033843975,992]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w5,w6,w169,w23,w39],[w140,w4,w5,w6,w23,w39],[w140,w5,w6,w23,w39],[w170,w4,w6,w23,w39],[w171,w4,w5,w6,w39],[w119,w4,w5,w6,w23,w39],[w172,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 154 [5814675288660907488,2397066701613958411,1301823339382407905,7926922346446396946,215611896715354385,8393271562628768481,9079785842752757268,216205844235911352,12979938167005199875,9455325015293261686,5179968539907260688,1189853090866664567,2384811265]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w4,w5,w6,w120,w23,w39],[w4,w173,w5,w6,w23,w39],[w105,w4,w5,w6,w23,w39],[w4,w174,w6,w23,w39],[w4,w5,w122,w6,w23,w39],[w4,w5,w122,w6,w39],[w4,w5,w6,w23,w175,w39],[w124,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 218 [6341595320014409597,3472881454047250392,2472476342278635040,4040328393113666560,5260731543823310931,3316957756093751828,210248477415973453,16149452933937775646,3426678433550663233,5191255664019502464,229683796335527751,18086983380270711266,2170752475645657117,2163278292487176960,4044550226190823540,17831725648448782389,253107654581604381,1091300236652592]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w176,w4,w6,w23,w39],[w52,w4,w75,w5,w6,w23,w39],[w4,w75,w5,w6,w23,w39],[w52,w61,w4,w5,w6,w23,w39],[w61,w4,w5,w6,w23,w39],[w74,w52,w4,w5,w6,w39],[w52,w4,w75,w5,w6,w39],[w76,w52,w4,w5,w6,w39],[w52,w61,w4,w5,w6,w39],[w154,w52,w4,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 280 [16479200207786885188,9861573107278487041,6149716250159415819,5846325500665348271,17929310616833708800,10212053111695508967,1463390463212064584,3674950967685218594,9190562453135503600,17631364932367788020,8034290410159070202,2461394294492626952,17934456590326423464,13266470085909317643,12641918559314845173,15879683474437750661,6336916043192633560,2160216121330917807,17308188937300079281,31102471790121245,17908693619264070310,2157857476286068779,10114957631638974210,4319552234567103167,369822284568704191,2497001761775148800,7490400433327846154,16114487151220880047,7638116423266445857,4321441279573238239,3326661635756040738]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w52,w4,w5,w151,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 228) (nx := s16_x_5) (decHints s16_P 34 [2346131495242691007,3593857238238634463,3470624026727457440,8707]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := (((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6))) ++ (((s16_d_6_7 ++ s16_d_6_8) ++ (s16_d_6_9 ++ s16_d_6_10)) ++ ((s16_d_6_11 ++ s16_d_6_12) ++ (s16_d_6_13 ++ s16_d_6_14))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append (LevelN_append s16_l_6_3 s16_l_6_4) (LevelN_append s16_l_6_5 s16_l_6_6))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_7 s16_l_6_8) (LevelN_append s16_l_6_9 s16_l_6_10)) (LevelN_append (LevelN_append s16_l_6_11 s16_l_6_12) (LevelN_append s16_l_6_13 s16_l_6_14))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 141 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w2,w4,w6,w23,w39],[w16,w4,w5,w6,w23,w39],[w4,w5,w6,w1,w23,w39],[w14,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 244 [2278054254075791223,7380303326012517440,2076548370474597436,2243355387985989919,4690243311365132643,2094192179948020092,1449910725124358417,5904794929078405934,1204116921966993423,17343568044815901169,17391799174314660465,2669324095087321409,5859590215601152318,2387490621295301153,2464351019530333982,8224731890230419970,2531935731518150439,17708087699746980397,10516393390937653699,1250858570720676619,1306362871626641682,26495078027568399]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w3,w4,w5,w6,w23,w39],[w45,w4,w5,w6,w23,w39],[w25,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 197 [1386567824680686097,1225279960852269843,6507508710873372351,18005791497582415698,3687074852233343600,12895626212893242467,14055930711709418452,2274591044691494968,17879021605794330125,18311531600210496401,16391756525639307184,15056514258382322529,17429859696032920035,17389620093772751618,5694019714329760482,13786928235469468402,4090205311337743703,16381375609882820398,801136143574496609,235297563684680255]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w77,w4,w5,w6,w23,w39],[w4,w5,w6,w23,w39,w67],[w101,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 217 [17582176601662065408,230211415298801747,16356051331924094979,301459974328656113,22242561915748862,4277891132598382805,122406900209037061,4539715285836372738,14073543709227500808,4540226712040961794,3410055805684490777,3410162043057120246,5237686837121463217,7274532725309536432,5702283847537923919,6598051970226963707,5723333269344171443,16285292061153495216,14343909711765745,10016578077073632605,428111278561560752,4599289780774118834,14078]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w71,w4,w5,w6,w23,w39],[w89,w4,w6,w23,w39],[w4,w5,w30,w6,w23,w39],[w160,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 222 [4613664520949223168,8003424608128470847,7418993192134188549,400077161906296288,323698296848535342,8088535575456137567,1437972913991065975,81101219167175664,17370460674343695536,17573460198900883851,6913291639701057872,8185557586124292384,16361886130118734305,4481100421578887953,2459975787122979809,3753511850289013259,1005341767773597982,16362177827313892244,2455061160439914017,3611379069084689171]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w4,w5,w177,w6,w23,w39],[w4,w5,w6,w23,w39,w132],[w178,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 200 [17327019461986751200,797438473255973032,8102049259664765071,16145422120758145088,1153124848491496241,738835536659153454,15937977545168851441,16336510789276137431,144116291899344626,1162246944856228098,3663381436817080592,8088782763234243106,1302405681244029296,12764293207347364129,4521260803555808,4522291829411872,482]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w56,w4,w5,w6,w23,w39],[w4,w5,w6,w72,w23,w39],[w4,w5,w6,w39,w68],[w52,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 216 [18158365823070208,2162291402250154103,15411518011802136627,17343561000767595037,153448319785361459,7998395012370792750,8090400200877633294,7926866889457811568,878256765986144514,13823246822307726563,2175471670028972576,16357741292026855942,17946707128969339393,7894590180827496215,3533951461906384644,2355980052447239728,3387902287298900146,208023408630359030,3330815652271229952,335815909890]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w52,w4,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 141) (nx := s16_x_6) (decHints s16_P 43 [3509600302658687,54944348154396428,12822354104012554252,13835093291251508208,9127091968]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2)) ++ ((s16_d_7_3 ++ s16_d_7_4) ++ (s16_d_7_5 ++ s16_d_7_6)))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2)) (LevelN_append (LevelN_append s16_l_7_3 s16_l_7_4) (LevelN_append s16_l_7_5 s16_l_7_6)))
def s16_x_7 := toC16 s16_d_7
theorem s16_n_7 : 22 = s16_d_7.length := rfl
def s16_d_8 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 22) (nx := s16_x_7) (decHints s16_P 33 [12419973585206629095,15701708901428522035,18437417814742781307,14670910287191841]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 17702794358491510188
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (14757395258967641292,5,[0,3,2],true) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(14757395258967641292,5,[0,3,2],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[2,3,7,8,13,14],[0,1,6,9,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,128,256,8192,16384]
def s17_QM : List Nat := [1,2,64,512,2048]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 31 6 5 32 34636833 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [45024]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 1549261911676163456
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s18_B s1_B s1_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[7,8,10,12],[0,3,5,6,9,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,256,1024,4096]
def s18_QM : List Nat := [1,8,32,64,512,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 4 7 128 2113665 268435455 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [49120]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 18325426507588107856
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,6,9,10,13],[0,2,5,7,8])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [16,64,512,1024,8192]
def s19_QM : List Nat := [1,4,32,128,256]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 31 5 5 32 1082401 33554431 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [4,16,32,64]
def s20_QM : List Nat := [1,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 3 4 2 4 85 255 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 9178476093011689312
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,6,9,10,11,12,13,14],[1,2,3,4,7,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,64,512,1024,2048,4096,8192,16384]
def s21_QM : List Nat := [2,4,8,16,128,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 63 8 6 64 4467856773185 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[2,0,1,3,4]]
def s21_d_4 : List (List Nat) := [[w7,w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [1]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 1) (nx := s21_x_4) (decHints s21_P 26 [5368919590179348,2062173798914]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 16130965468866196384
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s22_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (17294086455919964160,5,[0,4,1],true) := mkSlice (w := 12) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (17361641481138401520,6,[3,1,0,4],false) := mkSlice (w := 4) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (12297829382473034410,6,[4,3,1,2],false) := mkSlice (w := 1) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (12249977906276641280,5,[2,4,1],true) := mkSlice (w := 9) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (18374966859414961920,6,[4,0,2,1],true) := mkSlice (w := 8) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,4,2,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (2459565876494606882,3,[4,2,3],false) := mkSlice (w := 1) s22_B s20_B s20_L (by decide +kernel)
def s22_Z : List SliceD := [(3472328296227680304,4,[0,4,3],false),(17294086455919964160,5,[0,4,1],true),(17361641481138401520,6,[3,1,0,4],false),(723401728380766730,3,[1,4,3],false),(12297829382473034410,6,[4,3,1,2],false),(12249977906276641280,5,[2,4,1],true),(18374966859414961920,6,[4,0,2,1],true),(6148914691236517205,4,[1,2,3,4],false),(361700864190383365,3,[1,4,3],false),(3689348814741910323,6,[0,4,2,3],false),(71777214294589695,6,[0,1,2,4],false),(3689292520605548544,3,[0,2,3],false),(14355442858917939,4,[0,4,2],false),(2459565876494606882,3,[4,2,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(1,[(1,1,2),(2,3,0)]),(2,[]),(0,[(1,0,2)]),(3,[]),(4,[(1,2,3),(0,4,0)]),(0,[(3,0,2)]),(5,[(1,0,2),(0,3,1)]),(5,[(1,0,2),(2,3,1)]),(6,[(0,1,2)]),(1,[]),(4,[(2,1,2),(1,4,3)]),(6,[(2,0,3),(0,1,2)]),(0,[(1,1,2)]),(4,[(2,1,2),(2,4,3)]),(1,[(1,1,2)]),(0,[(3,1,2)]),(7,[]),(4,[]),(0,[]),(8,[]),(9,[(0,0,2)]),(6,[]),(10,[]),(10,[(3,1,3),(0,0,2)]),(9,[]),(4,[(2,1,3),(1,4,2)]),(4,[(2,1,3),(1,0,3)]),(4,[(2,1,3)]),(11,[]),(2,[(0,2,3),(1,2,3)]),(1,[(0,0,1),(1,0,1)]),(4,[(1,0,3)]),(1,[(2,0,1),(1,3,2)]),(1,[(3,0,1),(1,3,2)]),(1,[(0,0,1)]),(2,[(2,2,3),(1,4,1)]),(1,[(2,0,1)]),(10,[(0,0,2)]),(4,[(2,1,2),(2,0,2)]),(4,[(2,1,2)]),(4,[(1,2,3)]),(1,[(1,0,2)]),(10,[(0,0,2),(0,2,3)]),(12,[(0,0,2)]),(4,[(2,0,3)]),(1,[(1,0,1)]),(2,[(2,2,3)]),(2,[(3,2,3),(1,4,1)]),(1,[(3,0,1)]),(4,[(2,2,3)]),(10,[(3,1,3),(3,0,2)]),(10,[(2,0,3),(1,4,1)]),(9,[(3,0,1)]),(1,[(2,1,2)]),(10,[(2,2,3),(1,4,1)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(9,[(0,0,1)]),(13,[]),(5,[]),(2,[(0,2,3)]),(10,[(1,1,3)]),(10,[(3,1,3)]),(10,[(3,0,2)]),(10,[(0,0,3)]),(10,[(2,0,3)]),(10,[(0,2,3)]),(10,[(2,2,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,7,8,9,12,13,15,18,19,20,22,23,24,25,26,27,28,30,31],[0,1,2,3,4,6,10,11,14,16,17,21,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,128,256,512,4096,8192,32768,262144,524288,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,1073741824,2147483648]
def s22_QM : List Nat := [1,2,4,8,16,64,1024,2048,16384,65536,131072,2097152,536870912]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 69 69 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[4,17,2,18,25,10,21,19,6,23,22,29,38,9,40,20],[60,15,24,46,56,57,49,3,61,47,54,35,37,63,58,76],[28,39,73,74,43,69,70,75,100,71,119,53,72,84,41,45],[101,67,13,32,36,78,79,80,83,42,97,103,108,111,113,120],[11,77,16,30,81,82,86,88,89,90,91,93,94,104,106,114],[116,117,118,121,122,123,62,126,85,87,44,92,95,96,102,105],[107,110,112,115,124,125,129,138,154,165,65,12,99,109,59,127],[149,64,0,5,33,98,128,130,131,132,133,134,135,136,140,141],[151,152,155,160,164,166,169,175,181,1,14,26,27,31,34,51],[52,137,139,143,144,145,146,147,148,156,157,159,161,162,163,168],[170,172,66,173,174,178,68,179,180,182,7,8,48,50,55,142],[150,153,158,167,171,176,177,183,184]]
def s22_d_3 : List (List Nat) := [[w47,w16,w179,w39],[w16,w180,w181,w39],[w16,w5,w182,w39],[w183,w16,w5,w39],[w184,w185,w186,w6],[w185,w186,w5,w177],[w184,w16,w187,w39],[w16,w188,w181,w39],[w189,w5,w181,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [15005503]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 9 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w190,w16,w5,w23,w39],[w4,w180,w10,w6,w39],[w4,w191,w5,w6,w39],[w47,w184,w185,w4,w6],[w16,w5,w179,w23,w39],[w47,w192,w16,w5,w39],[w77,w186,w5,w6,w39],[w47,w16,w193,w6,w39],[w16,w5,w194,w23,w39],[w47,w16,w5,w59,w39],[w184,w4,w186,w6,w39],[w4,w186,w5,w177,w39],[w16,w4,w5,w187,w39],[w16,w180,w10,w6,w39],[w17,w10,w23,w39,w125],[w184,w10,w6,w23,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 6 [213036204]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w5,w195,w6,w23,w125],[w5,w10,w177,w23,w125],[w196,w17,w16,w10,w39],[w16,w5,w195,w177,w23],[w197,w16,w5,w177,w23],[w16,w180,w6,w39,w102],[w16,w5,w180,w177,w39],[w16,w5,w198,w39],[w199,w16,w5,w181,w39],[w5,w200,w6,w23,w125],[w201,w5,w6,w23,w39],[w201,w5,w6,w23,w125],[w47,w202,w5,w6,w125],[w16,w191,w5,w6,w39],[w202,w186,w5,w6,w39],[w185,w5,w177,w23,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 25 [18405974455495428159,16050832038676708359,104229314196465]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_2 : List (List Nat) := [[w47,w184,w16,w6,w125],[w47,w203,w16,w6,w39],[w47,w16,w5,w177,w125],[w16,w5,w181,w23,w125],[w204,w16,w5,w23,w125],[w47,w16,w205,w6,w39],[w206,w16,w205,w6,w39],[w207,w16,w5,w6,w39],[w185,w186,w5,w6,w39],[w47,w184,w185,w16,w6],[w47,w185,w16,w5,w177],[w185,w16,w5,w181,w23],[w184,w16,w186,w6,w39],[w16,w186,w5,w177,w39],[w208,w47,w184,w16,w39],[w47,w184,w16,w177,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_2 : LevelN true s22_T 4 s22_d_4_2 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 17 [10123116454070437896,2476684368196879]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_3 : List (List Nat) := [[w16,w5,w177,w187,w39],[w16,w5,w187,w39],[w184,w16,w181,w23,w39],[w171,w16,w5,w181,w39],[w209,w16,w5,w181,w39],[w16,w5,w188,w177,w39],[w47,w4,w179,w6,w39],[w184,w4,w6,w187,w39],[w4,w188,w6,w181,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_3 : LevelN true s22_T 4 s22_d_4_3 := levelStep_fast (nl := 9) (nx := s22_x_3) (decHints s22_P 20 [14734981023619420029,5506542576434752332,5277621597967]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := ((s22_d_4_0 ++ s22_d_4_1) ++ (s22_d_4_2 ++ s22_d_4_3))
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append (LevelN_append s22_l_4_0 s22_l_4_1) (LevelN_append s22_l_4_2 s22_l_4_3))
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 57 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w4,w5,w210,w6,w23,w39],[w16,w5,w211,w23,w39],[w190,w4,w5,w6,w23,w39],[w16,w5,w6,w23,w39,w212],[w16,w5,w213,w6,w23,w39],[w199,w4,w5,w10,w6,w39],[w101,w5,w10,w6,w23,w39],[w184,w4,w10,w6,w23,w39],[w196,w4,w5,w10,w6,w39],[w4,w5,w195,w6,w23,w39],[w214,w4,w5,w6,w23,w39],[w16,w4,w5,w180,w6,w39],[w199,w4,w5,w6,w39,w125],[w199,w185,w4,w5,w6,w39],[w4,w5,w200,w6,w23,w39],[w47,w202,w4,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 54 [194419439302816017,13567945038151467948,5205959596890482074,1251725761502233242,42624243141]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w77,w5,w6,w23,w125],[w4,w205,w6,w23,w39],[w4,w5,w215,w6,w23,w39],[w101,w185,w5,w6,w23,w39],[w47,w185,w4,w5,w6,w39],[w185,w4,w5,w6,w23,w102],[w184,w185,w4,w5,w6,w23],[w16,w5,w216,w6,w23,w39],[w192,w16,w5,w23,w39],[w47,w16,w77,w5,w6,w39],[w16,w5,w193,w6,w23,w39],[w16,w5,w59,w23,w39],[w101,w47,w16,w5,w6,w39],[w16,w4,w186,w5,w6,w39],[w4,w186,w5,w6,w39],[w47,w184,w16,w4,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 83 [12853004509949989131,3886810158680045776,12717095525863923024,13099999399786001074,1089329257366804672,7261247543016496134,13599940351557081813,13623049855205952689,30431232642632653]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w47,w16,w4,w5,w177,w39],[w217,w4,w5,w6,w23,w39],[w16,w4,w5,w181,w23,w39],[w199,w16,w5,w10,w6,w39],[w5,w10,w6,w23,w39,w125],[w166,w5,w10,w6,w23,w39],[w17,w16,w10,w23,w39],[w184,w16,w10,w6,w23,w39],[w196,w16,w5,w10,w6,w39],[w16,w5,w195,w6,w23,w39],[w16,w5,w6,w23,w39,w218],[w197,w16,w5,w6,w23,w39],[w214,w16,w5,w6,w23,w39],[w16,w5,w10,w177,w23,w39],[w16,w5,w6,w23,w39,w219],[w16,w5,w210,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 84 [12919545797304455117,15984899063505620770,2478675506945774066,135669636812269168,17933882072108858157,4327707638471194356,17569172231415333394,15058928418105946288,543293677]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_3 : List (List Nat) := [[w220,w5,w6,w23,w39,w125],[w16,w5,w180,w6,w39],[w199,w16,w5,w6,w39,w125],[w199,w185,w16,w5,w6,w39],[w17,w199,w16,w5,w39],[w199,w16,w5,w6,w39,w102],[w184,w199,w16,w5,w6,w39],[w199,w16,w5,w177,w39],[w16,w5,w200,w6,w23,w39],[w202,w5,w6,w23,w39,w125],[w202,w5,w6,w23,w125],[w47,w202,w16,w5,w6,w39],[w185,w5,w6,w23,w39,w125],[w17,w16,w5,w23,w39,w125],[w47,w16,w5,w6,w39,w125],[w16,w5,w6,w23,w125,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_3 : LevelN true s22_T 5 s22_d_5_3 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 115 [13260271527277948929,17365633360914317745,2269908518335223288,1117042608394558607,11285159702812755214,8726120958526192,3394354031762560392,3391509659888156913,17296091948854051058,3602189294254047104,17752623542064664028,6602768781106]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_4 : List (List Nat) := [[w184,w16,w5,w6,w23,w125],[w203,w16,w5,w6,w23,w39],[w16,w5,w177,w23,w39,w125],[w16,w5,w177,w23,w125],[w16,w5,w165,w23,w39,w125],[w16,w5,w205,w6,w23,w39],[w16,w205,w6,w23,w39],[w166,w185,w5,w6,w23,w39],[w166,w47,w16,w5,w6,w39],[w16,w5,w215,w6,w23,w39],[w17,w185,w16,w5,w23,w39],[w47,w185,w16,w5,w6,w39],[w185,w16,w5,w6,w23,w102],[w184,w185,w16,w5,w6,w23],[w185,w16,w5,w177,w23,w39],[w185,w16,w5,w177,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_4 : LevelN true s22_T 5 s22_d_5_4 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 92 [13312010680750910721,17919860291070374142,627355234024327168,1957660876680923602,11336397261187965185,3598852255248260352,4541935214264842966,7129303904813011890,2488253962618948899,36265369203168]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_5 : List (List Nat) := [[w208,w16,w5,w23,w39],[w16,w186,w5,w6,w39],[w47,w184,w16,w6,w39],[w47,w16,w5,w177,w39],[w217,w16,w5,w6,w23,w39],[w184,w16,w6,w23,w39,w102],[w16,w5,w177,w23,w39,w102],[w16,w5,w221,w23,w39,w102],[w16,w5,w221,w23,w39],[w16,w222,w5,w6,w23,w39],[w208,w184,w16,w5,w23,w39],[w184,w16,w5,w177,w23,w39],[w16,w5,w177,w181,w23,w39],[w16,w5,w181,w23,w39],[w171,w16,w5,w177,w39],[w47,w184,w3,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_5 : LevelN true s22_T 5 s22_d_5_5 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 167 [8349823246529490995,14650487475201489031,13046676517736935743,17488247784836493548,15522894682012941104,14220612937787073269,17560574989673914873,6147968158594633472,3711647276565679907,2309830974519669216,2342707985899070002,1111104879441608648,17776410579163061332,14445426648603041537,180750374093895359,4679767964539195888,5040758466848714992,27590683756]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_6 : List (List Nat) := [[w184,w3,w6,w23,w39,w102],[w184,w4,w216,w6,w23,w39],[w4,w5,w179,w6,w23,w39],[w47,w192,w4,w5,w6,w39],[w47,w184,w77,w4,w6,w39],[w47,w4,w193,w6,w39],[w4,w5,w6,w194,w23,w39],[w47,w4,w5,w59,w6,w39],[w223,w47,w184,w4,w6,w39],[w208,w47,w184,w4,w6,w39],[w47,w184,w4,w177,w6,w39],[w4,w5,w177,w6,w187,w39],[w4,w5,w6,w187,w39],[w140,w47,w4,w5,w6,w39],[w47,w224,w4,w5,w6,w39],[w47,w4,w225,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_6 : LevelN true s22_T 5 s22_d_5_6 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 55 [10108926753351648067,6986286732897356714,9437442276530509091,17977632992956758319,17859771817760095632,321030403572607634]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_7 : List (List Nat) := [[w184,w4,w6,w181,w23,w39],[w171,w4,w5,w6,w181,w39],[w209,w4,w5,w6,w181,w39],[w4,w5,w188,w177,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_7 : LevelN true s22_T 5 s22_d_5_7 := levelStep_fast (nl := 57) (nx := s22_x_4) (decHints s22_P 18 [3410367974659833796,17436301211274321834,370447]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (((s22_d_5_0 ++ s22_d_5_1) ++ (s22_d_5_2 ++ s22_d_5_3)) ++ ((s22_d_5_4 ++ s22_d_5_5) ++ (s22_d_5_6 ++ s22_d_5_7)))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append (LevelN_append (LevelN_append s22_l_5_0 s22_l_5_1) (LevelN_append s22_l_5_2 s22_l_5_3)) (LevelN_append (LevelN_append s22_l_5_4 s22_l_5_5) (LevelN_append s22_l_5_6 s22_l_5_7)))
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 116 = s22_d_5.length := by decide +kernel
def s22_d_6_0 : List (List Nat) := [[w220,w4,w5,w6,w23,w39],[w4,w5,w211,w6,w23,w39],[w223,w4,w5,w6,w23,w39],[w4,w5,w6,w23,w39,w212],[w226,w4,w5,w6,w23,w39],[w4,w5,w213,w6,w23,w39],[w15,w16,w5,w6,w23,w39],[w101,w15,w5,w6,w23,w39],[w16,w4,w5,w10,w6,w23,w39],[w4,w5,w10,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 269 [12797289134016258321,9549995228852038672,3768105632412140355,49709648176416564,1849449073123332588,4547857427558215949,12917240589564723475,12334825680591257780,836280510797382177,3744676298384684043,2314301776377614513,4775587240662968578,12807041149460231746,3774376857455145650,1678535830874927379,12762696329920255044,14903561304903717140,1957713455031198056,14111860392156356966,15651208600433484140,15037724599478364846,11]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w199,w16,w4,w5,w6,w39],[w202,w4,w5,w6,w23,w39],[w16,w4,w5,w6,w23,w39,w125],[w4,w5,w6,w23,w39,w125],[w166,w4,w5,w6,w23,w39],[w185,w16,w4,w5,w6,w23,w39],[w185,w4,w5,w6,w23,w39],[w16,w77,w5,w6,w23,w39],[w101,w16,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 280 [5828147002415393563,11597209881584700437,1567635649695585729,10381955837656565084,869196631181994657,2384897556368821037,12793472048204808995,10174250081450054128,810845905342892939,11002912059268202672,4691359977093077658,1192074639793295380,10082152954244825345,1500008805757559602,16005584356155642369,13527425261698687819,18307080789894829265,1230382172353921264,2384110848418062091,3682584584442212370,13020132683341908955,1252303019444412701,1957705858572882466,13743876853392854067,4139325444837828]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 : List (List Nat) := [[w17,w16,w4,w5,w23,w39],[w47,w16,w4,w5,w6,w39],[w16,w4,w5,w6,w23,w39,w102],[w184,w16,w4,w5,w6,w23,w39],[w16,w4,w5,w177,w23,w39],[w16,w5,w10,w6,w23,w39],[w220,w16,w5,w6,w23,w39],[w199,w16,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 265 [3108190935966823476,6920631050660114475,1987882160848233758,13131963876148247103,805391942644224433,4274959848492044043,6763393319009759519,17369009437854004917,2004296586002275122,17344153488235434801,23365735071656944,3472278612496285707,6723875275714900453,7377289960839361911,1599327825964226365,2751997779758745190,4543617371426995490,1113218205812371890,13547216246769970547,9435352497379258651,1594011490817823217,12804492067405328870,14231693619359347185,9808609452002099541,8542309211670815]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_3 : List (List Nat) := [[w202,w16,w5,w6,w23,w39],[w16,w5,w6,w23,w39,w125],[w166,w16,w5,w6,w23,w39],[w185,w16,w5,w6,w23,w39],[w17,w16,w5,w23,w39],[w47,w16,w5,w6,w39],[w16,w5,w6,w23,w39,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_3 : LevelN true s22_T 6 s22_d_6_3 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 252 [1274552785339348497,1225466258291494443,4543021178310083057,13318867320579296699,12894161958271436984,18248457888936439739,13308224181464154083,3917912530020814600,16225091954485539378,17300121771609092449,12761823728421116706,1059277396618850808,10066388149240876828,3148635496952842230,13496462466685279026,18136927102523674555,13527511072195459973,3474082569811418891,6048425237628133926,17502508111618275336,2186469607056076929,13122188461802986267,15274872189910673377,7274814201084113999,6909640166658912741,7867593276165066522,6910193598494113071,7362007887820300335]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_4 : List (List Nat) := [[w184,w16,w5,w6,w23,w39],[w16,w5,w177,w23,w39],[w47,w3,w5,w6,w39],[w3,w5,w6,w23,w39,w102],[w184,w3,w5,w6,w23,w39],[w101,w77,w5,w6,w23,w39],[w77,w4,w5,w216,w6,w23,w39],[w4,w5,w216,w6,w23,w39],[w192,w4,w5,w6,w23,w39],[w47,w77,w4,w5,w6,w39],[w77,w4,w5,w6,w23,w39,w102],[w184,w77,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_4 : LevelN true s22_T 6 s22_d_6_4 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 289 [31363771365554161,1957705858022843711,4585227059959238502,15201431015070807551,8089010805246523238,1508867447093986048,8004850189550420559,5726156445617221746,3121753983614777207,16509698285399848693,4276035060699653108,10734197186835375030,8769523558259470821,12826830285847889799,16353603423788428118,7690054372892353031,3708963850419156855,6571678817838123796,212817145976916747,742828114686221211,3472560379239501858,2565548829303108627,13896783538824347954,18010732579030845168,3455088575046958066,17677424842556813503,12731926496449084230,5697971900235707331,741194]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_5 : List (List Nat) := [[w4,w5,w193,w6,w23,w39],[w4,w5,w59,w6,w23,w39],[w101,w47,w4,w5,w6,w39],[w208,w4,w5,w6,w23,w39],[w227,w4,w5,w6,w23,w39],[w178,w17,w4,w5,w23,w39],[w47,w184,w4,w6,w39],[w47,w4,w5,w177,w6,w39],[w178,w47,w4,w5,w6,w39],[w228,w4,w5,w6,w23,w39,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_5 : LevelN true s22_T 6 s22_d_6_5 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 285 [15695355524667228433,49739085688922297,93172835616985122,4632797891248980755,11144457886745250175,833367620864123698,4903025087356122171,12808733991845713163,4254560230982776560,648641574070848270,8071927178655763114,12290331084827162759,1200703329536137,13296692666493452292,14390909265206026951,8875517873179293618,10876394064982256684,7815809127221037943,8957496980187445583,15688283252174706443,12030155639932415382,8679690291964632379,8040345003290808199,814147932831584443,17344176951513306871,6128004394437137846,105269]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_6 : List (List Nat) := [[w228,w4,w5,w6,w23,w39],[w184,w4,w6,w23,w39,w102],[w4,w5,w177,w6,w23,w39,w102],[w4,w5,w221,w6,w23,w39,w102],[w4,w5,w221,w6,w23,w39],[w223,w184,w4,w5,w6,w23,w39],[w229,w4,w5,w6,w23,w39],[w208,w184,w4,w5,w6,w23,w39],[w4,w230,w5,w6,w23,w39],[w184,w4,w5,w177,w6,w23,w39],[w140,w4,w5,w6,w23,w39],[w4,w5,w177,w6,w181,w23,w39],[w4,w5,w6,w181,w23,w39],[w178,w4,w5,w177,w23,w39],[w171,w4,w5,w177,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_6 : LevelN true s22_T 6 s22_d_6_6 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 285 [4155292082243220497,13950772556041139012,8897955065846711235,13717833287923617604,6845525522281312758,10378694258265112591,3490415348292823712,12340171319440104015,12340765242790388033,13641157739747060497,1376253236860125903,2470693406109024259,9233544748642824308,1237640820959803471,2536259590856720644,6467804605776144,13223251708276850871,16154747726179270900,825289086931011441,9521306275278399161,8121398268142944292,3317558005774557271,1089843618263676661,88159848298255]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_7 : List (List Nat) := [[w224,w4,w5,w6,w23,w39],[w4,w5,w225,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_7 : LevelN true s22_T 6 s22_d_6_7 := levelStep_fast (nl := 116) (nx := s22_x_5) (decHints s22_P 62 [2565548768917259281,12738133307163672882,13220068248513613837,12290398182109140735,1109861513]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (((s22_d_6_0 ++ s22_d_6_1) ++ (s22_d_6_2 ++ s22_d_6_3)) ++ ((s22_d_6_4 ++ s22_d_6_5) ++ (s22_d_6_6 ++ s22_d_6_7)))
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append (LevelN_append (LevelN_append s22_l_6_0 s22_l_6_1) (LevelN_append s22_l_6_2 s22_l_6_3)) (LevelN_append (LevelN_append s22_l_6_4 s22_l_6_5) (LevelN_append s22_l_6_6 s22_l_6_7)))
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_6 : 73 = s22_d_6.length := by decide +kernel
def s22_d_7_0 : List (List Nat) := [[w15,w4,w5,w6,w23,w39],[w16,w4,w5,w6,w23,w39],[w16,w5,w6,w23,w39],[w3,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 73) (nx := s22_x_6) (decHints s22_P 198 [13567974756658196964,3746644788835408785,4914628462326038813,8483625238459042868,3616924551162935131,12912742261599899462,11078041044131326865,2246694893127793873,12890186019754948157,17524545133610742577,13137764002818044897,12818072432576745713,12804492068126913058,3106132675324288866,11817395046866596533,15111356545019814207,2462094744334053221,16369207142560703007,17817070141698335523,33354218141489]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 : List (List Nat) := [[w77,w4,w5,w6,w23,w39],[w101,w4,w5,w6,w23,w39],[w17,w4,w5,w6,w23,w39],[w4,w5,w6,w231,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 73) (nx := s22_x_6) (decHints s22_P 196 [17011836473903878387,2374718697597899836,12751348152181329041,5466203624345500131,17566060939677731931,13668651028157774896,3514409447570324916,827563021860679951,10471419654271917332,17524848531754064412,13740679151419319265,7058743453622318270,16954903731602464267,9998022350405888779,11936110344608908035,2181870601301520533,338303433528492274,4680896625785454667,16551267658946059858,16870011320148770369,1]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_2 : List (List Nat) := [[w47,w4,w5,w6,w39],[w4,w5,w6,w23,w39,w102],[w184,w4,w5,w6,w23,w39],[w4,w5,w177,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_2 : LevelN true s22_T 7 s22_d_7_2 := levelStep_fast (nl := 73) (nx := s22_x_6) (decHints s22_P 218 [15928983692648202729,7058186454634313045,6494007179550843963,3601111082411815396,836316004877777695,13240780385504800667,8555747772269978681,12896971711249119083,12733570738925865767,4946844700406034934,4542789192491254772,2821349028368490317,3219997848255807243,3434969986963033673,840838300649042629,13975870868552213675,8121965916108862532,14771889275426110252,2446020786827620400,5710569482726822626,3337697777848641010,3395801492697348383,11058014551954265388,2083642341602]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_3 : List (List Nat) := [[w178,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_3 : LevelN true s22_T 7 s22_d_7_3 := levelStep_fast (nl := 73) (nx := s22_x_6) (decHints s22_P 61 [17344491702798454224,11931491368775434308,6044398805760251301,16519470485683063582,17501563707836572146,508748482]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7 : List (List Nat) := ((s22_d_7_0 ++ s22_d_7_1) ++ (s22_d_7_2 ++ s22_d_7_3))
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append (LevelN_append s22_l_7_0 s22_l_7_1) (LevelN_append s22_l_7_2 s22_l_7_3))
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 13 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 13) (nx := s22_x_7) (decHints s22_P 44 [4115500879774526516,14577241753741655098,3038167552726464836,11659000214221]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 8680820740569200760
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,32,64]
def s23_QM : List Nat := [2,4,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 3 3 8 73 511 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,1,2,5]]
def s23_d_1 : List (List Nat) := [[w7,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w7,w4,w6],[w7,w6],[w15,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 3 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w4,w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 3) (nx := s23_x_2) (decHints s23_P 5 [274960]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 1531247238284580160
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,10,12],[2,4,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,1024,4096]
def s24_QM : List Nat := [4,16,128,2048,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 3 6 64 4161 262143 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2272]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 18407618454937206644
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [4,16,32,256,512,2048]
def s25_QM : List Nat := [1,2,8,128]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 15 6 4 16 1118481 16777215 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 8459015074435331428
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s26_B s14_B s14_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,5,8,12,13,14],[0,1,3,4,9,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,32,256,4096,8192,16384]
def s26_QM : List Nat := [1,2,8,16,512,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 6 6 64 1090785345 68719476735 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 17831989534585779200
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s27_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,1,4,2],false) := mkSlice (w := 8) s27_B s25_B s25_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,4,[0,2,4,3],false),(18374966859414961920,4,[0,1,4,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[10,12,15,17,18,20,21,22,24,31],[1,2,4,7,8,11,19,23,27])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [1024,4096,32768,131072,262144,1048576,2097152,4194304,16777216,2147483648]
def s27_QM : List Nat := [2,4,16,128,256,2048,524288,8388608,134217728]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1]]
def s27_d_5 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 4 [4352]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 9178160395735490624
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,13,17,18,20,27,29,30],[2,4,5,7,11,21,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,8192,131072,262144,1048576,134217728,536870912,1073741824]
def s28_QM : List Nat := [4,16,32,128,2048,2097152,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 8 7 128 567382630219905 72057594037927935 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [135136]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 18397345769336111232
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(14757395258967641292,6,[0,3,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[7,15,20,22,24,26,31],[3,4,5,6,10,11,13,14,16,18,21,23])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,32768,1048576,4194304,16777216,67108864,2147483648]
def s29_QM : List Nat := [8,16,32,64,1024,2048,8192,16384,65536,262144,2097152,8388608]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [135136]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 17834526657667463040
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s30_B s3_B s3_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[7,13,14],[1,3,5,6,11])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [128,8192,16384]
def s30_QM : List Nat := [2,8,32,64,2048]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 1963640081612816448
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(18374966859414961920,7,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[6,14,22,24,25,27,28],[2,4,7,9,17,26,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [64,16384,4194304,16777216,33554432,134217728,268435456]
def s31_QM : List Nat := [4,16,128,512,131072,67108864,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 255 7 8 256 282578800148737 72057594037927935 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [122848]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 6341165033837320192
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[11,12,14],[3,4,6,8,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2048,4096,16384]
def s32_QM : List Nat := [8,16,64,256,512,1024,8192,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 255 3 8 256 65793 16777215 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2016]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 18429573838133198786
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[1,6,7,8,11,13],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,64,128,256,2048,8192]
def s33_QM : List Nat := [1,4,8,16,32]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 31 6 5 32 34636833 1073741823 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2016]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 17852541331059046336
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [64,512,1024,8192,32768]
def s34_QM : List Nat := [4,16,2048]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 7 5 3 8 4681 32767 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 8649295062133929992
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s35_B s23_B s23_L (by decide +kernel)
def s35_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[3,11,13,14],[1,2,5,6,7,9,10,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,2048,8192,16384]
def s35_QM : List Nat := [2,4,32,64,128,512,1024,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 255 4 8 256 16843009 4294967295 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [1248]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 8592999207785232192
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [64,512,1024]
def s36_QM : List Nat := [4,16,32,128,2048]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 31 3 5 32 1057 32767 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := []
def s36_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 8304764433519899456
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,8,12,14],[2,4,7,10,11])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,256,4096,16384]
def s37_QM : List Nat := [4,16,128,1024,2048]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 31 4 5 32 33825 1048575 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_3 : List (List Nat) := [[w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 18426474031385934976
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (71776119077928960,4,[0,2,1],true) := mkSlice (w := 16) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (14757170082422194176,4,[3,0,2],true) := mkSlice (w := 18) s38_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (57421771435671756,4,[4,0,2],false) := mkSlice (w := 2) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (14757395258967641292,5,[4,0,2,3],false) := mkSlice (w := 2) s38_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
def s38_Z : List SliceD := [(71776119077928960,4,[0,2,1],true),(14757170082422194176,4,[3,0,2],true),(57421771435671756,4,[4,0,2],false),(14757395258967641292,5,[4,0,2,3],false),(67555025218437360,3,[1,0,4],false),(723401728380766730,3,[1,3,4],false),(47851476196393130,3,[1,2,4],false)]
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
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,1)]),(3,[]),(4,[]),(5,[]),(2,[]),(2,[(2,0,2)]),(6,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[7,10,11,12,13,16,17,18,20,21,23,24,25,27,30],[0,1,2,3,4,5,6,8,9,19,22])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [128,1024,2048,4096,8192,65536,131072,262144,1048576,2097152,8388608,16777216,33554432,134217728,1073741824]
def s38_QM : List Nat := [1,2,4,8,16,32,64,256,512,524288,4194304]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 9 9 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[6,5,0,3,1,4,9,11,10,12,15,19,2,13,14,16],[18,8,31,17,20,24,25,21,22,23,26,27,28,30,7,29],[32,33,34,35,36]]
def s38_d_3 : List (List Nat) := [[w5,w232,w233,w39],[w234,w5,w6,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3 := toC16 s38_d_3
theorem s38_n_3 : 2 = s38_d_3.length := rfl
def s38_d_4 : List (List Nat) := [[w2,w234,w7,w6,w23],[w234,w16,w5,w6,w23],[w3,w234,w5,w6,w23],[w41,w7,w6,w23,w39],[w7,w5,w6,w233,w39],[w235,w7,w5,w6,w23],[w236,w5,w232,w23,w39],[w234,w236,w5,w6,w23],[w7,w5,w6,w237,w23],[w238,w234,w5,w6,w23],[w46,w5,w6,w239,w39],[w240,w4,w5,w6,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 2) (nx := s38_x_3) (decHints s38_P 4 [34438]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 12 = s38_d_4.length := rfl
def s38_d_5_0 : List (List Nat) := [[w234,w7,w4,w5,w6,w23],[w234,w4,w5,w6,w23],[w2,w7,w6,w23,w39],[w7,w16,w5,w6,w23,w39],[w7,w5,w6,w1,w23,w39],[w14,w7,w5,w6,w23,w39],[w3,w7,w5,w6,w23,w39],[w236,w7,w5,w6,w23,w39],[w7,w5,w6,w232,w23,w39],[w241,w7,w5,w6,w23,w39],[w238,w7,w5,w6,w23,w39],[w234,w7,w5,w6,w23],[w41,w4,w5,w6,w23,w39],[w4,w5,w6,w23,w239,w39],[w185,w4,w5,w6,w23,w39],[w46,w16,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_0 : LevelN true s38_T 5 s38_d_5_0 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 46 [3910023540845438050,5450397897842571653,13093288359432336410,12438237426097]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5_1 : List (List Nat) := [[w16,w77,w5,w6,w23,w39],[w4,w242,w5,w6,w23,w39],[w4,w5,w6,w243,w23,w39],[w244,w4,w5,w6,w23,w39],[w4,w245,w5,w6,w23,w39],[w3,w77,w5,w6,w23,w39],[w46,w5,w6,w38,w39],[w246,w46,w5,w6,w23,w39],[w247,w4,w5,w6,w23],[w248,w4,w5,w6,w23,w39],[w249,w4,w5,w6,w23,w39],[w105,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5_1 : LevelN true s38_T 5 s38_d_5_1 := levelStep_fast (nl := 12) (nx := s38_x_4) (decHints s38_P 16 [16451842958093849426,15377]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_d_5 : List (List Nat) := (s38_d_5_0 ++ s38_d_5_1)
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := (LevelN_append s38_l_5_0 s38_l_5_1)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 28 = s38_d_5.length := rfl
def s38_d_6_0 : List (List Nat) := [[w7,w4,w5,w6,w23,w39],[w7,w5,w6,w23,w39],[w2,w4,w5,w6,w23,w39],[w2,w5,w6,w23,w39],[w16,w4,w5,w6,w23,w39],[w4,w5,w6,w1,w23,w39],[w14,w4,w5,w6,w23,w39],[w3,w4,w5,w6,w23,w39],[w4,w5,w6,w23,w38,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_0 : LevelN true s38_T 6 s38_d_6_0 := levelStep_fast (nl := 28) (nx := s38_x_5) (decHints s38_P 199 [2460163727137255731,737230892370704454,818400912462701598,16437586563114615776,2602519701371428353,16437577756687413570,11399143086822078257,14642065581983810016,4474866236301094929,3548754447036431275,3697755606976106513,4473113615843524881,1159307541628522773,2162058135229582370,135670971793146337,2070444643075]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_1 : List (List Nat) := [[w5,w6,w23,w38,w39],[w46,w4,w5,w6,w23,w39],[w46,w5,w6,w23,w39],[w77,w4,w5,w6,w23,w39],[w71,w4,w5,w6,w23,w39],[w4,w42,w5,w6,w23,w39],[w19,w4,w5,w6,w23,w39],[w4,w5,w6,w23,w250,w39],[w35,w4,w5,w6,w23,w39],[w4,w5,w177,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_1 : LevelN true s38_T 6 s38_d_6_1 := levelStep_fast (nl := 28) (nx := s38_x_5) (decHints s38_P 222 [553944824845193184,1248922282894680606,73945845034130976,7734189356468011131,2162258739256756144,2378498829134804002,4842532963829463876,1306347640885215713,230545611833819618,221581022417011742,4746850294876427328,4899918469316949026,13563575794188768,3467228425752805377,2306245438556143619,2315470556937196610,18751746]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6_2 : List (List Nat) := [[w56,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6_2 : LevelN true s38_T 6 s38_d_6_2 := levelStep_fast (nl := 28) (nx := s38_x_5) (decHints s38_P 25 [1162494008317559061,3170023646274]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_d_6 : List (List Nat) := (s38_d_6_0 ++ (s38_d_6_1 ++ s38_d_6_2))
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := (LevelN_append s38_l_6_0 (LevelN_append s38_l_6_1 s38_l_6_2))
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 20 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 20) (nx := s38_x_6) (decHints s38_P 44 [10017336234475991942,4520965505961102171,18139095374147814315,2207642689728]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 17867054609671161728
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (187647121205930,4,[3,1,2],false) := mkSlice (w := 1) s39_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (3689348814741910323,3,[2,4,3],false) := mkSlice (w := 0) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (225176545447116,4,[3,0,2],false) := mkSlice (w := 2) s39_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (280375465148160,4,[0,1,2],true) := mkSlice (w := 8) s39_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s39_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6 : SliceProp true s39_R s39_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s39_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7 : SliceProp true s39_R s39_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s39_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_8 : SliceProp true s39_R s39_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s39_B s3_B s3_L (by decide +kernel)
def s39_Z : List SliceD := [(187647121205930,4,[3,1,2],false),(3689348814741910323,3,[2,4,3],false),(225176545447116,4,[3,0,2],false),(280375465148160,4,[0,1,2],true),(57421771435671756,3,[0,2,4],false),(6148914691236517205,4,[2,1,3,4],false),(1085086035472220160,3,[0,1,3],false),(1085102592571150095,4,[0,1,4,3],false),(1229782938247303441,3,[2,4,3],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_8
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2),(2,3,1)]),(1,[]),(2,[(1,0,1),(2,3,2)]),(3,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[]),(6,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,0,1)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[(3,0,1)]),(7,[]),(8,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[7,8,9,10,15,18,20,21,23,24,25,26,29,30,31],[1,2,3,4,5,6,11,13,14,16,17,19,27])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [128,256,512,1024,32768,262144,1048576,2097152,8388608,16777216,33554432,67108864,536870912,1073741824,2147483648]
def s39_QM : List Nat := [2,4,8,16,32,64,2048,8192,16384,65536,131072,524288,134217728]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 19 19 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[8,5,4,6,7,3,17,1,9,11,10,22,27,28,14,23],[25,26,29,30,18,19,20,21,24,16,31,32,33,0,15,36],[37,40,41,43,2,12,13,34,35,38,39,42,44,45,46,47],[48]]
def s39_d_4 : List (List Nat) := [[w4,w5,w6,w251,w39],[w252,w4,w5,w6,w39],[w253,w4,w5,w6,w39],[w5,w6,w232,w23,w254],[w255,w7,w5,w6,w39],[w7,w5,w6,w251,w39],[w7,w5,w6,w250,w254],[w160,w7,w5,w6,w254],[w19,w7,w6,w250,w39],[w19,w160,w7,w6,w39],[w252,w7,w5,w6,w39],[w7,w253,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 5 [1388955436]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide +kernel)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 12 = s39_d_4.length := rfl
def s39_d_5_0 : List (List Nat) := [[w4,w5,w6,w232,w23,w39],[w256,w4,w5,w6,w39],[w4,w5,w6,w23,w254],[w7,w4,w5,w6,w250,w39],[w160,w7,w4,w5,w6,w39],[w7,w5,w6,w232,w23,w39],[w238,w7,w5,w6,w23,w39],[w7,w5,w6,w257,w39],[w256,w7,w5,w6,w39],[w7,w5,w6,w23,w254],[w19,w7,w6,w23,w39],[w7,w5,w6,w250,w39],[w160,w7,w5,w6,w39],[w2,w5,w6,w250,w39],[w160,w2,w5,w6,w39],[w199,w4,w5,w6,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_0 : LevelN true s39_T 5 s39_d_5_0 := levelStep_fast (nl := 12) (nx := s39_x_4) (decHints s39_P 144 [4612306395102204690,14673162655556993538,8309180139657990531,6103192764777056964,24052109791834964,13092092927667356683,12804347749228224518,2184724885756664482,14317949497579375443,11759808934013381427,223633553715]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_1 : List (List Nat) := [[w4,w5,w6,w23,w258],[w14,w4,w5,w6,w250,w39],[w14,w160,w4,w5,w6,w39],[w4,w5,w6,w131,w23,w39],[w259,w4,w5,w6,w39],[w19,w4,w5,w6,w250,w39],[w19,w160,w4,w5,w6,w39],[w4,w5,w6,w260,w23,w39],[w160,w4,w5,w6,w39],[w4,w5,w6,w23,w261],[w160,w262,w4,w5,w6,w39],[w160,w4,w5,w6,w261],[w160,w4,w5,w6,w263],[w4,w5,w6,w264,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_5_1 : LevelN true s39_T 5 s39_d_5_1 := levelStep_fast (nl := 12) (nx := s39_x_4) (decHints s39_P 46 [1959929036542609412,3680304987466961707,1288894882951074609,305]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5 : List (List Nat) := (s39_d_5_0 ++ s39_d_5_1)
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := (LevelN_append s39_l_5_0 s39_l_5_1)
def s39_x_5 := toC16 s39_d_5
theorem s39_n_5 : 30 = s39_d_5.length := rfl
def s39_d_6_0 : List (List Nat) := [[w7,w4,w5,w6,w23,w39],[w7,w5,w6,w23,w39],[w2,w5,w6,w23,w39],[w16,w4,w5,w6,w23,w39],[w14,w4,w5,w6,w23,w39],[w45,w4,w5,w6,w23,w39],[w4,w42,w5,w6,w23,w39],[w19,w4,w5,w6,w23,w39],[w4,w265,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_0 : LevelN true s39_T 6 s39_d_6_0 := levelStep_fast (nl := 30) (nx := s39_x_5) (decHints s39_P 254 [3751802256709910530,288232841675817147,12683589770811802628,7733906849392493744,2860597212275022644,3858268765808502062,11385662817072980219,2035258483432883682,1244120063355667936,7351000509459514177,289093767820092420,1568592838638297308,19105547504788032,3612557741761171472,2747761063343034646,2319656320464061542,14322258676192287490,2477838728687534151,211009274400]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6_1 : List (List Nat) := [[w4,w5,w30,w6,w23,w39],[w4,w5,w6,w250,w39],[w160,w4,w5,w6,w23,w39],[w160,w4,w5,w6,w39],[w4,w5,w6,w23,w39,w132],[w178,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_6_1 : LevelN true s39_T 6 s39_d_6_1 := levelStep_fast (nl := 30) (nx := s39_x_5) (decHints s39_P 158 [10093430032476406835,11797895054034534672,13169570250645874188,2464595200510291475,3674956112504893715,15245650192286036243,5426014280944262706,1842418414732784635,150449559440686134,2166231833217458734,15087869092266369120,72163564334358629]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_d_6 : List (List Nat) := (s39_d_6_0 ++ s39_d_6_1)
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := (LevelN_append s39_l_6_0 s39_l_6_1)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 15 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 15) (nx := s39_x_6) (decHints s39_P 41 [12703247984337402795,1304679064529666317,1132850448436306434,285219852]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 8 := lowSearch s39_B s39_l_7 (by decide +kernel)

def stop_T : Nat := 16999526611154566912
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,33,35),(2,24,28),(3,0,8),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,2,0,3,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,1,3,2],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (67555025218437360,6,[1,4,5,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,1,5,3],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,5,3,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966855136706560,7,[0,2,4,1],true) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14699973487531969536,7,[0,2,4,5],true) := mkSlice (w := 10) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,3,4,2,0],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,4,5,3,0],false) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085102592318504960,4,[1,4,3,0],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (13889313184910721216,6,[0,3,4,5],false) := mkSlice (w := 6) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374686483949813760,5,[0,1,5,2],true) := mkSlice (w := 24) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,4,[1,5,3,4],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (281470681743360,5,[1,0,2,3],false) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,5,4,0,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (281470681808895,7,[1,0,5,2,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,5,4,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (93823560602965,4,[1,5,2,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (71777214277877760,5,[1,4,2,0],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,2,4,1,5],true) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1095216660735,5,[1,2,0,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462598732840960,5,[3,1,2,0],false) := mkSlice (w := 48) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17294086455919964160,6,[0,1,5,4],true) := mkSlice (w := 12) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14757170082422194176,5,[3,2,5,0],false) := mkSlice (w := 18) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (17361641477096079360,6,[3,4,0,1],false) := mkSlice (w := 36) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (858993459,4,[2,4,0,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,5,2,4],true) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3472328296227680304,4,[4,5,3,0],false) := mkSlice (w := 4) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (16557098929935,4,[1,5,0,3],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (187647121205930,3,[1,5,3],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (225176545447116,4,[0,5,2,3],false) := mkSlice (w := 2) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (264913582878960,6,[0,1,5,3],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (14757226376558555955,8,[2,1,5,0,3],false) := mkEqSlice (src := 1) (dst := 4) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361393124654452495,8,[1,5,2,3,0],false) := mkEqSlice (src := 2) (dst := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,5,3,4],false) := mkSlice (w := 5) stop_B s25_B s25_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,8,[5,2,0,3,4],false),(6148914689804861440,5,[4,1,3,2],false),(67555025218437360,6,[1,4,5,0],false),(6148820867675914240,5,[2,1,5,3],false),(4919131752989213764,5,[4,5,3,2],false),(18374966855136706560,7,[0,2,4,1],true),(14699973487531969536,7,[0,2,4,5],true),(18446744069414584320,9,[1,3,4,2,0],false),(17361641481138401520,9,[1,4,5,3,0],false),(1085102592318504960,4,[1,4,3,0],false),(13889313184910721216,6,[0,3,4,5],false),(18374686483949813760,5,[0,1,5,2],true),(12297829382473034410,4,[1,5,3,4],false),(281470681743360,5,[1,0,2,3],false),(1085102592571150095,6,[1,5,4,0,3],false),(281470681808895,7,[1,0,5,2,3],false),(71777214294589695,7,[1,2,5,4,0],false),(93823560602965,4,[1,5,2,3],false),(71777214277877760,5,[1,4,2,0],false),(18374966859414961920,8,[0,2,4,1,5],true),(1095216660735,5,[1,2,0,5],false),(18446462598732840960,5,[3,1,2,0],false),(17294086455919964160,6,[0,1,5,4],true),(14757170082422194176,5,[3,2,5,0],false),(17361641477096079360,6,[3,4,0,1],false),(858993459,4,[2,4,0,3],false),(6124988953138320640,5,[1,5,2,4],true),(3472328296227680304,4,[4,5,3,0],false),(16557098929935,4,[1,5,0,3],false),(187647121205930,3,[1,5,3],false),(225176545447116,4,[0,5,2,3],false),(264913582878960,6,[0,1,5,3],false),(14757226376558555955,8,[2,1,5,0,3],false),(17361393124654452495,8,[1,5,2,3,0],false),(11574427654092267680,4,[1,5,3,4],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(1,[(0,0,3),(3,4,2)]),(2,[(0,2,3),(0,0,2)]),(3,[(3,0,3),(0,1,2)]),(4,[(0,0,3),(3,4,2)]),(1,[(0,0,3)]),(5,[(3,0,1)]),(6,[(0,0,2),(3,0,1)]),(7,[(2,3,4)]),(8,[]),(9,[]),(10,[(0,0,3)]),(6,[(3,0,1)]),(11,[(3,0,3),(0,1,2)]),(12,[]),(10,[(2,1,3)]),(13,[(3,1,2)]),(10,[(3,2,3)]),(14,[]),(15,[(3,1,3),(3,5,0)]),(16,[(2,1,4),(3,5,0)]),(3,[]),(4,[(0,0,3)]),(17,[]),(18,[(2,2,3)]),(19,[(3,0,1)]),(16,[(2,1,4)]),(10,[(3,0,3)]),(4,[]),(16,[(2,1,4),(3,5,2)]),(15,[(1,1,3)]),(20,[(2,1,2)]),(16,[(2,1,4),(0,0,2)]),(15,[(3,1,3),(0,0,2)]),(3,[(3,0,3)]),(16,[(3,0,2),(1,1,4)]),(15,[(0,0,2),(1,1,3)]),(21,[(2,2,3)]),(22,[(1,0,3)]),(3,[(0,1,2)]),(10,[(1,0,2)]),(22,[(0,1,2),(1,0,3)]),(23,[(2,1,3)]),(11,[(3,0,3)]),(2,[(2,1,3)]),(24,[(0,1,2)]),(8,[(0,2,4),(0,0,2)]),(5,[(0,0,2),(3,0,1)]),(24,[(1,2,3)]),(8,[(0,0,2)]),(8,[(3,0,2)]),(6,[(3,0,2),(3,0,1)]),(25,[]),(6,[(0,0,2),(3,4,3)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(20,[(0,0,3)]),(3,[(3,1,2)]),(1,[(1,0,1)]),(26,[]),(27,[]),(28,[]),(16,[(0,0,4),(3,5,1)]),(1,[]),(6,[(3,0,1),(1,0,2)]),(0,[]),(23,[(1,1,3)]),(29,[]),(8,[(2,0,4),(3,5,2)]),(8,[(0,0,2),(0,5,4)]),(15,[(0,0,3),(1,5,1)]),(16,[(0,0,1),(2,5,4)]),(10,[]),(8,[(0,0,4),(1,1,4)]),(15,[(3,1,3)]),(8,[(3,1,3),(0,1,4)]),(8,[(0,0,4)]),(8,[(0,0,2),(3,5,4)]),(8,[(0,0,4),(3,5,2)]),(2,[(3,1,3)]),(8,[(0,2,4),(1,1,4)]),(8,[(3,1,4),(1,1,4)]),(16,[(3,3,4),(2,1,4)]),(8,[(0,0,2),(1,1,4)]),(8,[(0,0,2),(2,1,4)]),(8,[(3,0,2),(1,1,4)]),(8,[(3,0,2),(2,1,4)]),(24,[(3,1,2)]),(16,[(0,1,2),(2,5,4)]),(8,[(0,2,4)]),(10,[(0,0,2)]),(8,[(1,0,4)]),(30,[(3,0,2)]),(8,[(0,1,4),(3,5,0)]),(8,[(0,1,4),(3,5,2)]),(8,[(0,1,4),(3,5,3)]),(8,[(1,1,4),(0,5,0)]),(8,[(2,0,1),(3,5,4)]),(8,[(2,0,1),(0,5,4)]),(8,[(0,1,3),(3,5,4)]),(5,[(3,0,1),(1,0,2)]),(8,[(3,1,3),(3,5,4)]),(5,[(3,0,2),(3,0,1)]),(8,[(3,1,3),(0,5,4)]),(20,[]),(31,[(0,1,2)]),(6,[(2,0,2),(3,4,1)]),(5,[(2,0,2),(3,4,1)]),(6,[]),(7,[(0,0,4),(3,5,3)]),(32,[]),(0,[(1,2,4)]),(21,[]),(6,[(1,0,2)]),(19,[]),(7,[]),(8,[(2,0,4)]),(16,[(2,0,4)]),(6,[(2,0,2)]),(8,[(2,0,4),(1,5,1)]),(33,[]),(0,[(3,2,4)]),(7,[(2,3,4),(2,0,4)]),(34,[]),(7,[(2,0,4),(1,2,4)]),(8,[(2,1,4)]),(7,[(2,0,4),(2,2,4)]),(7,[(2,0,4),(2,0,2)]),(22,[]),(8,[(2,3,4)]),(8,[(0,3,4)]),(8,[(1,1,4)]),(8,[(3,1,4)]),(8,[(3,3,4)]),(7,[(1,2,4),(2,3,4)]),(8,[(0,1,4)]),(7,[(2,2,4),(2,3,4)]),(8,[(0,0,1)]),(5,[(0,2,3),(3,0,1)]),(7,[(0,0,2),(2,3,4)]),(7,[(2,3,4),(2,0,2)]),(8,[(2,0,1)]),(8,[(0,1,3)]),(8,[(3,1,3)]),(5,[(1,0,2)]),(7,[(0,2,4),(3,5,0)]),(31,[]),(7,[(0,2,4),(3,5,3)]),(7,[(0,2,4),(3,5,1)]),(5,[(0,0,2)]),(15,[]),(7,[(1,2,4),(0,5,0)]),(23,[]),(7,[(3,2,4),(3,5,0)]),(7,[(3,2,4),(3,5,3)]),(5,[(2,0,2)]),(7,[(2,2,4),(3,5,0)]),(7,[(0,0,2),(1,5,4)]),(8,[(2,0,1),(1,5,4)]),(7,[(2,0,2),(1,5,4)]),(6,[(3,0,2)]),(2,[]),(5,[(3,0,2)]),(7,[(0,0,4)]),(7,[(2,0,4)]),(16,[]),(5,[]),(7,[(0,2,4)]),(7,[(1,2,4)]),(11,[]),(7,[(3,2,4)]),(7,[(2,2,4)]),(19,[(3,0,2)]),(7,[(0,0,2)]),(7,[(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,12,14,15,17,21,23,24,26,29,33,37,38,40,44,45,46,49,51,54,56,59,62,63],[1,2,4,5,6,7,16,18,22,28,30,32,34,35,36,39,42,43,47,48,50,52,58,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,4096,16384,32768,131072,2097152,8388608,16777216,67108864,536870912,8589934592,137438953472,274877906944,1099511627776,17592186044416,35184372088832,70368744177664,562949953421312,2251799813685248,18014398509481984,72057594037927936,576460752303423488,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [2,4,16,32,64,128,65536,262144,4194304,268435456,1073741824,4294967296,17179869184,34359738368,68719476736,549755813888,4398046511104,8796093022208,140737488355328,281474976710656,1125899906842624,4503599627370496,288230376151711744,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 175 175 16777215 25 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[21,26,31,0,12,63,25,18,59,108,28,65,8,114,74,37],[9,10,14,7,6,51,150,115,39,64,16,66,61,52,43,23],[112,42,13,60,47,132,33,75,113,130,125,76,116,165,93,79],[104,137,142,19,100,123,135,40,111,131,166,5,182,81,96,129],[175,176,179,32,44,67,94,102,134,143,53,141,24,69,110,121],[140,177,184,22,72,99,118,136,181,183,185,186,187,196,199,208],[212,213,49,95,1,180,190,194,198,216,57,122,139,146,171,178],[189,191,192,195,200,202,207,209,30,221,223,251,101,105,144,164],[2,4,11,197,201,203,204,205,206,210,215,222,225,226,227,45],[253,254,255,256,50,260,261,167,168,170,20,188,193,214,217,218],[219,224,230,231,232,238,240,241,242,243,245,249,250,257,258,259],[271,97,106,145,154,160,27,211,220,228,229,233,234,235,239,244],[246,247,248,252,54,263,265,327,127,149,152,159,163,173,3,29],[38,236,237,55,262,264,266,83,270,84,293,90,91,316,98,107],[109,147,148,158,162,174,17,56,78,267,268,269,272,273,274,275],[276,277,85,86,283,284,87,291,292,294,295,296,303,304,306,307],[308,309,311,312,313,314,315,318,319,320,321]]
def stop_d_4 : List (List Nat) := [[w266,w4,w267,w268,w39],[w244,w4,w269,w39,w270],[w4,w271,w5,w269,w39],[w4,w271,w268,w269,w39],[w272,w4,w267,w268,w39],[w273,w4,w269,w39,w270],[w4,w274,w271,w268,w39],[w75,w245,w271,w268,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 8 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w4,w29,w275,w268,w23,w39],[w4,w245,w275,w268,w23,w39],[w4,w275,w268,w276,w23,w39],[w3,w4,w275,w268,w277,w39],[w278,w3,w4,w275,w268,w39],[w278,w33,w4,w276,w39,w270],[w33,w279,w4,w268,w23,w39],[w273,w4,w267,w5,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w266,w4,w267,w5,w39,w270],[w244,w4,w267,w268,w39,w270],[w280,w244,w4,w267,w39,w270],[w281,w266,w4,w268,w23,w39],[w266,w4,w245,w268,w23,w39],[w244,w75,w245,w5,w23,w270],[w3,w266,w4,w282,w23,w39],[w3,w283,w4,w5,w23,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 4 [89017749140751]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w3,w284,w266,w4,w5,w39],[w3,w285,w4,w5,w23,w39],[w3,w273,w4,w286,w23,w39],[w3,w266,w4,w268,w23,w39],[w28,w266,w4,w268,w23,w39],[w266,w4,w29,w268,w23,w39],[w3,w266,w4,w286,w23,w39],[w278,w3,w266,w4,w5,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w266,w4,w268,w276,w23,w39],[w287,w266,w4,w268,w23,w39],[w3,w266,w4,w268,w277,w39],[w278,w3,w266,w4,w268,w39],[w3,w266,w4,w288,w23,w39],[w287,w244,w4,w277,w39,w270],[w244,w4,w289,w268,w23,w39],[w3,w290,w4,w268,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w279,w244,w4,w268,w23,w39],[w3,w291,w4,w268,w23,w39],[w4,w267,w271,w268,w5,w39],[w4,w267,w271,w268,w39],[w3,w4,w5,w269,w39,w270],[w280,w3,w4,w267,w268,w39],[w273,w4,w267,w268,w39,w270],[w3,w4,w268,w269,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 14 [6121587693981753843,17658396397220787727,1140469666]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w272,w4,w267,w5,w39,w270],[w280,w272,w4,w267,w39,w270],[w280,w3,w4,w267,w292,w270],[w3,w4,w293,w268,w277,w39],[w278,w3,w4,w293,w268,w39],[w4,w271,w268,w169,w23,w39],[w4,w271,w268,w294,w23,w39],[w281,w4,w271,w268,w277,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 7 [17298155691268175631,859988]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w278,w281,w4,w271,w268,w39],[w3,w4,w274,w5,w39,w270],[w3,w295,w4,w268,w23,w39],[w281,w272,w4,w268,w23,w39],[w3,w268,w169,w277,w39,w270],[w3,w4,w274,w268,w39,w270],[w3,w296,w4,w268,w39,w270],[w278,w3,w268,w169,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 3 [56362071375]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w297,w278,w3,w4,w268,w39],[w3,w4,w268,w277,w39,w298],[w278,w3,w4,w268,w39,w298],[w3,w4,w299,w277,w39,w270],[w3,w4,w300,w277,w39,w270],[w3,w301,w268,w277,w39,w270],[w278,w3,w301,w268,w39,w270],[w4,w245,w271,w268,w23,w67]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 1 [15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w4,w271,w268,w302,w23,w39],[w4,w245,w271,w268,w277,w39],[w278,w4,w245,w271,w268,w39],[w4,w245,w271,w268,w23,w303],[w52,w4,w245,w271,w268,w23],[w75,w245,w271,w5,w23,w270],[w3,w4,w304,w268,w23,w39],[w3,w305,w4,w268,w277,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 4 [72763808667]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w278,w3,w305,w4,w268,w39],[w3,w305,w4,w268,w23,w303],[w272,w4,w245,w268,w23,w39],[w3,w4,w306,w268,w23,w39],[w278,w3,w4,w302,w39,w270],[w278,w307,w3,w4,w39,w270],[w3,w75,w245,w268,w23,w270],[w280,w3,w75,w245,w23,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 3 [1112243]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w308,w4,w271,w268,w23,w39],[w3,w4,w309,w268,w23,w39],[w3,w134,w271,w268,w23,w39],[w278,w3,w134,w268,w39,w270],[w130,w4,w271,w268,w23,w39],[w3,w4,w310,w268,w23,w39],[w4,w268,w59,w311,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 8) (nx := stop_x_4) (decHints stop_P 1 [3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 87 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w280,w238,w312,w4,w23,w39,w270],[w2,w3,w273,w4,w23,w39,w270],[w2,w3,w266,w4,w23,w39,w270],[w4,w29,w275,w5,w23,w39,w270],[w4,w245,w275,w5,w23,w39,w270],[w3,w4,w275,w268,w5,w23,w39],[w3,w4,w275,w268,w23,w39],[w33,w4,w245,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 27 [5722726807561630491,13046764754464518583,8970119544103985398,26028864575]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w280,w33,w4,w245,w23,w39,w270],[w52,w33,w4,w245,w5,w23,w270],[w33,w4,w268,w276,w23,w39,w270],[w278,w33,w3,w4,w268,w39,w270],[w313,w33,w3,w4,w268,w23,w39],[w33,w279,w4,w5,w23,w39,w270],[w244,w4,w267,w5,w39,w270],[w281,w273,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 28 [13384417578080149371,12669179698323878137,16280811133768290811,18401697040704568187,285155185]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w281,w266,w4,w5,w23,w39,w270],[w281,w244,w4,w268,w23,w39,w270],[w280,w281,w244,w4,w23,w39,w270],[w314,w3,w244,w4,w23,w39,w270],[w244,w4,w245,w5,w23,w315,w270],[w273,w4,w245,w5,w23,w39,w270],[w266,w4,w245,w5,w23,w39,w270],[w244,w4,w245,w5,w23,w67,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 10 [13771729445922733599,558097172405]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w244,w4,w245,w268,w23,w39,w270],[w280,w244,w4,w245,w23,w39,w270],[w52,w244,w4,w245,w5,w23,w270],[w3,w266,w4,w5,w23,w39,w316],[w3,w244,w4,w268,w23,w39,w316],[w3,w244,w4,w282,w23,w39,w270],[w3,w266,w4,w271,w5,w23,w39],[w3,w244,w4,w271,w268,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 13 [6571232613614424819,13341406527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w3,w317,w4,w5,w23,w315,w270],[w308,w244,w4,w5,w23,w39,w270],[w318,w3,w319,w4,w5,w23,w270],[w244,w4,w5,w276,w23,w39,w270],[w3,w284,w244,w4,w5,w39,w270],[w3,w273,w4,w5,w23,w39,w320],[w3,w266,w273,w4,w5,w23,w39],[w273,w4,w5,w276,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 12 [17374706272396753711,411586077970734947]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w28,w273,w4,w5,w23,w39,w270],[w273,w4,w29,w5,w23,w39,w270],[w3,w273,w4,w5,w321,w39,w270],[w3,w284,w273,w4,w5,w39,w270],[w3,w273,w4,w0,w23,w39,w270],[w280,w3,w273,w4,w23,w39,w270],[w3,w244,w4,w268,w23,w39,w320],[w322,w244,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 10 [3391760373844500838,1468]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w323,w3,w266,w4,w5,w23,w39],[w3,w266,w244,w4,w268,w23,w39],[w28,w266,w4,w5,w23,w39,w270],[w266,w4,w29,w5,w23,w39,w270],[w280,w3,w266,w4,w23,w39,w270],[w3,w266,w4,w0,w23,w39,w270],[w3,w266,w4,w268,w5,w23,w39],[w3,w266,w4,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 10 [18171781471072941887,16424065924]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w3,w266,w4,w268,w23,w39],[w324,w3,w266,w4,w5,w23,w39],[w3,w266,w4,w5,w325,w23,w39],[w326,w3,w266,w4,w5,w23,w39],[w3,w327,w4,w5,w23,w39,w270],[w3,w244,w4,w328,w23,w39,w270],[w244,w4,w268,w276,w23,w39,w270],[w287,w244,w4,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 27 [4581272632241651507,14141833975398605560,11886902646555342791,3183721602560435]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w278,w3,w244,w4,w268,w39,w270],[w3,w244,w4,w268,w23,w39,w329],[w313,w3,w244,w4,w268,w23,w39],[w244,w4,w289,w5,w23,w39,w270],[w3,w330,w4,w5,w23,w39,w270],[w3,w290,w4,w5,w23,w39,w270],[w3,w331,w244,w5,w23,w39,w270],[w3,w244,w4,w332,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 13 [14645615071350898587,489622811201335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w3,w333,w4,w5,w23,w39,w270],[w3,w334,w4,w5,w23,w39,w270],[w3,w244,w4,w335,w23,w39,w270],[w279,w244,w4,w5,w23,w39,w270],[w3,w336,w4,w5,w23,w39,w270],[w3,w291,w4,w5,w23,w39,w270],[w3,w337,w4,w268,w23,w39,w270],[w280,w3,w337,w4,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 10 [17416597548247757235,66]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w4,w267,w271,w5,w39,w270],[w101,w3,w4,w267,w5,w270],[w3,w4,w267,w268,w5,w39,w270],[w3,w4,w267,w268,w39,w270],[w280,w3,w4,w267,w5,w39,w270],[w280,w3,w4,w267,w39,w270],[w3,w4,w293,w268,w5,w23,w39],[w3,w4,w293,w268,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 89 [7744919855369780091,17779155211081807007,12838987911498787812,5733919257925054695,14410462666381397878,7738018368357880561,7726480618455715646,7733516255260373615,7719768855552179307,18101927048960474911,2191900679201010991,12979619777598518863,8018361932115554785,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w281,w4,w271,w268,w5,w23,w39],[w281,w4,w271,w268,w23,w39],[w3,w338,w4,w5,w23,w270],[w3,w4,w339,w5,w23,w39,w270],[w281,w4,w340,w5,w23,w39,w270],[w3,w341,w4,w5,w23,w39,w270],[w3,w4,w5,w294,w23,w39,w270],[w281,w3,w4,w5,w277,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 43 [13708758579856981055,71977047552225766,12686427970190426127,17472560243259964167,12712288867696779008,442219753825]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w280,w281,w3,w4,w268,w23,w39],[w3,w4,w268,w294,w23,w39,w270],[w3,w336,w4,w268,w23,w39,w270],[w281,w273,w4,w268,w23,w39,w270],[w281,w3,w4,w268,w277,w39,w270],[w278,w281,w3,w4,w268,w39,w270],[w342,w281,w3,w4,w268,w23,w39],[w3,w295,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 38 [13055738359834423647,1099752974686876854,9170277732581327608,17874778057819486654,16087174476599368566,1508474046752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w281,w272,w4,w5,w23,w39,w270],[w280,w3,w295,w4,w23,w39,w270],[w280,w281,w272,w4,w23,w39,w270],[w280,w281,w3,w4,w23,w292,w270],[w3,w4,w271,w268,w23,w39,w162],[w3,w4,w343,w268,w23,w39,w270],[w278,w3,w4,w5,w39,w162,w270],[w3,w4,w268,w277,w39,w162,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 19 [13704213909725380431,13245005931033853149,2192111607855041]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w278,w3,w4,w268,w39,w162,w270],[w344,w3,w4,w268,w23,w162,w270],[w3,w4,w345,w268,w23,w39,w270],[w346,w3,w4,w268,w23,w39,w270],[w3,w4,w268,w72,w23,w162,w270],[w280,w3,w4,w72,w23,w162,w270],[w3,w4,w300,w5,w23,w39,w270],[w3,w4,w347,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 14 [13169853586206125979,259511752241]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w3,w4,w268,w5,w23,w39,w298],[w3,w4,w268,w23,w39,w298],[w3,w4,w5,w299,w23,w39,w270],[w348,w278,w3,w4,w5,w39,w270],[w3,w4,w268,w299,w23,w39,w270],[w3,w4,w300,w268,w23,w39,w270],[w348,w3,w4,w268,w277,w39,w270],[w348,w278,w3,w4,w268,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 34 [2169410434684891964,1980594568492022127,17782479909564250383,10878922702559026984,150583199]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w314,w3,w4,w48,w23,w39,w270],[w52,w3,w4,w245,w5,w349,w270],[w350,w4,w245,w5,w23,w39,w270],[w52,w351,w4,w245,w5,w23,w270],[w3,w305,w4,w271,w5,w23,w39],[w3,w4,w245,w271,w268,w23,w39],[w4,w245,w271,w5,w23,w67,w270],[w352,w4,w245,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 10 [13241065265256140411,175046909]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w4,w245,w271,w268,w5,w23,w39],[w4,w245,w271,w268,w23,w39],[w52,w4,w245,w271,w5,w23,w270],[w3,w4,w245,w268,w23,w67,w270],[w280,w3,w4,w245,w23,w67,w270],[w307,w3,w4,w5,w23,w39,w270],[w3,w4,w304,w5,w23,w39,w270],[w314,w3,w4,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 41 [13815477355182874395,5763476370244035005,8049892653162096309,8018938893455578876,2405057999024400126,213623807998424819]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w280,w314,w3,w4,w23,w39,w270],[w3,w305,w4,w268,w5,w23,w39],[w3,w305,w4,w268,w23,w39],[w4,w340,w245,w5,w23,w39,w270],[w353,w3,w4,w5,w23,w39,w270],[w3,w4,w354,w5,w23,w39,w270],[w3,w4,w5,w302,w23,w39,w270],[w3,w4,w245,w5,w277,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 27 [17608930348672530255,10311865751532502085,12684303944844798197,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w280,w3,w4,w245,w268,w23,w39],[w355,w4,w245,w268,w23,w39,w270],[w273,w4,w245,w268,w23,w39,w270],[w3,w4,w268,w302,w23,w39,w270],[w307,w3,w4,w268,w23,w39,w270],[w3,w4,w245,w268,w277,w39,w270],[w278,w3,w4,w245,w268,w39,w270],[w3,w4,w245,w268,w23,w303,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 30 [3407924147128889471,3521588066940155057,17910805782586148016,9867474499510705078,2128478261907355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w52,w3,w4,w245,w268,w23,w270],[w342,w3,w4,w245,w268,w23,w39],[w272,w4,w245,w5,w23,w39,w270],[w3,w4,w306,w5,w23,w39,w270],[w280,w272,w4,w245,w23,w39,w270],[w280,w356,w4,w245,w23,w39,w270],[w280,w3,w4,w306,w23,w39,w270],[w52,w280,w3,w4,w245,w23,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 17 [573042650360771935,10022746711178295216,6682447]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w3,w75,w245,w5,w23,w270],[w3,w4,w357,w268,w23,w39,w270],[w3,w4,w268,w358,w23,w39,w270],[w3,w4,w268,w359,w23,w39,w270],[w33,w308,w4,w5,w23,w39,w270],[w351,w308,w4,w5,w23,w39,w270],[w308,w4,w271,w5,w23,w39,w270],[w3,w360,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 22 [2634459717429066528,13169007728512685552,530259751357]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w3,w4,w309,w5,w23,w39,w270],[w3,w308,w4,w268,w23,w39,w270],[w280,w3,w308,w4,w23,w39,w270],[w3,w134,w271,w5,w23,w39,w270],[w3,w134,w268,w23,w39,w270],[w3,w4,w268,w23,w361,w39,w270],[w280,w3,w4,w23,w361,w39,w270],[w33,w130,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 23 [17897176770086405619,17633615036733688725,13973178154786478887,130136007]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w130,w244,w4,w5,w23,w39,w270],[w351,w130,w4,w5,w23,w39,w270],[w130,w4,w271,w5,w23,w39,w270],[w362,w3,w4,w5,w23,w39,w270],[w3,w363,w4,w5,w23,w39,w270],[w3,w364,w4,w5,w23,w39,w270],[w3,w4,w310,w5,w23,w39,w270],[w3,w130,w4,w268,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 13 [18041164683314459059,182457604714311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w280,w3,w130,w4,w23,w39,w270],[w365,w366,w4,w6,w367,w39],[w365,w366,w4,w368,w6,w39],[w365,w366,w4,w6,w23,w303],[w369,w4,w5,w59,w23,w39,w270],[w4,w5,w59,w311,w23,w39,w270],[w370,w4,w268,w59,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 87) (nx := stop_x_5) (decHints stop_P 47 [1021456132893882719,11021092854900521359,17361625942466820495,14749056718136610348,15842523238767757810,14569390049452633132,13112148902684126642]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 199 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w238,w312,w4,w5,w23,w39,w270],[w2,w4,w357,w6,w23,w39,w270],[w2,w3,w244,w4,w23,w39,w270],[w3,w4,w275,w5,w23,w39,w270],[w33,w4,w245,w5,w23,w39,w270],[w33,w3,w4,w268,w23,w39,w270],[w313,w33,w3,w4,w5,w23,w39,w270],[w281,w244,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 217 [16180430708565024768,16361001584685167041,16956326112408181767,10109455266493431984,16369542506048700602,5167796161185985971,2261070903844599732,8192922058357699654,13236562501806866295,12913705939985557425,7756033577285936662,2050898008827411743,14065277884678801623,2081209551552777713,13166589697364014879,13164554020304511414,13164269885670016180,7778269306402099702,5379187676524790891,1130424357265551407,17828749474667103991,8448741869175936013,7204403707960327053,103428825971260283]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w3,w244,w4,w5,w23,w39,w162,w270],[w3,w244,w4,w245,w5,w23,w39,w270],[w244,w4,w245,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w270,w316],[w3,w244,w4,w271,w5,w23,w39,w270],[w3,w317,w244,w4,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w315,w270],[w318,w3,w244,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 89 [2842646783127652567,3475878189760381699,5702393650579732272,10219505449489191128,3672544069517390733,2448338735125289279,12907865965639709107,490135256445164337,810427497802103855,882426013459563250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w3,w319,w244,w4,w5,w23,w39,w270],[w3,w273,w244,w4,w5,w23,w39,w270],[w3,w273,w4,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w270,w320],[w323,w3,w244,w4,w5,w23,w39,w270],[w3,w266,w244,w4,w5,w23,w39,w270],[w3,w266,w4,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w67,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 117 [7718014158471466295,4674563743435966452,5722785545044567805,411428605263864575,1244953265883409259,6986613383159029762,4601255729806438943,4547427200756216702,7421720405208166847,7740482675364967195,18032277626171027807,3701738352357651396,2447195262042923379,17901657883546877567,15551758059896528790,1281033408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w71,w244,w4,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w270,w371],[w3,w372,w244,w4,w5,w23,w39,w270],[w3,w244,w4,w268,w23,w39,w270],[w3,w244,w4,w5,w23,w373,w39,w270],[w3,w244,w4,w5,w23,w39,w270,w329],[w374,w3,w244,w4,w5,w23,w39,w270],[w313,w3,w244,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 99 [15758283121343650007,13068098800960516528,11491250635923487575,11885896016627134327,16264505908761148751,18141823917460056944,17829582638038269729,4914334241874738054,15489889801876208495,8067910973680369263,4003448731301271803,14339374330773237887]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w3,w4,w29,w5,w23,w39,w162,w270],[w3,w4,w29,w5,w23,w39,w67,w270],[w3,w337,w4,w5,w23,w39,w270],[w3,w4,w267,w5,w39,w270],[w3,w4,w293,w5,w23,w39,w270],[w281,w4,w271,w5,w23,w39,w270],[w101,w281,w3,w4,w5,w23,w270],[w281,w3,w4,w5,w23,w231,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 193 [14244909900119806896,8878702901850210660,356403539055092603,6193056107616738075,4552701488055940703,13970577209495615269,6862213951228528564,4263186441963260968,5185532903012430395,1949283979865303647,17359038691241587120,2427917483322848004,2480194328811233058,17626938809721884151,69726293066758005,8574972106917785615,17847883433426467471,17328444140823228600,8900786667721227040,2234049364463056816,1058200361143200984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w375,w281,w3,w4,w5,w23,w39,w270],[w281,w3,w4,w268,w5,w23,w39,w270],[w281,w3,w4,w268,w23,w39,w270],[w280,w281,w3,w4,w5,w23,w39,w270],[w280,w281,w3,w4,w23,w39,w270],[w342,w281,w3,w4,w5,w23,w39,w270],[w3,w4,w271,w5,w23,w39,w162,w270],[w3,w4,w265,w5,w23,w39,w162,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 155 [17494779646261525238,9170840890653340171,17816077067305218482,17777032320753967016,12880131227150753737,7725916430885209782,11487392982872320956,13021793007318988473,15780877044372661940,17777596137699852251,16078801875916020587,5070828243538442001,1287806838413636735,11609706689160244024,8932525599188418555,17374723828406990783,7740310189156035493,9363237289103636671,13769291808278276127,11236956175875505014,1094785820]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w3,w4,w343,w5,w23,w39,w270],[w3,w4,w268,w5,w23,w39,w162,w270],[w3,w4,w268,w23,w39,w162,w270],[w280,w3,w4,w23,w39,w162,w270],[w3,w4,w5,w72,w23,w162,w270],[w3,w4,w5,w325,w23,w39,w162,w270],[w3,w4,w5,w23,w39,w376,w270],[w3,w4,w347,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 204 [144146095251599388,1953185855931048238,15068467963382136940,3797567965600269232,16480568500484250476,11302710823013891008,1287831424349812527,2157261464445984254,17633494841751718674,13242769056916786123,13898591980566856884,17633499933099013303,5425706214911315131,15850805141750464303,12803985203622125387,13763563559223149745,11173455278068784124,2025530988073844764,7010779934647648258,3977249315099777889,222472081848336503,271278937785474864,7138288]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w3,w4,w5,w23,w39,w298,w270],[w348,w3,w4,w265,w5,w23,w39,w270],[w348,w3,w4,w268,w5,w23,w39,w270],[w348,w3,w4,w268,w23,w39,w270],[w348,w280,w3,w4,w23,w39,w270],[w348,w3,w4,w5,w325,w23,w39,w270],[w3,w4,w245,w5,w48,w23,w39,w270],[w3,w4,w245,w5,w23,w349,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 146 [12689867334801817607,5475237276514451457,12953414751386644687,11462859042370624257,17524842739779362574,7827852035323010027,2158559715205540683,9292127505984998322,12740484656585711179,13165346307519593910,2440900549160055997,12919538917640025806,17601396378225129140,7803413359139638033,5434520161055624044,4094064194502311727,17394609715319873999,556]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w351,w4,w245,w5,w23,w39,w270],[w3,w4,w245,w271,w5,w23,w39,w270],[w4,w245,w271,w5,w23,w39,w270],[w3,w4,w245,w5,w23,w67,w270],[w314,w3,w4,w5,w23,w39,w270],[w3,w305,w4,w5,w23,w39,w270],[w3,w4,w245,w5,w23,w231,w39,w270],[w375,w3,w4,w245,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 178 [8070786842981015799,13220405625325779963,8385488040457384369,14925013766031219495,7853377006633029109,18424241584868424699,17451443174936115017,13244936330572161821,2174623797710079,2336514641987710843,13617424816519455264,12803587552547177250,3609178950053727735,4454937380305153827,3030818079226264895,1081339019263790878,17328579251837588475,2427917483332285226,13821542776649546530,17524108811170623423,2316613953800778781]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w3,w4,w245,w268,w5,w23,w39,w270],[w3,w4,w245,w268,w23,w39,w270],[w280,w3,w4,w245,w5,w23,w39,w270],[w280,w3,w4,w245,w23,w39,w270],[w52,w3,w4,w245,w5,w23,w270],[w342,w3,w4,w245,w5,w23,w39,w270],[w164,w3,w4,w23,w39,w270],[w3,w97,w4,w5,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 252 [16080048812249260791,2003243372267906369,6902032521028828879,2159548448620889588,14986848486346681236,8283447029759016885,11825885057614858959,7746459965447069628,14986778953786375275,16437572674341051903,18155168965196550076,3969111622243340767,4591771534744506847,5899492439786249459,18144035307863007028,13165348497952648970,17969164145727094708,13165905308523690940,8243027677241520575,17438162324498276098,3012693686568439665,5899702446399562240,2019052933204746086,10055165779738921898,13308704041766879266,10016658428247671336,2932654925882073600,2019916117992145547,6469915378665032587,2440986191500152801,144775692988797440]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w3,w366,w4,w5,w23,w39],[w3,w4,w357,w5,w23,w39,w270],[w3,w4,w5,w358,w23,w39,w270],[w3,w4,w5,w359,w23,w39,w270],[w3,w308,w4,w5,w23,w39,w270],[w3,w134,w5,w23,w39,w270],[w3,w377,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 230 [2063141970491589916,16509635483590761514,152561636981120035,2494039963501461660,3803127295853650432,5489891340418155056,14895745785754557211,409927819867570369,222472350587548419,6566383960947629104,17294670300662400439,5489891340431631645,5899441179417320219,15356707732967146235,2536564529427081200,12807764409098311265,2157331831932132849,16167548119642996758,13681977578103289777,16911968638982816234,12698729143725661697,1144007440461596136,137559397743323312,8055065374]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w3,w4,w5,w23,w361,w39,w270],[w3,w4,w5,w23,w175,w39,w270],[w3,w130,w4,w5,w23,w39,w270],[w3,w75,w5,w23,w39,w270],[w3,w61,w5,w23,w39,w270],[w365,w366,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 259 [12779828304322624031,7052432635934290373,1953541917588723221,8864686446225341467,13236114743155890096,12755907315795983166,1707341145467520615,1684873365295207665,5699694416069783553,17526428510557627825,7052397744209638941,7052374053296910780,12347481885938949630,16077850811743015198,152579091663484753,18064501200847241758,16068878817520692160,13979210494121805664,2306424719871443433,10060068637229584864,5788539081346900254,11253406724917359045,3170537171478301128,3194646794310890418,11730236924595867355,3056486576212524]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w365,w366,w4,w6,w23,w39],[w378,w366,w4,w6,w23,w39],[w98,w4,w5,w6,w23,w270],[w370,w4,w5,w59,w23,w39,w270],[w379,w4,w5,w59,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 156 [3180934202155447717,17492106159341093455,2818687924649975754,13669935313274780891,15803673930659487325,2223473876687772501,13532135720147345999,18327937643366305213,13776496965165453068,1512663838660689855,9359920952392974826,2488281728612474910,8205359832511672832,8205407941515999908,13979879383082989477,5400461702207078176,17631442969592029407,37705369461367]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w4,w5,w380,w23,w39,w270],[w381,w4,w5,w23,w39,w270],[w4,w5,w382,w23,w39,w270],[w383,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 199) (nx := stop_x_6) (decHints stop_P 161 [2449999635229450720,9719828400964096,2442956516495605330,6558841946920986670,2201662214218210928,16725811927467774432,2441332603110907393,2306439021407896064,6778453038829802469,1290023669745123842,2441265466532954654,13065505614465991168,2209191646388]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 102 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w2,w7,w4,w6,w23,w39,w270],[w238,w7,w4,w5,w23,w39,w270],[w238,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 115 [4490616725366787595,16165917284380970507,2184773716219534995,16357132876861277673,4828389994880048708,16430225798320414814,16167432156977782273,8206735229153119537,16437634717655043840,2176838882774298113,1348138468]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w5,w6,w23,w39,w254,w270],[w3,w7,w4,w5,w23,w39,w270],[w384,w2,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 176 [15267214831425445856,2237928988074630844,15037519203086052867,15604354640307467725,13098068606850641420,12686687434370241716,914332283292059074,58707257582420171,135985750752510435,12689892524056527939,7941500075908150529,998264534150159925,16112063675306445824,773126846715438448,732603163547050432,770308752031820298,11596419791787]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w4,w5,w6,w23,w39,w51,w270],[w113,w2,w4,w5,w6,w23,w39,w270],[w2,w3,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 207 [11664335129529049056,16185950513624304140,13021536046205153442,17343911662232510660,12720150998901880589,14174153787913732101,12686687434370129669,25981475949364674,16782948892979292,10415702032692937759,13835316629577141705,11664503096172268968,14114539661624577184,3476275025520309160,11664388435504030788,12257526168059607867,8871605415699946875,3472345111687991040,6789089006383785006,17836560607343408,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w2,w4,w5,w6,w23,w39,w67,w270],[w2,w71,w4,w5,w6,w23,w39,w270],[w89,w2,w4,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 180 [9861935472208511211,792831105765617162,764940878262349824,49552106883506411,15860834208591175435,809286759052478729,3009028502323376,156142411250990108,774896280168770078,130794604720074912,22566376809263327,16069033952436936875,2206165947763437168,10092016841399471627,17924506699916022266,137709491577211608,15634561855735851358,8059263263]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w33,w3,w4,w5,w23,w39,w270],[w3,w244,w4,w5,w23,w39,w270],[w28,w3,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 221 [4915452146439648051,8338140963746899044,3591467043690847095,3595967016042645310,12086108510174176286,2044143726820254587,8290578477755604075,2269285419969299171,12912685408717369847,7233981905336905941,17344189358318579524,17418849234446138211,7057953726181350275,12195645741106962916,17718320069503498575,1253809735643910052,3761706390145499359,1241604882974512708,16447417941191496113,2180843597289569891,4748516508856689126,11180663668363008814]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w3,w4,w29,w5,w23,w39,w270],[w281,w3,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 177 [2514721898657877740,7375601394057902911,2901147272964097457,1591534509327916699,1950534801191669777,16581771910704949681,8574864353225008657,1352196108191985133,4283737921240065650,18192229083912451954,2305966323933442791,554640977073206247,8865248069545900834,18315893403294836466,12889960691329100598,539852582]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w3,w4,w5,w23,w39,w162,w270],[w348,w3,w4,w5,w23,w39,w270],[w3,w4,w245,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 243 [17815252899572681408,4572480748218511539,6853921936382881294,220464373678982080,17781535902668354304,6922138261455761445,1116714602889203327,70931724699283483,1180048726202265648,8102124095442891744,17298291115093581918,10306753693428235414,7634129309913101489,260317434891068,17506044941088813303,12938683880804853670,25679105995009919,724844309111571890,1085279803220095010,1362043888041933610,1962227103253553762,2706653421539406258,9222241158922444802,18096031690755545072,33720562]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w3,w45,w4,w5,w23,w39,w270],[w3,w25,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 154 [1075331227941604849,7358489402946773476,76949751895114822,5310055198445601041,2189277321957205534,6926577897176675044,5206433528977709926,7358489402946020894,76949751895114822,11173906880291647761,698093135982584292,2189282249025906331,8629857889]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w3,w77,w4,w5,w23,w39,w270],[w3,w4,w5,w23,w39,w67,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 182 [10055161434132449984,2026620086299364138,3617234934298942620,171811894877092352,2427915188712924657,2305995843308945435,12849860602211862704,10060068865364338872,183284955347041061,15201828763355639810,8130953222274136187,1115658485837596080,17501247125252800013,16992359635740536965,73747741197462429,1949231110267177430,432]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w101,w3,w4,w5,w23,w39,w270],[w3,w71,w4,w5,w23,w39,w270],[w3,w4,w385,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 238 [1198010500252548352,5772209219475365984,3387244197756668608,9232344415546449414,577961262299865118,2307444388273448990,2535433868225265755,1115550341331594155,2523055929530761468,12826288186483351555,2306031154579512067,12334268174242417328,18067350722952831659,3076709710244588480,4262643540186026016,2026622161294408487,9167923751126991071,2306439227501125635,4918778602195521008,2428482202027443782,4554036829312989979,138074660401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w89,w3,w4,w5,w23,w39,w270],[w3,w4,w5,w72,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 146 [11957866732267761664,5063809885640454880,5904248805544440628,2242231743747719664,3329813920040759781,2163386014412783152,1664536432953527933,16839999159217036897,16578033528438070849,4943555668159249185,16472810922607658036,12761813421278519649,2208659742313]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w52,w3,w4,w5,w23,w39,w270],[w43,w4,w5,w23,w39,w270],[w4,w5,w6,w23,w39,w57,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 219 [10304765298144309521,4914610563149995547,11173906880291530262,583729512767728,2390956084574225650,5310557729765466592,6623774843162990110,10443855362944951734,698867313291828891,6800968267453294235,144396669730533531,14042261777453621790,991381814256926397,13885160648433672704,2416205177710097861,15403913815087587840,12831073174843095513,6638606573636362514,3574284765233184]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w4,w5,w6,w23,w39,w79,w270],[w25,w4,w5,w6,w23,w39,w67,w270],[w164,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 291 [9042384180484064,17350996203129667627,3598974245595581584,5425531726491287728,2449964597201951756,17632918301761886983,2383162939471434128,6638341177143820587,10284211676031691952,1159686035284752557,10003251421343035435,13988745591723657373,4679251960418767005,397073416205697280,13405961548077217008,1907938159501127168,12698808557886974859,6680395131079297792,12252781703357049547,15731164622587890336,10042336300794292403,10024453891037038776,4443000411418786363,6142130338983152523,13309697297190239037,15107]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w164,w4,w6,w23,w39,w270],[w192,w4,w5,w23,w39,w270],[w97,w4,w5,w6,w39,w270],[w366,w4,w5,w6,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 245 [13441096046209731232,9197855118739091459,9259495339532827912,16674678979449568,6717963523585293627,13212378233183647832,33169547699136261,9259577443532363579,12683186070449312480,267594352533924595,9296467825512534960,1418917013333573889,17330687196990670872,18051259659050180482,6318403989272771202,6161755177498423205,16929124458764154927,12751292486483861423,11574315914523870677,9256580651158581488,9645216142724292736,12752095242430200744,64872179761211]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w77,w4,w5,w6,w23,w67,w270],[w52,w77,w4,w5,w6,w23,w270],[w101,w4,w5,w6,w23,w67,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 156 [2206939605489446880,2589603337571533288,16149488115019305440,144680337589534753,2440986335686475808,3099074686548443648,188590433958539819,13603330269825073664,14465157283825027880,14711215752986818745,16180070834660744396,909949260403879983,16741369976742347240,9247214624884002561,8055063008]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w4,w357,w5,w6,w23,w39,w270],[w4,w138,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 203 [12698827184625729712,220448715741728222,14042465593790427919,5502005065340169221,3164671451823803483,5479731885719470348,17351442255583875295,877897573047930872,10154342885752746464,5490168040766037483,14893409198498860032,13835141638813765298,720589134713847984,361745957102723242,1905240046559853056,2161922164317192888,14653786956525865740,868219052341635596,11584764095242486240,3209941703734102815,14436337533990177877,1282]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w101,w4,w5,w59,w23,w39,w270],[w4,w5,w59,w23,w39,w270],[w101,w71,w4,w5,w6,w23,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 142 [25803341565043680,16163419422881480832,5899749050349822079,2164753808223417525,16149488115022869685,578069362422882466,8644474742977670664,6449040264303721096,4251523115411668901,9907702577424234327,18306463011590650757,2206922011842755339,137393125772382696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w101,w4,w5,w6,w72,w23,w270],[w101,w52,w4,w5,w6,w23,w270],[w167,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 192 [2197906186232378288,9259542132663484493,593077124060446848,14106314054289590280,6681386894390887347,4340429059662749532,4251400130523577165,3110579975820688188,18303385534333846192,886372389787553029,14174153788208188493,5569628159553209792,265713146277855720,12694241104345717504,14640640194726854914,10090031345093774512,1006769884340391083,13453892694326422473,631136769053427914,528501592239134]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w4,w5,w359,w6,w23,w39,w270],[w386,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 169 [14772057182321950160,991050318280983103,17350909955908042811,16049932626375207728,16131114440408100540,897568582305496464,3164646008296262747,4259843069308578795,13027982219021339659,4309359816720576716,4309139987229522688,12699002908383656704,6565696304822570499,3098761039849042011,196675327034032,215621024929853643,9504035582172242122,16149488113378517022,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w4,w134,w5,w6,w23,w39,w270],[w377,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 155 [747468847505864160,4251591609528917966,193672858726412288,12889314231115059243,4754310402046741260,14605348697142210219,782142787679287989,11465613614594436894,49552300594023088,25620500812152224,4550890171153399,5821760905709027504,14847065496651605216,2162546641612793845,16179384763230292821,2164182530270436945]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w4,w5,w6,w23,w175,w39,w270],[w124,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 195 [12466596610263748272,16747958959676047,1147253165848017672,13885668321057578681,18285652441951026627,5483275332169362228,16707407543907271,13263541780358582075,1734923864253333778,4253649859640013752,14752064719062780971,300182515954931,12707850958130950155,1346623572226830341,12739275982538550017,17861294814142530828,9312971102374403745,9295712336947044376,123009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w4,w75,w5,w6,w23,w39,w270],[w61,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 102) (nx := stop_x_7) (decHints stop_P 192 [11592069772865306897,11167484589638793457,12682321200093900800,1237085477873408773,14640642405108462048,13335065759604214960,11167377992872340250,1926047125678591915,1135184247889195488,1233435106141540377,6565696304822550529,12682441937614385243,193655346366065410,11736469461949145131,72058812182623456,1779290786558742017,10060068865330744203,14537988062422207253,16180053234763764985,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ stop_d_8_12) ++ (stop_d_8_13 ++ (stop_d_8_14 ++ stop_d_8_15))) ++ ((stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18)) ++ (stop_d_8_19 ++ (stop_d_8_20 ++ stop_d_8_21)))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 stop_l_8_12) (LevelN_append stop_l_8_13 (LevelN_append stop_l_8_14 stop_l_8_15))) (LevelN_append (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18)) (LevelN_append stop_l_8_19 (LevelN_append stop_l_8_20 stop_l_8_21)))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 58 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w7,w4,w5,w6,w23,w39,w270],[w2,w4,w5,w6,w23,w39,w270],[w3,w4,w5,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 204 [6561196003814219275,10817379539975778395,4895618444742437785,12739365714485326320,15046615363421839196,5787934893112495360,945353366033116683,1870657463713074432,2097845443707842640,10572649952841946554,1224169496138193195,18210943859326427935,16191864576356829955,11667104738542689698,12992779645368641311,16191653469151754720,4559039105460936337,3680268714878370800,4567770628082626671,3706728445153056503,3424127902105730591,17537933811642217213,12905963796453127060,13122189376622077169,481]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w45,w4,w5,w6,w23,w39,w270],[w25,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 156 [13950194036973833771,17018518442853380334,15343969619435240527,14635777066721280721,16336877119048949717,16335093855859638995,17204281305294778001,10440101066230325941,6594412356853894041,13480033252707108273,13380988046155035640,1099151119492893468,3326802413036507012,16860803672212783864,16335094597066810033,16335698909377478897,13384648283052487377,4057]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w77,w4,w5,w6,w23,w39,w270],[w4,w5,w6,w23,w39,w67,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 232 [49746006577433520,14752963690088872459,18148305649880751037,9417074287661789383,6607058533528579515,18185459827122883515,5745761742347083874,12734785232315090952,14757130905937796875,6862078713459497948,14469148360840693244,6686680839688541116,9643261573165956044,513144069609765765,17355761563470844431,842422653878202434,1147808710323649532,13537218900397990130,2233979165438098176,1139689293777780179,2377568619154767325,15013610132939407597,1139676855945339134,12694972309475167154,1139678227088551170,940983758615219661,6849057008852492124,13]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w101,w4,w5,w6,w23,w39,w270],[w71,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 211 [11578767437197990832,14244986068019184751,195956119790442234,6800170309786982443,12396731981136441547,842314418417746092,12305247104854330927,6890520325662046892,12432376875103675902,6898296735566397454,844522674879459328,4254507139610685445,12949450900948578315,194695681032322053,4308550335088799789,13903157690662908107,909972355550023631,17346709012817358941,2232716635096751923,266873230599659357,18167452672317453232,14100774496063668033,2288380375220859375,15841571836]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w4,w385,w5,w6,w23,w39,w270],[w89,w4,w5,w6,w23,w39,w270],[w4,w5,w6,w72,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 225 [4262089361609964347,2204880553392343995,4545243214662843195,7885023444164356593,10572650295494130523,12772132930559121707,13519255406357820348,4260002691794537995,17561198638892019053,17309004840151235347,139624486435024945,11025357380241436703,3598391545246225081,840751598334162207,139613719272369966,12317435084442343999,16193448091183705611,17302550423686553233,2237081652284432209,13524772519148644613,2174036954469627899,13384649372030909243,16334759915443625945,6592562945433874065,12891503230012456317,13479804455481760185,12818018439934364571,3300431978816187]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w52,w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 58) (nx := stop_x_8) (decHints stop_P 85 [11067297210783695569,13695412320116379833,3151160609610881813,18256690313688174878,5755865172905230825,17577566177651253947,16797911070668790528,16212412399546703826,13695336085653950208,170474615258034]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 13 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w5,w6,w23,w39,w270]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 13) (nx := stop_x_9) (decHints stop_P 47 [2246833736017556751,2279656005923718134,12733279151820050685,17345366622668034229,14631011065967348721,14639815847245225563,132257663787]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16999526611154566912
def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 42) (p2 := 46) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127594__k13

theorem PEqualNP.Outside.V_meta_127594__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16999526611154566912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16999526611154566912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127594__k13.upper, PEqualNP.Outside.V_meta_127594__k13.lower⟩
