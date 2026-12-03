import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133817__k13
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xffff0000ffff0000
def Jb : Nat := 0xcccccccccccccccc
def Jc : Nat := 0xf0f0f0f0f0f0f0f0
def Jd : Nat := 0xff00ff00ff00ff00
def Je : Nat := 0xaaaaaaaaaaaaaaaa
def Jf : Nat := 0xffffaaaaffffaaaa
def Jg : Nat := 0xfcfcfcfcfcfcfcfc
def Jh : Nat := 0xffccffccffccffcc
def Ji : Nat := 0xf000f000f000f000
def Jj : Nat := 0x0000cccc0000cccc
def Jk : Nat := 0xfcccfcccfcccfccc
def Jl : Nat := 0x0f000f000f000f00
def Jm : Nat := 0xfff0fff0fff0fff0
def Jn : Nat := 0x00f000f000f000f0
def Jo : Nat := 0xfffff0f0fffff0f0
def Jp : Nat := 0xffffff00ffffff00
def Jq : Nat := 0xfffff000fffff000
def Jr : Nat := 0x3333222233332222
def Js : Nat := 0x0000fcfc0000fcfc
def Jt : Nat := 0x0000ffcc0000ffcc
def Ju : Nat := 0xffffccccffffcccc
def Jv : Nat := 0xfffcfffcfffcfffc
def Jw : Nat := 0xf0f0a0a0f0f0a0a0
def Jx : Nat := 0xff00aa00ff00aa00
def Jy : Nat := 0x0f0c0f0c0f0c0f0c
def Jz : Nat := 0x00fc00fc00fc00fc
def JA : Nat := 0xcfcccfcccfcccfcc
def JB : Nat := 0xccfcccfcccfcccfc
def JC : Nat := 0x0000fccc0000fccc
def JD : Nat := 0x00ff00aa00ff00aa
def JE : Nat := 0x0f0f0a0a0f0f0a0a
def JF : Nat := 0x3300330033003300
def JG : Nat := 0x0ffc0ffc0ffc0ffc
def JH : Nat := 0x3333303033333030
def JI : Nat := 0x3333330033333300
def JJ : Nat := 0x3030303030303030
def JK : Nat := 0xfffffcfcfffffcfc
def JL : Nat := 0xffffffccffffffcc
def JM : Nat := 0x0cfc0cfc0cfc0cfc
def JN : Nat := 0x0fcc0fcc0fcc0fcc
def JO : Nat := 0x00ff00f000ff00f0
def JP : Nat := 0x0f0f0f000f0f0f00
def JQ : Nat := 0xffff00f0ffff00f0
def JR : Nat := 0xffff0f00ffff0f00
def JS : Nat := 0xaafaaafaaafaaafa
def JT : Nat := 0xafaaafaaafaaafaa
def JU : Nat := 0xf000fcccf000fccc
def JV : Nat := 0xf0ffa0aaf0ffa0aa
def JW : Nat := 0xff0faa0aff0faa0a
def JX : Nat := 0xaafeaafeaafeaafe
def JY : Nat := 0xafaeafaeafaeafae
def JZ : Nat := 0x0000aaaa0000aaaa
def J0 : Nat := 0xfffffcccfffffccc
def J1 : Nat := 0x0ccc0ccc0ccc0ccc
def J2 : Nat := 0xeeeeeeeeeeeeeeee
def J3 : Nat := 0xf3f3f2f2f3f3f2f2
def J4 : Nat := 0xfc00fc00fc00fc00
def J5 : Nat := 0xff33ff22ff33ff22
def J6 : Nat := 0x0c0c0c0c0c0c0c0c
def J7 : Nat := 0x5500550055005500
def J8 : Nat := 0xf0c0f0c0f0c0f0c0
def J9 : Nat := 0xf0f0fcfcf0f0fcfc
def Ka : Nat := 0xff00ffccff00ffcc
def Kb : Nat := 0x0000f0f00000f0f0
def Kc : Nat := 0x0000ff000000ff00
def Kd : Nat := 0xf0f0f000f0f0f000
def Ke : Nat := 0xff00f000ff00f000
def Kf : Nat := 0x0ff00ff00ff00ff0
def Kg : Nat := 0x00cc00cc00cc00cc
def Kh : Nat := 0xffff3030ffff3030
def Ki : Nat := 0xffff3300ffff3300
def Kj : Nat := 0x0033002200330022
def Kk : Nat := 0x0303020203030202
def Kl : Nat := 0x5050505050505050
def Km : Nat := 0xfcfca8a8fcfca8a8
def Kn : Nat := 0xffccaa88ffccaa88
def Ko : Nat := 0xfffffff0fffffff0
def Kp : Nat := 0x0000ccfc0000ccfc
def Kq : Nat := 0x0000cfcc0000cfcc
def Kr : Nat := 0xf0fcf0fcf0fcf0fc
def Ks : Nat := 0xff0cff0cff0cff0c
def Kt : Nat := 0xc0c0c0c0c0c0c0c0
def Ku : Nat := 0xfcfcececfcfcecec
def Kv : Nat := 0xffcceeccffcceecc
def Kw : Nat := 0xdcdcdcdcdcdcdcdc
def Kx : Nat := 0xddccddccddccddcc
def Ky : Nat := 0x5454545454545454
def Kz : Nat := 0x5544554455445544
def KA : Nat := 0xa0aaa0aaa0aaa0aa
def KB : Nat := 0xaa0aaa0aaa0aaa0a
def KC : Nat := 0xaaffaafaaaffaafa
def KD : Nat := 0xafafafaaafafafaa
def KE : Nat := 0xfafafafafafafafa
def KF : Nat := 0x3330333033303330
def KG : Nat := 0xf4f4f4f4f4f4f4f4
def KH : Nat := 0xfcfcfcccfcfcfccc
def KI : Nat := 0xffaaffaaffaaffaa
def KJ : Nat := 0xffccfcccffccfccc
def KK : Nat := 0xffffaafaffffaafa
def KL : Nat := 0xffffafaaffffafaa
def KM : Nat := 0x0333022203330222
def KN : Nat := 0x0fff0aaa0fff0aaa
def KO : Nat := 0x3333333033333330
def KP : Nat := 0xaefeaefeaefeaefe
def KQ : Nat := 0xafeeafeeafeeafee
def KR : Nat := 0xf3f0f3f0f3f0f3f0
def KS : Nat := 0xff44ff44ff44ff44
def KT : Nat := 0xfff0aaa0fff0aaa0
def KU : Nat := 0xffff2222ffff2222
def KV : Nat := 0xffffccfcffffccfc
def KW : Nat := 0xffffcfccffffcfcc
def KX : Nat := 0xaffeaffeaffeaffe
def KY : Nat := 0xeaeaeaeaeaeaeaea
def KZ : Nat := 0xf0f3a0a2f0f3a0a2
def K0 : Nat := 0xfccca888fccca888
def K1 : Nat := 0xff03aa02ff03aa02
def K2 : Nat := 0x3333300033333000
def K3 : Nat := 0x5555505055555050
def K4 : Nat := 0x5555550055555500
def K5 : Nat := 0xc0c0d0d0c0c0d0d0
def K6 : Nat := 0xcc00cc00cc00cc00
def K7 : Nat := 0xcc00dd00cc00dd00
def K8 : Nat := 0xf000a000f000a000
def K9 : Nat := 0xf3f3f3f0f3f3f3f0
def Qa : Nat := 0xff30ff30ff30ff30
def Qb : Nat := 0xff33ff30ff33ff30
def Qc : Nat := 0x0000dcdc0000dcdc
def Qd : Nat := 0x0000ddcc0000ddcc
def Qe : Nat := 0x000f000a000f000a
def Qf : Nat := 0x0033003000330030
def Qg : Nat := 0x00f050f000f050f0
def Qh : Nat := 0x00ff00fc00ff00fc
def Qi : Nat := 0x0303030003030300
def Qj : Nat := 0x0f005f000f005f00
def Qk : Nat := 0x0f0f0f0c0f0f0f0c
def Ql : Nat := 0x4444444444444444
def Qm : Nat := 0xa0f0a0f0a0f0a0f0
def Qn : Nat := 0xaf00af00af00af00
def Qo : Nat := 0xf333f222f333f222
def Qp : Nat := 0xfcfcfc00fcfcfc00
def Qq : Nat := 0xffccf0c0ffccf0c0
def Qr : Nat := 0xfffcaaa8fffcaaa8
def Qs : Nat := 0xffffa0aaffffa0aa
def Qt : Nat := 0xffffaa0affffaa0a
def Qu : Nat := 1082331758844
def Qv : Nat := 0x00000f0c00000f0c
def Qw : Nat := 0x0030003000300030
def Qx : Nat := 0x00f300f200f300f2
def Qy : Nat := 0x0300030003000300
def Qz : Nat := 0x0f030f020f030f02
def QA : Nat := 0xaaeeaaeeaaeeaaee
def QB : Nat := 0xaeaeaeaeaeaeaeae
def QC : Nat := 0xccccfcfcccccfcfc
def QD : Nat := 0xccccffccccccffcc
def QE : Nat := 0xf000f050f000f050
def QF : Nat := 0xf000f500f000f500
def QG : Nat := 0xf0fff000f0fff000
def QH : Nat := 0xff0ff000ff0ff000
def QI : Nat := 0xffff0030ffff0030
def QJ : Nat := 0xffff0300ffff0300
def QK : Nat := 1030792151280
def QL : Nat := 0x00000f0000000f00
def QN : Nat := 0x0000f0000000f000
def QO : Nat := 0x00f0ccfc00f0ccfc
def QP : Nat := 0x0f00cfcc0f00cfcc
def QQ : Nat := 0x3030202030302020
def QR : Nat := 0x3300220033002200
def QS : Nat := 0xccccfcccccccfccc
def QT : Nat := 0xccffccfcccffccfc
def QU : Nat := 0xcf00cf00cf00cf00
def QV : Nat := 0xcfcfcfcccfcfcfcc
def QW : Nat := 0xf030f020f030f020
def QX : Nat := 0xf300f200f300f200
def QY : Nat := 0xf3f0f2f0f3f0f2f0
def QZ : Nat := 0xff30ff20ff30ff20
def Q0 : Nat := 0xfff4fff4fff4fff4
def Q1 : Nat := 0xffff00fcffff00fc
def Q2 : Nat := 0xffff0f0cffff0f0c
def Q3 : Nat := 0x3033202230332022
def Q4 : Nat := 0x3303220233032202
def Q5 : Nat := 0x33f322f233f322f2
def Q6 : Nat := 0x3f332f223f332f22
def Q7 : Nat := 0xa0a2a0a2a0a2a0a2
def Q8 : Nat := 0xaa02aa02aa02aa02
def Q9 : Nat := 0xaeeeaeeeaeeeaeee
def Va : Nat := 0xc0f0c0f0c0f0c0f0
def Vb : Nat := 0xcccfcccecccfccce
def Vc : Nat := 0xccffcceeccffccee
def Vd : Nat := 0xcfcfcececfcfcece
def Ve : Nat := 0xcffccffccffccffc
def Vf : Nat := 0xf033a022f033a022
def Vg : Nat := 0xf033f022f033f022
def Vh : Nat := 0xf300f300f300f300
def Vi : Nat := 0xf303a202f303a202
def Vj : Nat := 0xf303f202f303f202
def Vk : Nat := 0xf5f0f5f0f5f0f5f0
def Vl : Nat := 0xfcfc3030fcfc3030
def Vm : Nat := 0xfefefefefefefefe
def Vn : Nat := 0xff50ff50ff50ff50
def Vo : Nat := 0xffcc3300ffcc3300
def Vp : Nat := 0xffeeffeeffeeffee
def Vq : Nat := 0xfff0faf0fff0faf0
def Vr : Nat := 0xfff0ffa0fff0ffa0
def Vs : Nat := 0xfffceeecfffceeec
def Vt : Nat := 0xffff5050ffff5050
def Vu : Nat := 0xffff5500ffff5500
def Vv : Nat := 0xffffa000ffffa000
def Vw : Nat := 0xfffff0c0fffff0c0
def Vx : Nat := 0xfffffafafffffafa
def Vy : Nat := 0xfffffc00fffffc00
def Vz : Nat := 0xffffffaaffffffaa
def VA : Nat := 0x0000f0c00000f0c0
def VB : Nat := 0x0000fc000000fc00
def VC : Nat := 0x00fc54fc00fc54fc
def VD : Nat := 0x00ff00fa00ff00fa
def VE : Nat := 0x00ff0ff000ff0ff0
def VF : Nat := 0x03fc03fc03fc03fc
def VG : Nat := 0x0f0c5f4c0f0c5f4c
def VH : Nat := 0x0f0f0f0a0f0f0f0a
def VI : Nat := 0x0f0f0ff00f0f0ff0
def VJ : Nat := 0x0f3c0f3c0f3c0f3c
def VK : Nat := 0x0fff0ff00fff0ff0
def VL : Nat := 0xa8fca8fca8fca8fc
def VM : Nat := 0xaf8caf8caf8caf8c
def VN : Nat := 0xc0ccc0ccc0ccc0cc
def VO : Nat := 0xc0f0d0f0c0f0d0f0
def VP : Nat := 0xcf00df00cf00df00
def VQ : Nat := 0xf003a002f003a002
def VR : Nat := 0xf0a0f0a0f0a0f0a0
def VS : Nat := 0xf0ccf0ccf0ccf0cc
def VT : Nat := 0xf0fff0faf0fff0fa
def VU : Nat := 0xf5f4f5f4f5f4f5f4
def VV : Nat := 0xfa00fa00fa00fa00
def VW : Nat := 0xfc0cfc0cfc0cfc0c
def VX : Nat := 0xfcccecccfccceccc
def VY : Nat := 0xff0fff0aff0fff0a
def VZ : Nat := 0xff54ff54ff54ff54
def V0 : Nat := 0xffffdcdcffffdcdc
def V1 : Nat := 0xffffddccffffddcc
def V2 : Nat := 0x0000fffc0000fffc
def V3 : Nat := 0x00cc00fc00cc00fc
def V4 : Nat := 0x00dc00dc00dc00dc
def V5 : Nat := 0x00f000fc00f000fc
def V6 : Nat := 0x00f00cfc00f00cfc
def V7 : Nat := 0x00fa00fa00fa00fa
def V8 : Nat := 0x00ff003000ff0030
def V9 : Nat := 0x0c0c0f0c0c0c0f0c
def Xa : Nat := 0x0d0c0d0c0d0c0d0c
def Xb : Nat := 0x0f000f0c0f000f0c
def Xc : Nat := 0x0f000fcc0f000fcc
def Xd : Nat := 0x0f0a0f0a0f0a0f0a
def Xe : Nat := 0x0f0f03000f0f0300
def Xf : Nat := 0x3033303230333032
def Xg : Nat := 0x3303330233033302
def Xh : Nat := 0x3c3c3c3c3c3c3c3c
def Xi : Nat := 0xa002a002a002a002
def Xj : Nat := 0xa0a0a0aaa0a0a0aa
def Xk : Nat := 0xaa00aa0aaa00aa0a
def Xl : Nat := 0xaaffa0f0aaffa0f0
def Xm : Nat := 0xafafaf00afafaf00
def Xn : Nat := 0xb0b0b0b0b0b0b0b0
def Xo : Nat := 0xcc0ccc0ccc0ccc0c
def Xp : Nat := 0xccccccfcccccccfc
def Xq : Nat := 0xcccccfcccccccfcc
def Xr : Nat := 0xcccf888acccf888a
def Xs : Nat := 0xccfc88a8ccfc88a8
def Xt : Nat := 0xccff88aaccff88aa
def Xu : Nat := 0xcfcc8a88cfcc8a88
def Xv : Nat := 0xcfcf8a8acfcf8a8a
def Xw : Nat := 0xecfcecfcecfcecfc
def Xx : Nat := 0xefccefccefccefcc
def Xy : Nat := 0xf030f030f030f030
def Xz : Nat := 0xfcfc0030fcfc0030
def XA : Nat := 0xfcfc00fcfcfc00fc
def XB : Nat := 0xffcc0300ffcc0300
def XC : Nat := 0xffcc0f0cffcc0f0c
def XD : Nat := 0xfff0fffcfff0fffc
def XE : Nat := 0xffff0ff0ffff0ff0
def XF : Nat := 0xffffa002ffffa002
def XG : Nat := 0xfffff3f0fffff3f0
def XH : Nat := 0xffffff30ffffff30
def XI : Nat := 0x0000a0aa0000a0aa
def XJ : Nat := 0x0000aa0a0000aa0a
def XK : Nat := 0x000c000c000c000c
def XL : Nat := 0x00f000a000f000a0
def XM : Nat := 0x00f350f200f350f2
def XN : Nat := 0x00f400f400f400f4
def XO : Nat := 0x00fe00fe00fe00fe
def XP : Nat := 0x0a0a0a0a0a0a0a0a
def XQ : Nat := 0x0f000a000f000a00
def XR : Nat := 0x0f035f020f035f02
def XS : Nat := 0x0f040f040f040f04
def XT : Nat := 0x0f0e0f0e0f0e0f0e
def XU : Nat := 0x0ff00ffc0ff00ffc
def XV : Nat := 0x3000300030003000
def XW : Nat := 0x3030300030303000
def XX : Nat := 0x30f030f030f030f0
def XY : Nat := 0x3232323232323232
def XZ : Nat := 0x3300300033003000
def X0 : Nat := 0x3333003033330030
def X1 : Nat := 0x3333030033330300
def X2 : Nat := 0x33cc33cc33cc33cc
def X3 : Nat := 0x33fc33fc33fc33fc
def X4 : Nat := 0x3f003f003f003f00
def X5 : Nat := 0x3f3c3f3c3f3c3f3c
def X6 : Nat := 0x5444544454445444
def X7 : Nat := 0x5554555455545554
def X8 : Nat := 0x5555500055555000
def X9 : Nat := 0x8888888888888888
def Ya : Nat := 0xaaaaaafaaaaaaafa
def Yb : Nat := 0xaaaaafaaaaaaafaa
def Yc : Nat := 0xaaaeaaaeaaaeaaae
def Yd : Nat := 0xbb00bb00bb00bb00
def Ye : Nat := 0xc0c0c0f0c0c0c0f0
def Yf : Nat := 0xc3c3d2d2c3c3d2d2
def Yg : Nat := 0xcc00cf00cc00cf00
def Yh : Nat := 0xcc33dd22cc33dd22
def Yi : Nat := 0xccccd000ccccd000
def Yj : Nat := 0xccfcccecccfcccec
def Yk : Nat := 0xccfcdcfcccfcdcfc
def Yl : Nat := 0xccffc0f0ccffc0f0
def Ym : Nat := 0xcfcccecccfcccecc
def Yn : Nat := 0xcfccdfcccfccdfcc
def Yo : Nat := 0xcfcfcf00cfcfcf00
def Yp : Nat := 0xdddddcdcdddddcdc
def Yq : Nat := 0xddddddccddddddcc
def Yr : Nat := 0xf000f0c0f000f0c0
def Ys : Nat := 0xf000fc00f000fc00
def Yt : Nat := 0xf00fa00af00fa00a
def Yu : Nat := 0xf040f040f040f040
def Yv : Nat := 0xf0f000f0f0f000f0
def Yw : Nat := 0xf0f0f0a0f0f0f0a0
def Yx : Nat := 0xf0f0f0c0f0f0f0c0
def Yy : Nat := 0xf400f400f400f400
def Yz : Nat := 0xf444f444f444f444
def YA : Nat := 0xfccc3000fccc3000
def YB : Nat := 0xfcccfcdcfcccfcdc
def YC : Nat := 0xfcccfdccfcccfdcc
def YD : Nat := 0xfcecfcecfcecfcec
def YE : Nat := 0xfdfcfdfcfdfcfdfc
def YF : Nat := 0xfeccfeccfeccfecc
def YG : Nat := 0xfeeefeeefeeefeee
def YH : Nat := 0xff000f00ff000f00
def YI : Nat := 0xff00fa00ff00fa00
def YJ : Nat := 0xff00fc00ff00fc00
def YK : Nat := 0xffdcffdcffdcffdc
def YL : Nat := 0xfffcfcfcfffcfcfc
def YM : Nat := 0xfffcffccfffcffcc
def YN : Nat := 0xffff3000ffff3000
def YO : Nat := 0xffff3330ffff3330
def YP : Nat := 0xffff5454ffff5454
def YQ : Nat := 0xffff5544ffff5544
def YR : Nat := 0xffffa0f0ffffa0f0
def YS : Nat := 0xffffaf00ffffaf00
def YT : Nat := 0xfffff0a0fffff0a0
def YU : Nat := 0xfffffa00fffffa00
def YV : Nat := 0xfffffaaafffffaaa

def s0_T : Nat := 0x1818181818181818
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 (ofL [65]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,6,2,3,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[XP,Kl,Jb],[J6,JJ,Je],[0x2a2a2a2a2a2a2a2a,Jb,Jc],[XY,Je,Jc],[0x4c4c4c4c4c4c4c4c,Je,Jc],[Ky,Jb,Jc],[X9,J2,Jc],[0xa8a8a8a8a8a8a8a8,Jb,Jc],[Je,Xn,Jb],[Je,0xc8c8c8c8c8c8c8c8,Jc],[Je,Jb,0xd0d0d0d0d0d0d0d0],[Je,Jb,0xf2f2f2f2f2f2f2f2],[Je,Jb,KG],[Je,0xecececececececec,Jc],[Jb,KY,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[XP,Je,Jb,Jc],[J6,Je,Jb,Jc],[0x2222222222222222,Je,Jb,Jc],[JJ,Je,Jb,Jc],[Ql,Je,Jb,Jc],[Kl,Je,Jb,Jc],[X9,Je,Jb,Jc],[0xa0a0a0a0a0a0a0a0,Je,Jb,Jc],[Je,Kt,Jb,Jc],[Je,Jb,J2,Jc],[Je,Jb,Jc,KE],[Je,Jb,Jc,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0x52b2081b1a0b104b,1732846395]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0410b860a753921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0x8e8e8e8e8e8e8e8e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,128]
def s1_QM : List Nat := [1,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x2bea2bea2bea2bea
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (65280,4,[1,2,0],true) := mkSlice (w := 8) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(21845,5,[1,2,3],false),(65280,4,[1,2,0],true),(52428,3,[0,2,3],false),(61680,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(0,0,2)]),(0,[]),(0,[(3,1,2)]),(0,[(3,0,2)]),(0,[(3,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(3,0,1),(3,3,2)]),(0,[(2,0,1),(3,3,2)]),(0,[(1,0,1)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,8,9,11,13],[0,2,4,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,256,512,2048,8192]
def s3_QM : List Nat := [1,4,16,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,15,16,17,18,21,22,24,3,19,20,9,13,23],[25,7,8,10,26,27,4,5,6,11,12,14,28,29,30,31],[32,33,34,35,36,37]]
def s3_d_2 : List (List Nat) := [[Jl,K6,KY],[JF,KY,Ji],[Je,Kt,0xc300c300c300c300]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[Jl,Je,Kt,K6],[Jl,Jb,KY,Jd],[JF,Je,Kt,Ji],[JF,KY,Jc,Jd],[Xh,Je,Kt,Jd],[Je,Kt,J4,Jd],[Kt,KY,Jg,Jd],[K6,KY,Jc,Jd],[Jb,0xeaaaeaaaeaaaeaaa,Jc,Jd],[Jb,KY,Ji,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 8 [1129595702]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 10 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[J6,Je,Jb,Ji,Jd],[J1,Je,Jb,Jc,Jd],[Jl,Je,Kt,Jb,Jd],[Jl,Je,K6,Jb,Jc],[JJ,Je,K6,Jc,Jd],[XX,Je,Jb,Jc,Jd],[JF,Je,Kt,Jc,Jd],[JF,Je,Jb,Ji,Jc],[X4,Je,Jb,Jc,Jd],[Je,0xc000c000c000c000,Jb,Jc,Jd],[Je,Kt,K6,Jc,Jd],[Je,Kt,Jb,Ji,Jd],[Je,Kt,Jg,Jd],[Je,VN,Jb,Jc,Jd],[Je,Va,Jb,Jc,Jd],[Je,Jb,QU,Jc],[Je,Jb,QU,Jc,Jd],[Je,Jb,Jc,Vh],[Je,Jb,Jc,Vh,Jd],[Je,Jb,Jc,J4,Jd],[Kt,Jb,KY,Jc,Jd],[Jb,KY,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (decHints s3_P 36 [0x53b560233403b25b,0x1b10beb75093184b,0x0049687a1b13b0fb]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 22 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[J6,Je,Jb,Jc,Jd],[Jl,Je,Jb,Jc,Jd],[JJ,Je,Jb,Jc,Jd],[JF,Je,Jb,Jc,Jd],[Je,Kt,Jb,Jc,Jd],[Je,K6,Jb,Jc,Jd],[Je,Jb,Ji,Jc,Jd],[Je,Jb,Jc,Jg,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (decHints s3_P 99 [0x18b5c6c121a18bac,0x6156b211c016b310,0x2b3c4c020a02b212,0x77b202c107b00b10,0x104b29019c8ca820,0x1b192cb59b75b0ab,0x9b409bb62020b5b0,0xc12bab100c121823,39]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Je,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 11 [0x047621b5380bdb4b]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x6666666666666666
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0x01ea01ea01ea01ea
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (771,3,[0,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,5,[1,2,3],false),(771,3,[0,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(1,1,2),(2,3,0)]),(0,[(1,0,2),(2,3,1)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64,128,256]
def s5_QM : List Nat := [1,4,16,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 8 8 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,8,11,2,4,9,10,12,1,3,5,6,7,13,14]]
def s5_d_4 : List (List Nat) := [[Jl,Je,Jb,Jd,Jm],[Jy,Je,Jb,Jd],[Jy,Je,Jb,Jd,Jh],[JF,Je,Jc,Jd,Jh],[KF,Je,Jc,Jd],[KF,Je,Jc,Jd,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 6 [11541249]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 6 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[Jl,Je,Jb,Jc,Jd],[JF,Je,Jb,Jc,Jd],[Je,Jb,Jc,Jd,Jh],[Je,Jb,Jc,Jd,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 6) (nx := s5_x_4) (decHints s5_P 25 [0x0a2040241031033b,0x000001172b095622]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 4 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[Je,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 4) (nx := s5_x_5) (decHints s5_P 7 [19226759]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 0xacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 0xeafceafceafceafc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,3,[0,1,3],false),(13107,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,4,1,5,0,2,6,7,8,9,10,11]]
def s7_d_2 : List (List Nat) := [[J7,Jb,KR],[J7,JA,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[Jl,J7,Jb,Jc],[JF,J7,Jb,Jc],[J7,Jb,Jc,Jh],[J7,Jb,Jc,Jm],[Kz,Jb,Jc,Jd],[0x5550555055505550,Jb,Jc,Jd],[Je,Jb,KR,Jd],[Je,JA,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 5 [65555]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 8 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[Jl,Je,Jb,Jc,Jd],[JF,Je,Jb,Jc,Jd],[J7,Jb,Jc,Jd],[Je,Jb,Jc,Jg,Jd],[Je,Jb,Jc,Jd,Jh],[Je,Jb,Jc,Jd,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 8) (nx := s7_x_3) (decHints s7_P 18 [0x4320613415902a0b,2151]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 6 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[Je,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 6) (nx := s7_x_4) (decHints s7_P 12 [0x0000085172562349]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x00035cce00035cce
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (65535,7,[1,2,3,0],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (2863311530,6,[4,2,3,1],true) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (13107,5,[2,3,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (43690,4,[2,3,1],true) := mkSlice (w := 1) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (61680,3,[1,3,0],false) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (65280,3,[1,2,0],false) := mkSlice (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (11141290,3,[4,2,1],true) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (168430090,3,[4,3,1],true) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (327685,3,[1,4],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(65535,7,[1,2,3,0],false),(1431655765,7,[1,2,3,4],false),(2863311530,6,[4,2,3,1],true),(13107,5,[2,3,0],false),(286331153,5,[2,3,4],false),(43690,4,[2,3,1],true),(61680,3,[1,3,0],false),(65280,3,[1,2,0],false),(11141290,3,[4,2,1],true),(168430090,3,[4,3,1],true),(327685,3,[1,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,s8_s_4,s8_s_5,s8_s_6,s8_s_7,s8_s_8,s8_s_9,s8_s_10,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(3,[]),(7,[]),(6,[]),(5,[]),(3,[(0,0,1)]),(4,[]),(3,[(3,0,1)]),(3,[(2,0,1)]),(8,[]),(3,[(1,0,1),(0,0,1)]),(2,[]),(9,[]),(3,[(1,0,1)]),(3,[(0,1,2)]),(3,[(0,0,2)]),(4,[(3,0,1)]),(4,[(2,0,1)]),(0,[(0,1,2),(1,4,0)]),(2,[(1,2,3)]),(2,[(1,1,3)]),(4,[(1,1,2)]),(4,[(1,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[]),(0,[(0,1,2)]),(3,[(3,1,2)]),(3,[(3,0,2)]),(2,[(1,1,3),(2,4,0)]),(2,[(1,2,3),(2,4,0)]),(1,[]),(0,[(0,1,2),(1,1,2)]),(2,[(3,0,3)]),(4,[(2,1,2)]),(4,[(2,0,2)]),(3,[(3,0,1),(3,3,2)]),(3,[(2,0,1),(3,3,2)]),(4,[(0,0,1)]),(1,[(1,2,3)]),(1,[(1,1,3)]),(3,[(3,0,1),(1,3,2)]),(3,[(2,0,1),(1,3,2)]),(0,[(3,1,2),(3,4,3)]),(0,[(2,1,2),(3,4,3)]),(1,[(1,2,3),(2,4,1)]),(1,[(1,1,3),(2,4,2)]),(4,[(1,0,1)]),(2,[(3,0,3),(1,1,3)]),(2,[(3,0,3),(1,2,3)]),(0,[(0,1,2),(1,4,0),(1,1,2)]),(0,[(3,1,3)]),(0,[(3,2,3)]),(3,[(0,0,2),(3,3,1)]),(3,[(0,1,2),(3,3,0)]),(0,[(0,2,3)]),(0,[(0,1,3)]),(4,[(1,1,2),(2,3,0)]),(4,[(1,0,2),(2,3,1)]),(4,[(3,0,1),(1,3,2)]),(4,[(2,0,1),(1,3,2)]),(2,[(1,1,2)]),(3,[(2,1,2)]),(3,[(2,0,2)]),(4,[(0,0,1),(1,0,1)]),(4,[(3,1,2)]),(4,[(3,0,2)]),(4,[(0,1,2)]),(4,[(0,0,2)]),(0,[(3,1,3),(0,2,3)]),(0,[(3,2,3),(0,1,3)]),(0,[(3,2,3),(0,1,2)]),(0,[(3,1,3),(0,1,2)]),(2,[(3,1,3)]),(2,[(3,2,3)]),(0,[(0,1,3),(3,1,2)]),(0,[(0,2,3),(2,1,2)]),(0,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(3,2,3)]),(1,[(3,1,3)]),(2,[(3,0,3),(3,2,3)]),(2,[(3,0,3),(3,1,3)]),(0,[(3,2,3),(0,1,2),(1,5,0)]),(0,[(3,1,3),(0,1,2),(1,5,0)]),(3,[(1,1,2),(0,3,0)]),(3,[(1,1,2)]),(3,[(1,0,2),(0,3,1)]),(3,[(1,0,2)]),(0,[(1,1,2),(0,4,3)]),(1,[(1,0,2),(1,1,3),(0,4,5)]),(1,[(1,0,1),(1,2,3),(0,4,5)]),(4,[(3,0,1),(3,3,2)]),(4,[(2,0,1),(3,3,2)]),(0,[(0,2,3),(3,4,1)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,1,2),(0,2,3)]),(0,[(3,1,3),(0,1,2),(0,2,3)]),(0,[(3,2,3),(0,1,2),(0,1,3)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,2),(0,4,3),(1,0,5)]),(0,[(0,1,2),(1,1,2),(0,5,3)]),(0,[(0,2,3),(0,1,2),(1,5,0)]),(0,[(3,1,3),(0,2,3),(0,1,2),(1,6,0)]),(0,[(3,2,3),(0,1,3),(0,1,2),(1,6,0)]),(0,[(0,1,3),(0,1,2),(1,5,0)]),(1,[(3,2,3),(1,0,1),(1,0,2),(2,6,3)]),(1,[(3,1,3),(1,0,2),(1,0,1),(2,6,3)]),(0,[(3,2,3),(3,4,1)]),(3,[(0,1,2),(1,3,0)]),(0,[(3,1,3),(3,4,2)]),(3,[(0,0,2),(1,3,1)]),(0,[(0,1,2),(1,1,2),(3,4,5),(3,6,3)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,1,2),(0,4,3)]),(1,[(3,2,3),(1,0,2),(2,5,3)]),(1,[(3,1,3),(1,0,1),(2,5,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6,7,10,11,12,14,16,17],[0,4,5,8,9,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,64,128,1024,2048,4096,16384,65536,131072]
def s8_QM : List Nat := [1,16,32,256,512,8192,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 117 117 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1,5,4,6,7,8,9,12,13,11,10,17,16],[20,19,18,22,39,15,21,14,23,25,24,27,33,28,29,36],[948,35,30,31,32,48,34,1076,41,43,63,40,64,119,38,117],[145,26,37,42,124,62,121,122,125,45,118,123,142,1025,44,67],[143,152,158,159,173,202,47,66,128,130,138,165,176,182,46,120],[126,133,135,137,140,141,144,151,154,157,163,166,167,168,169,285],[303,918,127,136,139,146,149,156,160,164,170,175,219,229,575,50],[65,129,131,147,148,150,162,174,181,183,184,187,188,190,192,204],[205,210,211,220,221,230,286,291,296,340,350,354,384,461,597,935],[49,155,161,171,172,178,179,185,195,198,199,201,203,209,218,228],[250,255,256,264,304,315,327,329,341,345,346,348,353,412,61,68],[134,153,177,180,186,191,196,215,225,241,248,249,259,287,298,312],[313,314,319,337,339,344,355,357,363,364,366,367,405,406,409,430],[460,507,511,525,555,581,1007,60,75,86,132,189,193,194,197,206],[208,213,216,222,240,242,244,247,254,257,263,270,275,284,290,302],[307,308,311,316,317,321,322,330,338,359,361,362,365,368,370,371],[375,377,379,383,396,399,407,408,413,416,423]]
def s8_d_1 : List (List Nat) := [[JU,VQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[Jj,Ji,VQ],[Jj,Vg,Jw],[Jj,Vj,Jx],[Jj,Qo,KT],[JC,Vf,Jc],[JC,Vi,Jd],[JG,JU,Jf],[JU,Vf,Jc],[JU,Vi,Jd],[VQ,Jk,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 3 [5066237]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 10 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[Jj,Kj,Ji,Jw],[Jj,Jn,J3,Jx],[Jj,Qg,J3,Jd],[Jj,XM,Jc,Jd],[Jj,VC,JE,Jd],[Jj,JD,VG,Jc],[Jj,JD,Ji,Km],[Jj,Kk,Ji,Jx],[Jj,Jl,Jw,J5],[Jj,Qj,Jc,J5],[Jj,XR,Jc,Jd],[Jj,JE,Ji,Kn],[Jj,JG,Ji,Jf],[Jj,Jr,Ji,KT],[Jj,Jr,QW,Jx],[Jj,Jr,Jw,QX],[Jj,Q5,Jc,Jx],[Jj,Q6,Jw,Jd],[Jj,Jb,Ji,Yt],[Jj,Ve,Ji,Jf],[Jj,Ji,Vf,Jc],[Jj,Ji,Vi,Jd],[Jj,Ji,Qr,Jf],[Jj,Ji,Vs,Jf],[Jj,Vg,Jc,Jf],[Jj,Jc,JV,J5],[Jj,Vj,Jd,Jf],[Jj,Qo,Jm,Jf],[Jj,J3,Jd,JW],[JC,JD,Jb,Jw],[JC,JD,Jw,Jk],[JC,JD,Jc,K0],[JC,KM,Jw,Jd],[JC,KM,Jc,Jx],[JC,JM,Jd,Jf],[JC,JE,Jb,Jx],[JC,JE,K0,Jd],[JC,JE,Jk,Jx],[JC,JN,Jc,Jf],[JC,Jr,Jw,Jd],[JC,Jr,Jc,Jx],[JC,Je,Jv,Jq],[JC,Ji,Jv,Jf],[Js,JD,Jw,Jh],[Js,JE,Jx,Jh],[Js,Jc,K1,Jh],[Js,Jc,JW,Jh],[Jt,JD,Jw,Jg],[Jt,JE,Jg,Jx],[Jt,KZ,Jg,Jd],[Jt,JV,Jg,Jd],[Qe,Jb,Vv,Jq],[JD,Jb,JU,Jw],[J1,KX,Jv,Ja],[JM,JY,Jh,Ja],[JM,KQ,Jh,Ja],[JM,JU,Jd,Jf],[JM,Jh,Jf,Jq],[JE,Jb,JU,Jx],[JN,JX,Jg,Ja],[JN,KP,Jg,Ja],[JN,JU,Jc,Jf],[JN,Jg,Jf,Jq],[XU,Je,Jk,Ja],[JG,Je,JU,Ja],[JG,KX,Jk,Ja],[JG,Jb,Jg,XF],[JG,Jb,Jh,XF],[JG,Jb,Jv,XF],[JG,Jk,Ja,Jf],[Jr,JU,Jw,Jd],[Jr,JU,Jc,Jx],[Je,Jb,Qr,Jq],[Jb,Yi,Jm,Jf],[Jb,Xr,Jf,Jq],[Jb,Vb,Jf,Jq],[Jb,Ji,VQ,Ja],[Jb,Vg,Jw,Ja],[Jb,Vj,Jx,Ja],[Jb,Qo,KT,Ja],[Jb,Qr,Jf,Jq],[Jb,Vs,Jf,Jq],[Ji,JU,Jv,Jf],[Vf,Jc,Jk,Ja],[Vi,Jk,Jd,Ja],[Jk,Jv,Jf,Jq],[Ku,Jh,Jf,Jq],[Jg,Kv,Jf,Jq],[Jv,Jf,Jq,J0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 10) (nx := s8_x_2) (decHints s8_P 28 [0x4d00ffd2d2dfd72f,0xcd41f2dfddd9d41f,0x51f51f00f9ddd0bd,0xcdbd00f41f2dfd4d]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 89 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Qu,Js,Jc,Jh,Jf],[Qv,Jt,Jg,Jd,Jf],[Jj,Qe,Jb,Ji,Jf],[Jj,Kj,K7,Jc,Jf],[Jj,Kj,Ji,Jc,Jf],[Jj,Kj,Jw,Jc,Jd],[Jj,Jn,Jr,Jc,Jx],[Jj,Jn,Jb,Jc,JV],[Jj,Jn,JA,Jc,Jf],[Jj,Jn,Jc,Kn,Jf],[Jj,Jn,Jc,Kv,Jf],[Jj,Jn,J3,Jd,Jf],[Jj,Qg,Jr,Jc,Jd],[Jj,Qg,Jc,Jh,Jf],[Jj,Qx,Jr,Jc,Jf],[Jj,Qx,Jc,Jf],[Jj,Jz,Jc,Jx,Jf],[Jj,VC,Jc,Jd,Jf],[Jj,JD,Jb,Ji,Jw],[Jj,JD,JB,Jc,Jf],[Jj,JD,Ji,Jg,Jf],[Jj,JD,Jw,Jc,Jh],[Jj,JD,Jc,Jk,Jf],[Jj,JD,Jc,Km,Jd],[Jj,Kk,K5,Jd,Jf],[Jj,Kk,Ji,Jd,Jf],[Jj,Kk,Jc,Jx,Jd],[Jj,KM,Jc,Jd,Jf],[Jj,JM,Ji,Jd,Jf],[Jj,Jl,Jr,Jw,Jd],[Jj,Jl,Jb,Jd,JW],[Jj,Jl,JB,Jd,Jf],[Jj,Jl,Jc,J5,Jf],[Jj,Jl,Km,Jd,Jf],[Jj,Jl,Ku,Jd,Jf],[Jj,Qj,Jr,Jc,Jd],[Jj,Qj,Jg,Jd,Jf],[Jj,Qz,Jr,Jd,Jf],[Jj,Qz,Jd,Jf],[Jj,Jy,Jw,Jd,Jf],[Jj,VG,Jc,Jd,Jf],[Jj,JE,Jb,Ji,Jx],[Jj,JE,JA,Jd,Jf],[Jj,JE,Ji,Jh,Jf],[Jj,JE,Jc,Jd,Kn],[Jj,JE,Jk,Jd,Jf],[Jj,JE,Jg,Jx,Jd],[Jj,JN,Ji,Jc,Jf],[Jj,Kf,Jb,Ji,Jf],[Jj,Kf,Jb,Jc,Jf],[Jj,Kf,Jb,Jd,Jf],[Jj,Kf,Jb,Jm,Jf],[Jj,JG,Je,Ji,Ja],[Jj,KN,Jc,Jh,Jf],[Jj,KN,Jg,Jd,Jf],[Jj,Q3,Jc,JV,Jd],[Jj,Q3,Jc,Jd,Jf],[Jj,Xf,Jc,Jd,Jf],[Jj,Q4,Jc,Jd,JW],[Jj,Q4,Jc,Jd,Jf],[Jj,Xg,Jc,Jd,Jf],[Jj,Jr,K5,Jw,Jd],[Jj,Jr,VO,Jd,Jf],[Jj,Jr,K7,Jc,Jx],[Jj,Jr,VP,Jc,Jf],[Jj,Jr,K8,Jc,Jd],[Jj,Jr,Ji,Jw,Jd],[Jj,Jr,Ji,Jc,Jx],[Jj,Jr,Ji,Jm,Jf],[Jj,Jr,QW,Jd,Jf],[Jj,Jr,Jw,J3,Jd],[Jj,Jr,Jc,JV,Jd],[Jj,Jr,Jc,QX,Jf],[Jj,Jr,Jc,Jx,J5],[Jj,Jr,Jc,Jd,JW],[Jj,Jr,Jc,Jd,KT],[Jj,Jr,Jc,QZ,Jf],[Jj,Jr,QY,Jd,Jf],[Jj,Q5,Jc,Jd,Jf],[Jj,Q6,Jc,Jd,Jf],[Jj,Je,Jb,Jm,XE],[Jj,Je,JB,Jd,JR],[Jj,Je,JA,Jc,JQ],[Jj,Je,Ve,Ji,Ja],[Jj,Jb,Ji,Jc,JV],[Jj,Jb,Ji,Jd,JW],[Jj,Jb,Ji,KT,Jf],[Jj,Jb,Ji,Vq,Jf],[Jj,Jb,Ji,Vr,Jf],[Jj,Xs,Jc,Jd,Jf],[Jj,Yj,Jc,Jd,Jf],[Jj,JB,Ji,Jd,Jf],[Jj,JB,Jc,Jx,Jf],[Jj,JB,Jc,Jd,JW],[Jj,JB,Jc,Jd,KK],[Jj,Yk,Jc,Jd,Jf],[Jj,Xu,Jc,Jd,Jf],[Jj,Ym,Jc,Jd,Jf],[Jj,JA,Ji,Jc,Jf],[Jj,JA,Jw,Jd,Jf],[Jj,JA,Jc,JV,Jd],[Jj,JA,Jc,Jd,KL],[Jj,Yn,Jc,Jd,Jf],[Jj,K8,Jc,Jh,Jf],[Jj,K8,Jg,Jd,Jf],[Jj,Ji,Jw,Jh,Jf],[Jj,Ji,Jc,Kn,Jf],[Jj,Ji,Jc,Kv,Jf],[Jj,Ji,Jk,Jm,Jf],[Jj,Ji,Km,Jd,Jf],[Jj,Ji,Ku,Jd,Jf],[Jj,Ji,Jg,Jx,Jf],[Jj,Ji,Jv,Jf],[Jj,QE,Jc,Jh,Jf],[Jj,QE,Jg,Jd,Jf],[Jj,QF,Jc,Jh,Jf],[Jj,QF,Jg,Jd,Jf],[Jj,Jw,Jc,Jd,J5],[Jj,Jw,Jk,Jd,Jf],[Jj,Jc,KZ,Jd],[Jj,Jc,KZ,Jd,Jh],[Jj,Jc,KZ,Jd,Jf],[Jj,Jc,JV,Jd,Jh],[Jj,Jc,Qo,Jd,Jf],[Jj,Jc,J3,Jx,Jd],[Jj,Jc,K0,Jd,Jf],[Jj,Jc,VX,Jd,Jf],[Jj,Jc,Jk,Jx,Jf],[Jj,Jc,YB,Jd,Jf],[Jj,Jc,YC,Jd,Jf],[Jj,Jc,Jg,Jd,K1],[Jj,Jc,Jg,Jd,JW],[Jj,Jc,Jd,K1],[Jj,Jc,Jd,K1,Jf],[Jj,Jc,Jd,Qr,Jf],[Jj,Jc,Jd,Vs,Jf],[Jj,Jc,JW,Jh,Jf],[Jj,JV,Jg,Jd,Jf],[Kp,JD,Jb,Jc,Jf],[Kp,Jb,Jc,Jx,Jf],[Kp,Jb,Jc,Jd,JW],[Kp,Jb,Jc,Jd,Qt],[Kp,Jb,Jc,Jd,KK],[Kq,JE,Jb,Jd,Jf],[Kq,Jb,Jw,Jd,Jf],[Kq,Jb,Jc,JV,Jd],[Kq,Jb,Jc,Jd,Qs],[Kq,Jb,Jc,Jd,KL],[Qc,Je,Jc,Jh,Jp],[Qd,Je,Jg,Jd,Jo],[0x0000eccc0000eccc,Jc,VX,Jd,Jf],[VA,Jt,Jg,Jd,Jf],[VB,Js,Jc,Jh,Jf],[JC,JD,Je,Jb,Jc],[JC,JD,Je,Jc,Jk],[JC,JD,Jb,Jc,Jf],[JC,JD,Jc,Jk,Jf],[JC,KM,Je,Jc,Jd],[JC,KM,Jc,Jd,Jf],[JC,JM,Je,Jd,Ja],[JC,JE,Je,Jb,Jd],[JC,JE,Je,Jk,Jd],[JC,JE,Jb,Jd,Jf],[JC,JE,Jk,Jd,Jf],[JC,JN,Je,Jc,Ja],[JC,Jr,Je,Jc,Jd],[JC,Jr,Jc,Jd,Jf],[JC,Je,Jb,Jm,Jq],[JC,Je,Ji,Jv,Ja],[JC,Je,Jc,Jh,Jq],[JC,Je,Jc,Jh,Jp],[JC,Je,Jc,YM,Jp],[JC,Je,Jk,Jm,Jq],[JC,Je,Jg,Jd,Jq],[JC,Je,Jg,Jd,Jo],[JC,Je,Jd,YL,Jo],[JC,Jb,Ji,Jm,Jf],[JC,Jb,Jw,Jd,Jf],[JC,Jb,Jc,Jx,Jf],[JC,Ji,Jc,Jh,Jf],[JC,Ji,Jk,Jm,Jf],[JC,Ji,Jg,Jd,Jf],[JC,Jw,Jk,Jd,Jf],[JC,Jc,K0,Jd,Jf],[JC,Jc,Jk,Jx,Jf],[JC,Jc,Jg,Jd,Jf],[JC,Jc,Jd,Jh,Jf],[Js,Jn,Je,Jh,Jo],[Js,Jn,Jc,Jh,Jf],[Js,Jz,Je,Jh,Jo],[Js,Jz,Jc,Jh,Jf],[Js,JD,Je,Jc,Jh],[Js,JD,Jb,Jw,Jd],[Js,JD,Jc,Jh,Jf],[Js,JO,Je,Jc,Jh],[Js,Qh,Je,Jc,Jh],[Js,JE,Je,Jd,Jh],[Js,JE,Jb,Jx,Jd],[Js,JE,Jd,Jh,Jf],[Js,JP,Je,Jh,Jp],[Js,Je,Kd,Jh,Jp],[Js,Je,Jc,Jh,JQ],[Js,Je,Jc,Jh,Q1],[Js,Je,Jc,Jh,Jq],[Js,Je,Jc,Jh,Vy],[Js,Je,Jg,Jh,Jq],[Js,Jb,Jc,Jd,K1],[Js,Jb,Jc,Jd,JW],[Js,QS,Jc,Jd,Jf],[Js,Ji,Jc,Jh,Jf],[Js,Ji,Jg,Jh,Jf],[Js,Jw,Jd,Jh,Jf],[Js,Jc,J4,Jh,Jf],[Js,Jc,Jk,Jd,Jf],[Js,Jc,Jx,Jh,Jf],[Js,Jc,Jd,Kv,Jf],[Jt,JD,Je,Jc,Jg],[Jt,JD,Jb,Jw,Jc],[Jt,JD,Jc,Jg,Jf],[Jt,JO,Je,Jg,Jo],[Jt,Jl,Je,Jg,Jp],[Jt,Jl,Jg,Jd,Jf],[Jt,Jy,Je,Jg,Jp],[Jt,Jy,Jg,Jd,Jf],[Jt,JE,Je,Jg,Jd],[Jt,JE,Jb,Jc,Jx],[Jt,JE,Jg,Jd,Jf],[Jt,JP,Je,Jg,Jd],[Jt,Qk,Je,Jg,Jd],[Jt,Je,Jg,Ke,Jo],[Jt,Je,Jg,Jd,JR],[Jt,Je,Jg,Jd,Q2],[Jt,Je,Jg,Jd,Jq],[Jt,Je,Jg,Jd,Vw],[Jt,Je,Jg,Jh,Jq],[Jt,Jb,Jc,KZ,Jd],[Jt,Jb,Jc,JV,Jd],[Jt,QS,Jc,Jd,Jf],[Jt,Ji,Jg,Jd,Jf],[Jt,Ji,Jg,Jh,Jf],[Jt,J8,Jg,Jd,Jf],[Jt,Jw,Jg,Jd,Jf],[Jt,Jc,Jk,Jd,Jf],[Jt,Jc,Ku,Jd,Jf],[Jt,Jc,Jg,Jx,Jf],[Qe,Jb,Jf,Jq],[Kj,Jb,Ji,Jw,Ja],[Kj,Jb,Jc,Jf,Jq],[0x0033ccee0033ccee,Jr,Jc,Jd,Jf],[Kg,Jl,JX,Jg,Ja],[Jn,J6,JY,Jh,Ja],[Jn,Jb,J3,Jx,Ja],[V6,Je,Ji,Jh,Ja],[V6,Je,Jk,Jd,Ja],[Qg,Jb,J3,Jd,Ja],[QO,Je,Jb,Jd,JR],[Qx,Jb,Jc,KU,Jf],[XM,Jb,Jc,Jd,Ja],[Jz,Jy,Je,Jk,Ja],[Jz,JN,Je,Jg,Ja],[VC,JE,Jb,Jd,Ja],[JD,VG,Jb,Jc,Ja],[JD,Jb,Ji,Km,Ja],[JD,Jb,JU,Jc,Jf],[JD,Jb,Jw,Jk,Ja],[JD,Jb,Jc,Vv,Jq],[JD,Jb,Jg,Jf,Jq],[JD,Jw,Jk,Ja],[JD,Jw,Jg,Jh,Ja],[JD,Jc,K0,Jk,Ja],[VE,KC,Jb,Jc,Ja],[VE,0xaaffaffaaaffaffa,Jb,Jc,Ja],[Kk,Jb,Ji,Jx,Ja],[Kk,Jb,Jd,Jf,Jq],[0x0303cece0303cece,Jr,Jc,Jd,Jf],[KM,Jw,Jk,Jd,Ja],[KM,Jc,Jk,Jx,Ja],[VF,JX,Jb,Jc,Ja],[VF,0xabfeabfeabfeabfe,Jb,Jc,Ja],[J1,JG,Je,Jg,Ja],[J1,JG,Je,Jh,Ja],[J1,JG,Je,Jv,Ja],[J1,Jm,Jf,Jq],[JM,Jy,Je,Jh,Ja],[JM,JN,Je,Jg,Ja],[JM,JN,Je,Jh,Ja],[JM,Je,Ji,Ka,Ja],[JM,Je,JU,Jd,Ja],[JM,Je,Jk,Jh,Ja],[JM,Je,Jk,Jv,Ja],[JM,Je,Jd,Ja,J0],[JM,Je,Jh,Ja,Jq],[JM,KP,Ji,Jh,Ja],[JM,KP,Jc,Jh,Ja],[JM,KP,Jk,Jd,Ja],[JM,KP,Jg,Jh,Ja],[JM,Jb,Jd,Jf,Jq],[JM,Ji,Jh,Ja,Jf],[JM,Jk,Jd,Ja,Jf],[Jl,Jb,Jw,J5,Ja],[Xc,Je,Ji,Jg,Ja],[Xc,Je,Jc,Jk,Ja],[Qj,Jb,Jc,J5,Ja],[QP,Je,Jb,Jc,JQ],[Qz,Jb,Jd,KU,Jf],[XR,Jb,Jc,Jd,Ja],[JE,Jb,Ji,Kn,Ja],[JE,Jb,JU,Jd,Jf],[JE,Jb,Jk,Jx,Ja],[JE,Jb,Jd,Vv,Jq],[JE,Jb,Jh,Jf,Jq],[JE,K0,Jk,Jd,Ja],[JE,Jk,Jx,Ja],[JE,Jg,Jx,Jh,Ja],[VI,KD,Jb,Jd,Ja],[VI,0xafafaffaafafaffa,Jb,Jd,Ja],[VJ,JY,Jb,Jd,Ja],[VJ,0xafbeafbeafbeafbe,Jb,Jd,Ja],[JN,Je,Ji,J9,Ja],[JN,Je,JU,Jc,Ja],[JN,Je,Jc,Ja,J0],[JN,Je,Jk,Jg,Ja],[JN,Je,Jk,Jv,Ja],[JN,Je,Jg,Ja,Jq],[JN,KQ,Ji,Jg,Ja],[JN,KQ,Jc,Jk,Ja],[JN,KQ,Jg,Jd,Ja],[JN,KQ,Jg,Jh,Ja],[JN,Jb,Jc,Jf,Jq],[JN,Ji,Jg,Ja,Jf],[JN,Jc,Jk,Ja,Jf],[XU,Je,Jb,Ji,Ja],[0x0ff0cffc0ff0cffc,Je,Jb,Ji,Ja],[JG,Xi,Jb,Jg,Ja],[JG,Xi,Jb,Jh,Ja],[JG,Xi,Jb,Jv,Ja],[JG,Q7,Jb,Jh,Ja],[JG,Q8,Jb,Jg,Ja],[JG,Je,Jb,Jk,Ja],[JG,Je,Ji,Ja,Ju],[JG,Je,Jk,Jg,Ja],[JG,Je,Jk,Jh,Ja],[JG,Je,Jk,Jv,Ja],[JG,Je,Jk,Ja],[JG,Je,Jg,Jh,Ja],[JG,JX,Jb,Jc,Ja],[JG,JX,Jb,Jg,Ja],[JG,JY,Jb,Jd,Ja],[JG,JY,Jb,Jh,Ja],[JG,KX,Jb,Ji,Ja],[JG,KX,Jb,Jc,Ja],[JG,KX,Jb,Jg,Ja],[JG,KX,Jb,Jd,Ja],[JG,KX,Jb,Jh,Ja],[JG,KX,Jb,Jm,Ja],[JG,KX,Jb,Jv,Ja],[JG,Jb,Ji,Ja,Jf],[KN,Je,Jg,Jh,Ja],[KN,Jg,Jh,Ja,Jf],[VK,0xafffaffaafffaffa,Jb,Jm,Ja],[0x3030ecec3030ecec,Jr,Jc,Jd,Jf],[0x3300eecc3300eecc,Jr,Jc,Jd,Jf],[KF,Jb,Jf,Jq],[Jr,Jb,Ji,KT,Ja],[Jr,Jb,QW,Jx,Ja],[Jr,Jb,Jw,QX,Ja],[Jr,Jb,Jm,Jf,Jq],[Jr,JU,Jc,Jd,Jf],[Jr,Jw,Jk,Jd,Ja],[Jr,Jc,Jk,Jx,Ja],[K2,Jb,Jm,Jf,Jq],[Q5,Jb,Jc,Jx,Ja],[X3,JX,Jb,Jc,Ja],[Q6,Jb,Jw,Jd,Ja],[X5,JY,Jb,Jd,Ja],[Je,0xc3c3c3f0c3c3c3f0,Jb,Jd,Ja],[Je,Yf,Jb,Jd,Ja],[Je,0xcc33cf30cc33cf30,Jb,Jc,Ja],[Je,Yh,Jb,Jc,Ja],[Je,Jb,Vb,Ji,Ja],[Je,Jb,Ji,Qr,Ja],[Je,Jb,Vg,Jc,Ja],[Je,Jb,Vj,Jd,Ja],[Je,Jb,Qo,Jm,Ja],[Je,Jb,QY,J5,Ja],[Je,Jb,J3,QZ,Ja],[Je,Jb,Jv,Jf,Jq],[Je,Ve,Ji,Ja,Ju],[Je,Ji,JU,Jv,Ja],[Je,Ji,Jk,XD,Ja],[Je,Ji,Jv,Ja,J0],[Je,Jc,Qb,KJ,Ja],[Je,Jc,XB,Jh,Jp],[Je,K9,KH,Jd,Ja],[Je,Jk,Jv,Ja,Jq],[Je,Xz,Jg,Jd,Jo],[Je,Jg,Jh,Jf,Jq],[Je,Jv,Ja,Jq,J0],[JX,Ji,Jg,Jh,Ja],[KP,Jb,Ji,Jv,Ja],[KP,Ji,Jg,Jh,Ja],[JY,Ji,Jg,Jh,Ja],[KQ,Jb,Ji,Jv,Ja],[KQ,Ji,Jg,Jh,Ja],[KX,Jb,Ji,Jv,Ja],[Yf,Jb,Jd,Ja,Jf],[Yh,Jb,Jc,Ja,Jf],[Jb,Yi,Jc,Jd,Jf],[Jb,Xr,Ji,Ja,Jf],[Jb,Vb,Ji,Ja,Jf],[Jb,JB,Jd,Qt,Jo],[Jb,JB,Jd,Jf,Jq],[Jb,JA,Jc,Qs,Jp],[Jb,JA,Jc,Jf,Jq],[Jb,Ve,Ji,Ja,Jf],[Jb,0xf000ecccf000eccc,Jc,Jd,Jf],[Jb,Ji,JU,Jm,Jf],[Jb,Ji,Yt,Ja],[Jb,Ji,Vf,Jc,Ja],[Jb,Ji,Vi,Jd,Ja],[Jb,Ji,Qr,Ja,Jf],[Jb,Ji,Vs,Ja,Jf],[Jb,Ji,Jv,Jf,Jq],[Jb,JU,Jw,Jd,Jf],[Jb,JU,Jc,Jx,Jf],[Jb,0xf000fcdcf000fcdc,Jc,Jd,Jf],[Jb,0xf000fdccf000fdcc,Jc,Jd,Jf],[Jb,Vg,Jc,Ja,Jf],[Jb,Jw,J3,Jd,KU],[Jb,Jw,Jh,Jf,Jq],[Jb,Jc,JV,J5,Ja],[Jb,Jc,JV,Jq],[Jb,Jc,0xf0ffa0faf0ffa0fa,Ja,JQ],[Jb,Jc,QG,Qs,Jp],[Jb,Jc,Jx,J5,KU],[Jb,Jc,Kn,Jf,Jq],[Jb,Jc,Kv,Jf,Jq],[Jb,Vj,Jd,Ja,Jf],[Jb,Qo,Jm,Ja,Jf],[Jb,QY,J5,Ja,Jf],[Jb,KR,Jf,Jq],[Jb,J3,Jd,JW,Ja],[Jb,J3,QZ,Ja,Jf],[Jb,Jk,Jm,Jf,Jq],[Jb,Km,Jd,Jf,Jq],[Jb,Ku,Jd,Jf,Jq],[Jb,Jg,Jx,Jf,Jq],[Jb,Jd,JW,Jq],[Jb,Jd,0xff0faf0aff0faf0a,Ja,JR],[Jb,Jd,QH,Qt,Jo],[Jb,Qa,Jf,Jq],[Jb,KT,Jf,Jq],[Jb,Vq,Jf,Jq],[Jb,Vr,Jf,Jq],[Jb,Jm,Ja,XE,0xffffaffaffffaffa],[Jb,Jm,Vv,Jf,Jq],[Jb,Jm,Jf,Jq,J0],[Jb,Jv,Jf,Jq],[K8,Jg,Jh,Ja,Jf],[Ji,JU,Jc,Jh,Jf],[Ji,JU,Jg,Jd,Jf],[Ji,Jc,Vo,Jh,Jf],[Ji,Jk,Jv,Ja,Jf],[Ji,Vl,Jg,Jd,Jf],[Ji,Ku,Jh,Ja,Jf],[Ji,Jg,Kv,Ja,Jf],[Ji,Jg,Jh,Jf,Jq],[QE,Jg,Jh,Ja,Jf],[QF,Jg,Jh,Ja,Jf],[JU,Jc,Jg,Jd,Jf],[JU,Jc,Jd,Jh,Jf],[Jw,Vl,Jg,Jd,Jf],[Jc,YA,Jk,Jd,Jf],[Jc,Jk,Jh,Jf,Jq],[Jc,Xz,Jg,Jd,Jf],[Jc,0xfcfc2020fcfc2020,Ku,Jd,Jf],[Jc,Jg,K1,Jh,Ja],[Jc,Jg,JW,Jh,Ja],[Jc,Jg,Jh,Jf,Jq],[Jc,Jx,Vo,Jh,Jf],[Jc,Jd,XB,Jh,Jf],[Jc,Jd,0xffcc2200ffcc2200,Kv,Jf],[Jc,Jh,Jf,Jq,J0],[KZ,Jg,Jd,Jh,Ja],[JV,Jg,Jd,Jh,Ja],[Jk,Jg,Jd,Jf,Jq],[Jk,Jm,Jf,Jq],[Jg,Jd,Jh,Jf,Jq],[Jg,Jd,Jf,Jq,J0],[Jg,Jh,Jf,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 89) (nx := s8_x_3) (decHints s8_P 393 [0xd4da1f26c44c44af,0x12dfd5d50ffd61f4,0x0fcd00f4d32fbd12,0x7ff0f90f9d9d50f0,0x1251fdd10fa1fdd5,0xbdd0fd0f9d03fcd2,0xfd3f71f82f81fa5f,0x14f4d04f35d10f63,0xff9f73fe0f1b1f9d,0x1fe0f5d73ff9f210,0x2e0f91f0182f57f6,0xf24d1730df630df1,0x2bf5f9d200f12bd0,0xdd72f51f392f63f1,0x41ffd2d3b1f27d02,0xfa2f291f92f13d01,0x0fc1fa3fb2f93f83,0xe1fc2f65fd1f67f6,0x80f2b1e70f80f70f,0xf65f60fe1fa2fc2f,0xfb2f080fc1f80f80,0x1fa3fd1f93f67f83,0xfb60dfd2fd2fb3ff,0xd2f8f1fb3f175f75,0x2fe2fe2fa60df75f,0x2f02f201f01f02f1,0x22f0134f01fe2f71,0xd5f85f011f14d2af,0xcdbd11f041f12dfd,0x2fa2f860df32f00f,0xe2fd2f83f860df12,0xa3fb2f029dd5f93f,0xf95f77f85f92bf2f,0x06fc3fc3f1c3f090,0x0f72f51fdd2afc1f,0x122f60f760df03fd,0x1f75fd1f760df67f,0xfb5fb5f1b5f0a5f0,0x3fe3f087f65f8c0d,0xf2f21f97f21fc5ff,0x7fa7f0163f97f1af,0xf24f01f9f73fe0fb,0x7f61fe1fc2f14f04,0x87fd3ff5f0af0af5,0xf11f70f54f70fa0f,0x7f24ff2f95f85f77,0xf0f5f2b82f234f1a,0x81f8c0df071f070d,0xf91f3af92ff0f06f,0x14f32f04f2ba0fe5,0x0f116f02afa1f03f,0x0b1fd5f50f44f201,0x153fa0f05d92bb7f,0x1020e5f10244f16f,0xaf2b54f54f22f010,0x5f8b630df730df13,0xa0f97ff5f90ff5fa,0xbb5fc3f44f16f80f,0x6c8f1fb3fa0f44cb,0xa0fa0f412f02f54f,0x48454f792b330df0,103]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 490 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[QK,JP,KD,Jb,Jd,Ja],[Qu,Js,Je,Jc,Jh,Ja],[Qu,Js,Jb,Jc,Jd,Jf],[Qu,Je,Jc,Jg,Jh,Ja],[QL,JO,KC,Jb,Jc,Ja],[Qv,Jt,Je,Jg,Jd,Ja],[Qv,Jt,Jb,Jc,Jd,Jf],[Qv,Je,Jg,Jd,Jh,Ja],[XI,Jb,Jc,Jd,Ja,KW],[0x0000a8fc0000a8fc,Je,Jb,Jc,Jd,Ja],[XJ,Jb,Jc,Jd,Ja,KV],[JZ,Jz,Jc,Jg,Jh,Ja],[JZ,Jy,Jg,Jd,Jh,Ja],[JZ,Jb,Ji,Jv,Ja],[JZ,Ji,Jg,Jh,Ja],[0x0000aafe0000aafe,Jb,Jc,Jg,Jd,Ja],[0x0000af8c0000af8c,Je,Jb,Jc,Jd,Ja],[0x0000afae0000afae,Jb,Jc,Jd,Jh,Ja],[Jj,Qe,Jb,Jc,Jd,Jf],[Jj,Kj,Jr,Jc,Jd,Jf],[Jj,Kj,Jc,Jd,Jf],[Jj,XL,Jb,Jc,Jd,Jf],[Jj,Jn,JD,Jb,Jc,Jf],[Jj,Jn,Jl,Jb,Jc,Jf],[Jj,Jn,Jl,Jb,Jd,Jf],[Jj,Jn,Jr,Jc,Jd,Jf],[Jj,Jn,Je,Jb,Jd,JR],[Jj,Jn,Je,JA,Jc,Ja],[Jj,Jn,Jb,Ji,Jd,Jf],[Jj,Jn,Jb,Jc,Jx,Jf],[Jj,Jn,Jb,Jc,Jd,JW],[Jj,Jn,Jb,Jc,Jd,KK],[Jj,Jn,Jb,Jc,Jm,Jf],[Jj,Jn,JB,Jc,Jd,Jf],[Jj,Jn,Jc,Jg,Jd,Jf],[Jj,Jn,Jc,Jh,Jf],[Jj,Qg,Jb,Jc,Jd,Jf],[Jj,Jz,Jc,Jg,Jd,Jf],[Jj,Jz,Jc,Jd,Jf],[Jj,JD,Jb,Ji,Jc,Jf],[Jj,JD,Jb,Jw,Jc,Jd],[Jj,JD,Jb,Jc,Jx,Jd],[Jj,JD,Jc,Jg,Jd,Jf],[Jj,JD,Jc,Jh,Jf],[Jj,Kk,Jr,Jc,Jd,Jf],[Jj,Kk,Jc,Jd,Jf],[Jj,JM,Je,Ji,Jd,Ja],[Jj,XQ,Jb,Jc,Jd,Jf],[Jj,Jl,JE,Jb,Jd,Jf],[Jj,Jl,Jr,Jc,Jd,Jf],[Jj,Jl,Je,Jb,Jc,JQ],[Jj,Jl,Je,JB,Jd,Ja],[Jj,Jl,Jb,Ji,Jc,Jf],[Jj,Jl,Jb,Jw,Jd,Jf],[Jj,Jl,Jb,Jc,JV,Jd],[Jj,Jl,Jb,Jc,Jd,KL],[Jj,Jl,Jb,Jd,Jm,Jf],[Jj,Jl,JA,Jc,Jd,Jf],[Jj,Jl,Jc,Jd,Jh,Jf],[Jj,Jl,Jg,Jd,Jf],[Jj,Qj,Jb,Jc,Jd,Jf],[Jj,Jy,Jc,Jd,Jh,Jf],[Jj,Jy,Jc,Jd,Jf],[Jj,JE,Jb,Ji,Jd,Jf],[Jj,JE,Jb,Jw,Jc,Jd],[Jj,JE,Jb,Jc,Jx,Jd],[Jj,JE,Jc,Jd,Jh,Jf],[Jj,JE,Jg,Jd,Jf],[Jj,JN,Je,Ji,Jc,Ja],[Jj,Kf,Je,Jb,Ji,Ja],[Jj,Kf,Je,Jb,Jc,Ja],[Jj,Kf,Je,Jb,Jd,Ja],[Jj,Kf,Je,Jb,Jm,Ja],[Jj,KN,Jb,Jc,Jd,Jf],[Jj,QQ,Jr,Jc,Jd,Jf],[Jj,QR,Jr,Jc,Jd,Jf],[Jj,Jr,K5,Jc,Jd,Jf],[Jj,Jr,K7,Jc,Jd,Jf],[Jj,Jr,Ji,Jc,Jd,Jf],[Jj,Jr,Jw,Jc,Jd],[Jj,Jr,Jc,J3,Jd,Jf],[Jj,Jr,Jc,Jx,Jd],[Jj,Jr,Jc,Jd,J5,Jf],[Jj,Jr,Jc,Jd,Jm,Jf],[Jj,Je,Jb,Jc,Jm,JQ],[Jj,Je,Jb,Jd,Jm,JR],[Jj,Je,JB,Ji,Jd,Ja],[Jj,Je,JB,Jc,Jd,JQ],[Jj,Je,JB,Jc,Jd,KV],[Jj,Je,JA,Ji,Jc,Ja],[Jj,Je,JA,Jc,Jd,JR],[Jj,Je,JA,Jc,Jd,KW],[Jj,Je,Ji,Jk,Jm,Ja],[Jj,Je,Ji,Jv,Ja],[Jj,Je,Jc,Jg,Jd,JQ],[Jj,Je,Jc,Jg,Jd,Q1],[Jj,Je,Jc,Jd,Jh,JR],[Jj,Je,Jc,Jd,Jh,Q2],[Jj,Je,Jc,Jh,JQ],[Jj,Je,Jg,Jd,JR],[Jj,JS,Jb,Jc,Jd,JQ],[Jj,JS,JB,Jc,Jd,Ja],[Jj,JS,Jc,Jg,Jd,Ja],[Jj,JX,Jc,Jg,Jd,Ja],[Jj,JT,Jb,Jc,Jd,JR],[Jj,JT,JA,Jc,Jd,Ja],[Jj,JT,Jc,Jd,Jh,Ja],[Jj,JY,Jc,Jd,Jh,Ja],[Jj,Jb,K8,Jc,Jd,Jf],[Jj,Jb,Ji,Jw,Jd,Jf],[Jj,Jb,Ji,Jc,Jx,Jf],[Jj,Jb,Ji,Jc,Jm,Jf],[Jj,Jb,Ji,Jd,Jm,Jf],[Jj,Jb,Ji,Jm,Jf],[Jj,Jb,QE,Jc,Jd,Jf],[Jj,Jb,QF,Jc,Jd,Jf],[Jj,Jb,Jc,JV,Jd],[Jj,Jb,Jc,JV,Jd,Jf],[Jj,Jb,Jc,VT,Jd,Jf],[Jj,Jb,Jc,Jd,JW],[Jj,Jb,Jc,Jd,JW,Jf],[Jj,Jb,Jc,Jd,VY,Jf],[Jj,Jb,Jc,Jd,KT,Jf],[Jj,Jb,Jc,Jd,Vq,Jf],[Jj,Jb,Jc,Jd,Vr,Jf],[Jj,Jb,Jc,Jd,JQ,KK],[Jj,Jb,Jc,Jd,JR,KL],[Jj,JB,Jc,Jd,Jf],[Jj,JA,Jc,Jd,Jf],[Jj,Ji,Jc,Jk,Jd,Jf],[Jj,Ji,Jc,Jg,Jd,Jf],[Jj,Ji,Jc,Jd,Jh,Jf],[Jj,Ji,Jc,Jh,Jf],[Jj,Ji,Jg,Jd,Jf],[Jj,J8,Jc,Jd,Jh,Jf],[Jj,Jw,Jc,Ku,Jd,Jf],[Jj,Jw,Jc,Jg,Jd,Jf],[Jj,Jw,Jc,Jd,Jh,Jf],[Jj,Jw,Jg,Jd,Jf],[Jj,Jc,J3,Jd,Jf],[Jj,Jc,J4,Jg,Jd,Jf],[Jj,Jc,Jk,Jd,Jf],[Jj,Jc,Km,Jg,Jd,Jf],[Jj,Jc,Km,Jd,Jf],[Jj,Jc,Ku,Jd,Jf],[Jj,Jc,Jg,Jx,Jd,Jf],[Jj,Jc,Jx,Jd,Kv,Jf],[Jj,Jc,Jx,Jd,Jh,Jf],[Jj,Jc,Jx,Jh,Jf],[Jj,Jc,Jd,J5,Jf],[Jj,Jc,Jd,Kn,Jh,Jf],[Jj,Jc,Jd,Kn,Jf],[Jj,Jc,Jd,Kv,Jf],[Jj,Jc,Jd,Jv,Jf],[Kp,Jn,Jb,Jc,Jd,Jf],[Kp,KB,Jb,Jc,Jd,Ja],[Kp,Je,Jb,Jc,Jd,JQ],[Kp,Je,Jb,Jc,Jd,Jf],[Kp,Je,Jb,Jc,Jd,KV],[Kp,Je,JB,Jc,Jd,Ju],[Kp,JS,Jb,Jc,Jd,Ja],[Kp,Jb,JB,Jc,Jd,Jf],[Kp,Jb,Jc,Jd,Jf],[0x0000ccfe0000ccfe,Je,Jb,Jc,Jd,Ja],[Kq,Jl,Jb,Jc,Jd,Jf],[Kq,KA,Jb,Jc,Jd,Ja],[Kq,Je,Jb,Jc,Jd,JR],[Kq,Je,Jb,Jc,Jd,Jf],[Kq,Je,Jb,Jc,Jd,KW],[Kq,Je,JA,Jc,Jd,Ju],[Kq,JT,Jb,Jc,Jd,Ja],[Kq,Jb,JA,Jc,Jd,Jf],[Kq,Jb,Jc,Jd,Jf],[0x0000cfce0000cfce,Je,Jb,Jc,Jd,Ja],[Qc,Je,Jb,Jc,Jd,V0],[Qc,Je,Jb,Jc,Jd,Jo],[Qc,Je,Jb,Jc,Jd,Jp],[Qc,Je,Kw,Jc,Jd,Ju],[Qc,Je,Jc,Jd,Jh,Ja],[Qd,Je,Jb,Jc,Jd,V1],[Qd,Je,Jb,Jc,Jd,Jo],[Qd,Je,Jb,Jc,Jd,Jp],[Qd,Je,Kx,Jc,Jd,Ju],[Qd,Je,Jc,Jg,Jd,Ja],[0x0000ecfc0000ecfc,Je,Jb,Jc,Jd,Ja],[0x0000efcc0000efcc,Je,Jb,Jc,Jd,Ja],[QN,Je,Jb,Jv,Ja],[QN,Je,Jg,Jh,Ja],[VA,Jt,Je,Jg,Jd,Ja],[VA,Jt,Jb,Jc,Jd,Jf],[Kb,Jz,Je,Jg,Jh,Ja],[Kb,JX,Jb,Jg,Jd,Ja],[VB,Js,Je,Jc,Jh,Ja],[VB,Js,Jb,Jc,Jd,Jf],[JC,Je,Jb,Ji,Jm,Ja],[JC,Je,Jb,Jc,Jd,Jf],[JC,Je,Jb,Jc,Jd,Jq],[JC,Je,Jb,Jc,Jd,Jo],[JC,Je,Jb,Jc,Jd,J0],[JC,Je,Jb,Jc,Jd,Jp],[JC,Je,Ji,Jc,Jh,Ja],[JC,Je,Ji,Jk,Jm,Ja],[JC,Je,Ji,Jg,Jd,Ja],[JC,Je,Jc,Jk,Jd,Jf],[JC,Je,Jc,Jk,Jd,Ju],[JC,Je,Jc,Jk,Jd,Jq],[JC,Je,Jc,Jk,Jd,Jo],[JC,Je,Jc,Jk,Jd,J0],[JC,Je,Jc,Jk,Jd,Jp],[JC,Je,Jc,KH,Jd,Jp],[JC,Je,Jc,Jg,Jd,Ja],[JC,Je,Jc,Jd,KJ,Jo],[JC,Je,Jc,Jd,Jh,Ja],[JC,Jb,Ji,Jc,Jd,Jf],[JC,Jb,Jc,Jk,Jd,Jf],[JC,Jb,Jc,Jd,Jf],[JC,Ji,Jc,Jk,Jd,Jf],[JC,Jc,Jk,Jd,Jf],[0x0000fcec0000fcec,Je,Jb,Jc,Jd,Ja],[Js,Jn,Je,Jb,Jd,Jo],[Js,Jn,Je,Jc,Jh,Ja],[Js,Jn,Jb,Jc,Jd,Jf],[Js,Jz,Je,Jb,Jd,Jo],[Js,Jz,Je,Jc,Jd,Ju],[Js,Jz,Je,Jc,Jh,Ja],[Js,Jz,Jb,Jc,Jd,Jf],[Js,JD,Je,Jb,Jc,Jd],[Js,JD,Jb,Jc,Jd,Jf],[Js,JO,Je,Jb,Jc,Jd],[Js,Qh,Je,Jb,Jc,Jd],[Js,JE,Je,Jb,Jd],[Js,JE,Jb,Jd,Jf],[Js,JP,Je,Jb,Jd,Jp],[Js,Qm,Je,Jb,Jd,Ja],[Js,Je,Jb,Kd,Jd,Jp],[Js,Je,Jb,Jc,Jd,JQ],[Js,Je,Jb,Jc,Jd,Q1],[Js,Je,Jb,Jc,Jd,Vt],[Js,Je,Jb,Jc,Jd,YP],[Js,Je,Jb,Jc,Jd,Vu],[Js,Je,Jb,Jc,Jd,Jq],[Js,Je,Jb,Jc,Jd,Vy],[Js,Je,Jb,Jg,Jd,Jq],[Js,Je,QS,Jc,Jd,Ja],[Js,Je,Kx,Jc,Jd,Ja],[Js,Je,Ji,Jc,Jh,Ja],[Js,Je,Ji,Jg,Jd,Ju],[Js,Je,Ji,Jg,Jh,Ja],[Js,Je,Jc,J4,Jh,Ja],[Js,Je,Jc,Jk,Jd,Ja],[Js,Je,Jc,Jg,Jd,JL],[Js,Je,Jc,Jg,Jh,Jp],[Js,Je,Jc,Jd,Jh,Jf],[Js,Je,Jc,Jd,Jh,Jo],[Js,Je,Jc,Jd,Jh,JK],[Js,Je,Jc,Jd,Jh,Jp],[Js,Je,Jc,Jd,Jh,JL],[Js,Je,Jc,Jh,Jp],[Js,Je,Jg,Jd,Jh,Jo],[Js,0xaaaaaafeaaaaaafe,Jb,Jc,Jd,Ja],[Js,JS,Jb,Jc,Jd,Ja],[Js,JX,Jb,Jc,Jd,Ja],[Js,Jb,Ji,Jc,Jd,Jf],[Js,Jb,Ji,Jg,Jd,Jf],[Js,Jb,Jw,Jc,Jd,Jf],[Js,Jb,Jw,Jg,Jd,Jf],[Js,Jb,Jw,Jd,Jf],[Js,Jb,Jc,J4,Jd,Jf],[Js,Jb,Jc,Km,Jd,Jf],[Js,Jb,Jc,Jx,Jd,Jf],[Js,Jc,Jg,Jd,Jh,Jf],[Js,Jc,Jd,Jh,Jf],[0x0000fecc0000fecc,Je,Jb,Jc,Jd,Ja],[0x0000feee0000feee,Je,Jc,Jk,Jd,Ja],[Kc,Jy,Je,Jg,Jh,Ja],[Kc,JY,Jb,Jc,Jh,Ja],[Jt,JD,Je,Jb,Jc],[Jt,JD,Jb,Jc,Jf],[Jt,JO,Je,Jb,Jc,Jo],[Jt,Jl,Je,Jb,Jc,Jp],[Jt,Jl,Je,Jg,Jd,Ja],[Jt,Jl,Jb,Jc,Jd,Jf],[Jt,Jy,Je,Jb,Jc,Jp],[Jt,Jy,Je,Jc,Jd,Ju],[Jt,Jy,Je,Jg,Jd,Ja],[Jt,Jy,Jb,Jc,Jd,Jf],[Jt,JE,Je,Jb,Jc,Jd],[Jt,JE,Jb,Jc,Jd,Jf],[Jt,JP,Je,Jb,Jc,Jd],[Jt,Qk,Je,Jb,Jc,Jd],[Jt,Je,Qn,Jb,Jc,Ja],[Jt,Je,Jb,Jc,Ke,Jo],[Jt,Je,Jb,Jc,Jd,JR],[Jt,Je,Jb,Jc,Jd,Q2],[Jt,Je,Jb,Jc,Jd,Vt],[Jt,Je,Jb,Jc,Jd,Vu],[Jt,Je,Jb,Jc,Jd,YQ],[Jt,Je,Jb,Jc,Jd,Jq],[Jt,Je,Jb,Jc,Jd,Vw],[Jt,Je,Jb,Jc,Jh,Jq],[Jt,Je,QS,Jc,Jd,Ja],[Jt,Je,Kw,Jc,Jd,Ja],[Jt,Je,Ji,Jc,Jh,Ju],[Jt,Je,Ji,Jg,Jd,Ja],[Jt,Je,Ji,Jg,Jh,Ja],[Jt,Je,J8,Jg,Jd,Ja],[Jt,Je,Jc,Jk,Jd,Ja],[Jt,Je,Jc,Jg,Jd,Jf],[Jt,Je,Jc,Jg,Jd,Jo],[Jt,Je,Jc,Jg,Jd,JK],[Jt,Je,Jc,Jg,Jd,Jp],[Jt,Je,Jc,Jg,Jd,JL],[Jt,Je,Jc,Jg,Jh,Jp],[Jt,Je,Jc,Jd,Jh,JK],[Jt,Je,Jg,Jd,Jh,Jo],[Jt,Je,Jg,Jd,Jo],[Jt,0xaaaaafaeaaaaafae,Jb,Jc,Jd,Ja],[Jt,JT,Jb,Jc,Jd,Ja],[Jt,JY,Jb,Jc,Jd,Ja],[Jt,Jb,Ji,Jc,Jd,Jf],[Jt,Jb,Ji,Jc,Jh,Jf],[Jt,Jb,J8,Jc,Jd,Jf],[Jt,Jb,Jw,Jc,Jd,Jf],[Jt,Jb,Jc,Jx,Jd,Jf],[Jt,Jb,Jc,Jx,Jh,Jf],[Jt,Jb,Jc,Jx,Jf],[Jt,Jb,Jc,Jd,Kn,Jf],[Jt,Jc,Jg,Jd,Jh,Jf],[Jt,Jc,Jg,Jd,Jf],[V2,Je,Jb,Jc,Jd,Jf],[V2,Jb,Jc,Jd,Jf],[Qe,Je,Jb,Ji,Ja],[Qe,Jb,Ji,Ja,Jf],[Qw,Jy,JY,Jb,Jd,Ja],[Kj,Je,K7,Jb,Jc,Ja],[Kj,Je,Jb,Ji,Jc,Ja],[Kj,K7,Jb,Jc,Ja,Jf],[Kj,Jb,Ji,Jc,Ja,Jf],[Kj,Jb,Jw,Jc,Jd,Ja],[Kj,Jb,Jc,Jd,KU,Jf],[Qf,Je,Yg,Jb,Jc,Ja],[Qf,Je,Jc,Jg,Jd,Ja],[Qf,Je,Jc,Jd,KJ,Ja],[Qf,Je,Jc,Jd,Ja,JK],[Qf,Je,Jg,Jd,Ja,Jo],[0x00bb00ba00bb00ba,JH,Je,Jb,Jc,Ja],[Kg,Jz,Jl,Je,Jg,Ja],[Kg,JX,Jc,Jg,Jd,Ja],[V3,Je,QC,Jc,Jh,Ja],[V4,Je,Kw,Jc,Jh,Ja],[Jn,J6,Jy,Je,Jh,Ja],[Jn,QP,Je,Jb,Jc,Ja],[Jn,Jy,Q7,Jb,Jh,Ja],[Jn,Jy,Je,Jg,Jh,Ja],[Jn,Jy,JY,Jb,Jd,Ja],[Jn,Jy,JY,Jb,Jh,Ja],[Jn,JP,KD,Jb,Jd,Ja],[Jn,Jr,Jb,Jc,Jx,Ja],[Jn,Je,Jb,Vc,Jc,Ja],[Jn,Je,Jb,Jc,Kn,Ja],[Jn,Je,Jb,J3,Jd,Ja],[Jn,Je,JA,Jc,Ja,Ju],[Jn,Je,Jc,J9,Jh,Ja],[Jn,Je,Jc,Jg,Ka,Ja],[Jn,Je,Jc,Jh,Ja,JK],[Jn,Je,Jg,Jh,Ja,Jo],[Jn,Je,Jh,Ja,Jo,JK],[Jn,JY,Jb,Jc,Jh,Ja],[Jn,Jb,Xt,Jc,Ja,Jf],[Jn,Jb,Vc,Jc,Ja,Jf],[Jn,Jb,JA,Jc,Ja,Jf],[Jn,Jb,Jc,JV,Ja],[Jn,Jb,Jc,Kn,Ja,Jf],[Jn,Jb,Jc,Kv,Ja,Jf],[Jn,Jb,J3,Jd,Ja,Jf],[Jn,Jb,Jd,Ja,JR,KL],[Jn,Jb,Jd,Qt,Jo],[Jn,Jb,Jd,Jf,Jq],[Jn,Jc,Jg,Jh,Ja,Jf],[V5,Je,Jc,J9,Jh,Ja],[V6,Je,Jb,Ji,Jd,Ja],[Qg,Jr,Jb,Jc,Jd,Ja],[Qg,Jb,Jc,Jh,Ja,Jf],[QO,Jl,Je,Jb,Jd,Ja],[QO,Je,Jb,Ji,Jd,Ja],[QO,JS,Jb,Jc,Jd,Ja],[Qx,Jr,Je,Jb,Jc,Ja],[Qx,Jr,Jb,Jc,Ja,Jf],[Qx,Je,Jb,Jc,Ja],[Qx,Jb,Jc,Ja,Jf],[0x00fc003000fc0030,Je,Jc,Jg,Jd,Ja],[Jz,Qy,JX,Jb,Jc,Ja],[Jz,VF,Je,Jb,Jc,Ja],[Jz,Jl,Q8,Jb,Jg,Ja],[Jz,Jl,Je,Jg,Jh,Ja],[Jz,Jl,JX,Jb,Jc,Ja],[Jz,Jl,JX,Jb,Jg,Ja],[Jz,Jy,Je,Jg,Jh,Ja],[Jz,JG,Je,Jb,Jc,Ja],[Jz,JG,Je,Jb,Jg,Ja],[Jz,JF,JX,Jb,Jc,Ja],[Jz,X3,Je,Jb,Jc,Ja],[Jz,Q8,Jc,Jg,Jh,Ja],[Jz,Je,Jb,JA,Jc,Ja],[Jz,Je,Ji,Jg,Jh,Ja],[Jz,Je,J8,Jg,Jh,Ja],[Jz,Je,Jc,Jk,Jh,Ja],[Jz,Je,Jc,Jg,Ka,Ja],[Jz,Je,Jc,Jg,Jh,Ja],[Jz,Je,Jc,Jh,Ja,JK],[Jz,Je,Kr,Jg,Jh,Ja],[Jz,Je,Jg,Jh,Ja,Jo],[Jz,JX,Jc,Jg,Jh,Ja],[Jz,Jb,Jc,Jx,Ja,Jf],[Jz,Jc,Jg,Jh,Ja,Jf],[VC,Jb,Jc,Jd,Ja,Jf],[0x00fcaafe00fcaafe,Jb,Jc,Jg,Jd,Ja],[XO,Je,Jc,Jg,Jh,Ja],[V8,Jb,Jc,Jd,Kh,Jf],[JD,Je,Jb,JB,Jc,Ja],[JD,Je,Jb,Ji,Jg,Ja],[JD,Je,Jb,Jc,Jk,Ja],[JD,Je,Jc,Jk,Ja],[JD,Je,Jc,Jg,Jh,Ja],[JD,Jb,JB,Jc,Ja,Jf],[JD,Jb,Ji,Jw,Ja],[JD,Jb,Ji,Jg,Ja,Jf],[JD,Jb,Jw,Jc,Jh,Ja],[JD,Jb,Jw,Jg,Jd,Ja],[JD,Jb,Jc,Jk,Ja,Jf],[JD,Jb,Jc,Km,Jd,Ja],[JD,Jb,Jc,Jd,Kh,Jf],[JD,Jb,Jc,Ki,Jf],[JD,Jb,Jc,Jf,Jq],[JD,Jc,Jk,Ja,Jf],[JD,Jc,Jg,Jh,Ja,Jf],[0x00ff00ba00ff00ba,Je,Jb,Jc,Ja,Kh],[JO,VE,Je,Jb,Jc,Ja],[JO,Jl,KC,Jb,Jc,Ja],[JO,VK,Je,Jb,Jc,Ja],[JO,JF,KC,Jb,Jc,Ja],[JO,KF,Je,Jb,Ja,Jo],[JO,KO,Je,Jb,Jc,Ja],[JO,0x33ff33f033ff33f0,Je,Jb,Jc,Ja],[JO,Je,Jb,Xq,Jc,Ja],[JO,Je,Jb,JA,Jc,Ja],[JO,Je,Jc,Jg,Jh,Ja],[JO,Je,Jc,Jh,Ja,JK],[JO,Je,Jg,Jh,Ja,Jo],[JO,Jb,Jc,Jd,Qt,Jo],[VD,JJ,Je,Jb,Ja,Jo],[VD,JH,Je,Jb,Jc,Ja],[Qh,Je,Jc,Jg,Jh,Ja],[Qh,Je,Jc,Jh,Ja,JK],[VE,Je,Jb,Jc,Ja],[Kk,Je,K5,Jb,Jd,Ja],[Kk,Je,Jb,Ji,Jd,Ja],[Kk,K5,Jb,Jd,Ja,Jf],[Kk,Jb,Ji,Jd,Ja,Jf],[Kk,Jb,Jc,Jx,Jd,Ja],[Kk,Jb,Jc,Jd,KU,Jf],[Qi,Je,Ye,Jb,Jd,Ja],[Qi,Je,Jc,KH,Jd,Ja],[Qi,Je,Jc,Jd,Jh,Ja],[Qi,Je,Jc,Jd,Ja,JL],[Qi,Je,Jc,Jh,Ja,Jp],[0x0333003003330030,Je,Jc,Jk,Jd,Ja],[KM,Je,Jb,Jc,Jd,Ja],[KM,Je,Jc,Jk,Jd,Ja],[KM,Jb,Jc,Jd,Ja,Jf],[KM,Jc,Jk,Jd,Ja,Jf],[0x0333030003330300,Je,Jc,Jk,Jd,Ja],[0x03cc03cc03cc03cc,Je,Jc,Jg,Jh,Ja],[VF,Je,Jb,Jc,Ja],[0x0b0b0b0a0b0b0b0a,JI,Je,Jb,Jd,Ja],[J6,JY,Jc,Jd,Jh,Ja],[V9,Je,QD,Jg,Jd,Ja],[0x0c3c0c3c0c3c0c3c,Je,Jg,Jd,Jh,Ja],[J1,Je,Ji,Jg,Jv,Ja],[J1,Je,Ji,Jh,Jv,Ja],[J1,Je,Ji,Jv,Ja],[J1,Je,Jk,Jm,Ja],[J1,Je,Jm,Ja,Jq],[J1,Q9,Ji,Jm,Ja],[J1,Ji,Jm,Ja,Jf],[J1,Jc,Jd,Jf,Jq],[JM,Je,Jb,Ji,Jh,Ja],[JM,Je,Jb,Ji,Jv,Ja],[JM,Je,Jb,Jk,Jd,Ja],[JM,Je,Jb,Jd,Ja,Jq],[JM,Je,Ji,Jg,Jh,Ja],[JM,Je,Ji,Jd,Ja,Ju],[JM,Je,Ji,Jh,Ja],[JM,Je,Jc,Jg,Jh,Ja],[JM,Je,Jc,Jh,Ja],[JM,Je,Jk,Jg,Jd,Ja],[JM,Je,Jk,Jd,Ja],[JM,Je,Jg,Jd,Jh,Ja],[JM,Je,Jg,Jh,Ja],[JM,KP,Jb,Ji,Jd,Ja],[JM,KP,Jb,Jc,Jd,Ja],[JM,KP,Jb,Jg,Jd,Ja],[JM,Jb,Ji,Jd,Ja,Jf],[Xa,Je,Kx,Jg,Jd,Ja],[Jl,Jr,Jb,Jw,Jd,Ja],[Jl,Je,Jb,Vd,Jd,Ja],[Jl,Je,Jb,Jc,J5,Ja],[Jl,Je,Jb,Km,Jd,Ja],[Jl,Je,JB,Jd,Ja,Ju],[Jl,Je,J9,Jd,Jh,Ja],[Jl,Je,Jg,Jd,Ka,Ja],[Jl,Je,Jg,Jd,Ja,JL],[Jl,Je,Jg,Jh,Ja,Jp],[Jl,Je,Jg,Ja,Jp,JL],[Jl,JX,Jb,Jg,Jd,Ja],[Jl,Jb,JB,Jd,Ja,Jf],[Jl,Jb,Xv,Jd,Ja,Jf],[Jl,Jb,Vd,Jd,Ja,Jf],[Jl,Jb,Jc,J5,Ja,Jf],[Jl,Jb,Jc,Ja,JQ,KK],[Jl,Jb,Jc,Qs,Jp],[Jl,Jb,Jc,Jf,Jq],[Jl,Jb,Km,Jd,Ja,Jf],[Jl,Jb,Ku,Jd,Ja,Jf],[Jl,Jb,Jd,JW,Ja],[Jl,Jg,Jd,Jh,Ja,Jf],[Xb,Je,Jg,Jd,Ka,Ja],[Xc,Je,Jb,Ji,Jc,Ja],[Qj,Jr,Jb,Jc,Jd,Ja],[Qj,Jb,Jg,Jd,Ja,Jf],[QP,Je,Jb,Ji,Jc,Ja],[QP,JT,Jb,Jc,Jd,Ja],[Qz,Jr,Je,Jb,Jd,Ja],[Qz,Jr,Jb,Jd,Ja,Jf],[Qz,Je,Jb,Jd,Ja],[Qz,Jb,Jd,Ja,Jf],[0x0f0c03000f0c0300,Je,Jc,Jd,Jh,Ja],[Jy,VJ,Je,Jb,Jd,Ja],[Jy,JG,Je,Jb,Jd,Ja],[Jy,JG,Je,Jb,Jh,Ja],[Jy,JJ,JY,Jb,Jd,Ja],[Jy,X5,Je,Jb,Jd,Ja],[Jy,Q7,Jg,Jd,Jh,Ja],[Jy,Je,Jb,JB,Jd,Ja],[Jy,Je,Ji,Jg,Jh,Ja],[Jy,Je,J9,Jd,Jh,Ja],[Jy,Je,J4,Jg,Jh,Ja],[Jy,Je,Jk,Jg,Jd,Ja],[Jy,Je,Jg,Jd,Jh,Ja],[Jy,Je,Jg,Jd,Ja,JL],[Jy,Je,Jg,Ks,Jh,Ja],[Jy,Je,Jg,Jh,Ja,Jp],[Jy,JY,Jg,Jd,Jh,Ja],[Jy,Jb,Jw,Jd,Ja,Jf],[Jy,Jg,Jd,Jh,Ja,Jf],[VG,Jb,Jc,Jd,Ja,Jf],[0x0f0cafae0f0cafae,Jb,Jc,Jd,Jh,Ja],[XT,Je,Jg,Jd,Jh,Ja],[Xe,Jb,Jc,Jd,Ki,Jf],[JE,Je,Jb,JA,Jd,Ja],[JE,Je,Jb,Ji,Jh,Ja],[JE,Je,Jb,Jk,Jd,Ja],[JE,Je,Jk,Jd,Ja],[JE,Je,Jg,Jd,Jh,Ja],[JE,Jb,JA,Jd,Ja,Jf],[JE,Jb,Ji,Jx,Ja],[JE,Jb,Ji,Jh,Ja,Jf],[JE,Jb,Jc,Jx,Jh,Ja],[JE,Jb,Jc,Jd,Kn,Ja],[JE,Jb,Jc,Jd,Ki,Jf],[JE,Jb,Jk,Jd,Ja,Jf],[JE,Jb,Jg,Jx,Jd,Ja],[JE,Jb,Jd,Kh,Jf],[JE,Jb,Jd,Jf,Jq],[JE,Jk,Jd,Ja,Jf],[JE,Jg,Jd,Jh,Ja,Jf],[0x0f0f0b0a0f0f0b0a,Je,Jb,Jd,Ja,Ki],[JP,VI,Je,Jb,Jd,Ja],[JP,VK,Je,Jb,Jd,Ja],[JP,JJ,KD,Jb,Jd,Ja],[JP,KF,Je,Jb,Ja,Jp],[JP,KO,Je,Jb,Jd,Ja],[JP,0x3f3f3f303f3f3f30,Je,Jb,Jd,Ja],[JP,Je,Jb,Xp,Jd,Ja],[JP,Je,Jb,JB,Jd,Ja],[JP,Je,Jg,Jd,Jh,Ja],[JP,Je,Jg,Jd,Ja,JL],[JP,Je,Jg,Jh,Ja,Jp],[JP,Jb,Jc,Jd,Qs,Jp],[VH,JF,Je,Jb,Ja,Jp],[VH,JI,Je,Jb,Jd,Ja],[Qk,Je,Jg,Jd,Jh,Ja],[Qk,Je,Jg,Jd,Ja,JL],[VI,Je,Jb,Jd,Ja],[VJ,Je,Jb,Jd,Ja],[JN,Je,Jb,Ji,Jg,Ja],[JN,Je,Jb,Ji,Jv,Ja],[JN,Je,Jb,Jc,Jk,Ja],[JN,Je,Jb,Jc,Ja,Jq],[JN,Je,Ji,Jc,Ja,Ju],[JN,Je,Ji,Jg,Jh,Ja],[JN,Je,Ji,Jg,Ja],[JN,Je,Jc,Jk,Jh,Ja],[JN,Je,Jc,Jk,Ja],[JN,Je,Jc,Jg,Jh,Ja],[JN,Je,Jg,Jd,Jh,Ja],[JN,Je,Jg,Jd,Ja],[JN,Je,Jg,Jh,Ja],[JN,KQ,Jb,Ji,Jc,Ja],[JN,KQ,Jb,Jc,Jd,Ja],[JN,KQ,Jb,Jc,Jh,Ja],[JN,Jb,Ji,Jc,Ja,Jf],[Kf,Je,Jb,Ji,Ja,Ju],[Kf,Je,Jb,Jc,Ja,Ju],[Kf,Je,Jb,Jd,Ja,Ju],[Kf,Je,Jb,Jm,Ja,Ju],[Kf,Jb,Ji,Ja,Jf],[Kf,Jb,Jc,Ja,Jf],[Kf,Jb,Jd,Ja,Jf],[Kf,Jb,Jm,Ja,Jf],[JG,Je,Jb,Ji,Jg,Ja],[JG,Je,Jb,Ji,Jh,Ja],[JG,Je,Jb,Ji,Jv,Ja],[JG,Je,Jb,Ji,Ja],[JG,Je,Jb,Jc,Jh,Ja],[JG,Je,Jb,Jc,Ja],[JG,Je,Jb,Jg,Jd,Ja],[JG,Je,Jb,Jg,Ja],[JG,Je,Jb,Jd,Ja],[JG,Je,Jb,Jh,Ja],[JG,Je,Jb,Jm,Ja],[JG,Je,Jb,Jv,Ja],[KN,Je,Jb,Jc,Jh,Ja],[KN,Je,Jb,Jg,Jd,Ja],[KN,Jb,Jc,Jh,Ja,Jf],[KN,Jb,Jg,Jd,Ja,Jf],[VK,Je,Jb,Jm,Ja],[0x2233203022332030,Je,Jb,Jc,Jd,Ja],[0x2323230023232300,Je,Jb,Jc,Jd,Ja],[QQ,Je,Jb,J3,Jd,Ja],[QQ,Jb,J3,Jd,Ja,Jf],[XW,Je,Jb,K9,Jd,Ja],[JJ,KC,Jb,Jd,Ja,Jo],[JJ,Jb,JV,Jd,Ja],[JJ,Jb,JV,Jd,Ja,Jf],[JJ,Jb,VT,Jd,Ja,Jf],[JJ,Jb,Jd,Ja,JR,KL],[JJ,Jb,Jd,Jf,Jq],[Q3,Je,Jb,Jc,Jd,Ja],[Q3,Jb,Jc,JV,Jd,Ja],[Q3,Jb,Jc,Jd,Ja,Jf],[Xf,Je,Jb,Jc,Jd,Ja],[Xf,Jb,Jc,Jd,Ja,Jf],[QR,Je,Jb,Jc,J5,Ja],[QR,Jb,Jc,J5,Ja,Jf],[XZ,Je,Jb,Jc,Qb,Ja],[JF,KD,Jb,Jc,Ja,Jp],[JF,Jb,Jc,JW,Ja],[JF,Jb,Jc,JW,Ja,Jf],[JF,Jb,Jc,VY,Ja,Jf],[JF,Jb,Jc,Ja,JQ,KK],[JF,Jb,Jc,Jf,Jq],[Q4,Je,Jb,Jc,Jd,Ja],[Q4,Jb,Jc,Jd,JW,Ja],[Q4,Jb,Jc,Jd,Ja,Jf],[Xg,Je,Jb,Jc,Jd,Ja],[Xg,Jb,Jc,Jd,Ja,Jf],[KF,Je,Jb,Ja,Jq],[KF,Jb,Ji,Ja,Jf],[X0,Je,Jc,Jg,Jd,Ja],[X1,Je,Jc,Jd,Jh,Ja],[0x3333203033332030,Je,Jb,Jc,Jd,Ja],[Jr,Je,VO,Jb,Jd,Ja],[Jr,Je,Jb,VP,Jc,Ja],[Jr,Je,Jb,Ji,Jm,Ja],[Jr,Je,Jb,QW,Jd,Ja],[Jr,Je,Jb,Jc,QX,Ja],[Jr,Je,Jb,Jc,QZ,Ja],[Jr,Je,Jb,QY,Jd,Ja],[Jr,Je,Jc,Jk,Jd,Ja],[Jr,K5,Jb,Jw,Jd,Ja],[Jr,VO,Jb,Jd,Ja,Jf],[Jr,K7,Jb,Jc,Jx,Ja],[Jr,Jb,VP,Jc,Ja,Jf],[Jr,Jb,K8,Jc,Jd,Ja],[Jr,Jb,Ji,Jw,Jd,Ja],[Jr,Jb,Ji,Jc,Jx,Ja],[Jr,Jb,Ji,Jm,Ja,Jf],[Jr,Jb,QW,Jd,Ja,Jf],[Jr,Jb,Jw,Jc,Jd,KU],[Jr,Jb,Jw,J3,Jd,Ja],[Jr,Jb,Jc,JV,Jd,Ja],[Jr,Jb,Jc,QX,Ja,Jf],[Jr,Jb,Jc,Jx,Jd,KU],[Jr,Jb,Jc,Jx,J5,Ja],[Jr,Jb,Jc,Jd,JW,Ja],[Jr,Jb,Jc,Jd,KT,Ja],[Jr,Jb,Jc,Jd,Jf,Jq],[Jr,Jb,Jc,QZ,Ja,Jf],[Jr,Jb,QY,Jd,Ja,Jf],[Jr,Jw,Jc,Ku,Jd,Ja],[Jr,Jc,Jk,Jd,Ja,Jf],[Jr,Jc,Jx,Jd,Kv,Ja],[0x3333230033332300,Je,Jb,Jc,Jd,Ja],[K2,Je,Jb,Ji,Jm,Ja],[K2,Je,Jb,Jm,Ja,Jq],[K2,Je,Jc,Jk,Jd,Ja],[K2,Je,Jc,Jd,Ja,J0],[K2,Jb,Jc,Jd,Jf,Jq],[0x3333302033333020,Je,Jb,Jc,Jd,Ja],[JH,Qm,Je,Jb,Jd,Ja],[JH,Je,0xbb00ba00bb00ba00,Jb,Jc,Ja],[JH,Je,Jb,Ji,Jm,Ja],[JH,Je,Jb,Jc,YI,Ja],[JH,Je,Jb,Jc,Jd,QI],[JH,Je,Jb,Vk,Jd,Ja],[JH,Je,Jb,Ke,Jm,Ja],[JH,Je,JB,Jc,Jd,Ja],[JH,Je,JB,Jd,Ja,Jo],[JH,Je,QT,Jc,Jd,Ja],[JH,Je,Kw,Jc,Jd,Ja],[JH,Je,Yp,Jc,Jd,Ja],[JH,Je,Ji,Jg,Jd,Ja],[JH,Je,Jc,Jk,Jd,Ja],[JH,Je,Jc,Jd,KJ,Ja],[JH,Je,Jg,Ke,Jd,Ja],[JH,Yb,Jb,Jc,Jd,Ja],[JH,0xaabbaabaaabbaaba,Jb,Jc,Jd,Ja],[JH,JS,Jb,Jc,Jd,Ja],[JH,KC,Jb,Jc,Jd,Ja],[JH,JT,Jb,Jc,Jd,Ja],[0x3333313033333130,Je,Jb,Jc,Jd,Ja],[0x3333320033333200,Je,Jb,Jc,Jd,Ja],[JI,Je,Qn,Jb,Jc,Ja],[JI,Je,0xb0b0b0a0b0b0b0a0,Jb,Jd,Ja],[JI,Je,Jb,Ji,Jm,Ja],[JI,Je,Jb,Kd,Jm,Ja],[JI,Je,Jb,Yw,Jd,Ja],[JI,Je,Jb,Jc,Jd,QJ],[JI,Je,Jb,Jc,Vn,Ja],[JI,Je,JA,Jc,Jd,Ja],[JI,Je,JA,Jc,Ja,Jp],[JI,Je,QV,Jc,Jd,Ja],[JI,Je,Kx,Jc,Jd,Ja],[JI,Je,Yq,Jc,Jd,Ja],[JI,Je,Ji,Jc,Jh,Ja],[JI,Je,Kd,Jc,Jh,Ja],[JI,Je,Jc,Jk,Jd,Ja],[JI,Je,Jc,KH,Jd,Ja],[JI,Ya,Jb,Jc,Jd,Ja],[JI,JS,Jb,Jc,Jd,Ja],[JI,0xabababaaabababaa,Jb,Jc,Jd,Ja],[JI,JT,Jb,Jc,Jd,Ja],[JI,KD,Jb,Jc,Jd,Ja],[0x3333331033333310,Je,Jb,Jc,Jd,Ja],[KO,Je,Jb,Ji,Jm,Ja],[KO,Je,Jb,Kd,Jd,Ja],[KO,Je,Jb,Jc,Ke,Ja],[KO,Je,J2,Jc,Jd,Ja],[Q5,Je,Jb,Jc,Jd,Ja],[Q5,Jb,Jc,Jd,Ja,Jf],[Q6,Je,Jb,Jc,Jd,Ja],[Q6,Jb,Jc,Jd,Ja,Jf],[Ky,Je,Jb,Ji,Jv,Ja],[Ky,Je,Ji,Jg,Jh,Ja],[Kz,Je,Jb,Ji,Jv,Ja],[Kz,Je,Ji,Jg,Jh,Ja],[X7,Je,Jb,Ji,Jv,Ja],[X8,Je,Jb,Jm,Ja,Jq],[0x7373735073737350,Je,Jb,Jc,Jd,Ja],[0x7733753077337530,Je,Jb,Jc,Jd,Ja],[Xj,Jb,QV,Jc,Jd,Ja],[KA,Jb,JA,Jc,Ja,Jp],[KA,Jb,JA,Jd,Jv,Ja],[KA,Jb,Jc,QG,Ja],[KA,Jb,Jc,QG,Ja,Jp],[KA,Jb,Jc,Jd,Ja,KW],[KA,JA,Jc,Jd,Ja,Ju],[KA,JA,Jg,Jd,Ja],[Qm,Je,Jb,Jd,Ja,JK],[Qm,Je,Jg,Jd,Ja,Ju],[VL,Je,Jb,Jd,Ja,Jo],[VL,Je,Jc,Jd,Ja,Ju],[Xk,Jb,QT,Jc,Jd,Ja],[KB,Jb,JB,Jc,Jv,Ja],[KB,Jb,JB,Jd,Ja,Jo],[KB,Jb,Jc,Jd,Ja,KV],[KB,Jb,Jd,QH,Ja],[KB,Jb,Jd,QH,Ja,Jo],[KB,JB,Jc,Jd,Ja,Ju],[KB,JB,Jc,Jh,Ja],[Je,Xl,Jb,Jg,Jd,Ja],[Je,0xaaffa8fcaaffa8fc,Jb,Jc,Jd,Ja],[Je,Qn,Jb,Jc,Ja,JL],[Je,Qn,Jc,Jh,Ja,Ju],[Je,VM,Jb,Jc,Ja,Jp],[Je,VM,Jc,Jd,Ja,Ju],[Je,Xm,Jb,Jc,Jh,Ja],[Je,0xafafaf8cafafaf8c,Jb,Jc,Jd,Ja],[Je,Jb,Vb,Jc,Jd,Ja],[Je,Jb,Xs,Jc,Jd,Ja],[Je,Jb,JB,Ji,Jh,Ja],[Je,Jb,JB,Ji,Jv,Ja],[Je,Jb,JB,Jc,VZ,Ja],[Je,Jb,JB,Jd,QH,Ja],[Je,Jb,JB,Jd,Ja,JR],[Je,Jb,JB,Jd,Ja,Jq],[Je,Jb,Xu,Jc,Jd,Ja],[Je,Jb,JA,Ji,Jg,Ja],[Je,Jb,JA,Ji,Jv,Ja],[Je,Jb,JA,Jc,QG,Ja],[Je,Jb,JA,Jc,Ja,JQ],[Je,Jb,JA,Jc,Ja,Jq],[Je,Jb,JA,VU,Jd,Ja],[Je,Jb,Ve,Ji,Ja],[Je,Jb,0xdcdcdc00dcdcdc00,Jc,Jd,Ja],[Je,Jb,0xddccd0c0ddccd0c0,Jc,Jd,Ja],[Je,Jb,Xw,Jd,Ja,Jo],[Je,Jb,J2,Jm,Ja,Jq],[Je,Jb,0xeeffecfceeffecfc,Jc,Jd,Ja],[Je,Jb,Xx,Jc,Ja,Jp],[Je,Jb,0xefefefccefefefcc,Jc,Jd,Ja],[Je,Jb,Ji,JU,Jm,Ja],[Je,Jb,Ji,Jc,Kn,Ja],[Je,Jb,Ji,VU,Jh,Ja],[Je,Jb,Ji,Jk,Jv,Ja],[Je,Jb,Ji,Km,Jd,Ja],[Je,Jb,Ji,Jg,VZ,Ja],[Je,Jb,Ji,Jm,Ja,J0],[Je,Jb,Ji,XD,Ja],[Je,Jb,Ji,Q0,Ja],[Je,Jb,Ji,Jv,Ja],[Je,Jb,Ji,Jv,Ja,Jf],[Je,Jb,Ji,Jv,Ja,Jq],[Je,Jb,0xf00cf00cf00cf00c,Jm,Ja],[Je,Jb,Yu,Q0,Ja],[Je,Jb,Kd,K9,Jd,Ja],[Je,Jb,Kd,Jv,Ja],[Je,Jb,Jc,KZ,Jd,Ja],[Je,Jb,Jc,0xf0fff0aaf0fff0aa,Ja,Jp],[Je,Jb,Jc,Qo,Jd,Ja],[Je,Jb,Jc,K0,Jd,Ja],[Je,Jb,Jc,Ke,Qb,Ja],[Je,Jb,Jc,Jd,K1,Ja],[Je,Jb,Jc,Jd,Qr,Ja],[Je,Jb,Jc,Jd,Ja,0xffffa8fcffffa8fc],[Je,Jb,Jc,Jd,Ja,0xffffaf8cffffaf8c],[Je,Jb,Jc,Jd,Ja,0xffffecfcffffecfc],[Je,Jb,Jc,Jd,Ja,0xffffefccffffefcc],[Je,Jb,Jc,Jd,Ja,0xfffffcecfffffcec],[Je,Jb,Jc,Jd,Ja,0xfffffeccfffffecc],[Je,Jb,Jc,Jd,QI,KV],[Je,Jb,Jc,Jd,QJ,KW],[Je,Jb,Jc,JW,Jh,Ja],[Je,Jb,Jc,Jh,Ja,YS],[Je,Jb,Jc,Jh,Ja,YU],[Je,Jb,Jc,Jh,Jf,Jq],[Je,Jb,JV,Jg,Jd,Ja],[Je,Jb,KR,Ja,Jq],[Je,Jb,Yy,Q0,Ja],[Je,Jb,Yz,Jm,Ja],[Je,Jb,Jk,Jm,Ja,Jq],[Je,Jb,Jg,Jd,Ja,YR],[Je,Jb,Jg,Jd,Ja,YT],[Je,Jb,Jg,Jd,Jf,Jq],[Je,Jb,Ke,Jv,Ja],[Je,Jb,Jd,0xff0ffa0aff0ffa0a,Ja,Jo],[Je,Jb,Qa,Ja,Jq],[Je,Jb,Jm,Ja,XE],[Je,Jb,Jm,Ja,Jq,YV],[Je,Jb,Jm,Ja,Jq,J0],[Je,Jb,Jm,Jf,Jq],[Je,Jb,Jv,Ja,Jq],[Je,JB,Ji,Jd,Ja,Ju],[Je,JB,Ji,Jh,Ja],[Je,JA,Ji,Jc,Ja,Ju],[Je,JA,Ji,Jg,Ja],[Je,Kw,Jc,Jd,Ja,JL],[Je,Kw,Jc,Jh,Ja,Jp],[Je,Kx,Jc,Jd,Ja,JK],[Je,Kx,Jg,Jd,Ja,Jo],[Je,Xw,Jc,Jd,Ja,Ju],[Je,Xx,Jc,Jd,Ja,Ju],[Je,Ji,JU,Jc,Jh,Ja],[Je,Ji,JU,Jg,Jd,Ja],[Je,Ji,Jc,J9,Jh,Ja],[Je,Ji,Jc,Jk,Ka,Ja],[Je,Ji,Jc,Jg,Ka,Ja],[Je,Ji,Jc,Vo,Jh,Ja],[Je,Ji,Jc,Jh,Ja,J0],[Je,Ji,Jc,Jh,Ja,JK],[Je,Ji,J9,Jk,Jd,Ja],[Je,Ji,J9,Jd,Jh,Ja],[Je,Ji,J9,Jh,Ja],[Je,Ji,Jk,Jg,Jh,Ja],[Je,Ji,Jk,Jg,Jv,Ja],[Je,Ji,Jk,Jh,Jv,Ja],[Je,Ji,Jk,Jm,Ja,Ju],[Je,Ji,Jk,Jm,Ja,J0],[Je,Ji,Jk,Jv,Ja],[Je,Ji,Vl,Jg,Jd,Ja],[Je,Ji,Jg,Vm,Jh,Ja],[Je,Ji,Jg,Jd,Ka,Ja],[Je,Ji,Jg,Jd,Ja,J0],[Je,Ji,Jg,Jd,Ja,JL],[Je,Ji,Jg,Ka,Ja],[Je,Ji,Jg,Jh,Vp,Ja],[Je,Ji,Jg,Jh,Jv,Ja],[Je,Ji,Jg,Jh,Ja],[Je,Ji,Jg,Jh,Ja,Jf],[Je,Ji,Jg,Jh,Ja,Jq],[Je,Ji,Jg,Jh,Ja,Jo],[Je,Ji,Jg,Jh,Ja,JK],[Je,Ji,Jg,Jh,Ja,Jp],[Je,Ji,Jg,Jh,Ja,JL],[Je,Ji,Jv,Ja,Ju],[Je,Yr,Jg,Jd,Ka,Ja],[Je,Ys,Jc,J9,Jh,Ja],[Je,JU,Jc,Jg,Jd,Ja],[Je,JU,Jc,Jd,Jh,Ja],[Je,VR,Jg,Jd,Ja,Ju],[Je,J8,J9,Jd,Jh,Ja],[Je,J8,Jg,Jd,Ja,JL],[Je,J8,Jg,Jh,Ja,Jp],[Je,0xf0c0fcccf0c0fccc,Jc,Jd,Jh,Ja],[Je,VS,Jg,Jd,Jh,Ja],[Je,VS,Jg,Jd,Ja],[Je,Kd,Jg,Jd,Ja,JL],[Je,Kd,Jg,Jh,Ja],[Je,Kd,Jg,Jh,Ja,Jp],[Je,Yx,Jg,Jd,Ja,JL],[Je,Jc,J9,Jk,Jd,Ja],[Je,Jc,K9,Jd,Jh,Ja],[Je,Jc,K9,Jd,Ja,JL],[Je,Jc,K9,Jh,Ja,Jp],[Je,Jc,VV,Jh,Ja,Ju],[Je,Jc,J4,Jg,Ka,Ja],[Je,Jc,J4,Jh,Ja,JK],[Je,Jc,0xfc00fcccfc00fccc,Jg,Jd,Ja],[Je,Jc,VW,Jg,Jh,Ja],[Je,Jc,VW,Jh,Ja],[Je,Jc,YA,Jk,Jd,Ja],[Je,Jc,K0,Jk,Jd,Ja],[Je,Jc,0xfcccf0c0fcccf0c0,Jk,Jd,Ja],[Je,Jc,0xfcccfc00fcccfc00,Jk,Jd,Ja],[Je,Jc,Jk,Jd,Ka,Ja],[Je,Jc,Jk,Jd,Ja,0xffff5444ffff5444],[Je,Jc,Jk,Jd,Ja,JK],[Je,Jc,Jk,Jd,Ja,JL],[Je,Jc,Jk,Ks,Ja],[Je,Jc,Jk,KS,Ja],[Je,Jc,Jk,Jh,Ja,Jq],[Je,Jc,Jk,Jh,Ja,Jp],[Je,Jc,YD,Jd,Ja,Ju],[Je,Jc,Xz,Jg,Jd,Ja],[Je,Jc,XA,Jg,Jh,Ja],[Je,Jc,Qp,KH,Jd,Ja],[Je,Jc,Qp,Jg,Jh,Ja],[Je,Jc,Qp,Jd,Jh,Ja],[Je,Jc,Qp,Jd,Ja,JL],[Je,Jc,Qp,Jh,Ja,Jp],[Je,Jc,KH,Jd,Ja,JL],[Je,Jc,KH,Jh,Ja,Jp],[Je,Jc,KH,YM,Ja,Jp],[Je,Jc,Jg,Jd,Qb,Ja],[Je,Jc,Jg,Jd,Qq,Ja],[Je,Jc,Jg,Jd,0xfffcff30fffcff30,Ja],[Je,Jc,Jg,Jd,Ja,V1],[Je,Jc,Jg,Jd,Ja,J0],[Je,Jc,Jg,VZ,Jh,Ja],[Je,Jc,Jg,Jh,Ja,JQ],[Je,Jc,Jg,Jh,Ja,Q1],[Je,Jc,Jg,Jh,Ja,Jq],[Je,Jc,Jg,Jh,Ja,Vy],[Je,Jc,YF,Jd,Ja,Ju],[Je,Jc,Ke,Jh,Ja,JK],[Je,Jc,YJ,Jh,Ja,JK],[Je,Jc,Jd,Qb,Ja,JK],[Je,Jc,Jd,XB,Jh,Ja],[Je,Jc,Jd,Qq,KJ,Ja],[Je,Jc,Jd,Qq,Ja,JK],[Je,Jc,Jd,KJ,Ja,JK],[Je,Jc,Jd,Jh,0xfffcf3f0fffcf3f0,Ja],[Je,Jc,Jd,Jh,Ja,V0],[Je,Jc,Jd,Jh,Ja,J0],[Je,Jc,Jh,Ja,Jq,J0],[Je,Kr,Jk,Jd,Ja],[Je,KG,Jk,Jd,Ja],[Je,VU,Jg,Jd,Jh,Ja],[Je,J4,Jg,Jh,Ja,Jo],[Je,Jk,Jg,Jd,Ja,Jq],[Je,Jk,Jg,Jd,Ja,Jo],[Je,Jk,Jm,Ja,Jq],[Je,Jg,Ke,Jh,Ja],[Je,Jg,Ke,Jh,Ja,Jo],[Je,Jg,Jd,Qb,Ja,Jo],[Je,Jg,Jd,XC,Jh,Ja],[Je,Jg,Jd,Qq,Jh,Ja],[Je,Jg,Jd,Qq,Ja,Jo],[Je,Jg,Jd,KJ,Ja,Jo],[Je,Jg,Jd,Jh,Ja,JR],[Je,Jg,Jd,Jh,Ja,Q2],[Je,Jg,Jd,Jh,Ja,Jq],[Je,Jg,Jd,Jh,Ja,Vw],[Je,Jg,Jd,Ja,Jq,J0],[Je,Jg,Jh,Ja,Jq],[Je,Jd,KJ,YL,Ja,Jo],[Yc,Jb,Ji,Jm,Ja],[QA,Jb,Ji,Jm,Ja],[QA,Jc,Jk,Jd,Ja],[0xaaeeaafeaaeeaafe,Jb,QC,Jc,Jd,Ja],[JS,Jb,JB,Jd,Ja,Jo],[JS,Jb,Jc,J9,Jd,Ja],[JS,Jb,Jc,Jd,Ja,KV],[JS,Jb,Jc,Jd,Ja,JK],[JS,Jb,Jc,Ks,Ja],[JS,Jb,Kr,Jd,Ja],[JS,Jb,Jg,Jd,Ja,Jo],[JS,Jb,Jd,QH,Ja,Jo],[JS,JB,Jc,Jd,Ja,Ju],[JS,Jc,Jg,Jd,Ja,Ju],[0xaafaaafeaafaaafe,Jb,Jc,J9,Jd,Ja],[JX,Jb,JB,Jc,Jd,Ja],[JX,Jb,Ji,Jg,Jd,Ja],[JX,Jb,Jc,Kr,Jd,Ja],[JX,Jb,Jc,Jd,Ja,JK],[JX,Jb,Kr,Jg,Jd,Ja],[JX,Jb,Kr,Jd,Ja],[JX,Jb,Jg,Jd,Ja,Jo],[JX,Jc,Jg,Jd,Jh,Ja],[JX,Jc,Jg,Jd,Ja,Ju],[0xaaffaabaaaffaaba,Jb,Jc,Jd,Ja,Kh],[KC,Jb,QT,Jc,Jd,Ja],[KC,Jb,Jc,Jd,Ja,JK],[KC,Jb,Jg,Jd,Ja,Jo],[0xaaffaafeaaffaafe,Jb,Jc,Jd,Ja,JK],[QB,Jb,Ji,Jm,Ja],[QB,Jc,Jk,Jd,Ja],[0xaeaeafaeaeaeafae,Jb,QD,Jc,Jd,Ja],[Q9,Jb,Ji,Jm,Ja],[Q9,Jc,Jk,Jd,Ja],[KP,Jb,Ji,Jg,Jd,Ja],[JT,Jb,JA,Jc,Ja,Jp],[JT,Jb,Jc,QG,Ja,Jp],[JT,Jb,Jc,Jd,Ka,Ja],[JT,Jb,Jc,Jd,Ja,KW],[JT,Jb,Jc,Jd,Ja,JL],[JT,Jb,Jc,Ks,Ja],[JT,Jb,Jc,Jh,Ja,Jp],[JT,Jb,Kr,Jd,Ja],[JT,JA,Jc,Jd,Ja,Ju],[JT,Jc,Jd,Jh,Ja,Ju],[0xafaaafaeafaaafae,Jb,Jc,Jd,Ka,Ja],[JY,Jb,JA,Jc,Jd,Ja],[JY,Jb,Ji,Jc,Jh,Ja],[JY,Jb,Jc,Jd,Ks,Ja],[JY,Jb,Jc,Jd,Ja,JL],[JY,Jb,Jc,Ks,Jh,Ja],[JY,Jb,Jc,Ks,Ja],[JY,Jb,Jc,Jh,Ja,Jp],[JY,Jc,Jg,Jd,Jh,Ja],[JY,Jc,Jd,Jh,Ja,Ju],[0xafafabaaafafabaa,Jb,Jc,Jd,Ja,Ki],[KD,Jb,QV,Jc,Jd,Ja],[KD,Jb,Jc,Jd,Ja,JL],[KD,Jb,Jc,Jh,Ja,Jp],[0xafafafaeafafafae,Jb,Jc,Jd,Ja,JL],[KQ,Jb,Ji,Jc,Jh,Ja],[VO,Jb,Jd,Ja,Jf],[Jb,Xr,Jc,Jd,Ja,Jf],[Jb,Vb,Jc,Jd,Ja,Jf],[Jb,Xs,Jc,Jd,Ja,Jf],[Jb,Yj,Jc,Jd,Ja,Jf],[Jb,JB,Ji,Jd,Ja,Jf],[Jb,JB,Jc,Jx,Ja,Jf],[Jb,JB,Jc,Jd,JW,Ja],[Jb,JB,Jc,Jd,Ja,Qt],[Jb,JB,Jc,Jd,Ja,KK],[Jb,Yk,Jc,Jd,Ja,Jf],[Jb,Vc,Jw,Jc,Jd,Ja],[Jb,VP,Jc,Ja,Jf],[Jb,Xu,Jc,Jd,Ja,Jf],[Jb,Ym,Jc,Jd,Ja,Jf],[Jb,JA,Ji,Jc,Ja,Jf],[Jb,JA,Jw,Jd,Ja,Jf],[Jb,JA,Jc,JV,Jd,Ja],[Jb,JA,Jc,Jd,Ja,Qs],[Jb,JA,Jc,Jd,Ja,KL],[Jb,Yn,Jc,Jd,Ja,Jf],[Jb,Vd,Jc,Jx,Jd,Ja],[Jb,K8,Jc,Jh,Ja,Jf],[Jb,K8,Jg,Jd,Ja,Jf],[Jb,Ji,JU,Jc,Jd,Jf],[Jb,Ji,Jw,Jh,Ja,Jf],[Jb,Ji,Jc,JV,Ja],[Jb,Ji,Jc,Kn,Ja,Jf],[Jb,Ji,Jc,Kv,Ja,Jf],[Jb,Ji,Jc,Jh,Jf,Jq],[Jb,Ji,KR,Ja,Jf],[Jb,Ji,Jk,Jm,Ja,Jf],[Jb,Ji,Km,Jd,Ja,Jf],[Jb,Ji,Ku,Jd,Ja,Jf],[Jb,Ji,Jg,Jx,Ja,Jf],[Jb,Ji,Jg,Jd,Jf,Jq],[Jb,Ji,Jd,JW,Ja],[Jb,Ji,Qa,Ja,Jf],[Jb,Ji,KT,Ja,Jf],[Jb,Ji,Vq,Ja,Jf],[Jb,Ji,Vr,Ja,Jf],[Jb,Ji,Jm,Jf,Jq],[Jb,Ji,Jv,Ja,Jf],[Jb,QE,Jc,Jh,Ja,Jf],[Jb,QE,Jg,Jd,Ja,Jf],[Jb,QF,Jc,Jh,Ja,Jf],[Jb,QF,Jg,Jd,Ja,Jf],[Jb,JU,Jc,Jd,Jf],[Jb,QW,Jd,Ja,Jf],[Jb,Jw,Jc,Jd,J5,Ja],[Jb,Jw,Jk,Jd,Ja,Jf],[Jb,Jw,Jd,Ja,JR,KL],[Jb,Jw,Jd,Kh,Jf],[Jb,Jw,Jd,Jf,Jq],[Jb,Jc,KZ,Jd,Jh,Ja],[Jb,Jc,KZ,Jd,Ja],[Jb,Jc,KZ,Jd,Ja,Jf],[Jb,Jc,JV,Jd,Jh,Ja],[Jb,Jc,QX,Ja,Jf],[Jb,Jc,Qo,Jd,Ja,Jf],[Jb,Jc,J3,Jx,Jd,Ja],[Jb,Jc,J3,Jd,KU,Jf],[Jb,Jc,K0,Jd,Ja,Jf],[Jb,Jc,VX,Jd,Ja,Jf],[Jb,Jc,Jk,Jx,Ja,Jf],[Jb,Jc,Jk,Jd,Jf,Jq],[Jb,Jc,YB,Jd,Ja,Jf],[Jb,Jc,YC,Jd,Ja,Jf],[Jb,Jc,Jg,Jd,K1,Ja],[Jb,Jc,Jg,Jd,JW,Ja],[Jb,Jc,Jg,Jd,Jf,Jq],[Jb,Jc,0xfcffa8aafcffa8aa,Jd,Ja],[Jb,Jc,Jx,Ja,JQ,KK],[Jb,Jc,Jx,Ki,Jf],[Jb,Jc,Jx,Jf,Jq],[Jb,Jc,Jd,K1,Ja],[Jb,Jc,Jd,K1,Ja,Jf],[Jb,Jc,Jd,J5,KU,Jf],[Jb,Jc,Jd,Jh,Jf,Jq],[Jb,Jc,Jd,0xffcfaa8affcfaa8a,Ja],[Jb,Jc,Jd,Qr,Ja,Jf],[Jb,Jc,Jd,Vs,Ja,Jf],[Jb,Jc,Jd,Ja,KK,KV],[Jb,Jc,Jd,Ja,KL,KW],[Jb,Jc,Jd,QI,Jf],[Jb,Jc,Jd,QI,0xffffaabaffffaaba],[Jb,Jc,Jd,JQ,Qt],[Jb,Jc,Jd,QJ,Jf],[Jb,Jc,Jd,QJ,0xffffabaaffffabaa],[Jb,Jc,Jd,JR,Qs],[Jb,Jc,Jd,0xffff2020ffff2020,Kh,Jf],[Jb,Jc,Jd,0xffff2200ffff2200,Ki,Jf],[Jb,Jc,Jd,YN,Jf],[Jb,Jc,Jd,Kh,Jf,XH],[Jb,Jc,Jd,Ki,Jf,XG],[Jb,Jc,Jd,YO,Jf],[Jb,Jc,Jd,Vv,Jf,Jq],[Jb,Jc,Jd,Jf,Jq,J0],[Jb,Jc,JW,Jh,Ja],[Jb,Jc,JW,Jh,Ja,Jf],[Jb,Jc,QZ,Ja,Jf],[Jb,Jc,Jh,Jf,Jq],[Jb,Jc,Jm,Jf,Jq],[Jb,JV,Jg,Jd,Ja],[Jb,JV,Jg,Jd,Ja,Jf],[Jb,QY,Jd,Ja,Jf],[Jb,Jg,Jd,Jf,Jq],[Jb,Jd,Jm,Jf,Jq],[Jb,Jm,Jf,Jq],[Ji,Jc,Jk,Jh,Ja,Jf],[Ji,Jc,Jg,Jh,Ja,Jf],[Ji,Jk,Jg,Jd,Ja,Jf],[Ji,Jk,Jm,Ja,Jf],[Ji,Jg,Jd,Jh,Ja,Jf],[Ji,Jg,Jh,Ja,Jf],[J8,Jg,Jd,Jh,Ja,Jf],[Jw,Jk,Jd,Ja,Jf],[Jw,Jg,Jd,Jh,Ja,Jf],[Jc,J4,Jg,Jh,Ja,Jf],[Jc,K0,Jk,Jd,Ja,Jf],[Jc,VX,Jd,Ja,Jf],[Jc,Jk,Jg,Jd,Ja,Jf],[Jc,Jk,Jx,Ja,Jf],[Jc,Jk,Jd,Jh,Ja,Jf],[Jc,Jk,Jd,Jf,Jq],[Jc,Vl,Jg,Jd,Jf],[Jc,Ku,Jd,Jh,Ja,Jf],[Jc,Jg,Jx,Jh,Ja,Jf],[Jc,Jg,Jd,Kv,Ja,Jf],[Jc,Jg,Jd,Kh,Jf],[Jc,Jd,Vo,Jh,Jf],[Jc,Jd,Jh,Ki,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 490) (nx := s8_x_4) (decHints s8_P 2942 [0x44c31ffa1dff52df,0x81df04d4c7c4d78f,0x6c8cfd07f46cb0f3,0x04010101017c20fd,0xf1cb1cf2d18c4708,0x3fcd1bdcb1212c41,0xf182f513dfc0df14,0xf83f93f12f9ddd02,0x00f1d0fa7f511fd5,0x5afddf5fe5f471df,0x0f72f526f01a0f2b,0xec74f15a0f3d64f0,0x64f74f5af312b13d,0xf1314182f7f55f41,0xd4d0df051f12df0d,0x55f463fe0f730df3,0x1f1208f56f182caf,0x81f92f2dbdc71df6,0x13171ff0f7dcd71f,0x12c91f81f17e0df2,0xb781df1f0f43fa4f,0x210fab2123ca1f2a,0x391df491df55f50f,0x280f527d6d0df5d1,0x2fb2f214f590fb7f,0xf93fe5ff5f4a1dfa,0xc1f57af0206f2bc7,0xf206f57d9d0dfa2f,0x6fc7f312b27d8d36,0xfe0df43f419d0df3,0x02a3f1daf2423271,0x60f630df67f7d13f,0xdf23271de0df43f4,0x1df2c2f1ce0dfee0,0x70fd2fb3f2d10f8a,0xdf170ff1f3d50f23,0x0df23c75fd2f28e0,0x4b1df55ff1f2ab9e,0xf01c1dfe2f13b1df,0x3af12f02f01f8c0d,0xdff2f85fb1f3c22f,0x2ced1dfd3f1afdd1,0x150dfa1f8bb5f2af,0x4e1df87f6c41fa5f,0xf521fbd10fb1f9af,0x204f32abf3fe3fc5,0x0f21f5cdae0dfa5f,0x3f0af04f2a2fe3f6,0x24f3150fe7fcb537,0x00ff3f63f21f87f1,0xf126c24fd1f97f15,0x74f5af1010534fc5,0xf0af1df2b36fc7f2,0x153f2b19f1df2bd7,0x255f0155f032f23f,0x127218143f0143f0,0x3f36f25055f74f15,0x4f33f0df03412df4,0x0df0c12df21f84f9,0x4f5e3f8af3e0dfbe,0x46fbaf0d12df71f5,0x270f44f5f3f0e0df,0xf02b512df12f102f,0x01fc5f2b23f12bd7,0x0dfe12df2d16f22f,0xff12dfa4f7e0df5f,0x7d8e0df9e0df6f0d,0x9d06ffe0df95f7d2,0x0df214f90f7ddaf0,0xf3d1f7f3d7dc3fb3,0x3ddf0df083fa0f03,0xd77fa30df1a7f11f,0xf216f34f3cf0df03,0x4af13121554f1544,0x282f26f93f5af11f,0xf7afddc7f90f6af3,0xf28a42dfd7f47b80,0x42df042df417b42d,0x3f12f2f84f7e2f12,0x4bdfd0dfd2f8af22,0x4f285d442df142df,0x0f2e0df223f185f9,0x4c2ab012481f46f1,0x0fc2f8afe1f184f2,0xc250dfc42dfabcdf,0xdfd0f28b267f94f4,0xf250df8bf9f12250,0xfab0d42df42124e7,0xbafb1faafb3fbe0d,0x12a3f2e0dfab292f,0x30052dfab91f55f2,0xf94f2ab1c1f3e0df,0xb050f61f57ff1f46,0xf84f452dfcb16c1c,0xb2f1bb16c150dfe0,0x1150dfae0df65f12,0xdfcb143f1bb150df,0xcb175f43f251ffd0,0xb272f0e0df0652df,0xbf0df1723f120b1c,0x18f1201df0eaf18f,0xf966f76f10318f3b,0x86f2faf02601df86,0x1df501df20386f4b,0x01df43f901df0a40,0xca01df55fa01df09,0xf40708012b0108c7,0xcc01df05fc01dff4,0xdf541dfd01dfabf4,0x42f2b521df010d01,0xbf511dfa11df02bf,0x28fc4f2bfb4f3bf0,0x042fb4f911dfd4f4,0xf2b921df0af1df2b,0x411df38f442f121d,0x11df611df042f3bf,0x4f121df3bff01df2,0xf4bf021df28fc4fb,0x7b428f52f421dfc4,0xf07b521dfd4f38f4,0x621dfb11df52f44b,0xb011df721df711df,0xbf0d4f921df38f47,0xf52f811dfb21df44,0x11dfd21df1bfc21d,0xdfe31df4c496f7c1,0x1df441df7c96f131,0xf5bf78f4c231df13,0xf5bf341df7c8231d,0xf7bf531df631df6b,0x23c58f7c470df248,0xf8bf7c68f3ca6fab,0x2041df78fe31df9b,0xf487c541dfbbfabf,0xb6f8028041df641d,0x8f4ccbfabfc6fbbf,0xf3048f7bf96f6bf5,0x4f8bf9bf0df1df28,0x41dfcbf87c231dfc,0x841df2ab2b6f8426,0xfabcbf531df7c2ab,0x1df3c41df02ab2c6,0xbfc6fb6f4bf68fb4,0x5f52f4dd01dfcbf5,0x841df131df641df3,0x08c631dfb41dfa6f,0xcd41df8c370df109,0xe41df2cf41dfcb12,0x1df6c488f051df8c,0xdbf17f8c88fdbfb5,0xc798fe4f07f6c98f,0x51dfd6fe4f061df8,0xff6fe6fa8f651df7,0xf4f1d51df07fb51d,0x8f47178c05ff51df,0x51df461df7d51dfb,0xfd6f6cebff4fc8ff,0xfe6fa8f88f30d41d,0x6f0002dfc4f98f28,0x1b8febf78c051dff,0x0c8f3ebf1461df74,0xe41df661df3861df,0x651df8ccbfbf1cb1,0xf461df52f1cb47f1,0xffdc01dfebfe4fc8,0xfdbfb8f6cf42df4b,0x41dffbf751df661d,0x9e02df1090f1df1f,0x1b1df00cf192d191,0xb02df22f1dffe1df,0xd8fe8fbd022df41f,0x90ee1df1cbd8fcd0,0x8ff8f871dfcf1df0,0xdf4a1df09f091dff,0xdf0d1df04b25f5c1,0xcf8e1df31f09f1d1,0xb48b9b3f1df00f02,0x0dd09f4b96f96f48,0xdfa22df72f51f9d2,0xf532df2cf0d0fe22,0xdfa0632df1edf02d,0xdf491432dfa1c012,0xdf3cf19b131df252,0x730df163f04cf171,0xdfb30df1471dfe0f,0xf2b30df12173f571,0x1dfa81df0b30dff9,0xf03b25f6c1df02a8,0xb25ff8ffc1dfec1d,0xdf020ec1df5cf3b4,0x1df9e1df6c1dffc1,0xcf871df302df9b9e,0x2df0231df48b08b5,0x15bf152df461f530,0x00bfa103b06cf57f,0x9c0f0f01df350df9,0x8f66f82fd41df6bf,0xf260df15fd71df0d,0xf8cf81f1260df071,0x0a71dff0f181df7c,0x31df0181df2e41df,0xdfd71df92f350df5,0x2e8f97cf91f05011,0xf90e71dfa8cf00cf,0x81df111df350df15,0x1df842dfa350df92,0x81dff41df631df18,0x7bf48b7bf40b0f03,0xf8b48f01051df48b,0x1dfe40df0481df48,0xa1fa02df13f1dfde,0x1df681df10fa22df,0xdf2ab581df50f058,0x040309ef1df0ace1,0x881df40b1f3211df,0x2b81df09981df1bf,0x2bd81df9cf09f020,0xb02be81df02b02b0,0xacf2b02b02b02b02,0x02b02b02b53f02b0,0x9f0acf9a409acf2b,0xdcf119f29f402df1,0x91df0502dfbcfccf,0xe91df08039fbcf11,0x808a91dfccf291df,0xf029f808091df080,0xf19ff91df29fb91d,0x3b803b27f411dfbc,0xb91df402df8019f8,0xdf127fa91df3b39f,0xf5de91dff91df812,0xdfa2fecfae1df0dc,0x8f88f4bb4bb9b2f1,0xdf022df93ff8f3b8,0xf522dfecf0b2f322,0xf90622df230f112d,0x3fa2422df91c212d,0xf952df483f10c1fa,0xf1a1df2a1df19bdb,0x7f630df260f03a1d,0x2d1f5a1dfa30df26,0xa30df65f1a30df21,0xf010d1df011b1df0,0xdfbe1df5c1df1d1d,0xf091df602df9bbe1,0x02df098f4bb0bb5c,0xf2e4f852df4c2f56,0x1df9104b0a71dfe1,0xf0611df450df9051,0x01df80fd6f58fa40,0xa1df9a1df0581df4,0x1160df070f160dfd,0xf049ffcfba1dfd2f,0xf450dffcf75f651d,0x49f9a1df5711dfb3,0x681dfa68f06cff1f,0xaa1df9ba1df00cf1,0xca1df811df450df0,0x42df9450dfda1df9,0xa1df751df49fa6f9,0xf4bba8f4bba8f40f,0xb1dfe6fbbe6f028b,0x1df010102b1df100,0xb1df7b1df702df6b,0xb1df8b1dfdb1df16,0x91df0802df5b1df5,0x1dfeb1df079b1df2,0xdf07b1df78b1df19,0x1dffb1df7b1dfab1,0xb1df911df5b1df6b,0xf4b7871df070707b,0x706b1df74b70cb1d,0xb9b1dfab1df702df,0x12df1cb1dfbb1df4,0xdfe2feb1dffb1df7,0xf90312df8f1dfdb1,0x2f2001fe40df612d,0xdf022f101012f100,0xd81dfac1df9cf9c1,0xfe81dfbc1df902df,0x7c1df09d1df12d1d,0xf125f32f8c1df59f,0xf125f02020103d1d,0x20109cf2c1df4d1d,0x1df1010105d1df20,0x1010d81df3c1df6d,0x1df1010107d1df10,0x1010e81df4c1df8d,0xbd1df0ad1dfad1df,0xcd1df85fbd1dff2f,0x2df6f1dfde1df0a2,0xe1dfef1dff22dfa0,0x4a732df0407d021c,0x90f3095f2322df0a,0x0fe1df5f1dfc3f30,0xfcf1dfb02dfc22df,0x22df0403d012ee1d,0x3003f1e22df0949d,0xfd1df2b077f1011f,0xfd1df2b02b89f010,0x010104f1df1090a0,0xdf206f1df1020201,0xdfa5fa11df0405f1,0xf630df87f0b5f730,0x5e1df0d8f621f0d3,0xf3f6e1df581dfe3f,0xdf3e1dfc5f10199f,0x31e1df97f10100e1,0x04f122dfbc0122df,0x014f2322df02e1df,0x22df32e1df0af202,0xe1df24f722dfcb07,0xf34f0a7f10e22df1,0x02dfe8f681df0e1d,0xaf10f22df3e1df6c,0x40df02af20c22df1,0x1dfb11df5e1df405,0xdf37e1df1947f06e,0x210ef1dfcf1df7e1,0x1dfb7f28e1dfd5f1,0x02112df0294b3bae,0x02df01202622df02,0xdf5101632df0101f,0xf20012dfe5f100f1,0x1df0312df212dff5,0x2b512df958c0df8f,0xc1df02b2019f1df0,0xc1dfaf1df69f2b17,0x7f1df53f10101010,0x2b79fb12df11f1df,0x10ef1df10101069f,0xdf94f1df1c50df20,0xf1f1df5d50df1cf1,0xb07f1df102df62c9,0xb02b092092d22df2,0xf2bf2b079f032df2,0x017f1df102df6137,0x32df10732df10101,0xf010903afe40df0b,0x09092bf202dfd32d,0x1df0907f1df90901,0x202df2b0e32df17f,0xdf901df920210101,0xdf4b1df042df4a01,0x1df491df142df9f1,0xf8af1df42a1df89f,0xf3cf69f5b1df242d,0xdf8171df44b4af1d,0x9f06b1df19f473b1,0xac1df7b1df9c1df2,0xdf02b342df069f2b,0xf42f69f79f59fbc1,0xf4669fbcf73b442d,0x5f4b471a1df8391d,0xf102df0647080402,0xb1dfccf742dfad1d,0xb12b69f8c1df1788,0x4040b42dfa42df42,0x40409bf747080407,0xf79fe42df49d42df,0x0002dff42df28fb4,0xdf0021df7b28f074,0x1df352df78f04e31,0xdf1df35f8abf0804,0xf202df752df45840,0xf79f3bf4a52df0b4,0x9f0b52df330df0c4,0x8402b121df330df7,0x1df0c4f40f6f8470,0x51dfc52df07f04b5,0x202dfd52dff4f47d,0xf40e52df102df3bf,0x421df07f51df48bb,0xfec4192b0192b014,0x7c17c0302df1302d,0x2b02b02b04292b02,0x8d402df502df3b40,0xc28c0602df2602df,0x0df702df802df4b8,0x4afe02df6189f073,0x2df5af163fc0df03,0xf1064f1576f26f01,0xff02df201df13bea,0xc730df4d0df18f74,0x0df036af0630df94,0x7af212dfc7f2636d,0xdf209d0df25501df,0x6f112dffaf24b601,0xfa6c630df13f86f3,0x4f33f684f33f630d,0xf142df47b6730df9,0xf8afa9f512df042d,0x006f2020d8f1222d,0x2dffd0df20422df2,0xf0e0df642dffcf82,0x1742df4e42df922d,0xf202b0b12dfdb1df,0xdf0342df2b09d22d,0xdf101032dfd7f330,0x7cf132df2e0df521,0x2df232df3e0dfa9f,0x581df2332df46f64,0xf2dcf742df4a52df,0x2df10a0f1010b12d,0xdf0a732df102ba43,0xe1df916f560dfa12,0x02019832df560df0,0x10109932df2044f2,0x32df09a32df1054f,0x12dfacf02bb52df0,0xf12b342df91902bb,0xb12df9d1df23f153,0x2df8b0912dfe32df,0xf7e0df842dfa4f84,0x942dfbb8e0df942d,0x2df4a42df7b9e0df,0x1dfc12df04e1dfb4,0x50dfc71dfd12df8a,0x1df3a1dfae0df0a5,0xbe0df960df2ecf6a,0xd71df621df5e1df9,0xf0222df232dfaab0,0xdde0df852df9a32d,0xe0df2ce0df061df7,0xf017ffe0df952dfe,0xe7f399f9af09750d,0x2df21671df2cf4cf,0xf460df4c571df012,0xdf63f0df460df0aa,0xa1df6e1df9baf660,0x42df0a52df721df9,0x5f0df404032df04e,0xf152df6c36f0df4c,0xf7f252df341df1ca,0xd8423352df0441df,0x2df0332df9cb0207,0x6f108f3d9932df92,0xdf03722df5a1df05,0xbf0df013d7413c52,0x12dfcf0df03912df,0x0a50a3086f18f63a,0x096020950930a601,0xa1dfc32df0308793,0x752dfd52dfe71dfa,0x0df1252df3dd32df,0x401f60dfdf0df1d5,0x52df40e52df352df,0xdf222df2e32df127,0x20674e8f822dfba1,0x27d952df0a12a020,0xc52df402d60dfdaf,0x32df12d52dfe52df,0xdf84681df132df2e,0x92190101068cf332,0x92bfd1df0e32df10,0xe1dfd32df2b3e1df,0x101c0cf19832df07,0x2dffb1df409c32df,0x352df8d4f342dfe4,0x4a52dff91df641df,0x330df02b342df38f,0x30df0342df9b52df,0x8fc52df709921df3,0x2df7eb1df8e91dfb,0xbd1df33fe52df474,0xdfac8f40461dfb6f,0x5f881df9b21df960,0xf181df841df33f01,0xdf0ca1dfc6f4661d,0x1df460df281dfc21,0xda1dfacbf44bf0b0,0x981df9d21df660df,0xf9aa52dfebf452f0,0xdf3947be42dfb52d,0xf60a9f3c42df2442,0xb41df049f33f861d,0xa8bc41df642dffbf,0x1452df31242df3a2,233875]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1200 = s8_d_5.length := rfl
def s8_d_6_0 : List (List Nat) := [[QK,JP,Je,Jb,Jd,Ja],[QK,JI,Je,Jb,Jc,Jd,Ja],[QK,Je,Jb,Jc,Jh,Ja],[Qu,Js,Je,Jb,Jc,Jd,Ja],[Qu,Je,Jb,Jc,Jg,Jd,Ja],[Qu,Je,Jb,Jc,Jd,Ja],[QL,JO,Je,Jb,Jc,Ja],[QL,JH,Je,Jb,Jc,Jd,Ja],[QL,Je,Jb,Jg,Jd,Ja],[Qv,Jt,Je,Jb,Jc,Jd,Ja],[Qv,Je,Jb,Jc,Jd,Jh,Ja],[Qv,Je,Jb,Jc,Jd,Ja],[0x0000545400005454,Js,Je,Jb,Jc,Jd,Ja],[0x0000554400005544,Jt,Je,Jb,Jc,Jd,Ja],[XI,Jb,Jc,Jd,Ja,JR],[XJ,Jb,Jc,Jd,Ja,JQ],[JZ,Jn,Jb,Jc,Jh,Ja],[JZ,Jz,Jb,Jc,Jg,Jd,Ja],[JZ,Jz,Jb,Jc,Jd,Ja],[JZ,Jl,Jb,Jg,Jd,Ja],[JZ,Jy,Jb,Jc,Jd,Jh,Ja],[JZ,Jy,Jb,Jc,Jd,Ja],[JZ,Jb,JB,Jc,Jd,Ja],[JZ,Jb,JA,Jc,Jd,Ja],[JZ,Jb,Ji,Jc,Jh,Ja],[JZ,Jb,Ji,Jg,Jd,Ja],[JZ,Jb,Ji,Jm,Ja],[JZ,Jb,Jc,Jk,Jd,Ja],[JZ,Jb,Jc,Jd,Jv,Ja],[JZ,Jc,Jk,Jd,Ja],[JZ,Jc,Jg,Jd,Jh,Ja],[0x0000aafa0000aafa,Jb,Jc,Jd,Ja],[0x0000afaa0000afaa,Jb,Jc,Jd,Ja],[Jj,Jn,Jl,Je,Jb,Jc,Ja],[Jj,Jn,Jl,Je,Jb,Jd,Ja],[Jj,Jn,Je,Jb,Ji,Jd,Ja],[Jj,Jn,Je,Jb,Jc,Jd,JQ],[Jj,Jn,Je,Jb,Jc,Jm,Ja],[Jj,Jn,Je,JB,Jc,Jd,Ja],[Jj,Jn,Je,Jc,Jg,Jd,Ja],[Jj,Jn,Je,Jc,Jh,Ja],[Jj,Jn,JS,Jb,Jc,Jd,Ja],[Jj,Jn,Jb,Jc,Jd,Jf],[Jj,Jz,Je,Jc,Jg,Jd,Ja],[Jj,Jz,Je,Jc,Jd,Ja],[Jj,JD,Jb,Jc,Jd,Jf],[Jj,Jl,Je,Jb,Ji,Jc,Ja],[Jj,Jl,Je,Jb,Jc,Jd,JR],[Jj,Jl,Je,Jb,Jd,Jm,Ja],[Jj,Jl,Je,JA,Jc,Jd,Ja],[Jj,Jl,Je,Jc,Jd,Jh,Ja],[Jj,Jl,Je,Jg,Jd,Ja],[Jj,Jl,JT,Jb,Jc,Jd,Ja],[Jj,Jl,Jb,Jc,Jd,Jf],[Jj,Jy,Je,Jc,Jd,Jh,Ja],[Jj,Jy,Je,Jc,Jd,Ja],[Jj,JE,Jb,Jc,Jd,Jf],[Jj,Jr,Jc,Jd,Jf],[Jj,Je,Jb,Ji,Jc,Jm,Ja],[Jj,Je,Jb,Ji,Jd,Jm,Ja],[Jj,Je,Jb,Ji,Jm,Ja],[Jj,Je,Jb,Jc,Jd,JQ],[Jj,Je,Jb,Jc,Jd,JR],[Jj,Je,JB,Jc,Jd,Ja],[Jj,Je,JA,Jc,Jd,Ja],[Jj,Je,Ji,Jc,Jk,Jd,Ja],[Jj,Je,Ji,Jc,Jg,Jd,Ja],[Jj,Je,Ji,Jc,Jd,Jh,Ja],[Jj,Je,Ji,Jc,Jh,Ja],[Jj,Je,Ji,Jg,Jd,Ja],[Jj,Je,J8,Jc,Jd,Jh,Ja],[Jj,Je,Jc,J4,Jg,Jd,Ja],[Jj,Je,Jc,Jk,Jd,Ja],[Jj,Je,Jc,Jd,Jv,Ja],[Jj,JS,Jb,Jc,Jd,Ja],[Jj,JT,Jb,Jc,Jd,Ja],[Jj,Jb,Ji,Jc,Jd,Jf],[Jj,Jb,Jw,Jc,Jd,Jf],[Jj,Jb,Jc,Jx,Jd,Jf],[Jj,Jb,Jc,Jd,Jm,Jf],[Jj,Jc,Jg,Jd,Jf],[Jj,Jc,Jd,Jh,Jf],[Kp,Jn,Je,Jb,Jc,Jd,Ja],[Kp,Je,Jb,JB,Jc,Jd,Ja],[Kp,Je,Jb,Jc,Jd,Ja],[Kq,Jl,Je,Jb,Jc,Jd,Ja],[Kq,Je,Jb,JA,Jc,Jd,Ja],[Kq,Je,Jb,Jc,Jd,Ja],[Qc,Je,Jb,Kw,Jc,Jd,Ja],[Qc,Je,Jb,Jc,Jd,Ja],[Qd,Je,Jb,Kx,Jc,Jd,Ja],[Qd,Je,Jb,Jc,Jd,Ja],[QN,Je,Jb,Jc,Jh,Ja],[QN,Je,Jb,Jg,Jd,Ja],[QN,Je,Jb,Jm,Ja],[VA,Jt,Je,Jb,Jc,Jd,Ja],[Kb,Jn,Je,Jb,Jh,Ja],[Kb,Jz,Je,Jb,Jg,Jd,Ja],[Kb,Jz,Je,Jb,Jd,Ja],[Kb,JH,Je,Jb,Jc,Jd,Jo],[Kb,Ky,Je,Jb,Jg,Jd,Ja],[Kb,Je,Jb,JB,Jd,Ja],[Kb,Je,Jb,Jg,Jd,Jo],[Kb,Je,Jb,Jd,Jv,Ja],[Kb,Je,Jg,Jd,Jh,Ja],[VB,Js,Je,Jb,Jc,Jd,Ja],[JC,Je,Jb,Ji,Jc,Jd,Ja],[JC,Je,Jb,Jc,Jk,Jd,Ja],[JC,Je,Jb,Jc,Jd,Ja],[JC,Je,Ji,Jc,Jk,Jd,Ja],[JC,Je,Jc,Jk,Jd,Ja],[Js,Jn,Je,Jb,Jc,Jd,Ja],[Js,Jz,Je,Jb,Jc,Jd,Ja],[Js,Kl,Je,Jb,Jc,Jd,Ja],[Js,Ky,Je,Jb,Jc,Jd,Ja],[Js,J7,Je,Jb,Jc,Jd,Ja],[Js,Je,Jb,Ji,Jc,Jd,Ja],[Js,Je,Jb,Ji,Jg,Jd,Ja],[Js,Je,Jb,Jc,J4,Jd,Ja],[Js,Je,Jb,Jc,Jg,Jd,Jf],[Js,Je,Jb,Jc,Jg,Jd,Jp],[Js,Je,Jb,Jc,Jd,KI,Ja],[Js,Je,Jb,Jc,Jd,Jf],[Js,Je,Jb,Jc,Jd,Jo],[Js,Je,Jb,Jc,Jd,JK],[Js,Je,Jb,Jc,Jd,Jp],[Js,Je,Jb,Jg,Jd,Jo],[Js,Je,Jc,Jg,Jd,Jh,Ja],[Js,Je,Jc,Jg,Jd,Ju],[Js,Je,Jc,Jd,Jh,Ja],[Js,Jb,Jc,Jg,Jd,Jf],[Js,Jb,Jc,Jd,Jf],[Kc,Jl,Je,Jb,Jg,Ja],[Kc,Jy,Je,Jb,Jc,Jh,Ja],[Kc,Jy,Je,Jb,Jc,Ja],[Kc,JI,Je,Jb,Jc,Jd,Jp],[Kc,Kz,Je,Jb,Jc,Jh,Ja],[Kc,Je,Jb,JA,Jc,Ja],[Kc,Je,Jb,Jc,Jh,Jp],[Kc,Je,Jb,Jc,Jv,Ja],[Kc,Je,Jc,Jg,Jh,Ja],[Jt,Jl,Je,Jb,Jc,Jd,Ja],[Jt,Jy,Je,Jb,Jc,Jd,Ja],[Jt,Kl,Je,Jb,Jc,Jd,Ja],[Jt,J7,Je,Jb,Jc,Jd,Ja],[Jt,Kz,Je,Jb,Jc,Jd,Ja],[Jt,Je,Jb,Ji,Jc,Jd,Ja],[Jt,Je,Jb,Ji,Jc,Jh,Ja],[Jt,Je,Jb,J8,Jc,Jd,Ja],[Jt,Je,Jb,Jc,KE,Jd,Ja],[Jt,Je,Jb,Jc,Jd,Jh,Jf],[Jt,Je,Jb,Jc,Jd,Jh,Jo],[Jt,Je,Jb,Jc,Jd,Jf],[Jt,Je,Jb,Jc,Jd,Jo],[Jt,Je,Jb,Jc,Jd,Jp],[Jt,Je,Jb,Jc,Jd,JL],[Jt,Je,Jb,Jc,Jh,Jp],[Jt,Je,Jc,Jg,Jd,Jh,Ja],[Jt,Je,Jc,Jg,Jd,Ja],[Jt,Je,Jc,Jd,Jh,Ju],[Jt,Jb,Jc,Jd,Jh,Jf],[Jt,Jb,Jc,Jd,Jf],[V2,Je,Jb,Jc,Jd,Ja],[XK,Je,Jb,Ji,Jm,Ja],[Qe,Je,Jb,Jc,Jd,Ja],[Qe,Jb,Jc,Jd,Ja,Jf],[Qw,Jy,Je,Jb,Jd,Ja],[Qw,Je,Jb,Ji,Jh,Ja],[Qw,Je,Jb,Jd,Ja,Jo],[Qw,Jb,Jc,Jd,Ja,Jf],[Kj,Jr,Je,Jb,Jc,Jd,Ja],[Kj,Jr,Jb,Jc,Jd,Ja,Jf],[Kj,Je,Jb,Jc,Jd,Ja],[Kj,Jb,Jc,Jd,Ja,Jf],[Qf,JH,Je,Jb,Jc,Jd,Ja],[Qf,Je,Jb,Jc,Jd,Ja],[Qf,Je,Jb,Jc,Jd,Ja,Jo],[0x00b000b000b000b0,Je,Jb,Jc,KS,Ja],[Kg,Jz,Je,Jc,Jg,Jd,Ja],[Kg,Jl,Je,Jg,Jd,Ja],[Kg,Je,Jb,Ji,Jm,Ja],[Kg,Je,JB,Jc,Jd,Ja],[Kg,Je,Ji,Jg,Jd,Ja],[Kg,Je,Jc,Jk,Jd,Ja],[Kg,Je,Jc,Jg,Jd,Jv,Ja],[Kg,JS,Jb,Jc,Jd,Ja],[Kg,JT,Jb,Jc,Jd,Ja],[V3,Je,Jb,QC,Jc,Jd,Ja],[V3,Je,Jb,Jc,Jd,Ja],[V4,Je,Jb,Kw,Jc,Jd,Ja],[V4,Je,Jb,Jc,Jd,Ja],[XL,Jb,Jc,Jd,Ja,Jf],[Jn,QO,Je,Jb,Jc,Jd,Ja],[Jn,JD,Je,Jb,Jc,Ja],[Jn,JD,Jb,Jc,Ja,Jf],[Jn,J6,Je,Jc,Jh,Ja],[Jn,Jl,Je,Jb,Jc,Ja,Ju],[Jn,Jl,Je,Jb,Jd,Ja,Ju],[Jn,Jl,Jb,Jc,Ja,Jf],[Jn,Jl,Jb,Jd,Ja,Jf],[Jn,Jy,Je,Jb,Jc,Jh,Ja],[Jn,Jy,Je,Jb,Jc,Ja],[Jn,Jy,Je,Jb,Jd,Ja],[Jn,Jy,Je,Jb,Jh,Ja],[Jn,JP,Je,Jb,Jd,Ja],[Jn,JF,Je,Jb,Ja,Jo],[Jn,JF,Jb,Jc,Ja,Jf],[Jn,Jr,Je,Jb,Jc,Jd,Ja],[Jn,Jr,Jb,Jc,Jd,Ja,Jf],[Jn,JH,Je,Jb,Jc,Jd,Ja],[Jn,JH,Je,Jb,Jd,Ja,Jo],[Jn,JI,Je,Jb,Jc,Jd,Ja],[Jn,Kz,Je,Jb,Jc,Jh,Ja],[Jn,K3,Je,Jb,Jd,Ja,Jo],[Jn,KB,Jb,Jc,Jd,Ja,Ju],[Jn,KB,Jb,Jc,Jh,Ja],[Jn,KB,Jb,Jd,Ja,Jo],[Jn,Je,Xo,Jc,Jh,Ja],[Jn,Je,Jb,JB,Jc,Jh,Ja],[Jn,Je,Jb,JB,Jc,Jv,Ja],[Jn,Je,Jb,JB,Jd,Ja,Jo],[Jn,Je,Jb,JA,Jc,Ja],[Jn,Je,Jb,J2,Jd,Ja,Jo],[Jn,Je,Jb,Ji,Jd,Ja,Ju],[Jn,Je,Jb,Ji,Jh,Ja],[Jn,Je,Jb,J8,Jh,Ja],[Jn,Je,Jb,Jc,J9,Jd,Ja],[Jn,Je,Jb,Jc,Jg,Jh,Ja],[Jn,Je,Jb,Jc,Jd,Ja,KV],[Jn,Je,Jb,Jc,Jd,Ja,JK],[Jn,Je,Jb,Jc,Ka,Ja],[Jn,Je,Jb,Jc,Ks,Ja],[Jn,Je,Jb,Jc,KS,Ja],[Jn,Je,Jb,Jc,Jh,Ja],[Jn,Je,Jb,Jc,Jh,Ja,Jf],[Jn,Je,Jb,Jc,Jh,Ja,Jo],[Jn,Je,Jb,Jc,Jm,Ja,Ju],[Jn,Je,Jb,Jc,Jv,Ja],[Jn,Je,Jb,Kr,Jd,Ja],[Jn,Je,Jb,KG,Jd,Ja],[Jn,Je,Jb,Jg,Jd,Ja,Jo],[Jn,Je,Jb,Jd,QH,Ja],[Jn,Je,Jb,Jd,QH,Ja,Jo],[Jn,Je,Jb,Jd,Ja,JR],[Jn,Je,Jb,Jd,Ja,Jq],[Jn,Je,Jb,Jd,Ja,Jo,Vx],[Jn,Je,Jb,Jd,Ja,Jo,JK],[Jn,Je,Jb,Jh,Ja,Jo],[Jn,Je,Jb,Jm,Ja,Jo],[Jn,Je,JB,Jc,Jd,Ja,Ju],[Jn,Je,JB,Jc,Jh,Ja],[Jn,Je,Jc,Jg,Jd,Ja,Ju],[Jn,Je,Jc,Jg,Jh,Ja],[Jn,Je,Jc,Jh,Ja,Ju],[Jn,QA,Jb,Jc,Jd,Ja],[Jn,JS,Jb,Jc,Jd,Ja,Ju],[Jn,JS,Jb,Jc,Jh,Ja],[Jn,JS,Jb,Jd,Ja,Jo],[Jn,QB,Jb,Jc,Jd,Ja],[Jn,Jb,JB,Jc,Jd,Ja,Jf],[Jn,Jb,Ji,Jd,Ja,Jf],[Jn,Jb,Jc,Jg,Jd,Ja,Jf],[Jn,Jb,Jc,Jx,Ja,Jf],[Jn,Jb,Jc,Jd,JW,Ja],[Jn,Jb,Jc,Jd,Ja,Qt],[Jn,Jb,Jc,Jd,Ja,KK],[Jn,Jb,Jc,Jh,Ja,Jf],[Jn,Jb,Jc,Jm,Ja,Jf],[V5,Je,Jb,Jc,J9,Jd,Ja],[V5,Je,Jb,Jc,Jd,Ja],[Qg,Jb,Jc,Jd,Ja,Jf],[0x00f0aafa00f0aafa,Jb,Jc,Jd,Ja],[QO,Je,Jb,Jc,Jd,Ja],[XN,Je,Jb,Jc,Jd,Ja],[XN,Je,Jb,KG,Jd,Ja],[V7,Je,Jb,Jc,Jd,Ja,Ju],[V7,Je,Jb,Jc,Jh,Ja],[Jz,Qy,Je,Jb,Jc,Ja],[Jz,Jl,Je,Jb,Jc,Ja],[Jz,Jl,Je,Jb,Jg,Jd,Ja],[Jz,Jl,Je,Jb,Jg,Ja],[Jz,Jl,Je,Jb,Jd,Ja],[Jz,JF,Je,Jb,Jc,Jg,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 1200) (nx := s8_x_5) (decHints s8_P 2557 [0x6c2df6b2df1525df,0xf0b104d1cb2df31f,0x8013030610bb263d,0xd2d217f44c871df0,0x180151241f4065bf,0x0fb32dfa22df2810,0x3df0b20bd2132dfb,0x0702030306208bb4,0x0f1a91df46c1b1df,0x7025219d4066bcd0,0xb7c2b8fab1720232,0x20af4df208c1dcfc,0x7f4df102ddc9f025,0x13b0172f37f01510,0x0f40512df1080803,0x24b210820805102d,0x401a2df202020303,0x020703270520163f,0x0707070708080808,0xe0f10470473f0404,0x24080473f0404040,0x01c02be0f01ce0f0,0x1e0f010b0407b07b,0x363f73f0307b07b0,0x1df050505053d0f0,0xdf91fb1f12f04f4d,0xfa1f50f22f14f4f1,0xdf15d2b16f015f1d,0x93f306f44f37f9d0,0x3b36f1b2f06f2b01,0xe1df01a3f844f16f,0xf81c1f374f9b13f0,0x7f13141613b1fd1d,0x3b6f1df1260f13bc,0x93f59d0df36f3b01,0xb2f45dbafa3f8081,0x0df83fbc93ff0f0b,0x860f18c1fce0dfde,0x2fa1f91fb2f5d10f,0xb84fc02df69f92fa,0xb1313bd1f24d0df9,0x2c12cbc2c1265f13,0xdf71fbe0dff0f81f,0x2f12c80f70fbc7e0,0x0fe1f92fc2fbc2cd,0x32f2b4af02782df7,0x3a0ffc0dfc9f94f2,0xaf290fa0f2b0295f,0x1c3f7fc0df4af4b8,0x6af9bfd0df272df0,0x624b372df27203f3,0x7111f24b7af24232,0x4f8af4b02882df4b,0xf0dfc3f707295f59,0x95fe2f432f0b90f5,0x79e0dfae0df85fbc,0x0f32f02f03f711f2,0x2df01ff2fa1f91f9,0xdf9b0e0df692dfd8,0xf24b2324ba5f16d0,0xb3f3c23cbc3c21b5,0x0df71fee0dfe2fbc,0xe3f3cf3f23cd3f8e,0x3521fd3f01f87fbc,0xfb3f75f76f3afa7f,0x82fa01dff5f34f1a,0x0f8c0dfd5f2af81f,0x2020e5fb7fbc02f1,0x23f0101004f246f0,0x12b9ba3df53f14f1,0xf2b53f2b02b2b3df,0xaf97f2b64f126fa4,0xf37faafbc0818010,0x2712f06f18c7f174,0xf2c9f3f0dfbc0707,0x10150fa0f26af77a,0xf16f54f82baf83b8,0xf715f0df74b70222,0x3df047b0b1f4af5a,0x26f46f0dfbe3df0f,0x28cafce3df0b04df,0x7f7f01f3df3c04df,0xf3dfae3df8e3df41,0xc5f108f49bde3df2,0xdf9e3df4264f1247,0x49bef3dfbf3df9f3,0xf264f12428f1f56f,0x2bf0dfe04df4114d,0x2eafd14df4f14df1,0x224df40814df9b21,0x201df7b9b40624df,0x764f10bf2ac0b10b,0xcec010964df3bbc1,0xf4ba2053b113fecb,0xfd0df25bc8d0984d,0xf400d4df9b4df48d,0xf56fcaf201df6f0d,0xf732f85dd5f08ff7,0xa4f23f46f24fbcd7,0x0df87f2e0df32f5d,0xfcf0dfab0abc2f3e,0xcdaf66fdf0df501d,0x77ff0fe7fd7fb7fb,0x1fd3ff2f2e0dfd3f,0xdffafcb601df0cbe,0xe5fbc901df86fd01,0xe0dfe2f67f9afd7f,0x00b70f70f21fa2f3,0xf8c0df0b0bf10b12,0xf790fb2fa4f23f46,0x371f5fe0dfb2f890,0xfc1f256fcafe15df,0x3f255f66fdf0df11,0x18f65fd1f0bfeaff,0x01dfb3f255f401df,0xf7f325df380f55f6,0xfbf0df03f60f108f,0x3f43fdafb5fa5f0b,0x2f143f901df86f3e,0xf143fc01dfb01dfd,0x011df511df813b81,0xdf8081f01df111df,0x080501bf411df611,0x1711df211df1bf82,0x11dfa11df28f7178,0xf021df7072911dfb,0x742f071705042fb4,0x1dfbc572121df2bf,0xbc4f0104c1dc4f62,0x5421df721df4cbc8,0x5d4fb21dfbc521df,0xdffcbcbbd4fcb020,0x0703038f921dfc21,0x0803052f10496f04,0x01c52f02496f0404,0xdf1a1df71c52f01c,0x10131df231df1f91,0x0815bf06bf208010,0x0202080806208201,0xf96f03610b252f12,0x1df835bf0303954d,0x1df631df2661df86,0x78f47bcbf0404053,0x41df7b07bf58f9bf,0xf7047b050a6fabfb,0x6fb6fc41df48f4a6,0xf3df09b7b8bf68fc,0xbbbf4d41dfbe3df0,0xf0909bfe31df78f7,0xf04624df0404814d,0xe41df041df7b441d,0xf4c6f7b341df4b6f,0xf0140541df7b441d,0x88fdbf8061df4c6c,0xf4ca71df010051df,0xfe4fd6f651df1d17,0x7cb8f207c05f2698,0xdff4f2fbf4c551f2,0xcf8f7cf24807c461,0x71df28042c8f0cf4,0xf2142ebfd8fe8f8c,0xdf661df1cf3f8f15,0x9f2cf2327c24c540,0x7c4c7c4c7c010500,0x1df7c4c7c4c7c24c,0x1dfb51df7c27c317,0xf051df23cf37c375,0x020f6f234cf7c0e6,0x2671df471df37c02,0x35cf23d51dff51df,0x81dfb6f41f0398f2,0xf8fd6f1cf5cfe8f3,0x2d8f4c09f2cf34cf,0xd0531df09f3e4f23,0xf4c34cf744dfc6ff,0x88f0cf481df3171d,0x1df671df471df3cf,0xf3381df232463257,0x1df15fe71df2c71d,0x631df327c181df65,0xf481df3627c4c2d2,0x7c8cfd71dfdbf27c,0x20a8f7c281df07f2,0x81df0881df107020,0x0707061071020727,0x6f020b152f210101,0x81df030303034df9,0xf6c2b1df02403037,0x9cfd81dfe81df739,0x3a91df6c3b1df020,0xf091df191df291df,0x12a1df6c561f10ac,0xc27f168cb91dfbcf,0xb1df41708cdcf108,0x41e91df4a1dffcf4,0xdf5a1df75b1df170,0xf6b1df1241ecf3a1,0x050f91df6a1df3fc,0xf1318c16c47f8c02,0xc8c6c8c6c49ffa1d,0xa1df8c16c8c6c8c6,0x81df8c1391df8c38,0xdf9a1df38c010109,0xf8c0b81dfccf10b1,0xf8c019f9cf13ba1d,0x13da1df29f13ca1d,0xfcb1df3c6f9d0acf,0xdf191df6a1df5a1d,0xdfda1df49ffcffa1,0xdfb6fcd0131dfca1,0x8a1df6cca1df3f24,0xd81df4a1dfdb1df3,0xfaa1df0b1df9a1df,0x91df13a1df6cba1d,0x313cb1df631349f0,0x291df6b1df5b1df1,0xdf318cbb1df9b1df,0xdf3618c6c00f1231,0xdfe81df14b1dfdb1,0xf8b1df491df8c7b1,0x120650a81df1ab1d,0xf0120bfb1dfeb1df,0xb05c17b3df01464d,0x2023493df1031012,0x201933a4df0c1df1,0xe82df021c1df971f,0x12c1df492df7c2df,0x105c14fd3df62f10,0xf4df808084030810,0xcb3ba180f4dfa505,0xb69c0f3c1df147f9,0x382f8c1df5c1df1c,0x16bc0f1010209c0f,0xcb12c6102094c1df,0x7c1df16c1df81f2c,0x3df8bc43df06b16b,0xc1df159f3f33df44,0x8b30df1010810159,0x59f25f40305ac1df,0x1df89f010193b518,0x73d2df07fc1df40d,0xfc1df07070607070,0x15c02b01564df017,0xdf041010101012b0,0x0408040420f04314,0x0404f44df04664df,0x64df010d9f070404,0xdf04b0d9f013b01d,0xd04b0d9f8d04be84,0x5121d1df40764df8,0x12d1df9b05082080,0x5a4df010103bd9f0,0xdf3b0f0f101ed193,0xf0b0f1015f1df6f1,0xdfa510bd1df1812d,0x2f10a6e1df151d12,0x80808060362df809,0xd1dfad2df83d1df0,0xd2df0172dfbd2dfe,0xf28e1dfa7e1df02e,0xdf9872dffd2df091,0xb5e2df0a1f101182,0xd1df6d1df04e1df4,0x02020206e2df2013,0xf492df9e2dff82df,0xdf092df101017d1d,0x1df5d1df8d1dfae2,0xdf31f7b2df10103d,0x08040109d1df1db2,0x01603df703df0803,0x03dfc63df085e1df,0x63df010dd1df165b,0xe1dfc23df5d03dfd,0xdf4ad1df10f1010b,0x43df41243df8bd43,0xbac10bb363df80b3,0x3d783df06a83df53,0x0101610b83df3b01,0xf983df03d683df01,0x108060de1df1883d,0xdf583df8162f3b10,0xdf683df864df0793,0xf7e1df0a3df01993,0xf12bed3dfb1fed1d,0x010105c14fd3df62,0x2fd1df9b964df101,0x13783dfa64df289b,0x1611e1df48bb64df,0xb12180e1df131413,0xb03b108ac0c64df3,0xf161080803061080,0xf48b1cd1df3bac3d,0x022b011e1df82e1d,0x0d64df3b12010b5c,0x4df80a8aca3b5014,0x51df12e1df408be6,0x401c993df883df00,0xf1a2983dff64df01,0xf050f10ce1dfa93d,0xdf0ee1df101cb93d,0x051df3e1df4017d3,0x11c1013e1df80141,0xd3df3a83df074df0,0x1fd3df0b83df3b1e,0x0f0602046174df10,0x34df3124df024df2,0xdf6d1df08fe1df0f,0x1416188f1e1df2e1,0x508181e1df121313,0xdfec074df61a803b,0xdf103b03b1ec0a64,0xdf1864df01010c64,0x4df3080803b50f64,0xa3f18a4dfaa4df6a,0x1ca306a4dff01df8,0x1df105d1015c4dfa,0xe1df6e4df5b409ee,0xf07a4dfdbf12c1ff,0x40dfae1df050d40d,0xad40dfad1dfaa2fd,0xa5c4df03d8a4df01,0xa4df0a1a83fed015,0x01ed5a7f4dfed069,0xaa4df0ade1df103b,0xa1a93f101eda19ec,0x5df405df13141310,0x260f13b18fe1df30,0x2f201301c09e1df1,0x20f1df9b274df0ab,0xa4df012182013b51,0x730dfedae50df03b,0xfa67fe50df03f1df,0x501b0ae50df02f1d,0x1df5f1df18203b50,0xa3b5a10103b5184f,0x30101309ec80a8ac,0xdfdf1df2106b0130,0x02df2020cf1dfe42,0x002df6e2df302df8,0x7e2df20802df2020,0xfc1df79f3b0772df,0x02df8e2df402df20,0x12020fc1dfef1df1,0x9f010101019e2df0,40]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[Jz,JF,Je,Jb,Jc,Ja],[Jz,Ky,Je,Jb,Jc,Jd,Ja],[Jz,Q8,Jb,Jc,Jg,Jd,Ja],[Jz,Q8,Jb,Jc,Jd,Ja],[Jz,Je,JX,Jb,Jc,Jd,Ja],[Jz,Je,Jb,JB,Jc,Jd,Ja],[Jz,Je,Jb,Ji,Jg,Jd,Ja],[Jz,Je,Jb,Ji,Jd,Ja],[Jz,Je,Jb,Jc,Kr,Jd,Ja],[Jz,Je,Jb,Jc,Jg,Jd,Ja],[Jz,Je,Jb,Jc,Jg,Jh,Ja],[Jz,Je,Jb,Jc,Vm,Jd,Ja],[Jz,Je,Jb,Jc,Jd,Ja],[Jz,Je,Jb,Jc,Jd,Ja,Jf],[Jz,Je,Jb,Jc,Jd,Ja,Jo],[Jz,Je,Jb,Jc,Jd,Ja,JK],[Jz,Je,Jb,Jc,Jh,Ja],[Jz,Je,Jb,Jc,Jm,Ja],[Jz,Je,Jb,Jc,Jv,Ja],[Jz,Je,Jb,Kr,Jg,Jd,Ja],[Jz,Je,Jb,Kr,Jd,Ja],[Jz,Je,Jb,Jg,Jd,Ja,Jo],[Jz,Je,Jb,Jd,Ja,Jo],[Jz,Je,Jc,Jg,Jd,Jh,Ja],[Jz,Je,Jc,Jg,Jd,Ja,Ju],[Jz,Je,Jc,Jg,Jh,Ja],[Jz,Je,Jc,Jd,Ja,Ju],[Jz,JX,Jb,Jc,Jg,Jd,Ja],[Jz,JX,Jb,Jc,Jd,Ja],[Jz,Jb,Jc,Jg,Jd,Ja,Jf],[Jz,Jb,Jc,Jd,Ja,Jf],[XO,Je,Jb,Jc,Jg,Jd,Ja],[V8,Je,Jb,Jc,Jd,Ja],[V8,Je,Jb,Jc,Jd,Ja,Kh],[JD,JJ,Jb,Jc,Jd,Ja,Jf],[JD,JF,Je,Jb,Jc,Ja],[JD,JF,Jb,Jc,Ja,Jf],[JD,Je,Jb,Ji,Jc,Ja],[JD,Je,Jb,Jc,Jg,Jd,Ja],[JD,Je,Jb,Jc,Jh,Ja],[JD,Jb,Ji,Jc,Ja,Jf],[JD,Jb,Jw,Jc,Jd,Ja],[JD,Jb,Jc,Jg,Jd,Ja,Jf],[JD,Jb,Jc,Jx,Jd,Ja],[JD,Jb,Jc,Jh,Ja,Jf],[JO,Jl,Je,Jb,Jc,Ja],[JO,JJ,Je,Jb,Jd,Ja,Jo],[JO,JF,Je,Jb,Jc,Ja],[JO,JF,Je,Jb,Jc,Ja,Jo],[JO,JH,Je,Jb,Jc,Jd,Ja],[JO,K3,Je,Jb,Jc,Jd,Ja],[JO,Xk,Jb,Jc,Jd,Ja],[JO,Xk,Jb,Jc,Jd,Ja,Jo],[JO,Je,KC,Jb,Jc,Jd,Ja],[JO,Je,Jb,QT,Jc,Jd,Ja],[JO,Je,Jb,J2,Jc,Jd,Ja],[JO,Je,Jb,Jc,Jg,Jd,Ja],[JO,Je,Jb,Jc,Jd,Ja,Vx],[JO,Je,Jb,Jc,Jd,Ja,JK],[JO,Je,Jb,Jc,Jh,Ja],[JO,Je,Jb,Jc,Jh,Ja,Jo],[JO,Je,Jb,Jc,Jm,Ja],[JO,Je,Jb,Jc,Ja,Ko],[JO,Je,Jb,Jg,Jd,Ja,Jo],[JO,Je,Jb,Jm,Ja,Jo],[JO,KC,Jb,Jc,Jd,Ja],[JO,KC,Jb,Jc,Jd,Ja,Jo],[VD,Je,Jb,Jc,Jd,Ja,Jo],[VD,Je,Jb,Jc,Ja,Jo],[Qh,Je,Jb,Jc,Jg,Jd,Ja],[Qh,Je,Jb,Jc,Jd,Ja],[Qh,Je,Jb,Jc,Jd,Ja,Jo],[Qh,Je,Jb,Jc,Jd,Ja,JK],[Qy,Je,Jb,Ji,Jg,Ja],[Qy,Je,Jb,Jc,Ja,Jp],[Qy,Jb,Jc,Jd,Ja,Jf],[Kk,Jr,Je,Jb,Jc,Jd,Ja],[Kk,Jr,Jb,Jc,Jd,Ja,Jf],[Kk,Je,Jb,Jc,Jd,Ja],[Kk,Jb,Jc,Jd,Ja,Jf],[Qi,JI,Je,Jb,Jc,Jd,Ja],[Qi,Je,Jb,Jc,Jd,Ja],[Qi,Je,Jb,Jc,Jd,Ja,Jp],[0x0b000b000b000b00,Je,Jb,KG,Jd,Ja],[J6,Jy,Je,Jc,Jd,Jh,Ja],[J6,Je,Jb,Ji,Jm,Ja],[J6,Je,JA,Jc,Jd,Ja],[J6,Je,Ji,Jc,Jh,Ja],[J6,Je,Jc,Jk,Jd,Ja],[J6,Je,Jc,Jd,Jh,Jv,Ja],[J6,JS,Jb,Jc,Jd,Ja],[J6,JT,Jb,Jc,Jd,Ja],[V9,Je,Jb,QD,Jc,Jd,Ja],[V9,Je,Jb,Jc,Jd,Ja],[J1,Je,Jb,Ji,Jm,Ja],[J1,Je,Ji,Jc,Jh,Ja],[J1,Je,Ji,Jg,Jd,Ja],[J1,Je,Ji,Jm,Ja],[J1,Je,Jc,Jk,Jd,Ja],[J1,Je,Jc,Jd,Ja,Jq],[J1,Q9,Ji,Jc,Jd,Ja],[J1,Ji,Jc,Jd,Ja,Jf],[JM,Je,Jb,Ji,Jg,Jd,Ja],[JM,Je,Jb,Ji,Jd,Ja],[JM,Je,Jb,Jc,Jg,Jd,Ja],[JM,Je,Jb,Jc,Jd,Ja],[JM,Je,Jb,Jg,Jd,Ja],[Xa,Je,Jb,Kx,Jc,Jd,Ja],[Xa,Je,Jb,Jc,Jd,Ja],[XQ,Jb,Jc,Jd,Ja,Jf],[Jl,QP,Je,Jb,Jc,Jd,Ja],[Jl,JE,Je,Jb,Jd,Ja],[Jl,JE,Jb,Jd,Ja,Jf],[Jl,JJ,Je,Jb,Ja,Jp],[Jl,JJ,Jb,Jd,Ja,Jf],[Jl,Jr,Je,Jb,Jc,Jd,Ja],[Jl,Jr,Jb,Jc,Jd,Ja,Jf],[Jl,JH,Je,Jb,Jc,Jd,Ja],[Jl,JI,Je,Jb,Jc,Jd,Ja],[Jl,JI,Je,Jb,Jc,Ja,Jp],[Jl,Ky,Je,Jb,Jg,Jd,Ja],[Jl,K4,Je,Jb,Jc,Ja,Jp],[Jl,KA,Jb,Jc,Jd,Ja,Ju],[Jl,KA,Jb,Jc,Ja,Jp],[Jl,KA,Jb,Jg,Jd,Ja],[Jl,Je,VN,Jg,Jd,Ja],[Jl,Je,Jb,JB,Jd,Ja],[Jl,Je,Jb,JA,Jc,Ja,Jp],[Jl,Je,Jb,JA,Jg,Jd,Ja],[Jl,Je,Jb,JA,Jd,Jv,Ja],[Jl,Je,Jb,J2,Jc,Ja,Jp],[Jl,Je,Jb,Ji,Jc,Ja,Ju],[Jl,Je,Jb,Ji,Jg,Ja],[Jl,Je,Jb,Jc,QG,Ja],[Jl,Je,Jb,Jc,QG,Ja,Jp],[Jl,Je,Jb,Jc,Jd,Ka,Ja],[Jl,Je,Jb,Jc,Jd,Ja,KW],[Jl,Je,Jb,Jc,Jd,Ja,JL],[Jl,Je,Jb,Jc,Ks,Ja],[Jl,Je,Jb,Jc,KS,Ja],[Jl,Je,Jb,Jc,Jh,Ja,Jp],[Jl,Je,Jb,Jc,Ja,JQ],[Jl,Je,Jb,Jc,Ja,Jq],[Jl,Je,Jb,Jc,Ja,Jp,Vz],[Jl,Je,Jb,Jc,Ja,Jp,JL],[Jl,Je,Jb,J9,Jd,Ja],[Jl,Je,Jb,Kr,Jd,Ja],[Jl,Je,Jb,KG,Jd,Ja],[Jl,Je,Jb,J4,Jg,Ja],[Jl,Je,Jb,Jg,Jd,Jh,Ja],[Jl,Je,Jb,Jg,Jd,Ja],[Jl,Je,Jb,Jg,Jd,Ja,Jf],[Jl,Je,Jb,Jg,Jd,Ja,Jp],[Jl,Je,Jb,Jg,Ja,Jp],[Jl,Je,Jb,Jd,Jm,Ja,Ju],[Jl,Je,Jb,Jd,Jv,Ja],[Jl,Je,Jb,Jm,Ja,Jp],[Jl,Je,JA,Jc,Jd,Ja,Ju],[Jl,Je,JA,Jg,Jd,Ja],[Jl,Je,Jc,Jd,Jh,Ja,Ju],[Jl,Je,Jg,Jd,Jh,Ja],[Jl,Je,Jg,Jd,Ja,Ju],[Jl,QA,Jb,Jc,Jd,Ja],[Jl,QB,Jb,Jc,Jd,Ja],[Jl,JT,Jb,Jc,Jd,Ja,Ju],[Jl,JT,Jb,Jc,Ja,Jp],[Jl,JT,Jb,Jg,Jd,Ja],[Jl,Jb,JA,Jc,Jd,Ja,Jf],[Jl,Jb,Ji,Jc,Ja,Jf],[Jl,Jb,Jw,Jd,Ja,Jf],[Jl,Jb,Jc,JV,Jd,Ja],[Jl,Jb,Jc,Jd,Jh,Ja,Jf],[Jl,Jb,Jc,Jd,Ja,Qs],[Jl,Jb,Jc,Jd,Ja,KL],[Jl,Jb,Jg,Jd,Ja,Jf],[Jl,Jb,Jd,Jm,Ja,Jf],[Xb,Je,Jb,Jc,Jd,Ka,Ja],[Xb,Je,Jb,Jc,Jd,Ja],[Qj,Jb,Jc,Jd,Ja,Jf],[0x0f00afaa0f00afaa,Jb,Jc,Jd,Ja],[QP,Je,Jb,Jc,Jd,Ja],[XS,Je,Jb,Jc,Jd,Ja],[XS,Je,Jb,Jc,KS,Ja],[Xd,Je,Jb,Jc,Jd,Ja,Ju],[Xd,Je,Jb,Jg,Jd,Ja],[Jy,JJ,Je,Jb,Jd,Jh,Ja],[Jy,JJ,Je,Jb,Jd,Ja],[Jy,Kz,Je,Jb,Jc,Jd,Ja],[Jy,Q7,Jb,Jc,Jd,Jh,Ja],[Jy,Q7,Jb,Jc,Jd,Ja],[Jy,Je,JY,Jb,Jc,Jd,Ja],[Jy,Je,Jb,JA,Jc,Jd,Ja],[Jy,Je,Jb,Ji,Jc,Jh,Ja],[Jy,Je,Jb,Ji,Jc,Ja],[Jy,Je,Jb,Jc,Jd,Ks,Ja],[Jy,Je,Jb,Jc,Jd,Jh,Ja],[Jy,Je,Jb,Jc,Jd,Vp,Ja],[Jy,Je,Jb,Jc,Jd,Ja],[Jy,Je,Jb,Jc,Jd,Ja,Jf],[Jy,Je,Jb,Jc,Jd,Ja,Jp],[Jy,Je,Jb,Jc,Jd,Ja,JL],[Jy,Je,Jb,Jc,Ks,Jh,Ja],[Jy,Je,Jb,Jc,Ks,Ja],[Jy,Je,Jb,Jc,Jh,Ja,Jp],[Jy,Je,Jb,Jc,Ja,Jp],[Jy,Je,Jb,Jg,Jd,Jh,Ja],[Jy,Je,Jb,Jg,Jd,Ja],[Jy,Je,Jb,Jd,Jm,Ja],[Jy,Je,Jb,Jd,Jv,Ja],[Jy,Je,Jc,Jg,Jd,Jh,Ja],[Jy,Je,Jc,Jd,Jh,Ja,Ju],[Jy,Je,Jc,Jd,Ja,Ju],[Jy,Je,Jg,Jd,Jh,Ja],[Jy,JY,Jb,Jc,Jd,Jh,Ja],[Jy,JY,Jb,Jc,Jd,Ja],[Jy,Jb,Jc,Jd,Jh,Ja,Jf],[Jy,Jb,Jc,Jd,Ja,Jf],[XT,Je,Jb,Jc,Jd,Jh,Ja],[Xe,Je,Jb,Jc,Jd,Ja],[Xe,Je,Jb,Jc,Jd,Ja,Ki],[JE,JJ,Je,Jb,Jd,Ja],[JE,JJ,Jb,Jd,Ja,Jf],[JE,JF,Jb,Jc,Jd,Ja,Jf],[JE,Je,Jb,Ji,Jd,Ja],[JE,Je,Jb,Jc,Jd,Jh,Ja],[JE,Je,Jb,Jg,Jd,Ja],[JE,Jb,Ji,Jd,Ja,Jf],[JE,Jb,Jw,Jc,Jd,Ja],[JE,Jb,Jc,Jx,Jd,Ja],[JE,Jb,Jc,Jd,Jh,Ja,Jf],[JE,Jb,Jg,Jd,Ja,Jf],[JP,JJ,Je,Jb,Jd,Ja],[JP,JJ,Je,Jb,Jd,Ja,Jp],[JP,JF,Je,Jb,Jc,Ja,Jp],[JP,JI,Je,Jb,Jc,Jd,Ja],[JP,K4,Je,Jb,Jc,Jd,Ja],[JP,Xj,Jb,Jc,Jd,Ja],[JP,Xj,Jb,Jc,Jd,Ja,Jp],[JP,Je,KD,Jb,Jc,Jd,Ja],[JP,Je,Jb,QV,Jc,Jd,Ja],[JP,Je,Jb,J2,Jc,Jd,Ja],[JP,Je,Jb,Jc,Jd,Jh,Ja],[JP,Je,Jb,Jc,Jd,Ja,Vz],[JP,Je,Jb,Jc,Jd,Ja,JL],[JP,Je,Jb,Jc,Jh,Ja,Jp],[JP,Je,Jb,Jg,Jd,Ja],[JP,Je,Jb,Jg,Jd,Ja,Jp],[JP,Je,Jb,Jd,Jm,Ja],[JP,Je,Jb,Jd,Ja,Ko],[JP,Je,Jb,Jm,Ja,Jp],[JP,KD,Jb,Jc,Jd,Ja],[JP,KD,Jb,Jc,Jd,Ja,Jp],[VH,Je,Jb,Jc,Jd,Ja,Jp],[VH,Je,Jb,Jd,Ja,Jp],[Qk,Je,Jb,Jc,Jd,Jh,Ja],[Qk,Je,Jb,Jc,Jd,Ja],[Qk,Je,Jb,Jc,Jd,Ja,Jp],[Qk,Je,Jb,Jc,Jd,Ja,JL],[JN,Je,Jb,Ji,Jc,Jh,Ja],[JN,Je,Jb,Ji,Jc,Ja],[JN,Je,Jb,Jc,Jd,Jh,Ja],[JN,Je,Jb,Jc,Jd,Ja],[JN,Je,Jb,Jc,Jh,Ja],[Kf,Je,Jb,Ji,Ja],[Kf,Je,Jb,Jc,Ja],[Kf,Je,Jb,Jd,Ja],[Kf,Je,Jb,Jm,Ja],[KN,Je,Jb,Jc,Jd,Ja],[KN,Jb,Jc,Jd,Ja,Jf],[0x1111101011111010,JH,Je,Jb,Jc,Jd,Ja],[0x1111110011111100,JI,Je,Jb,Jc,Jd,Ja],[XV,Jb,Jc,Jd,Ja,Jf],[QQ,Jr,Je,Jb,Jc,Jd,Ja],[QQ,Jr,Jb,Jc,Jd,Ja,Jf],[QQ,Jb,Jc,Jd,Ja,Jf],[XW,JI,Je,Jb,Jc,Jd,Ja],[JJ,K3,Je,Jb,Jd,Ja,Jo],[JJ,Je,Jb,Ji,Jh,Ja],[JJ,Je,Jb,Jd,Ja,JR],[JJ,Je,Jb,Jd,Ja,Jq],[JJ,Je,Jb,Jd,Ja,Jo,Vx],[JJ,Je,Jb,Jd,Ja,Jo,Ko],[JJ,Je,Jg,Jd,Ja,Jo],[JJ,Jb,Ji,Jd,Ja,Jf],[JJ,Jb,Jw,Jd,Ja,Jf],[JJ,Jb,Jc,Jd,Kh,Jf],[JJ,Jc,Jg,Jd,Ja,Jf],[QR,Jr,Je,Jb,Jc,Jd,Ja],[QR,Jr,Jb,Jc,Jd,Ja,Jf],[QR,Jb,Jc,Jd,Ja,Jf],[XZ,JH,Je,Jb,Jc,Jd,Ja],[JF,K4,Je,Jb,Jc,Ja,Jp]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 1200) (nx := s8_x_5) (decHints s8_P 2397 [0x502df0602df525df,0xb3b013b53b801808,0x01ef1df702df9b05,0x4df3b1010103b501,0xdf82474df0108137,0x0105c14101012902,0x405b203b574df101,0x03b519b5289b289f,0x03b0c3df51651082,0x48b674df01488b51,0x89f82413161e02df,0x015c01201021c121,0xb12f02df06774df2,0x74df120820874df3,0x1898f1012df408b9,0xf902df03a74df084,0x61e4f2046b74df79,0xf02df0702df112df,0x1f044df320f902df,0xa02dfd0f312df3b4,0x2df5bf012df202df,0x13131d6fe02df0b0,0xdf774df0d1df0812,0xdf1102df112df474,0x74df10374df3bcf1,0x2df502df10874df5,0x12df5e4df5b40300,0x15101651df82d1f3,0x2165f8ce4dfde4df,0xf53b0205b0212df1,0x080101080512612d,0xfa1901712dfc74df,0x10390a1422dfaf2d,0x2c9a1090392c02c0,0xa4c1df902c5522df,0xb12dfa12df00c1df,0xf92102840df912df,0xdf1912dfc12df9c0,0x6b16bc0f10310751,0x9981df101c12df2c,0x22df01c1df26c1df,0x40dff12df722dfa2,0xa622df840dfac2f8,0xca4df9840dfe12df,0xdf0509230f07c1df,0xe1f740df022df122,0x40dfe12df0740df0,0xf822df921dc4df27,0xa8f1122dff12df80,0x070f1015019322df,0x22dfcb13cc4df131,0xb022dfad2f2c92c8,0xc22dfc0f5a81df16,0xdf12232dfb0f99f0,0xd22df0032df107f2,0x8be43df082080103,0x01b0f010501443df,0x151010106483df15,0x74dfb0f101632df0,0x0df5650131483dfd,0x2df41ac1df405bb3,0xdf10b0f05e6f1233,0xf2432df459f8be74,0x332df808248161e6,0x32df532df088b121,0x101021c1b81df284,0x8bf74dff22df2010,0x2df101532df0125f,0xf1050ecd74df10e2,0xd101099fd22df1b0,0xf51201505b0f015b,0x732df25b0f2091b0,0xdf05b832df2b30df,0xf6f12932df084ac1,0x5128b30df1089c15,0x059f8b084df2088b,0xdfd93dff6f2a32df,0x4030720205c241e3,0x4df9508f4df70707,0xf2540dfaab92078e,0x32df2ab6a40fc32d,0x12a40f375f142dfe,0xd32df25b40f240f0,0xb3f3cab23c62012a,0xf040f5b042df233f,0x753dfb53dfbb463d,0x272025242df2a9f3,0x5442df7a30df2024,0xb527a9f642df4030,0x2df992df02027a24,0x2184df023d1df405,0x0202022b025c02b0,0x0420f04124df0427,0xdf0404284df04704,0xb5b3b053b0404a24,0xfec0ec0ecc64df03,0x8d02c84df020a40d,0x0521152df4384df0,0x02b484df02b17032,0x652df02b02b5c02b,0xf04042b02b35f02b,0xf452df044b040420,0x408040420f040435,0xdf852df35f0352df,0xdf952df02b35f652,0x040404584df04752,0x52df40404652df04,0x9b584df04752df0a,0xf4047b4852df0404,0x84df0952df9aa52d,0x2f52df08462df026,0x2df08862df0c52df,0xdfd52dfb62df5cc5,0x2df162dfb52df562,0xf0305be52dff1f06,0x20805962df62262d,0x3b808362df080808,0x2df8083b820a62df,0xf9b058020762df66,0x20320a40df02c62d,0x0230f203fa4df020,0x82df882df4b0e2f2,0xdf24a2df031f2017,0xf2529a2df9520e62,0x30704001f209a72d,0xf028f2df9f2df070,0xdf2dfe63df07972d,0xf63df0f62df20265,0x2df20823df5ff2df,0x70bd62df02f4b0b7,0xb563df4208bf43df,0xbaca53df42953dfb,0x7dd73df06e73df54,0xfc73df07d973df02,0x3df4b0d72df2b73d,0x02070620202062f7,0x72df872dfa93df02,0xdf973df784df22f1,0xdf71d93df4b02f93,0x2b0e3df0e93dfa73,0x05c241e3dfd93df2,0x1cf93dfb73df0202,0x01c73df884df0240,0x4df1372df9b984df,0xbbb84df23d73dfa8,0xb0c84df4b2472df4,0x84df7097a14b5029,0xdf9cf2572df40bbd,0xdf012f20c72df0a3,0x3df0e72df201c1a3,0x2629cf672df402cb,0xb212272df7242323,0x24b20279b2e84df4,0x62179b20202027a3,0xc3df267020203030,0x72df4bb2072df4be,0xdf7024201472df75,0x1010b5c012b02672,0x3e73dff84df011c2,0xf02f73df4b20e3df,0x1046094df2021e3d,0x314df214df20f060,0xdf779f282dfd54df,0x62d81df472df0572,0x07472df212324232,0x620204b5070704b5,0x28d0a84df8df84df,0xb060884df2784df0,0xdf3202020e84df24,0x3f22b4df4b4df0b4,0xc9300b4df911df7c,0xf2032f202bb4df91,0xc40df1b4df09e72d,0xf2fc40df082df050,0x4df0c40df2d62df9,0x202bb4df05907d2b,0xfad4df6b4020985f,0xdfe81df2103f282d,0xf59af4df30f063b4,0xf0d72df2924b0230,0xf20230f9208d4b4d,0x05df242323202095,0x11f7282df0805df9,0x102301c0f72df212,0x82df9b194df0990f,0xf02127a2324b5213,0xf30f9f50df035b4d,0xff50df630df0682d,0x09f50df0582df977,0x2df27a714b50501b,0x0203205274d1df78,0x0a8d71097014b592,0x5b4b5b205b302023,0x0292df1992df0120,0x2654b702707192df,0x1df392df9b06b4b0,0x202020620502025d,0x94df02072294df4b,0x24202021592df713,0x04b494df2020205c,0x529b51992df406b1,0xbb3df52652070320,0x594df0147bb5204b,0xf06694dfa92df4bb,0x701794df4b21b92d,0x92df40bb894df212,0x62179b07427acf2c,0x24b992df02023202,0x1015c02101011c21,0x1df592df030994df,0x091df1046a94df6d,0x2dfd92df67123232,0x20f592dfb92df039,0x3ff92df4b9de54df,0x892df202df792df6,0x92df781dfc92df70,0x94df052df0191dfa,0x8d1dfd92df394df6,0xf20294df4b2c1df2,0x192df20794df494d,0xf7d4df6b4037d1df,0x32291df71a5ff92d,0x78d4df9d4df25202,0x106b02e92df12b5f,0x02705212a2df54b0,0x023a2dfb94df0702,0x20a03a3c03c0203a,0x92a03c51b2df3ca9,0xdfa092ea2df803df,0xf6a2df00c1df9d32,0x01940df5a2df7a2d,0xa2df8a2dfa40fa12,0x5b205b320391df25,0x203c8a2df025b40f,0x01c1df133fab51df,0xba2df3b2df9fa2df,0xdf940df987f940df,0x2a940dfaa2df92b2,0x4df2a20d3f202aab,0xf0a1ed0a5042df6b,0x1f640dfca2df0b2d,0x0df0640dfaa2df02,0x4b2dfa12ec4df164,0xdfca2df2ba2dfe3f,0xdf25b325da2df491,0xf3f3c4b2dfaabfc4,0xf40f0b2df5b07f29,0x0702038b2df0bb2d,0xb663df420503df21,0x231f020502b53dfb,0x25202026873df250,0x94df31f2021c2df0,0x0df5650232873dfc,0x2df42442df406ba3,0xdf2031f0519f21eb,0xf1fb2df4a9fbbd94,0x02642dfbbe94df19,0x020203232620c2df,0xc2df02bb217eb2df,0x1c2d51df17fb2df0,0x02ab2df101020101,0x28dc94df209b2df2,0xd1df8b2df231f205,0x50531f0254d20209,0x531f10a231f52102,0xc2df1a30df2c2df1,0xc2df074442df06b3,0xdf24279c2529f214,0x94df107bb5217a30,0x29f15c2df0a9fbbf,0xdf7fc2df0100a4df,0x5d2df09c2df10dc2,0xdf8d2df5c9c2df07,0x2df8c2df0d2dfac2,0xbbc2dfc5fcc2dfec,0x6d2df612d2df0306,0x073d2df070707105,0xb707107d2df4b707,0x10704d2df1d2df74,0xdfdd2df3a3df0710,0xd2df097f9d2dfe40,0xf004fad2dfe40dfe,0x4fbd2dfe40dffd2d,0x2df10e2df9d3df01,0x2df930170df0afcd,0x3de2dfee2df09084,0x2df0170df9a42dfa,0x4f170df9fe2dfa0f,0x5d53df8b5643df02,0x0949df4df407b0bb,0xb6613dfa13df5b3c,0xdff23df5b04f2dfa,0x7fab05f2df3c6023,0x6da4df505df0ab0a,0xf163df70ab0abaab,0x0405c1020f406f2d,0xfbf2df0702470403,0xcf2df48d3df040c9,0x30307732df03c040,0xdf404a6c4df04020,0xa5d4dfab0ab0acf2,0x3a30225df30a60ab,0x02030225df303a30,0xb6513dfb13df6b2c,0xdf033df6b0203dfc,0x4fcb0303df2c6e13,0x61a4dfa05df0cb03,0xf943df80cb0cb9cb,16445]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[JF,Je,Jb,Ji,Jg,Ja],[JF,Je,Jb,Jc,Ja,JQ],[JF,Je,Jb,Jc,Ja,Jq],[JF,Je,Jb,Jc,Ja,Jp,Vz],[JF,Je,Jb,Jc,Ja,Jp,Ko],[JF,Je,Jc,Jh,Ja,Jp],[JF,Jb,Ji,Jc,Ja,Jf],[JF,Jb,Jc,Jx,Ja,Jf],[JF,Jb,Jc,Jd,Ki,Jf],[JF,Jc,Jd,Jh,Ja,Jf],[KF,Je,Jb,Ji,Ja],[KF,Je,Jb,Jc,Ja,Jp],[KF,Je,Jb,Jd,Ja,Jo],[KF,Jb,Jc,Jd,Ja,Jf],[X0,Je,Jb,Jc,Jd,Ja],[X1,Je,Jb,Jc,Jd,Ja],[Jr,Je,K5,Jb,Jc,Jd,Ja],[Jr,Je,K7,Jb,Jc,Jd,Ja],[Jr,Je,Jb,Ji,Jc,Jd,Ja],[Jr,Je,Jb,Jc,J3,Jd,Ja],[Jr,Je,Jb,Jc,Jd,J5,Ja],[Jr,Je,Jb,Jc,Jd,Jm,Ja],[Jr,K5,Jb,Jc,Jd,Ja,Jf],[Jr,K7,Jb,Jc,Jd,Ja,Jf],[Jr,Jb,Ji,Jc,Jd,Ja,Jf],[Jr,Jb,Jw,Jc,Jd,Ja],[Jr,Jb,Jc,J3,Jd,Ja,Jf],[Jr,Jb,Jc,Jx,Jd,Ja],[Jr,Jb,Jc,Jd,J5,Ja,Jf],[Jr,Jb,Jc,Jd,Jm,Ja,Jf],[Jr,Jb,Jc,Jd,KU,Jf],[K2,Je,Jb,Ji,Jc,Jd,Ja],[K2,Je,Jb,Jc,Jd,Ja],[K2,Je,Jb,Jc,Jd,Ja,Jq],[JH,Kl,Je,Jb,Jc,Jd,Ja],[JH,J7,Je,Jb,Jc,Jd,Ja],[JH,K3,Je,Jb,Jc,Jd,Ja],[JH,Je,0xbbbbbababbbbbaba,Jb,Jc,Jd,Ja],[JH,Je,Yg,Jb,Jc,Jd,Ja],[JH,Je,Jb,Ji,Jc,Jd,Ja],[JH,Je,Jb,Jc,KE,Jd,Ja],[JH,Je,Jb,Jc,Ke,Jd,Ja],[JH,Je,Jb,Jc,Jd,Qb,Ja],[JH,Je,Jb,Jc,Jd,KI,Ja],[JH,Je,Jb,Jc,Jd,Jm,Ja],[JH,Je,Jb,Jc,Jd,Ja,Vx],[JH,Je,Jb,Jc,Jd,Ja,Ko],[JH,Je,Jb,Jd,Jm,Ja,Jo],[JH,Je,Jc,Jg,Jd,Ja],[JH,Je,Jc,Jd,Ja,JK],[JH,Je,Jg,Jd,Ja,Jo],[0x3333323233333232,Je,Jb,Jc,Jd,Ja,Jo],[JI,Kl,Je,Jb,Jc,Jd,Ja],[JI,J7,Je,Jb,Jc,Jd,Ja],[JI,K4,Je,Jb,Jc,Jd,Ja],[JI,Je,0xbbbbbbaabbbbbbaa,Jb,Jc,Jd,Ja],[JI,Je,Ye,Jb,Jc,Jd,Ja],[JI,Je,Jb,Ji,Jc,Jd,Ja],[JI,Je,Jb,Kd,Jc,Jd,Ja],[JI,Je,Jb,Jc,K9,Jd,Ja],[JI,Je,Jb,Jc,KE,Jd,Ja],[JI,Je,Jb,Jc,Jd,KI,Ja],[JI,Je,Jb,Jc,Jd,Jm,Ja],[JI,Je,Jb,Jc,Jd,Ja,Vz],[JI,Je,Jb,Jc,Jd,Ja,Ko],[JI,Je,Jb,Jc,Jm,Ja,Jp],[JI,Je,Jc,Jd,Jh,Ja],[JI,Je,Jc,Jd,Ja,JL],[JI,Je,Jc,Jh,Ja,Jp],[0x3333332233333322,Je,Jb,Jc,Jd,Ja,Jp],[KO,Je,Jb,Jc,Jd,Jm,Ja],[KO,Je,Jb,Jc,Jd,Ja],[KO,Je,Jb,Jc,Jd,Ja,Jo],[KO,Je,Jb,Jc,Jd,Ja,Jp],[KO,Je,Jb,Jc,Jd,Ja,Ko],[X2,Je,Jc,Jd,Jh,Ja],[X2,Je,Jc,Jd,Ja],[Xh,Je,Jc,Jg,Jd,Ja],[Xh,Je,Jc,Jd,Ja],[Ql,Je,Jb,Ji,Jm,Ja],[Ql,Je,Jc,Jk,Jd,Ja],[0x4444545444445454,Je,Jb,QC,Jc,Jd,Ja],[0x4444554444445544,Je,Jb,QD,Jc,Jd,Ja],[0x4454445444544454,Je,Jb,JB,Jc,Jd,Ja],[0x44f444f444f444f4,Je,Jb,Jc,Jd,Ja],[0x4544454445444544,Je,Jb,JA,Jc,Jd,Ja],[0x4f444f444f444f44,Je,Jb,Jc,Jd,Ja],[Kl,Je,Jb,Jc,Jd,Ja,JK],[Kl,Je,Jb,Jc,Jd,Ja,JL],[Kl,Je,Jb,Jc,Jh,Ja,Jp],[Kl,Je,Jb,Jg,Jd,Ja,Jo],[Kl,Je,Jc,Jg,Jd,Ja,Ju],[Kl,Je,Jc,Jd,Jh,Ja,Ju],[X6,Je,Jb,Jc,Jk,Jd,Ja],[X6,Je,Jc,Jk,Jd,Ja],[Ky,Je,Jb,Ji,Jg,Jd,Ja],[Ky,Je,Jb,Jc,Jd,Jv,Ja],[Ky,Je,Jb,Jc,Jd,Ja,JK],[Ky,Je,Jb,Jg,Jd,Ja,Jo],[Ky,Je,Jc,Jg,Jd,Jh,Ja],[Ky,Je,Jc,Jg,Jd,Ja,Ju],[J7,Je,Jb,Jc,Jd,Ja,JK],[J7,Je,Jb,Jc,Jd,Ja,JL],[J7,Je,Jb,Jc,Jh,Ja,Jp],[J7,Je,Jb,Jg,Jd,Ja,Jo],[J7,Je,Jc,Jg,Jd,Ja,Ju],[J7,Je,Jc,Jd,Jh,Ja,Ju],[Kz,Je,Jb,Ji,Jc,Jh,Ja],[Kz,Je,Jb,Jc,Jd,Jv,Ja],[Kz,Je,Jb,Jc,Jd,Ja,JL],[Kz,Je,Jb,Jc,Jh,Ja,Jp],[Kz,Je,Jc,Jg,Jd,Jh,Ja],[Kz,Je,Jc,Jd,Jh,Ja,Ju],[X7,Je,Jb,Jc,Jd,Jv,Ja],[0x5555101055551010,Je,Jb,Jc,Jd,Ja,Kh],[0x5555110055551100,Je,Jb,Jc,Jd,Ja,Ki],[X8,Je,Jb,Jc,Jd,Ja,Jq],[K3,Je,Jb,Jc,Jd,Ja,JK],[K3,Je,Jb,Jc,Jd,Ja,Ko],[K3,Je,Jb,Jg,Jd,Ja,Jo],[K3,Je,Jb,Jd,Jm,Ja,Jo],[0x5555545455555454,Je,Jb,Jc,Jd,Ja,JK],[K4,Je,Jb,Jc,Jd,Ja,JL],[K4,Je,Jb,Jc,Jd,Ja,Ko],[K4,Je,Jb,Jc,Jh,Ja,Jp],[K4,Je,Jb,Jc,Jm,Ja,Jp],[0x5555554455555544,Je,Jb,Jc,Jd,Ja,JL],[0x5555555055555550,Je,Jb,Jc,Jd,Ja,Ko],[KA,Jb,JA,Jc,Jd,Ja],[KA,Jb,Jc,Jd,Ja,JR],[Qm,Je,Jb,Jc,Jd,Ja,Ju],[Qm,Je,Jb,Jg,Jd,Ja],[Qm,Je,Jb,Jd,Ja,Jo],[VL,Je,Jb,Jc,Jg,Jd,Ja],[VL,Je,Jb,Jc,Jd,Ja],[KB,Jb,JB,Jc,Jd,Ja],[KB,Jb,Jc,Jd,Ja,JQ],[Je,Xl,Jb,Jc,Jd,Ja],[Je,Xl,Jb,Jc,Jd,Ja,Jo],[Je,Qn,Jb,Jc,Jd,Ja,Ju],[Je,Qn,Jb,Jc,Jh,Ja],[Je,Qn,Jb,Jc,Ja,Jp],[Je,VM,Jb,Jc,Jd,Jh,Ja],[Je,VM,Jb,Jc,Jd,Ja],[Je,Xm,Jb,Jc,Jd,Ja],[Je,Xm,Jb,Jc,Jd,Ja,Jp],[Je,Va,Jb,Jg,Jd,Ja],[Je,Va,Jb,Jd,Ja,Jo],[Je,Jb,Xp,Jc,Jd,Ja],[Je,Jb,Xp,Jc,Jd,Ja,Jp],[Je,Jb,Xq,Jc,Jd,Ja],[Je,Jb,Xq,Jc,Jd,Ja,Jo],[Je,Jb,QS,Jc,Jd,Ja],[Je,Jb,0xccccfffcccccfffc,Jc,Jd,Ja],[Je,Jb,JB,0xeefeeefeeefeeefe,Jc,Jd,Ja],[Je,Jb,JB,Ji,Jd,Ja],[Je,Jb,JB,Jc,Jg,Jd,Ja],[Je,Jb,JB,Jc,Jd,Jh,Ja],[Je,Jb,JB,Jc,Jd,Jv,Ja],[Je,Jb,JB,Jc,Jd,Ja],[Je,Jb,JB,Jc,Jd,Ja,JQ],[Je,Jb,JB,Jc,Jd,Ja,Jf],[Je,Jb,JB,Jc,Jd,Ja,KV],[Je,Jb,JB,Jc,Jd,Ja,Jo],[Je,Jb,JB,Jc,Jd,Ja,Jp],[Je,Jb,JB,Jd,Ja,Jo],[Je,Jb,0xccfeccfeccfeccfe,Jc,Jd,Ja],[Je,Jb,Xt,Jc,Jd,Ja],[Je,Jb,Yl,Jc,Jd,Ja],[Je,Jb,Yl,Jc,Jd,Ja,Jo],[Je,Jb,Vc,Jc,Jd,Ja],[Je,Jb,QT,Jc,Jd,Ja],[Je,Jb,QT,Jc,Jd,Ja,Jo],[Je,Jb,QU,Jc,Jh,Ja],[Je,Jb,QU,Jc,Ja,Jp],[Je,Jb,JA,0xefeeefeeefeeefee,Jc,Jd,Ja],[Je,Jb,JA,Ji,Jc,Ja],[Je,Jb,JA,Jc,Jg,Jd,Ja],[Je,Jb,JA,Jc,Jd,Jh,Ja],[Je,Jb,JA,Jc,Jd,Jv,Ja],[Je,Jb,JA,Jc,Jd,Ja],[Je,Jb,JA,Jc,Jd,Ja,JR],[Je,Jb,JA,Jc,Jd,Ja,Jf],[Je,Jb,JA,Jc,Jd,Ja,KW],[Je,Jb,JA,Jc,Jd,Ja,Jo],[Je,Jb,JA,Jc,Jd,Ja,Jp],[Je,Jb,JA,Jc,Ja,Jp],[Je,Jb,0xcfcecfcecfcecfce,Jc,Jd,Ja],[Je,Jb,Xv,Jc,Jd,Ja],[Je,Jb,Vd,Jc,Jd,Ja],[Je,Jb,Yo,Jc,Jd,Ja],[Je,Jb,Yo,Jc,Jd,Ja,Jp],[Je,Jb,QV,Jc,Jd,Ja],[Je,Jb,QV,Jc,Jd,Ja,Jp],[Je,Jb,Kw,Jc,Jd,YK,Ja],[Je,Jb,Kw,Jc,Jd,Ja,V0],[Je,Jb,Kw,Jc,Jd,Ja,Jo],[Je,Jb,Kw,Jc,Jd,Ja,Jp],[Je,Jb,Kx,Jc,YE,Jd,Ja],[Je,Jb,Kx,Jc,Jd,Ja,V1],[Je,Jb,Kx,Jc,Jd,Ja,Jo],[Je,Jb,Kx,Jc,Jd,Ja,Jp],[Je,Jb,Yp,Jc,Jd,Ja,Jo],[Je,Jb,Yq,Jc,Jd,Ja,Jp],[Je,Jb,Xw,Jc,Jd,Ja],[Je,Jb,J2,Ji,Jm,Ja],[Je,Jb,J2,Jc,Jd,Ja,JQ],[Je,Jb,J2,Jc,Jd,Ja,JR],[Je,Jb,J2,Jc,Jd,Ja,Jq],[Je,Jb,J2,Jc,Jd,Ja,Ko],[Je,Jb,J2,Jc,Jm,Ja,Jp],[Je,Jb,J2,Jd,Jm,Ja,Jo],[Je,Jb,Xx,Jc,Jd,Ja],[Je,Jb,Ji,JU,Jc,Jd,Ja],[Je,Jb,Ji,Jc,J9,Jd,Ja],[Je,Jb,Ji,Jc,Jk,Jh,Ja],[Je,Jb,Ji,Jc,Jg,Jh,Ja],[Je,Jb,Ji,Jc,Jd,Ka,Ja],[Je,Jb,Ji,Jc,Jd,Ja,J0],[Je,Jb,Ji,Jc,Jd,Ja,JK],[Je,Jb,Ji,Jc,Jd,Ja,JL],[Je,Jb,Ji,Jc,Ka,Ja],[Je,Jb,Ji,Jc,Ks,Ja],[Je,Jb,Ji,Jc,KS,Ja],[Je,Jb,Ji,Jc,Jh,Vp,Ja],[Je,Jb,Ji,Jc,Jh,Jv,Ja],[Je,Jb,Ji,Jc,Jh,Ja],[Je,Jb,Ji,Jc,Jh,Ja,Jf],[Je,Jb,Ji,Jc,Jh,Ja,Jq],[Je,Jb,Ji,Jc,Jh,Ja,Jo],[Je,Jb,Ji,Jc,Jh,Ja,Jp],[Je,Jb,Ji,Jc,Jh,Ja,JL],[Je,Jb,Ji,Jc,Jm,Ja,Ju],[Je,Jb,Ji,Jc,Jv,Ja],[Je,Jb,Ji,J9,Jd,Ja],[Je,Jb,Ji,Kr,Jd,Ja],[Je,Jb,Ji,KR,Ja],[Je,Jb,Ji,KG,Jd,Ja],[Je,Jb,Ji,Jk,Jg,Jd,Ja],[Je,Jb,Ji,Jk,Jm,Ja],[Je,Jb,Ji,Jg,Vm,Jd,Ja],[Je,Jb,Ji,Jg,Jd,Jh,Ja],[Je,Jb,Ji,Jg,Jd,Jv,Ja],[Je,Jb,Ji,Jg,Jd,Ja],[Je,Jb,Ji,Jg,Jd,Ja,Jf],[Je,Jb,Ji,Jg,Jd,Ja,Jq],[Je,Jb,Ji,Jg,Jd,Ja,Jo],[Je,Jb,Ji,Jg,Jd,Ja,JK],[Je,Jb,Ji,Jg,Jd,Ja,Jp],[Je,Jb,Ji,Jg,Jh,Ja],[Je,Jb,Ji,Jg,Jm,Ja],[Je,Jb,Ji,Jg,Jv,Ja],[Je,Jb,Ji,Jd,Jm,Ja,Ju],[Je,Jb,Ji,Jd,Jv,Ja],[Je,Jb,Ji,Qa,Ja],[Je,Jb,Ji,Jh,Jm,Ja],[Je,Jb,Ji,Jh,Jv,Ja],[Je,Jb,Ji,Jm,Jv,Ja],[Je,Jb,Ji,Jm,Ja],[Je,Jb,Ji,Jm,Ja,Jf],[Je,Jb,Ji,Jm,Ja,Ju],[Je,Jb,Ji,Jm,Ja,Jq],[Je,Jb,Ji,Jm,Ja,Jo],[Je,Jb,Ji,Jm,Ja,Jp],[Je,Jb,Ji,Jm,Ja,Ko],[Je,Jb,Ji,Jv,Ja],[Je,Jb,Yr,Jc,Jd,Ka,Ja],[Je,Jb,Ys,Jc,J9,Jd,Ja],[Je,Jb,JU,Jc,Jd,Ja],[Je,Jb,Yu,Jc,KS,Ja],[Je,Jb,VR,Jc,Jd,Ja,Ju],[Je,Jb,VR,Jg,Jd,Ja],[Je,Jb,J8,Jc,Jd,Ja,JL],[Je,Jb,J8,Jc,Jh,Ja,Jp],[Je,Jb,J8,Jg,Jd,Jh,Ja],[Je,Jb,J8,Jg,Jd,Ja],[Je,Jb,J8,Jd,Jv,Ja],[Je,Jb,VS,Jc,Jd,Jh,Ja],[Je,Jb,VS,Jc,Jd,Ja],[Je,Jb,Yv,Jc,Jh,Ja],[Je,Jb,Jw,Jg,Jd,Ja],[Je,Jb,Kd,Jc,Jd,Ja,JL],[Je,Jb,Kd,Jc,Jh,Ja],[Je,Jb,Kd,Jc,Jh,Ja,Jp],[Je,Jb,Kd,Jg,Jd,Ja],[Je,Jb,Kd,Jg,Jd,Ja,Jp],[Je,Jb,Kd,Jd,Ja,Ko],[Je,Jb,Kd,Jm,Ja],[Je,Jb,Kd,Jm,Ja,Jp],[Je,Jb,Yw,Jd,Ja,Jp],[Je,Jb,Yx,Jc,Jd,Ja,JL],[Je,Jb,Jc,0xf0f0fffcf0f0fffc,Jd,Ja],[Je,Jb,Jc,JV,Jd,Ja],[Je,Jb,Jc,VT,Jd,Ja],[Je,Jb,Jc,KR,Ja,Jp],[Je,Jb,Jc,J3,Jd,Ja],[Je,Jb,Jc,K9,Jd,Ja],[Je,Jb,Jc,K9,Jd,Ja,Jp],[Je,Jb,Jc,Yz,Jd,Ja],[Je,Jb,Jc,Vk,Jd,Ja,Ju],[Je,Jb,Jc,VU,Jd,Jh,Ja],[Je,Jb,Jc,0xf5f5f5f0f5f5f5f0,Jd,Ja,Jp],[Je,Jb,Jc,VV,Jd,Ja,Ju],[Je,Jb,Jc,VV,Jh,Ja],[Je,Jb,Jc,KE,Jd,Ja,JL],[Je,Jb,Jc,KE,Jh,Ja,Jp],[Je,Jb,Jc,J4,Jg,Jh,Ja],[Je,Jb,Jc,J4,Jd,Ja,JK],[Je,Jb,Jc,J4,Jh,Ja],[Je,Jb,Jc,J4,Jv,Ja],[Je,Jb,Jc,VW,Jg,Jd,Ja],[Je,Jb,Jc,VW,Jd,Ja],[Je,Jb,Jc,Jk,Jg,Jd,Ja],[Je,Jb,Jc,Jk,YG,Jd,Ja],[Je,Jb,Jc,Jk,Jd,Jh,Ja],[Je,Jb,Jc,Jk,Jd,Ja],[Je,Jb,Jc,Jk,Jd,Ja,Jf],[Je,Jb,Jc,Jk,Jd,Ja,Jq],[Je,Jb,Jc,Jk,Jd,Ja,Jo],[Je,Jb,Jc,Jk,Jd,Ja,J0],[Je,Jb,Jc,Jk,Jd,Ja,Jp],[Je,Jb,Jc,YD,Jd,Ja],[Je,Jb,Jc,XA,Jg,Jd,Ja],[Je,Jb,Jc,XA,Jd,Ja],[Je,Jb,Jc,Km,Jg,Jd,Ja],[Je,Jb,Jc,Km,Jd,Ja],[Je,Jb,Jc,0xfcfcccfcfcfcccfc,Jd,Ja],[Je,Jb,Jc,Ku,Jd,Ja],[Je,Jb,Jc,Qp,Jg,Jd,Ja],[Je,Jb,Jc,Qp,Jd,Ja],[Je,Jb,Jc,Qp,Jd,Ja,Jp],[Je,Jb,Jc,KH,Jd,Ja],[Je,Jb,Jc,KH,Jd,Ja,Jp],[Je,Jb,Jc,Jg,Jd,VZ,Ja],[Je,Jb,Jc,Jg,Jd,Ja,JQ],[Je,Jb,Jc,Jg,Jd,Ja,Q1],[Je,Jb,Jc,Jg,Jd,Ja,Vt],[Je,Jb,Jc,Jg,Jd,Ja,YP],[Je,Jb,Jc,Jg,Jd,Ja,Vu],[Je,Jb,Jc,Jg,Jd,Ja,Jq],[Je,Jb,Jc,Jg,Jd,Ja,Vy],[Je,Jb,Jc,Jg,Jd,QJ],[Je,Jb,Jc,0xfcfcfffcfcfcfffc,Jd,Ja],[Je,Jb,Jc,YE,Jd,Ja],[Je,Jb,Jc,YF,Jd,Ja],[Je,Jb,Jc,Jx,Jh,Ja],[Je,Jb,Jc,Ke,Jd,Ja,JK],[Je,Jb,Jc,Ke,Jh,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 1200) (nx := s8_x_5) (decHints s8_P 2355 [0x405c2020f40525df,0x903df08014804030,0x03df4fc3df04037f,0x03082c2df02c040a,0x3df4049fb4df0401,0xae4dfcb030cb09a0,0x930425df30960cb9,0x030425df30309303,0x13df02b113df5c01,0x0b19b2df00b00b20,0x5df0b01e22df00b0,0x3df00b02a4df5000,0xf801a81015100b11,0xf70242720252213d,0x191dc32df02a313d,0xfdb3df04fc3c1df0,0x564c1dfd32df842d,0xf2df2713df3c13df,0x17f1df913df58b04,0xdf813df5bb0203df,0xfa40df6010102982,0xf1af1de32df0713d,0x2affc5c1df01d13d,0xa42dfcd4df0f13df,0x5f233df46c1df33f,0x23df5123dfe23dfd,0xf32ab323df223df4,0xf2d4dfd13df2723d,0x33dfab0623df7c1d,0xb582df123df5b7f1,0x5f2dfd62df223dfa,0xf3af850dfed4df02,0xf58f1df923df723d,0x3df31cb042dfdd4d,0xcb0a23dff13df1b2,0x1df123dfe5f333df,0xfcb5ad1df323df2f,0x5fe9fee4df01303d,0xb23dfa82df523dff,0x3df8c0df10101025,0xdfed4df05d23df42,0x3538c1dfee4df142,0x3df4a23df623dfbc,0x4833df050533df73,0x3df833df933df470,0xdf5543df8b5ab063,0xf043df8b2f2df773,0xf3c5643df8b5b33d,0x9c1df01ec1dfc33d,0x33df743df843df48,0xfa43df0fb3df802d,0xf644df143df3943d,0x33df00b01071403d,0xdf7832dfe33df3cd,0x8bac1df934df3143,0x2459f644df743df2,0x43df28b325f854df,0x2df673df5258b3ca,0x5cb253df853df03f,0x5d53dfbb5c53dfbb,0xdf02f42df353df2c,0xfe53df063df47242,0x163df9b3df02453d,0xa14df553dff53df3,0xf00b01020826f2df,0x3c2df653df2c453d,0x442df914df553df8,0x9fa14dfe53df1bb3,0xbb3642dfb14df14a,0xf10b15bb2c1f53df,0xdf0b170b1050863d,0xa63df23070b12b63,0xdf963df1308f22df,0x0f22dfab2df13ab2,0x0303020303030303,0x91d3df053f030303,0x2b02b0902b3b3df0,0x04b24df04054df09,0x5893df03b1cb2ab4,0x2a3df4b8082a3ba0,0xf2ab707071909050,0x3df10e83df132e3d,0x093df13e3dfbb539,0xff83df1040f293df,0x0404063c44df193d,0x4df0a054df090509,0xdf6090a4724df9b2,0x073df173df3b00b3,0x0340f2ab073df202,0xf1d60173df6e34df,0x83df20083df24e3d,0x235e3dfc0f5c0f5d,0x83df26c83df283df,0x06063c34df383df1,0xdf373df4b0da3df6,0x0f1cb273df101273,0x060373df60154dfc,0x3df09090a473df05,0x167c208b507c2657,0x4df0508c10bb508c,0xbe73dff73df04b3b,0x1dfd73df20a73df4,0x20af4df2973df0a1,0xec02d73dfc9f0205,0xdf05304c3df6e3df,0xd3df9b03083df183,0xb183df05b05b3b03,0x56a3dff4f083df03,0x05bb33df083df050,0x2c3df305b05b3b9b,0x0383df3b5b05b51f,0x3df13b9a4df283df,0x1583df0a83df3bb8,0x683df0011df783df,0xf37f0105107f4df1,0xa3df35050501783d,0xb0f5c83df02f2df8,0xf35c3df07e3df4b5,0x06b06b0e83dff83d,0x3df0bc3df9b0306b,0x505bcfe83df04bf8,0x53dfe83df59a3df0,0xb04b6b306b4b6b02,0x193df61f3c3df306,0xdf350505093df04b,0x05293df03f2dfaa3,0x8401808080840803,0xcb2df080b1808080,0xb132df070b270707,0xdf050120b0407b07,0xed3dffd3df62f6a4,0x4b93df5c793df16f,0x93df01492df62f08,0x4df8080808492df7,0x080111df844f10aa,0x593df211df53b505,0x8154f812df0b03df,0x80b104243df801bf,0x82343df818db2df0,0x2c02c811df930904,0x012c9c0f080802c0,0x0502cbd1df9c0f92,0x43df820818b30df5,0x0402707074070704,0xe3dfd93df0b4df05,0x5ce93df4af0e3df1,0x02dfd93df071a3df,0x7802dfe93df01038,0x0df204b4df707070,0x4b505070b11df7fc,0xf0df2dfc93df2bf5,0x70b242f725af4a2d,0x2704953df7232df0,0xbfa30a0471a53df7,0x3ca40fa3c03c03c3,0x0703ce62dfa6010a,0x0b27a30df5050307,0x0c4f5010b53df797,0xf40f421df543df1d,0x21df1012e3df3e3d,0xf50203f2df4a3df5,0x20264e3df5e3dfd4,0x02f2df5a3df921df,0xdf1dcb38fc53dffc,0xfd53dfbb421df643,0xdf303b6e3df05b38,0xf96a3df0d21df4c3,0xf0153f91053f0953,0x0965c9f56537f545,0xb63df65045f56565,0xf304b7e3df06b9a1,0x4df9a3df04bf5c3d,0x8e3df9e3df047b9b,0xf8814dfba3df0404,0x2df403f3df42ae3d,0x24df2804ea3df0ac,0xcf3df47b1bf3df76,0xf824df1b3dfee3df,0x1df3df7924df28b9,0xf3dfce3dfbe3df46,0x2b3df1247482df1e,0x1044b04a24df0402,0x044b04b24df0405c,0x14b0ff3df63b3df9,0x4025e2df0004df0b,0xb05c10470420f040,0xe2df0dc3df204df9,0xca3df5a2df5b3dfd,0x4c24dfeb4df4c1df,0xbc2df1ee3df304df,0x1b9f404df46b3df0,0x53df604df7d24df2,0x1e53df704df77b1e,0x2020202020ad2df2,0xdf0f3df466e2df20,0x4281f1df2f3df1f3,0xf44df04022b3df12,0xb5cfb4df5c024014,0xa4054df04fc3df02,0xf3df043b3df0244b,0xfea3df040d52df33,0xa3df652df02b0c4d,0x6f3df330df8f3dfe,0xea3df2d3df02b26f,0x3df067bf1b3df15c,0x004df0b170423baf,0x0f040404017e2df0,0x04df9b5c02408042,0xb3dfee2df05d3df2,0x912dfd32dffa3df5,0x304df4354df4c4df,0xb3df02e52dfcf3df,0x43df404df8454df6,0x2743df504df87b27,0x49b12df3df604df4,0x2df8b52df403f3df,0x202020205c12478c,0x4f3df073df205c20,0xe2dfc52df20352df,0x1010bd2df18e2df1,0xdf09e2df10101010,0x1018d3df02b5c6c4,0xf273df105c101010,0x9c2df10452df5f3d,0x101010ae2df2e2df,0x02b5c01c0be2df10,0xf5b3df0102b0901c,0xcd3df1c0713df953,0xdf2b092b00c1df90,0x9d2df2b804df16f3,0xb012b01b3dfcd2df,0xf2d3df0ac4df1c02,0xb3df752df02b554d,0x010533df1b3df2b6,0x0120d33df22b0202,0x1010453df12b0101,0xf1010863df12b010,0xdf473df1053f1f2d,0xdf2be0f0bc4df5b3,0xdf2b035f8f3dfea3,0x4e2df3e2df64f804,0x0dd3df6b3dfce2df,0x2904df4624df152f,0x9b21a04df4814df1,0x4dfb04df40d4df7b,0x04b24df04044b0c0,0x6e24df8b3df9044b,0x550df6c3df0d04df,0x03b09bd04df09b5b,0x04df7924df14d3df,0x12410014dfd24dff,0x1010104080403040,0x4214df07c2df15c0,0x0404314df0404010,0xb05b2ab108080316,0x34dfab0604c0ab0a,0x4df0404017414df6,0xf40ab3df10470451,0x17f53df614df734d,0x804514df04040404,0xf614df4ab3df0240,0xf1010f51df12414d,0xf01c06c2df10963d,0xf12b0101c02bab3d,0x550df0101010553d,0xdf7634df10653df1,0x09090170b5101714,0xf930ec3df30f930f,0x29030f0c50dfdf2d,0x020b0259003df230,0xba40df8b28b20302,0x29f1df120dd1df28,0x0b1202914df0b520,0x29b3dfa14dfb14df,0x4041d3df04049b08,0x0da3df154df30202,0x14df6344df0203b2,0x306b750df7c3df0c,0xcc3df4b09bc14df0,0x4df0129b02105020,0x70403040e14df882,0x2df2025c0202b204,0xf0404028024df0e4,0x040503040404124d,0x5050409407b07b03,0xf56a2df0c13df99b,0x2df0842dfeb3df48,0x24df354df2e4dfa1,0x2d3df0733df47b4c,0x4df40454df58f404,0x3df168f40843df82,0x4df40d24dfa6f473,0x05b28bf40063df92,0xdf6c3df309be24df,0x01024034df05bf41,0xb2ab5ab208108051,0xdfab0ab540df5b2a,0x080ab010072dffa3,0xab0ab0ab05b82808,0x5b50df212234df40,0x0334df40134df450,0x2074cc534df04242,0x734df407b07b07b0,0xbf40163df634df40,0x104b0b3dfe34df28,0x13df74ff34df65b0,0xdf05b4061df12402,0x202213df4d0df044,0x05f1dab05b2017f8,0x05bbabb8f5ab5b26,0x461df502c34df35b,0xf144df07e4df51f2,0xdf8c8f7b2023d34d,0x61df4202d34df244,0x20b0202020702016,0x4df06b20202ac5b1,0x81df7c3dfcb09b34,0xfcbfc0cb0306b105,0xf040282444dfa44d,0x706d3df10404654d,4]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_3 : List (List Nat) := [[Je,Jb,Jc,Ke,Jh,Ja,Jo],[Je,Jb,Jc,Ke,Ja,Ko],[Je,Jb,Jc,YI,Ja,Jo],[Je,Jb,Jc,YJ,Jd,Ja,JK],[Je,Jb,Jc,Jd,0xff00fffcff00fffc,Ja],[Je,Jb,Jc,Jd,JW,Ja],[Je,Jb,Jc,Jd,VY,Ja],[Je,Jb,Jc,Jd,J5,Ja],[Je,Jb,Jc,Jd,Qb,Ja],[Je,Jb,Jc,Jd,Qb,Ja,Jo],[Je,Jb,Jc,Jd,Vn,Ja,Ju],[Je,Jb,Jc,Jd,0xff55ff50ff55ff50,Ja,Jo],[Je,Jb,Jc,Jd,KI,Ja,JK],[Je,Jb,Jc,Jd,XC,Jh,Ja],[Je,Jb,Jc,Jd,XC,Ja],[Je,Jb,Jc,Jd,Kn,Jh,Ja],[Je,Jb,Jc,Jd,Kn,Ja],[Je,Jb,Jc,Jd,0xffcccfccffcccfcc,Ja],[Je,Jb,Jc,Jd,Kv,Ja],[Je,Jb,Jc,Jd,Qq,Jh,Ja],[Je,Jb,Jc,Jd,Qq,Ja],[Je,Jb,Jc,Jd,Qq,Ja,Jo],[Je,Jb,Jc,Jd,KJ,Ja],[Je,Jb,Jc,Jd,KJ,Ja,Jo],[Je,Jb,Jc,Jd,Jh,Ja,JR],[Je,Jb,Jc,Jd,Jh,Ja,Q2],[Je,Jb,Jc,Jd,Jh,Ja,Vt],[Je,Jb,Jc,Jd,Jh,Ja,Vu],[Je,Jb,Jc,Jd,Jh,Ja,YQ],[Je,Jb,Jc,Jd,Jh,Ja,Jq],[Je,Jb,Jc,Jd,Jh,Ja,Vw],[Je,Jb,Jc,Jd,Jh,QI],[Je,Jb,Jc,Jd,0xffccfffcffccfffc,Ja],[Je,Jb,Jc,Jd,YK,Ja],[Je,Jb,Jc,Jd,XD,Ja],[Je,Jb,Jc,Jd,Q0,Ja],[Je,Jb,Jc,Jd,Jv,Ja],[Je,Jb,Jc,Jd,Jv,Ja,Jf],[Je,Jb,Jc,Jd,Ja,QI],[Je,Jb,Jc,Jd,Ja,JQ,KK],[Je,Jb,Jc,Jd,Ja,JQ,KV],[Je,Jb,Jc,Jd,Ja,0xffff00faffff00fa],[Je,Jb,Jc,Jd,Ja,Q1],[Je,Jb,Jc,Jd,Ja,QJ],[Je,Jb,Jc,Jd,Ja,JR,KL],[Je,Jb,Jc,Jd,Ja,JR,KW],[Je,Jb,Jc,Jd,Ja,0xffff0f0affff0f0a],[Je,Jb,Jc,Jd,Ja,Q2],[Je,Jb,Jc,Jd,Ja,YN],[Je,Jb,Jc,Jd,Ja,Kh,0xffffbabaffffbaba],[Je,Jb,Jc,Jd,Ja,Kh,XH],[Je,Jb,Jc,Jd,Ja,0xffff3232ffff3232],[Je,Jb,Jc,Jd,Ja,Ki,0xffffbbaaffffbbaa],[Je,Jb,Jc,Jd,Ja,Ki,XG],[Je,Jb,Jc,Jd,Ja,0xffff3322ffff3322],[Je,Jb,Jc,Jd,Ja,YO],[Je,Jb,Jc,Jd,Ja,YR],[Je,Jb,Jc,Jd,Ja,YS],[Je,Jb,Jc,Jd,Ja,0xffffc0f0ffffc0f0],[Je,Jb,Jc,Jd,Ja,KV],[Je,Jb,Jc,Jd,Ja,0xffffcf00ffffcf00],[Je,Jb,Jc,Jd,Ja,KW],[Je,Jb,Jc,Jd,Ja,V0],[Je,Jb,Jc,Jd,Ja,V1],[Je,Jb,Jc,Jd,Ja,Jq,YV],[Je,Jb,Jc,Jd,Ja,Jq,J0],[Je,Jb,Jc,Jd,Ja,YT],[Je,Jb,Jc,Jd,Ja,Vw],[Je,Jb,Jc,Jd,Ja,XG],[Je,Jb,Jc,Jd,Ja,0xfffff5f0fffff5f0],[Je,Jb,Jc,Jd,Ja,YU],[Je,Jb,Jc,Jd,Ja,Vy],[Je,Jb,Jc,Jd,Ja,J0],[Je,Jb,Jc,Jd,Ja,XH],[Je,Jb,Jc,Jd,Ja,0xffffff50ffffff50],[Je,Jb,Jc,Jd,Ja,0xfffffffcfffffffc],[Je,Jb,Jc,Jd,QI],[Je,Jb,Jc,Jd,JQ,Jp],[Je,Jb,Jc,Jd,QJ],[Je,Jb,Jc,Jd,JR,Jo],[Je,Jb,Jc,Jd,Kh,Jf],[Je,Jb,Jc,Jd,Ki,Jf],[Je,Jb,Jc,Jd,Jf,Jq],[Je,Jb,Jc,Ks,Jm,Ja],[Je,Jb,Jc,Ks,Jv,Ja],[Je,Jb,Jc,Qa,Jh,Ja],[Je,Jb,Jc,Qa,Ja,Jp],[Je,Jb,Jc,KS,Jm,Ja],[Je,Jb,Jc,KS,Q0,Ja],[Je,Jb,Jc,Vn,Jh,Ja],[Je,Jb,Jc,Vn,Ja,Jp],[Je,Jb,Jc,Jh,Ja,JQ],[Je,Jb,Jc,Jh,Ja,Jq],[Je,Jb,Jc,Jm,Ja,JQ],[Je,Jb,Jc,Jm,Ja,Jq],[Je,Jb,Jc,Jv,Ja,Jp],[Je,Jb,Kr,Jd,Jm,Ja],[Je,Jb,Kr,Jd,Jv,Ja],[Je,Jb,KR,Jg,Jd,Ja],[Je,Jb,KR,Jd,Ja,Jo],[Je,Jb,Yy,KG,Jd,Ja],[Je,Jb,KG,Jd,Jm,Ja],[Je,Jb,KG,Jd,Q0,Ja],[Je,Jb,Vk,Jg,Jd,Ja],[Je,Jb,Vk,Jd,Ja,Jo],[Je,Jb,J4,Jg,Jd,Ja,Jo],[Je,Jb,Jg,YH,Jd,Ja],[Je,Jb,Jg,Ke,Jd,Ja],[Je,Jb,Jg,Ke,Jd,Ja,Jo],[Je,Jb,Jg,Jd,KI,Ja,Jo],[Je,Jb,Jg,Jd,Ja,JR],[Je,Jb,Jg,Jd,Ja,Jq],[Je,Jb,Ke,Jm,Ja],[Je,Jb,Ke,Jm,Ja,Jo],[Je,Jb,Jd,Qa,Ja,Jo],[Je,Jb,Jd,Jm,Ja,JR],[Je,Jb,Jd,Jm,Ja,Jq],[Je,Jb,Jd,Jv,Ja,Jo],[Je,Jb,Jm,Ja,Jq],[Je,QS,Jc,Jd,Ja],[Je,QC,Jc,Jd,Jh,Ja],[Je,QD,Jc,Jg,Jd,Ja],[Je,JB,Jc,Jd,Jh,Ja],[Je,JB,Jc,Jd,Ja,Ju],[Je,JA,Jc,Jg,Jd,Ja],[Je,JA,Jc,Jd,Ja,Ju],[Je,Kw,Jc,Jd,Jh,Ja],[Je,Kw,Jc,Jd,Ja,Ju],[Je,Kx,Jc,Jg,Jd,Ja],[Je,Kx,Jc,Jd,Ja,Ju],[Je,J2,Jc,Jk,Jd,Ja],[Je,Ji,Jc,Jk,Jd,Ja,Ju],[Je,Ji,Jc,Jk,Jd,Ja,J0],[Je,Ji,Jc,Jk,Jh,Ja],[Je,Ji,Jc,Jg,Jd,Ja,Ju],[Je,Ji,Jc,Jg,Jh,Ja],[Je,Ji,Jc,Jd,Jh,Ja,Ju],[Je,Ji,Jc,Jh,Ja,Ju],[Je,Ji,Jk,Jg,Jd,Ja],[Je,Ji,Jk,Jm,Ja],[Je,Ji,Jg,Jd,Jh,Ja],[Je,Ji,Jg,Jd,Ja,Ju],[Je,Ji,Jg,Jh,Ja],[Je,Xy,Jg,Jd,Ja],[Je,J8,Jc,Jd,Jh,Ja,Ju],[Je,J8,Jg,Jd,Jh,Ja],[Je,Jc,J9,Jd,Jh,Ja],[Je,Jc,Vh,Jh,Ja],[Je,Jc,KE,Jd,Jh,Ja,Ju],[Je,Jc,J4,Jg,Jd,Ja,Ju],[Je,Jc,J4,Jg,Jh,Ja],[Je,Jc,Jk,Jg,Jd,Jh,Ja],[Je,Jc,Jk,Jg,Jd,Ja],[Je,Jc,Jk,YG,Jd,Ja],[Je,Jc,Jk,Jd,Jh,Ja],[Je,Jc,Jk,Jd,Ja],[Je,Jc,Jk,Jd,Ja,Jf],[Je,Jc,Jk,Jd,Ja,Ju],[Je,Jc,Jk,Jd,Ja,Jq],[Je,Jc,Jk,Jd,Ja,Jo],[Je,Jc,Jk,Jd,Ja,J0],[Je,Jc,Jk,Jd,Ja,Jp],[Je,Jc,Vl,Jg,Jd,Ja],[Je,Jc,KH,Jd,Ja],[Je,Jc,KH,Jd,Ja,Jp],[Je,Jc,Jg,Vm,Jd,Jh,Ja],[Je,Jc,Jg,Jd,Ka,Ja],[Je,Jc,Jg,Jd,KI,Ja,Ju],[Je,Jc,Jg,Jd,Jh,Vp,Ja],[Je,Jc,Jg,Jd,Jh,Jv,Ja],[Je,Jc,Jg,Jd,Jh,Ja],[Je,Jc,Jg,Jd,Jh,Ja,Jf],[Je,Jc,Jg,Jd,Jh,Ja,Jo],[Je,Jc,Jg,Jd,Jh,Ja,JK],[Je,Jc,Jg,Jd,Jh,Ja,Jp],[Je,Jc,Jg,Jd,Jh,Ja,JL],[Je,Jc,Jg,Jd,Ja,Kh],[Je,Jc,Jg,Jd,Ja,Jp,JL],[Je,Jc,Jg,Jd,Ja,JL],[Je,Jc,Jg,Jh,Ja,Jp],[Je,Jc,Jd,Vo,Jh,Ja],[Je,Jc,Jd,KJ,Ja],[Je,Jc,Jd,KJ,Ja,Jo],[Je,Jc,Jd,Jh,Ja,Ki],[Je,Jc,Jd,Jh,Ja,Jo,JK],[Je,Jc,Jd,Jh,Ja,JK],[Je,Jc,Jd,Jv,Ja,Ju],[Je,Jg,Jd,Jh,Ja,Jo],[Ya,Jb,Jc,Jd,Ja,Jp],[Yb,Jb,Jc,Jd,Ja,Jo],[Yc,Jb,Jc,Jd,Jm,Ja],[0xaabaaabaaabaaaba,Jb,Jc,Jd,Jh,Ja],[QA,Jb,Ji,Jc,Jd,Ja],[QA,Jb,Jc,Jd,Jm,Ja],[JS,Xo,Jb,Jc,Jd,Ja],[JS,Jb,JB,Jc,Jd,Ja],[JS,Jb,Jc,Jg,Jd,Ja],[JS,Jb,Jc,Jd,Jh,Ja],[JS,Jb,Jc,Jd,Ja,JQ],[JS,Jb,Jc,Jd,Ja,Ju],[JS,Jb,Jc,Jd,Ja,Jo],[JS,Jb,Jc,Jd,Ja,Jp],[JX,Jb,Jc,Jg,Jd,Ja],[KC,Jb,Jc,Jd,Ja,Jo],[0xabaaabaaabaaabaa,Jb,Jc,Jg,Jd,Ja],[QB,Jb,Ji,Jc,Jd,Ja],[QB,Jb,Jc,Jd,Jm,Ja],[Q9,Jb,Ji,Jc,Jd,Ja],[JT,VN,Jb,Jc,Jd,Ja],[JT,Jb,JA,Jc,Jd,Ja],[JT,Jb,Jc,Jg,Jd,Ja],[JT,Jb,Jc,Jd,Jh,Ja],[JT,Jb,Jc,Jd,Ja,JR],[JT,Jb,Jc,Jd,Ja,Ju],[JT,Jb,Jc,Jd,Ja,Jo],[JT,Jb,Jc,Jd,Ja,Jp],[JY,Jb,Jc,Jd,Jh,Ja],[KD,Jb,Jc,Jd,Ja,Jp],[K5,Jb,Jc,Jd,Ja,Jf],[Va,Jb,Jc,Jd,Ja,Jf],[K7,Jb,Jc,Jd,Ja,Jf],[Jb,JB,Jc,Jd,Ja,Jf],[Jb,Xt,Jc,Jd,Ja,Jf],[Jb,Vc,Jc,Jd,Ja,Jf],[Jb,QU,Jc,Jd,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_3 : LevelN true s8_T 6 s8_d_6_3 := levelStep_fast (nl := 1200) (nx := s8_x_5) (decHints s8_P 2033 [0x444df4754df525df,0xa63df20202ccf121,0x50df020b32df2020,0x8a44df020e33df27,0x0a0120b5102544df,0xa30ac3dfed0ed03d,0x010ed0d50dfb03df,0xd9fbb1510e03df13,0x0f62df1bbd9fe9f1,0xf0b510b82df12101,0x644df854df12934d,0x30101031fb3df20b,0x01954df06b205010,0xcb5cb12420127052,0xca3dfcb1cb147f6b,0x070cb6b2020cd1df,0xa54dfcb0cb06b707,0xdf4505a50df24130,0x40414140844dfa34,0x01084944df0b54df,0xdf40c54df407b07b,0x6b168f40943dfa44,0x02313df6afd54df6,0xdfe54df06b439f24,0xa91df201313df6d0,0x501c44df36b058b4,0xfccb06b61f1b91df,0xfcbdcf5cb6b1627f,0x3d44df0f54dffe4d,0xdf064df7e91df401,0x080102f91df41d44,0xc101ac6b120b0101,0xf0ad172b3df120ba,0x51015c010b013b3d,0x3dfeb1df55b3dfac,0x0805105f4df1021c,0x1df172f3f4df0101,0x51501937f0150311,0x4df2010828501051,0xf4df02020705208f,0x9f02503b11df2dd4,0x17502052520502ac,0x50a040df4df40242,0x107ef4df922df03c,0x5b2df050908b0bc0,0xbb0bc082ff4df02c,0x050500b0005df0b0,0x3df4c3df37f3d3df,0xfc9fbc3df0505041,0x0808080433df5c3d,0x71bf8140137f1505,0x70b2c9f250507070,0xb5c44df8b1d42f70,0xbc34dfc4f5101038,0x509d4ffcbb20205b,0x40df0940df0ad3df,0x44df164df205df08,0x558fbd3df833df4e,0x33df6c3df304d3df,0x0b0202040404050a,0xf50053df23020202,0x153df7c3df30cc3d,0xdf50504040404050,0x40833dfd44df4d34,0x13010100b01a6f40,0xf0120b51010763df,0x0801018c3df86f4d,0x2029c3df79f4df01,0x0a3a0a03fb292070,0x0909a09090390903,0xdf03dc3df05d3df9,0x1ac1020100b09cd3,0x100b03010175c120,0x00b03010120b00b0,0x78b3df100bac10b9,0xdf1010101ac106b1,0x18f34df610150853,0xdc3df1028c7f137f,0x4df144df40605df4,0xdd3df12e44df4026,0x1006f20107ecf402,0xc01c02020705df20,0xb023ab3df120b011,0xc1201ac170b10100,0x10202320b00b0175,0x54df0402020b00b0,0x00b0d3df0244ba40,0x0d3df020bac2820a,0x202026020ac5b282,0x8454df050043df20,0x32030260420254df,0x084654df04040202,0x4dfc54df46d3df02,0x202062428a43df75,0x021727af7d54df06,0x4df40b05df45d3df,0xdf12164df264dff5,0x3df01c08ebf42dd3,0x3df22b0201c02b6d,0x020301010b012014,0x010c05df1020a0f1,0x3df210b021c01c01,0x3df1c02b45f0136d,0x3dfad3df0d05dfcd,0x2b013df0dd3df157,0x01c01c633dfbd3df,0x31d1df0307b07b01,0x030303152df03030,0xf8281fd3df018101,0x172dfed3df80411d,0x21e3df0202020810,0xdf0e3df2b4f71720,0xdf2d1df06b707ed1,0xf03e3df6721dfc44,0x1df51352a1df2e3d,0x2df05b1d2e3df062,0xdf06c21dfc34dfc6,0xffc25fbf4e3df5e3,0x09b04e3dffc0b21d,0x6f3df407b49b9409,0x0ee3df7f3dfcf3df,0xd2dffc2df04e05df,0xdf20f3f3dfc24df0,0x9bfee3df8f3df5f3,0xff05df0202d34df8,0xdf1d2df362df262d,0xf592df004df04144,0x4df70cfb9f04404d,0xdf47cc2df14601d4,0xf4b9f2804df12ee3,0xdf04015df0403a1d,0x3df354df562df462,0x3df78fcf3df20f3f,0x52df115df8f3df4f,0x330df8f3df554df6,0x215df0e31df7f3df,0xf3d2df2d2df662df,0x9b902df004dff54d,0xa1dfdf3df4604df0,0xcf3df428062df464,0x3df0d8f42804df12,0x3dfaf3df0609b4df,0x04df373dfff3df17,0xff52df473f315df2,0xdfdc2df762df162d,0x4df304df4d2dfec2,0x04df3f3df496f026,0x704dfe8f504df400,0x4df743030305a1df,0xf252df415df041d4,0x02df064df992df20,0x1dff04df0014df4a,0xdf1f3dfae3df366a,0x4df272dffd1df2f3,0x1df0a04df692dfe0,0x0303d82df114df0f,0x34df82401c14df63,0xdf0420f715df042d,0xd42df89f254df792,0xdf31cfe14df244df,0xb02df03892df03f3,0x34df454df04a15df,0x090f8f824df4b6fd,0xf94c15df0681df94,0xf40d24df4c6fd44d,0x0907b07b0fcf924d,0x41df7b7a2df9040a,0xdf90942dfa324df0,0xf40824df40940b12,0xb04924df07b07bab,0x54df354df0d15df7,0x07b04bbf7bc24df5,0x24df341df7b454df,0x07b0742df4824df4,0x4824df04d34df909,0x4df0441df7bd44df,0xd24df0441df7b492,0x24df524df541df7b,0x15df36040c42df49,0x69fb34df329f3dfe,0x07b07b07b07b07b0,0x34df641df7b834df,0x6040342df4634df1,0x3df36612df0af3df,0xe1dfef3dfbf3dfce,0x82df904df0372df0,0x14dfc02dfd14df33,0x3df602d04df669ff,0xdf004df62a2df0ff,0x92df20f0389f0992,0xdf0204df6389f039,0x1dfc12df171df8a2,0x33cf2e1df404df8a,0xa34df9a1df332df0,0xe14df3504dfac1df,0xdf04cf824dfe02df,0x4dfac1dfaa1df932,0x71dfeb2df572df60,0xba1df442df334df4,0xa92dff04df704df3,0x571df924df4c2df0,0x5df30ca1df3442df,0x4df672df02303022,0x1df3a9fccfb2df41,0x0472dfdf3df3bbba,0xf009f35c2df714df,0x3bbca1df3a9f634d,0x4df0c92df014df30,0x24df0c2df514df61,0xf234df671df2cf3d,0xa1df642df41f534d,0xdfde3df325df160d,0x07b07b03d82dfb44,0x1df7b07b364df07b,0x1df4a44df844df84,0xf013030425df30bc,0xf432df444df33e1d,0x9f38b3cf059f944d,0x32df544df01e1dfb,0xf359fa44df049f3a,0x02b1317804df124c,0x012df254df038b0b,0xf754df05cf3454df,0xffa1df3532df654d,0x9db54dfa54df0b1d,0x0263df1ec015025f,0xc020b43df28d0251,0x03b06b1464df00ba,0x0404664df049b101,0x1564df00bac564df,0xb0ecc64df03b0ec0,0xf074dfaa4df0ec13,0xdf0511dfa64df136,0x3f174df03b05b864,0xfb64df1e64df03b1,0x1051010103b06b6c,0x013ba64df9d0df10,0xb64dfec1ec174df5,0x3b0e64df5ec01ec0,0x015010d43dfb64df,0xbf9f5b10363df13b,0xf0d1dfa74df03b03,0xdf474df3b84fb74d,0xf50106bf974df772,0xdff74dfa71df674d,0x1e43dfe74dfec7f2,0x0204b05ba1010105,0x0404284df049b202,0x2184df00bac184df,0xf0404584df049b28,0xd08de84df08d484d,0x28aff84df4b4df08,0x5b784df028fa84df,0xf04b06b2020204b0,0xd84df4bfd0df094d,0x05202b1dfb84df20,0x5024ba84df94f202,0x84df02028d094df2,0x20f43df24b0258db,0xfb84df4b0d84df50,0x94df57f6b020563d,0x94df04b04b052df9,0x4e1df394df0e0dfa,0x5881df894df4b202,0xfe94df3b1df594df,0x663dfd94df8d503d,0xd21d01d920520202,0x0fc0a808a8080a01,0x820baf81090fc1fc,0x54a4df711df611df,0x8872df6a4dfd03df,0x9202c0d12df7a4df,0x102c05e1df9c0f2c,0x1df9c0f2c9209c0f,0x707c0f92cca4df6e,620969]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_4 : List (List Nat) := [[Jb,JA,Jc,Jd,Ja,Jf],[Jb,Xv,Jc,Jd,Ja,Jf],[Jb,Vd,Jc,Jd,Ja,Jf],[Jb,K8,Jc,Jd,Ja,Jf],[Jb,Ji,Jw,Jd,Ja,Jf],[Jb,Ji,Jc,Jk,Jd,Ja,Jf],[Jb,Ji,Jc,Jg,Jd,Ja,Jf],[Jb,Ji,Jc,Jx,Ja,Jf],[Jb,Ji,Jc,Jd,Jh,Ja,Jf],[Jb,Ji,Jc,Jd,Jf,Jq],[Jb,Ji,Jc,Jh,Ja,Jf],[Jb,Ji,Jc,Jm,Ja,Jf],[Jb,Ji,Jg,Jd,Ja,Jf],[Jb,Ji,Jd,Jm,Ja,Jf],[Jb,Ji,Jm,Ja,Jf],[Jb,QE,Jc,Jd,Ja,Jf],[Jb,QF,Jc,Jd,Ja,Jf],[Jb,J8,Jc,Jd,Jh,Ja,Jf],[Jb,J8,Jc,Jd,Ja,Jf],[Jb,Jw,Jc,Ku,Jd,Ja,Jf],[Jb,Jw,Jc,Jg,Jd,Ja,Jf],[Jb,Jw,Jc,Jd,Jh,Ja,Jf],[Jb,Jw,Jg,Jd,Ja,Jf],[Jb,Jc,JV,Jd,Ja],[Jb,Jc,JV,Jd,Ja,Jf],[Jb,Jc,VT,Jd,Ja,Jf],[Jb,Jc,KR,Jd,Ja,Jf],[Jb,Jc,J3,Jd,Ja,Jf],[Jb,Jc,J4,Jg,Jd,Ja,Jf],[Jb,Jc,J4,Jd,Ja,Jf],[Jb,Jc,Jk,Jd,Ja,Jf],[Jb,Jc,Km,Jg,Jd,Ja,Jf],[Jb,Jc,Km,Jd,Ja,Jf],[Jb,Jc,Ku,Jd,Ja,Jf],[Jb,Jc,Jg,Jx,Jd,Ja,Jf],[Jb,Jc,Jx,Jd,Kv,Ja,Jf],[Jb,Jc,Jx,Jd,Jh,Ja,Jf],[Jb,Jc,Jx,Jh,Ja,Jf],[Jb,Jc,Jd,JW,Ja],[Jb,Jc,Jd,JW,Ja,Jf],[Jb,Jc,Jd,VY,Ja,Jf],[Jb,Jc,Jd,Qa,Ja,Jf],[Jb,Jc,Jd,J5,Ja,Jf],[Jb,Jc,Jd,Kn,Jh,Ja,Jf],[Jb,Jc,Jd,Kn,Ja,Jf],[Jb,Jc,Jd,Kv,Ja,Jf],[Jb,Jc,Jd,KT,Ja,Jf],[Jb,Jc,Jd,Vq,Ja,Jf],[Jb,Jc,Jd,Vr,Ja,Jf],[Jb,Jc,Jd,Jv,Ja,Jf],[Jb,Jc,Jd,Ja,JQ,KK],[Jb,Jc,Jd,Ja,JR,KL],[Jb,Jc,Jd,Kh,Jf],[Jb,Jc,Jd,Ki,Jf],[Jb,Jc,Jd,Jf,Jq],[Ji,Jc,Jk,Jd,Ja,Jf],[Jc,Jk,Jd,Ja,Jf],[Jc,Jg,Jd,Jh,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_4 : LevelN true s8_T 6 s8_d_6_4 := levelStep_fast (nl := 1200) (nx := s8_x_5) (decHints s8_P 915 [0x0715f0df702525df,0xea4df121df021df7,0x7e1df0b4dfff2df5,0x023c079a2df1b4df,0x03c972dfa40f3c01,0xdfa40f3c010a40f2,0xdf40f6b4dfa3ca72,0x4df0303915df00e4,0x9d7f270df7b4df8b,0xdf09270df60123df,0x4df2c4df515df3d4,0x3df92e0df360dfab,0x096d4df360df0522,0xdf040e12df99c4df,0x46f0df7be05df015,0xbf4040c4df02e4df,0x8caff05df0a15dfc,0x01e4df7cf427e4df,0xfdb4df3c4dfb15df,0x5323dfa3e0df060d,0x4df09be4df060df0,0xf3c15df0aa2df98c,0xb1fe4df7f7f0215d,0x15df2e4df04b1df7,0x4df4c4dfa52df04d,0x4e72df9ee1dfa4eb,0x5dfe05df4ac4df9a,0x2df108f40315dff0,0xdf605df4eb4df78d,0x2bc4df12fe2df7b4,0x5b1df4ba2dfab4df,0x2020206c1dfcb4df,0xa705df2ed2df046f,0xdf215df40015df40,0x4df28b62df56f315,0x2df8b4dfb05df44c,0xc71df42bc4df120f,0x2df3c4df33f1c4df,0xd2df023f101010f1,0xdf0c4df09c05df1f,0xc4df10952df2b115,0xf92ba4f1c113df0b,0xc0e2dfdd2df0423d,0xdf019d05dfac4df1,0x3e4df01c1df197c4,0x60dfcc4dfdc4df03,0x09c60dfdc07e0dfc,0xc4dffc4df034e4df,0xdf0d08e0dfe60dfe,0x415df4c15df0ae60,0x7b06b1df412bf0df,0xdfcf0df0a1a40404,0xdf025540df5ab133,0xdf2d71dfab21ddf0,0xb4dfdaf615df3f15,0xf0ab4df0a2df1017,0xf7b1df5022dfe92d,0x66fab615df037c1d,0x82df8b4df1da40df,0x5b8cfe71dfab0266,0x0805df20122df5b2,0x4dfef2df97d8f2df,0x2909e0df30f07dad,0x30f928e1dfbb4df0,0xf2df939f2df905df,0x23df97dae0df30ff,0x30f030f9290a1908,0xf103df23af2df209,0xb02930f25901be0d,0x020302fb4df00b00,0xe1df276f850df025,0xf12bd4df02a40dfb,0xdd4dfa40df32af1d,0xeaf715df4a15df8b,0x909b047b015f4212,0x15df4aa15df49b94,0x233dfa201df47b0c,0xdf404fa2df3d4df8,0xdf5fd4dfc41dfb41,0x8f0222df1e4dfa42,0xb2181dfab01d25b1,0xdf1c4dfab0401dfa,0xb2540dfab0102f72,0x15df0540df322df5,0xc4dfab5b501dfabf,0x540dfab010082df2,0xf025df3125df02ab,0xf3c4df28b4df601d,0x12df0412df200b2d,0xfaf0042df281df52,0x6f01547f5cb333df,0x25df18b1dfcb1fc8,0x7b4df901dfcb0cb0,0xd9fca2df6b03f1df,0xab1df9b1dfcb16fc,0xf106e4df3d47f16b,0x3dfa3d603df0305d,0xf5c4df0ce0dfedc0,0x05dfed1a0eda182d,0xfedd03dfa3703df4,0xeda9c23dfa3dde0d,0x3803df10a1a01a0a,0x15a12ee0dff03df1,0x6c4df00b05ed1a10,0x1dfe9f01501a120b,0x21d4df10b72df1a0,0xf1d9f2d4dfc82df1,0xbb01dfbbd9fe9fd9,0xfcb1bb1dfcb0fc16,0x209e1dfcb4dfc01d,0x7fcb1cbda2df6b20,0xfcb0cb125df47f14,0xae1dfdb4df6bd01d,0x7f1cb47fcb6b2020,0xe0df950df02f4df4,0xdf7c4df0d23dfadf,0x0df0160950df0950,0xd28c4df99af202d6,0x7f101f60df0ad21a,0x0ad1012ad9c4df0e,0x1317bc4df120bf0b,0xdf10151f4dffb1df,0xdf1ec3f4dfaaf903,0xdf209e4df1050c72,0x28d4f4df3f0dfbf2,0x3050504d4dfce1df,0x2df5d4dfa30225df,0xdfa712dfef4df01b,0x5df38ba6bf4df422,0xdf93a2dfff4df042,0xf522dfae4df93ea2,0xdf7e4df4bb96cf4d,0xffe4df4cf2dfab05,0x23df94a03df0605d,0x5df0933df205df4e,0xe1dfd05dfc05df70,0xb2dfa6d4dfe72dfe,0x622dfbe4df9400c2,0x7b04096105df400c,0x15df9015dfad15df,0xf09d41df7be05df1,0xdf515dfa7b04a15d,0x1df7b04c15df03b2,0x97bb42dfa815dfe4,0x05df30722dfb15df,0xfe1df315df215dff,0xf92df415df0282df,0x715df4b2df615df3,0xc15dfa15df312df0,0xdf481df381df307b,0x1dfcb1df822df025,219]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := ((((s8_d_6_0 ++ s8_d_6_1) ++ s8_d_6_2) ++ s8_d_6_3) ++ s8_d_6_4)
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s8_l_6_0 s8_l_6_1) s8_l_6_2) s8_l_6_3) s8_l_6_4)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 1206 = s8_d_6.length := rfl
def s8_d_7_0 : List (List Nat) := [[QK,Je,Jb,Jc,Jd,Ja],[QK,Je,Jb,Jc,Jd,Ja,Jp],[QL,Je,Jb,Jc,Jd,Ja],[QL,Je,Jb,Jc,Jd,Ja,Jo],[0x0000303000003030,Je,Jb,Jc,Jd,Ja],[0x0000330000003300,Je,Jb,Jc,Jd,Ja],[JZ,Jn,Jb,Jc,Jd,Ja],[JZ,Jl,Jb,Jc,Jd,Ja],[JZ,JJ,Jb,Jc,Jd,Ja],[JZ,JF,Jb,Jc,Jd,Ja],[JZ,Jb,Ji,Jc,Jd,Ja],[JZ,Jb,Jc,Jg,Jd,Ja],[JZ,Jb,Jc,Jd,Jh,Ja],[JZ,Jb,Jc,Jd,Jm,Ja],[Jj,Jn,Je,Jb,Jc,Jd,Ja],[Jj,Jl,Je,Jb,Jc,Jd,Ja],[Jj,Je,Jb,Ji,Jc,Jd,Ja],[Jj,Je,Jb,Jc,Jd,Jm,Ja],[Jj,Je,Jc,Jg,Jd,Ja],[Jj,Je,Jc,Jd,Jh,Ja],[Jj,Jb,Jc,Jd,Jf],[QN,Je,Jb,Jc,Jd,Ja],[Kb,Jn,Je,Jb,Jd,Ja],[Kb,JJ,Je,Jb,Jd,Ja],[Kb,Je,Jb,QC,Jc,Jd,Ja],[Kb,Je,Jb,J2,Jc,Jd,Ja],[Kb,Je,Jb,Jc,Jg,Jd,Ja],[Kb,Je,Jb,Jc,Jd,Jh,Ja],[Kb,Je,Jb,Jc,Jd,Jo],[Kb,Je,Jb,Jg,Jd,Ja],[Kb,Je,Jb,Jd,Jm,Ja],[0x0000fafa0000fafa,Je,Jb,Jc,Jd,Ja],[Js,Je,Jb,Jc,Jg,Jd,Ja],[Js,Je,Jb,Jc,Jd,Ja],[Kc,Jl,Je,Jb,Jc,Ja],[Kc,JF,Je,Jb,Jc,Ja],[Kc,Je,Jb,QD,Jc,Jd,Ja],[Kc,Je,Jb,J2,Jc,Jd,Ja],[Kc,Je,Jb,Jc,Jg,Jd,Ja],[Kc,Je,Jb,Jc,Jd,Jh,Ja],[Kc,Je,Jb,Jc,Jd,Jp],[Kc,Je,Jb,Jc,Jh,Ja],[Kc,Je,Jb,Jc,Jm,Ja],[0x0000ffaa0000ffaa,Je,Jb,Jc,Jd,Ja],[Jt,Je,Jb,Jc,Jd,Jh,Ja],[Jt,Je,Jb,Jc,Jd,Ja],[0x0000fff00000fff0,Je,Jb,Jc,Jd,Ja],[XK,Je,Jb,Jc,Jd,Jm,Ja],[Qw,Je,Jb,Jc,Jd,Jh,Ja],[Qw,Je,Jb,Jc,Jd,Ja],[Kg,Jn,Je,Jb,Jc,Jd,Ja],[Kg,Jl,Je,Jb,Jc,Jd,Ja],[Kg,JF,Je,Jc,Jd,Ja],[Kg,Je,Jb,Ji,Jc,Jd,Ja],[Kg,Je,Jb,Jc,Jd,Jm,Ja],[Kg,Je,Jc,Jg,Jd,Ja],[Jn,J6,Je,Jb,Jc,Jd,Ja],[Jn,Jl,Je,Jb,Jc,Ja],[Jn,Jl,Je,Jb,Jd,Ja],[Jn,JF,Je,Jb,Jc,Ja],[Jn,Ql,Je,Jb,Jc,Jd,Ja],[Jn,KB,Jb,Jc,Jd,Ja],[Jn,Je,Xo,Jb,Jc,Jd,Ja],[Jn,Je,Jb,JB,Jc,Jd,Ja],[Jn,Je,Jb,J2,Jc,Jd,Ja],[Jn,Je,Jb,Ji,Jd,Ja],[Jn,Je,Jb,Jc,Jg,Jd,Ja],[Jn,Je,Jb,Jc,Jd,Jh,Ja],[Jn,Je,Jb,Jc,Jd,Ja],[Jn,Je,Jb,Jc,Jd,Ja,JQ],[Jn,Je,Jb,Jc,Jd,Ja,Jf],[Jn,Je,Jb,Jc,Jd,Ja,Ju],[Jn,Je,Jb,Jc,Jd,Ja,Jo],[Jn,Je,Jb,Jc,Jd,Ja,Jp],[Jn,Je,Jb,Jc,Jh,Ja],[Jn,Je,Jb,Jc,Jm,Ja],[Jn,Je,Jb,Jd,Ja,Jo],[Jn,JS,Jb,Jc,Jd,Ja],[Jn,Jb,Jc,Jd,Ja,Jf],[V7,Je,Jb,Jc,Jd,Ja],[Jz,Je,Jb,Jc,Jg,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 1206) (nx := s8_x_6) (decHints s8_P 1603 [0x843df0601b0b25df,0xc4df082d0eb0eb03,0xdf1db03943df00dc,0xd10fd180101dbd54,0xfb03a43df0601b04,0x0dcdc4df07dd0fb0,0xf54df20db03b43df,0x0f20209d270202db,0x0303030303030300,0x392f0eb06481df03,0x42df0eb0861f0eb0,0x2f0fb0391f0fb063,0x03030303030fb078,0xb1f00c0303030303,0xc04a1f10f0303a2f,0x10f083f303650f00,0x3071f57f5d20382f,0xd161fa1f03083f36,0x35d0db03f0f81f05,0x1df8db0db50f00b0,0xa751df3b0581df53,0xf70f3b808b51df18,0xcd1f460f87f65fa7,0x2f80f83ba5f67f8a,0xfa3fd1f60f8e1f1c,0x4b0442dfef1df7c1,0x707712df07122df2,0x1fd3f02f34f32f4b,0xbb5fe2f79bf1f0b0,0xf1f12f722f2f2f74,0x983df9bc1fa3f01f,0x93dfa83df400c3df,0xb40193dfd83df40e,0x7fe3f0af21f1af49,0x4bf1f860fc5ff3f9,0xf1f60f77f11f03f4,0x0b234df10b0102ac,0xf10b12b7f0bac0b0,0xd1f77f11f03f0b24,0x3dbd1f80b01f701f,0xaf366b4df2b4df30,0xf322fc2f297fe3f3,0x4df375fd2f24f214,0x3fe5f364c4df302a,0x4f04f12fe1f1c5ff,0x5f3af39c395f85f2,0xf2f80fb7f1afc3fe,0xf0b3fd5f90fbc2af,0x0c00c03784dfc43d,0xeb0374f0426f64f0,0x03eb6af0eb0336f0,0x30304c0305030303,0x04c54c54c3030302,0x0303030304ca4ca3,0xdf303013f3030303,0x0034df12d26f0884,0x4f0303e14dfd14df,0xb03084f16af03039,0x6060307af2313f0d,0x13f3a74df64f0303,0x2094f30309d0df20,0x74f03c7f6d0df84f,0x30db00b84f0db0db,0x25b0501b06b03050,0x7e0df24cbd203026,0x3baf2324cafce0df,0x3f0df2ae0df5f0df,0xe0df3e7f23fbe0df,0x208af34c63f524cd,0xce7f30cd41f414df,0xe0dfee0df4ca4f24,0xf6f0dff7ffe0df38,0xbaaf39af46f29e0d,0x08f0fb03daf0fb0f,0x03030503030303fb,0x6c56c30303010103,0x030306c96cbb06c5,0x4df2dd64f0984df3,0x3037f3df6f3df0a0,0xf020308f03eaf030,0x1030130303030376,0x1366f0db066f1030,0xf0303606c30cf0df,0x0df1066f3bc3df26,0x56f76f1030eaf3df,0x0db0db74f03bf0df,0xb0305030db00b76f,0x10301616b0501b06,0x1df601df16c1372f,0x1313211df511dfb0,0xf901df186f411df3,0x11df111dfc01df18,0xd0df36ce0f516c30,0x30d0f51f7d3df104,0x01dfa01df6c011df,0x1dfd01df3501df14,0xf3201df1faf1bf61,0xb03d43df0f01df0b,0x2ec4df0100b0db0d,0x0b0cc364df1074df,0x6fc4df01811df010,0x564dfa84df153df0,0x01080103f24dfcc1,0xf0601b0b11df12bf,0x03c54df634df353d,0x010327f142f08b4f,0xbf3bf4f1b8f014cf,0xf07101801038f804,0x2df07232df07592d,0x070304b52f070722,0x03df0370707d4f07,0x0d4df04030303030,0x04f93df04ac3df04,0xdf04c21df040462f,0x01921df040404b21,0x100b074df011d4df,0xf0101010100b03cc,0x4df3f94df031921d,0xf03d4fb21df036ab,0xf1df803721dfd21d,0xcf080303bae1df09,0x8f08080807f08085,0xfd12df892df08084,0x2df0a3f58f2a6fdb,0x18bf861dfe02df99,0x5b2df03060c1f68f,0xdf8bbf08341dff4f,0xdf03b803b5030803,0x0808a8d51df08461,0xdc33df06b33df01b,0xdf3bc41dfd71df0e,0x62d4dfd41df01b41,0x7f0808080353df80,0xdf0808e41df18080,0xff43df08b33df3d4,0xf41df871df08453d,0x5f051df65ff8f09f,0x03b588f0f5fe6f10,0x3ba03b3283df0605,0x3f43df98f013ba10,0xe4f1d6f6cf6b3df0,0xdf064d4dffbf060f,0x3dfae3df45f03053,0x08a71df03204dfbe,0x08c2f2cf171dfa8f,0x046ff6f805f02c8f,0x84df153df065d4df,0x0101010160cc103a,0x3df0601b078f1d6f,0xb08f4f0eb0eb0335,0x53dfc33df6d4df0e,0x71df10ebd64df084,0x101e6f867feb010e,0x3df09c0515060eb0,0x0514dfa050eb0355,0xdfa3b0f51df1080a,0xf3b631dfa0eb0441,0x6b41df7d4df5471d,0x17f4e4fb84df8f8f,0xa8080b44dfe6f80b,0x17fe4f83cf12cf80,0xf080180f6f68f58f,0xeb03753df0dc8d4d,0x61df08c8f0eb00c0,0x011cf0641dff6f80,0xb03853df00d9d4df,0x010ebdb03d54df1d,0x06abf1010841df18,0x41df86c41df571df,0xfd6f0e41df8009ff,0x64df1307f05f1362,0xff51dfc6f103b2db,0xf171dfa8f861f08c,0x651df0e1f3cf8048,0x41dfe31df9bf05f1,0xf016af0e8f061df0,0x5f15fd64df036b3d,0x71df1cf0d1f17f10,0x2f953df88fd41df6,0x1dfebfebdb1cf084,0x0cf0eb0898f00c66,0xfd8f8bbf0e8f1cbf,0xf3d4df06010101b6,0xe71df056d4df2d4d,0xf070f471df1571df,0x0de4df871df3671d,0xdb15f00c6cf08b4f,0xa501be71df6bfaeb,0xf715df815dfc71df,0x341df08cf108a71d,0x06cf541dfa880feb,0xcf01aeb8bfa6f15f,0x3a53df01b07bf1a7,0x981df01b03934df0,0xba1df0501881df3b,0x1df6291dfad4df5b,0x9f33a1df0053df72,0xf3bbd304df245f02,0x7fda1df191dfb91d,0xa1dffcfa91df0805,0x2f8a1dfacf721df9,0xdfd81df9cf229f8d,0x2a1df1206d0df5a1,0x23ff91df1a81df02]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[Jz,Je,Jb,Jc,Jd,Ja],[JD,Je,Jb,Jc,Jd,Ja],[JD,Jb,Jc,Jd,Ja,Jf],[JO,Je,Jb,Jc,Jd,Ja],[JO,Je,Jb,Jc,Jd,Ja,Jo],[Qy,Je,Jb,Jc,Jg,Jd,Ja],[Qy,Je,Jb,Jc,Jd,Ja],[J6,Jl,Je,Jb,Jc,Jd,Ja],[J6,JJ,Je,Jc,Jd,Ja],[J6,Je,Jb,Ji,Jc,Jd,Ja],[J6,Je,Jb,Jc,Jd,Jm,Ja],[J6,Je,Jc,Jd,Jh,Ja],[J1,Je,Jb,Ji,Jc,Jd,Ja],[J1,Je,Ji,Jc,Jd,Ja],[J1,Je,Jc,Jd,Ja],[Jl,JJ,Je,Jb,Jd,Ja],[Jl,Ql,Je,Jb,Jc,Jd,Ja],[Jl,KA,Jb,Jc,Jd,Ja],[Jl,Je,VN,Jb,Jc,Jd,Ja],[Jl,Je,Jb,JA,Jc,Jd,Ja],[Jl,Je,Jb,J2,Jc,Jd,Ja],[Jl,Je,Jb,Ji,Jc,Ja],[Jl,Je,Jb,Jc,Jg,Jd,Ja],[Jl,Je,Jb,Jc,Jd,Jh,Ja],[Jl,Je,Jb,Jc,Jd,Ja],[Jl,Je,Jb,Jc,Jd,Ja,JR],[Jl,Je,Jb,Jc,Jd,Ja,Jf],[Jl,Je,Jb,Jc,Jd,Ja,Ju],[Jl,Je,Jb,Jc,Jd,Ja,Jo],[Jl,Je,Jb,Jc,Jd,Ja,Jp],[Jl,Je,Jb,Jc,Ja,Jp],[Jl,Je,Jb,Jg,Jd,Ja],[Jl,Je,Jb,Jd,Jm,Ja],[Jl,JT,Jb,Jc,Jd,Ja],[Jl,Jb,Jc,Jd,Ja,Jf],[Xd,Je,Jb,Jc,Jd,Ja],[Jy,Je,Jb,Jc,Jd,Jh,Ja],[Jy,Je,Jb,Jc,Jd,Ja],[JE,Je,Jb,Jc,Jd,Ja],[JE,Jb,Jc,Jd,Ja,Jf],[JP,Je,Jb,Jc,Jd,Ja],[JP,Je,Jb,Jc,Jd,Ja,Jp],[XV,Je,Jb,Jc,Jd,Ja],[JJ,Je,Jb,Ji,Jd,Ja],[JJ,Je,Jb,Jc,Jg,Jd,Ja],[JJ,Je,Jb,Jc,Jd,Jh,Ja],[JJ,Je,Jb,Jc,Jd,Ja],[JJ,Je,Jb,Jc,Jd,Ja,Kh],[JJ,Je,Jb,Jc,Jd,Ja,Jf],[JJ,Je,Jb,Jc,Jd,Ja,Jo],[JJ,Je,Jb,Jc,Jd,Ja,Jp],[JJ,Je,Jb,Jd,Ja,Jo],[JJ,Je,Jc,Jg,Jd,Ja],[JJ,Jb,Jc,Jd,Ja,Jf],[XX,Je,Jb,Jc,Jd,Ja],[XY,Je,Jb,Jc,Jd,Ja],[JF,Je,Jb,Ji,Jc,Ja],[JF,Je,Jb,Jc,Jg,Jd,Ja],[JF,Je,Jb,Jc,Jd,Jh,Ja],[JF,Je,Jb,Jc,Jd,Ja],[JF,Je,Jb,Jc,Jd,Ja,Ki],[JF,Je,Jb,Jc,Jd,Ja,Jf],[JF,Je,Jb,Jc,Jd,Ja,Jo],[JF,Je,Jb,Jc,Jd,Ja,Jp],[JF,Je,Jb,Jc,Ja,Jp],[JF,Je,Jc,Jd,Jh,Ja],[JF,Jb,Jc,Jd,Ja,Jf],[0x3322332233223322,Je,Jb,Jc,Jd,Ja],[KF,Je,Jb,Jc,Jd,Ja],[Jr,Je,Jb,Jc,Jd,Ja],[Jr,Jb,Jc,Jd,Ja,Jf],[JH,Je,Jb,Jc,Jd,Ja],[JH,Je,Jb,Jc,Jd,Ja,Jo],[JI,Je,Jb,Jc,Jd,Ja],[JI,Je,Jb,Jc,Jd,Ja,Jp],[X4,Je,Jb,Jc,Jd,Ja],[Ql,Je,Jb,Ji,Jc,Jd,Ja],[Ql,Je,Jb,Jc,Jd,Jm,Ja],[Kl,Je,Jb,Jc,Jg,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 1206) (nx := s8_x_6) (decHints s8_P 1801 [0xca1df491df0b25df,0xf19f86391df0511b,0x0834a1dfccf0353d,0x4df13cc2a1df1bcf,0x1f49fdcf03b3cda3,0x091df0ecf1039f87,0x1dfbcf075faa1df8,0x91dfe81dfb81df1a,0xf530df1c7f6a1dfe,0x1df1e53df92cf40d,0x11df19d3df902c12,0x1bf40df530df1b09,0xdf2c530df1bf40df,0x3b1df07b1df106b1,0x0df631df5b1df02c,0x2c3bf1fe4df92c53,0xa11df1a05df96bf1,0xf1b530df1b005df9,0x2b1dfab1df2cbb1d,0x30df4b1df9cb1df1,0x7bf18b1df91bb3f5,0x0df9b1df1b530df9,0xf0f40dfbb1df1b53,0xdf0511b1d1df5c1d,0x1f53df6c1df863c1,0xbec1df10eb8421df,0xf0b0f087c1df0ebd,0x1df108c1df8eb0b0,0x1df25f08fb1df0bc,0xbd4df52d1df0ebdb,0x1df063df3dc4c1df,0xf0ebb0f0eb20eb52,0xdffc1df2c1df9c1d,0xc1df80c1df59feb1,0xeb20d1df121c1dfa,0x00f20ec1df210eb0,0x4df563df26cd4df0,0x904df20cc274dfc8,0x2029d1df02070203,0x3df0601b02a81df0,0xdf03e54dfb34df86,0x0335f2ad1df07bd1,0xdf0622df2332df02,0x1df70be1df4b2a12,0x3203df032070206e,0x04dd4df040303030,0x93df0445f04be3df,0xdf04048e1df04042,0xdf025e1df04047e1,0xb03cc2364df02ed4,0x825e1df00b020200,0x3633a4df0ab4df32,0xdf9e1df48f7e1df0,0xb9f04fd4df0434e1,0xdf040462f0445f04,0xe1df040f1df042f1,0xf4f1dfee1df0404f,0xdf0f1dfba4df2f1d,0x33f1df5f1df04fe1,0xf0306030361f1df0,0x07202df622df6a2d,0xb5030a03df7102df,0x2df07322df04b704,0x433df01b070797b1,0xc32df030f533df06,0xdf02a02df4bc02df,0x863df7060e4dfb02,0x789f07222df07070,0xf07433df1e4df070,0x732df07963df463d,0xfd22dfe22df012df,0x812df299f112df02,0x60504b5f02df0a0f,0xb9204b94b3383df0,0xf03463df212df024,0xf2412df832df6b3d,0x4dfe12df0f1f312d,0x03c84df563df062e,0xdf02027202030cc2,0xdf02b81df0202412,0xf62f03663df063e4,0x03824dfac3df9c3d,0x7032df522dfb32df,0xf7099f112ff22df0,0x201df912df70c12d,0x0fb03863df0601b0,0x4df0fb07622df0fb,0xdf07963df533df4e,0xb020d32df20fb384,0xfb0202812df7e2ff,0x3a63df09c0525060,0x70908d3df9050fb0,0x302df94b0722df20,0xf5432df60fb79f90,0x7d22df6a02df5e4d,0x12df0ba22dfd84df,0x070d44df812df743,0xf22df7132df27097,0x68f58fa22df312df,0x6e4df070912df702,0xffb0db03c63df0dc,0xdf27020fbdb0f54d,0x4df0db1df2020502,0xc0fb03d63df00d7e,0x7c12df822df0fb00,0x2df0602df912df70,0xdfb02df532df02c2,0xf07ad1dfe63dff02,0x2df612dffbdbc22d,0xf0fb07212df00c51,0x0922df2902dff12d,0x702df022df7102df,0x2df632df06020202,0x70e22df012df76c0,0xdf03222df99f289f,0x4bdde74df245f412,0x32df722df0802df2,0x032df522df0282fe,0xf022f132df70d4f7,0xd81df9cf99f2422d,0x0922df822dfe81df,0x84df036b3df0708f,0x01fa22df299f33f3,0x4df1e4df06c22df0,0xdfd32df054e4df0e,0x2df032f432df2632,0xdf01f4df732df353,0x832df0db33f07bd1,0xbd32dfdf1df9fb0c,0xdf905dfa32df9501,0x202df0e32df20805,0xdf97f2ffb07b32df,0xfa6f33f0832df402,0x002df29932df028b,0xdf03f63df01b09fb,0xf4b842df01b03e34,0xf6b562df0502742d,0xf4e1df6c42df8e4d,0x2df3952df010663d,0xb72f924df362f005,0x762dfb42df452df4,0x2df162dfd52df81f,0xf070942df4e1df46,0x9bf1052df85f262d,0xf10062df120041df,0x2df56fb52df7b11d,0x662dfe42df018f85,0x42df76d42df0521b,0x0cc062df20863dff,0x2df073a52df252df,0x04b3d0ff34df2715,0xf27f0f862df652df,0x7352dfa42df0e52d,0x152df095f362df70,0xdf278fe31dff52df,0xf7bf0df0c52df752,0x73dfa3c050df430d,0x14dfa053ced1df21,0x0df430df0911df26,0x430df1b050df1b05,0xf3cc62dfa172df20,0x79ff62df03c0072d,0xdf23f4dfa3c430df,0x5dfadf1df253cfd1,0xdf105dfaa11df291,0x72df2a372df1b430,0xdf572df3cd62dfa6,0xdfa1b90f430dfe62,0x430df002df2a2272,0xdf1b430df372df1b,0xdfe72df0050df472,0xf76c72df0521ba82,0x71e1df2473dff72d,0xdf0fb0fbdb882df2,0x20fb031f031f7082,0x182df772df0582df,0xf0fbabf782df0707,0xdd72df9e4df5b82d,0x0fb12e1df573df30,0xdf282df0fb31f0fb,0x2df872df682dfb72,0x2df382df7972df48,0xdf120fb982df12a7,0xfb9f020fb4d10882,0xf92df03044dfba4d,0xa2df2b3df0345f04,0x37a2df045a2df03b,0xb4df303030303030,0x0cc1163df564df0a,0x030303863df663df,0x42df942df5a2df03,0xdf3030303030303a,0x3030da2df30300c4,0xdf305b0650506030,0x0606073dfa050064,0x03020c62dfa0303a,0xf030303aa2df0303,0x54df103263df664d,0x0303273df373df09,0x72df872df03102df,0xf284df0aa2df3047,0x4a2df8a2df030342,0xdf03eb1df9a2df03,0x2aa2df03ea2df0c4,0x5dff92df0ea2df30,0xda2df30f4dfb4fa1,0xfa5052a2dfa525df,0xba2df0ea2df32f4d,0x62dfca2dfa3202df,0x30303062b1dfa03d,0xf0601b03344df01b,0x03ab2df0a3df0362,0x4df36b2df044b2df,0xcc2643df274df0ab,0x30303353df053df0,0x091dfacf034b2df0,0x0303030303030303,0xdf30307c4df30303,0x6505060303030cb2,0x3df9050164df3030,0xdf903039060603b5,0x743df374df0303b1,0xdfd53df0454df203,0xdf03bbf030303c53,0x03030303fb1df0c1,0x09b2df304039b2df,0xdf0303ad1dfad3df,0xf8b2df033b2df7b2,0xdb2df7c4df06972d,0xf0db2df319b2df06,0xdfbd1dfb05dff92d,0xf9625dfcb2df3be4,0xdf3ee4df95051b2d,0x03341dfab2df0db2,0x1dfbb2df93e62df9,0x601b03644df0564b,0xb1c2df03744dfcc0,0xb2df0c2dfeb2df00,0xdf7c2df00a2df53f,0x2dfed1dfcd1dfbd3,0x14df8c2dffa2df4c,0xb65c2df121df28f7,0xf9c2df6c2df31b61,0x1a2df1b302df441d,0xfc05dfec2df2a2df,0xdfac2dffd1dfdd1d,0x2df1b2df0b2dfae4,0xf3bf021dfb15df0d,0xc2d2df3ce4dfbc2d,0xd2dfcc2df35c3f39,0x2df1b402df541df1,0x2df8b6fc2df1b3dc,0x5e2df38bd92df59d,0x814dfed2df02b2df,0x8b3ad2df421dfc4f,0xffd2df6d2dfcd2df,0xfbd2df4e2df37d2d,0x50502df641df0e2d,0xb3521df914df0320,0x2df238d2df1e2df8,0xf3e2df35e2df236e,0xd2e2dfdd2df7afb6,0xbe2dfbb7af1c1df9,0xdf7f2df3bbe92df5,0xdfcd3dffe2df03a2,0xbb3ce2df1e1df0e1,0xf1f2df8e2df0f2df,0xfde2df6f2df39e2d,0x50602df841df2f2d,0xbb32e1dfdd3df010,0xf2df13ae2df3f2df,0xdf5f2df37f2df138,0xffd4f2dfee2df702,0x06cf0dfcf0dfa72d,0x403ed3df99b30303,0x404393df041a3df0,0xc303df0404403df0,0xb764df00b574df0a,0x00b00b00b334df00,0x4df0620b00b303df,0x3df065b05b05b340,0xfb03df5e03df06f0,164]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_2 : List (List Nat) := [[Kl,Je,Jb,Jc,Jd,Jh,Ja],[Kl,Je,Jb,Jc,Jd,Ja,Ju],[Kl,Je,Jb,Jc,Jd,Ja,Jo],[Kl,Je,Jb,Jc,Jd,Ja,Jp],[Ky,Je,Jb,Jc,Jg,Jd,Ja],[J7,Je,Jb,Jc,Jg,Jd,Ja],[J7,Je,Jb,Jc,Jd,Jh,Ja],[J7,Je,Jb,Jc,Jd,Ja,Ju],[J7,Je,Jb,Jc,Jd,Ja,Jo],[J7,Je,Jb,Jc,Jd,Ja,Jp],[Kz,Je,Jb,Jc,Jd,Jh,Ja],[K3,Je,Jb,Jc,Jd,Ja,Jo],[K4,Je,Jb,Jc,Jd,Ja,Jp],[Qm,Je,Jb,Jc,Jd,Ja],[Je,Qn,Jb,Jc,Jd,Ja],[Je,Xn,Jb,Jc,Jd,Ja],[Je,Xn,Jb,Jd,Ja],[Je,Yd,Jb,Jc,Jd,Ja],[Je,Yd,Jb,Jc,Ja],[Je,Kt,Jc,Jg,Jd,Ja],[Je,Va,Jb,Jc,Jd,Ja],[Je,K6,Jc,Jd,Jh,Ja],[Je,Jb,QC,Jc,Jd,Ja],[Je,Jb,QD,Jc,Jd,Ja],[Je,Jb,JB,Jc,Jd,Ja],[Je,Jb,QU,Jc,Jd,Ja],[Je,Jb,JA,Jc,Jd,Ja],[Je,Jb,Kw,Jc,Jd,Ja],[Je,Jb,Kx,Jc,Jd,Ja],[Je,Jb,J2,Ji,Jc,Jd,Ja],[Je,Jb,J2,Jc,Jd,Jm,Ja],[Je,Jb,J2,Jc,Jd,Ja,Jo],[Je,Jb,J2,Jc,Jd,Ja,Jp],[Je,Jb,Ji,Jc,Jk,Jd,Ja],[Je,Jb,Ji,Jc,Jg,Jd,Ja],[Je,Jb,Ji,Jc,Jd,Jh,Ja],[Je,Jb,Ji,Jc,Jd,Ja],[Je,Jb,Ji,Jc,Jd,Ja,Jf],[Je,Jb,Ji,Jc,Jd,Ja,Ju],[Je,Jb,Ji,Jc,Jd,Ja,Jq],[Je,Jb,Ji,Jc,Jd,Ja,Jo],[Je,Jb,Ji,Jc,Jd,Ja,Jp],[Je,Jb,Ji,Jc,Jh,Ja],[Je,Jb,Ji,Jc,Jm,Ja],[Je,Jb,Ji,Jg,Jd,Ja],[Je,Jb,Ji,Jd,Jm,Ja],[Je,Jb,Ji,Jm,Ja],[Je,Jb,Xy,Jc,Jd,Ja],[Je,Jb,Xy,Jd,Ja],[Je,Jb,VR,Jc,Jd,Ja],[Je,Jb,J8,Jc,Jd,Jh,Ja],[Je,Jb,J8,Jc,Jd,Ja],[Je,Jb,Yv,Jc,Jd,Ja],[Je,Jb,0xf0f03030f0f03030,Jc,Jd,Ja],[Je,Jb,Jw,Jc,Jd,Ja],[Je,Jb,Kd,Jc,Jd,Ja],[Je,Jb,Kd,Jc,Jd,Ja,Jp],[Je,Jb,Jc,J9,Jd,Ja],[Je,Jb,Jc,0xf0f0fff0f0f0fff0,Jd,Ja],[Je,Jb,Jc,Kr,Jd,Ja],[Je,Jb,Jc,Vh,Jd,Ja],[Je,Jb,Jc,Vh,Ja],[Je,Jb,Jc,KR,Jd,Ja],[Je,Jb,Jc,KG,Jd,Ja],[Je,Jb,Jc,Vk,Jd,Ja],[Je,Jb,Jc,VV,Jd,Ja],[Je,Jb,Jc,KE,Jg,Jd,Ja],[Je,Jb,Jc,KE,Jd,Jh,Ja],[Je,Jb,Jc,KE,Jd,Ja,Ju],[Je,Jb,Jc,KE,Jd,Ja,Jo],[Je,Jb,Jc,KE,Jd,Ja,Jp],[Je,Jb,Jc,J4,Jg,Jd,Ja],[Je,Jb,Jc,J4,Jd,Ja],[Je,Jb,Jc,Jk,Jd,Ja],[Je,Jb,Jc,0xfcf0fcf0fcf0fcf0,Jd,Ja],[Je,Jb,Jc,Jg,Vm,Jd,Ja],[Je,Jb,Jc,Jg,Jd,KI,Ja],[Je,Jb,Jc,Jg,Jd,Jh,Ja],[Je,Jb,Jc,Jg,Jd,Jm,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_2 : LevelN true s8_T 7 s8_d_7_2 := levelStep_fast (nl := 1206) (nx := s8_x_6) (decHints s8_P 1682 [0x4df0e84df60b25df,0xdf0134df1043df96,0x6b3a24df343df243,0x6013df0606b06b60,0xdfc03df50d03df60,0xfa14df5f84df6401,0x651d5e44df1df33d,0x05013dff03df6565,0x01d0c03df1db03df,0x505930df503873df,0xd2dfb03df6e03df0,0xa64df03973df0506,0x3df5a54df15143df,0x6d03df050443df54,0x6201d08e2dfc03df,0x263504df5b020f5b,0x713df065b65b65b6,0x802df313df813df6,0x413df09d0df613df,0x7e0df513df5191df,0x3df774df0094df60,0xdf933df0b04df273,0x05b65b63604dfa33,0xc13df06d13df065b,0x060618e0df913df5,0x606b06b06b3b24df,0x50b13df606e13df0,0x194df6501dfa13df,0xffc56633dffd3df5,0x3df656565fc5f44d,0xfc913df05e13dfd1,0x03c73df0fc0a13df,0x54df25833df874df,0xf050d33dfe33df55,0x07d2df913df6c13d,0x5830df503d73df05,0xdfa13df6b13df050,0x0e3df6b610fc09e2,0x6166b63c24df6b60,0x23df0323df66b66b,0x023df0c6ff13df64,0xdf0df223df6b42df,0xe73df601df123df5,0xdc0b14df5930df03,0xb23dfdc5dc52dc50,0xd2df923df8b4a2df,0x3df0505cbfc23df8,0xf53f73df52c1dfa2,0x10d50d500d301e3d,0xfbb3b2df033df0d5,0xdf133dfae2dfe23d,0x05b72dff23dfa902,0x4df03083df01b9fc,0x3b733df01b01b384,0xb01b833df05633df,0x44df03883df01b01,0x5f33df4b043df039,0x3036303036143df0,0x3df0303036303036,0x4df020303203df10,0x03a44df03353dfbe,0xdf03743df08643df,0xf0520303003dfff2,0x884df3020305503d,0x0131df96f034df20,0x0305603df0510303,0xfa04df1030984df3,0xf3b3030de1dfce1d,0x3df05703df05e43d,0x53df0892fde4df55,0x8f8a84df153df080,0x53df087fb84df803,0x7f19fcc253df0830,0xc0dfb44df653df82,0xfe02dff43df006f8,0x3df836f953df753d,0x3863df0f4df08085,0xf03c44df07163df0,0x3df05363df4b263d,0x1f1f4dfa63df0590,0xdf7c84df563df079,0x84df707663df06e1,0xf42dfcc763dfd3fd,0x3df7073663df035f,0xdf044f16fd44dfb6,0x63df7c63dfdbf463,0x6561b7daf0e63dfd,0x3df0f84dfe84df60,0x55bf231df134df67,0x4af54fe44df773df,0x1b50973df5873df0,0x0194df60094df656,0x1df69fb04dfa73df,0xdff44dfb73df56cf,0x3df5c73df05affc0,0xdf09b99b509b50d7,0x049b9409b509b294,0x600b183df03483df,0x1acad10acad0acad,0x683df783df183df0,0xb58b58b58b4583df,0x3df58b58b58b5028,0x1df583df03098f78,0xbb5bb5bb5bb5bb7c,0xdf683df5bb5bb510,0x03082df583dfa212,0xdf2f1df046f4df04,0x4dfb83dfa94df2a3,0xf04021f394df7b59,0xdf45f2a3df041f3d,0x83df462fb83df3a3,0xe3df7f4df0fd0dfe,0x83df0403038a4dfc,0xdfe3f694df794dfc,0xf04704df9f1df8f1,0x04aa3df412dfea3d,0x0dff83df4d93df02,0x4dfee3df9f4df09e,0xc94df5a3df0303aa,0xf492dff3f894df04,0x3b3df03d24df592d,0x3df09b01b3df1d6f,0xf00c0faf093df4a9,0x2f45f0303ba4dfb9,0x069096b3df00c046,0xa4df0f3df9050605,0xb793df8a3df0303c,0x0264df0c06c2df99,0xfa7b3df0b92df905,0x5659b5b1df90f62d,0xdfda4df394df4094,0x4df894dfd94df694,0x3df47312df8e4f99,0xc93df4040854dfe8,0x2dfe4f8b3df0b3df,0x40093df40f83df31,0xdf1f3df0af4df0c0,0xf9a3df3f1df04ea4,0x03d2dfe83df4893d,0xc9b3df04e12dffbf,0x0303fa4df2f3df00,0xf83df4993dfaa3df,0xf0eb00c0eb0bd2df,0xdf4f3df00c04ab3d,0x93dfca3df03031b4,0xcfb0de2df093df4a,0x609b94bb3df0fb00,0x793dff13df493df0,0xdfb83df4a1fbf4df,0xfc83df03fe1df594,0xf4e94df794dfda3d,0x994df45a2df07e1d,0xf292dff4fd6f0c5f,0xdf893df692df392d,0x3df593df0426fc64,0x52df2bfdb3df5cd9,0x93df4993df152df0,0xfea3dfcf4df086fb,0xfc93df2d93df5e1d,0x3dfe64df892df003,0xf4a3df0609b21cab,0x0fdf4df8a3df313d,0xf1dfa94df2a3df41,0x4dfda3df5a3df030,0xdf0b21df4e94dfc9,0xf1df97fd94df44b2,0x12df0af1df7f1df6,0xf74df9a3df622df4,0xffa3df6a3df0464f,0xfbcf29fdb3df1b3d,0xfae0dfba3df49d1d,0xb3dfef4df040ca3d,0xb3df11b3df921df3,0xf484df992df011f0,0x03df183df01cbb3d,0x1c50fff4df7b3df3,0xee1dfb94df3a3df0,0xfdb3df5b3df1f1df,0x8b3df1ceb2df811d,0xdfa92df792df077f,0x3df1c74f684df9b3,0x3f94df030301c0cb,0x01b30f94df303030,0xdf9b3c3df035f3df,0xdf0503254df052c3,0x303aa4dfee3df205,0x4df041a4df6c3df0,0xf352df0362f04f0a,0xf1651df03e24df35,0x3df405c3df408c3d,0xb9f305df0901df4c,0xdf047c3df03ba4df,0x3df0eb0601b03354,0xeb0eb08bc3df03af,0xb0301b3030303030,0xabcc3df03bf3df01,0x00c0930df0930df0,0xdf03033b4dfff3df,0xf00c0304ec3df0d3,0xf004df00c00c3d3d,0x3df1d3df03034b4d,0x030ee2dfdc3df4fc,0x00c4d3df0fb00cfb,0x2a4df360402d3df1,0x751df2e93dfa83df,0x4df20fb3df3122df,0xb030281df181df23,0xb0db00b03a04df0d,0x8f074dff93df036d,0x7fccfcc203222dfb,0x3033a4df03030302,0xfb05df0303a4df30,0x0a3df00b03cc274d,0xdf03454df03374df,0x574df1a3df036ad3,0x4df203322df461df,0x4df01b30681dfa33,0xfd3dfac03b04df77,0x1b03554df874df02,0xf9b3e3df03c04df0,0x06503654df052e3d,0x206206202065b65b,0x64a4df0606b06020,0x6b06b981df3e3df0,0x205e3df850df06b0,0xf25656a01df4e3df,0xdf202064a4df850d,0x850df53881df52e3,0x020850df4e3df050,0xc020cd2df2602025,0x3df05050505dc30d,0x0500f2df4e3df65e,0x3df04d05df020505,0x6e3df03038a4dfce,0x45f14f5a4df6a4df,0xf39f974df422df04,0xf49e3df02804df27,0xfe05df0be0df7e3d,0x048e3df03ba4dfb9,0x40294df9b03754df,0x3df05de3df0403df,0x1ff05df0f3df0511,0xf48a4dfce3df07bb,0x4aa4dfee3df08e1d,0xafda4df47b0c21df,0x3df0403ce3df07b0,0x3df4043ee3df042f,0xfd7f0e0df854df3f,0x6303030307b04f3d,0x265b4df065b65b62,0x20b91df2024a3df6,0xf6065b65b06fa1df,0xf842df3c3df07b4d,0x0dfc14df105bd74d,0x3df303036205b0ee,0xfa8fda3df5a3dfc8,0x27c3df6c3df0522d,0x3df3e52dfd52df20,0xcfa91df18e3df06e,0x2b9fee3dfce3df0e,0xf020200b02030cc1,0x1df0202622dfea3d,137979806234]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_3 : List (List Nat) := [[Je,Jb,Jc,Jg,Jd,Jv,Ja],[Je,Jb,Jc,Jg,Jd,Ja],[Je,Jb,Jc,Jg,Jd,Ja,Jf],[Je,Jb,Jc,Jg,Jd,Ja,Jo],[Je,Jb,Jc,Jg,Jd,Ja,JK],[Je,Jb,Jc,Jg,Jd,Ja,Jp],[Je,Jb,Jc,YH,Jd,Ja],[Je,Jb,Jc,0xff003300ff003300,Jd,Ja],[Je,Jb,Jc,Jx,Jd,Ja],[Je,Jb,Jc,Ke,Jd,Ja],[Je,Jb,Jc,Ke,Jd,Ja,Jo],[Je,Jb,Jc,Jd,Ka,Ja],[Je,Jb,Jc,Jd,0xff00fff0ff00fff0,Ja],[Je,Jb,Jc,Jd,Ks,Ja],[Je,Jb,Jc,Jd,Qa,Ja],[Je,Jb,Jc,Jd,KS,Ja],[Je,Jb,Jc,Jd,Vn,Ja],[Je,Jb,Jc,Jd,KI,Jh,Ja],[Je,Jb,Jc,Jd,KI,Ja,Ju],[Je,Jb,Jc,Jd,KI,Ja,Jo],[Je,Jb,Jc,Jd,KI,Ja,Jp],[Je,Jb,Jc,Jd,0xffc0ffc0ffc0ffc0,Ja],[Je,Jb,Jc,Jd,Jh,Vp,Ja],[Je,Jb,Jc,Jd,Jh,Jm,Ja],[Je,Jb,Jc,Jd,Jh,Jv,Ja],[Je,Jb,Jc,Jd,Jh,Ja],[Je,Jb,Jc,Jd,Jh,Ja,Jf],[Je,Jb,Jc,Jd,Jh,Ja,Jo],[Je,Jb,Jc,Jd,Jh,Ja,Jp],[Je,Jb,Jc,Jd,Jh,Ja,JL],[Je,Jb,Jc,Jd,Jm,Jv,Ja],[Je,Jb,Jc,Jd,Jm,Ja],[Je,Jb,Jc,Jd,Jm,Ja,Jf],[Je,Jb,Jc,Jd,Jm,Ja,Ju],[Je,Jb,Jc,Jd,Jm,Ja,Jo],[Je,Jb,Jc,Jd,Jm,Ja,Jp],[Je,Jb,Jc,Jd,Jm,Ja,Ko],[Je,Jb,Jc,Jd,Jv,Ja],[Je,Jb,Jc,Jd,Ja,JQ],[Je,Jb,Jc,Jd,Ja,JR],[Je,Jb,Jc,Jd,Ja,Kh],[Je,Jb,Jc,Jd,Ja,Ki],[Je,Jb,Jc,Jd,Ja,Vt],[Je,Jb,Jc,Jd,Ja,Vu],[Je,Jb,Jc,Jd,Ja,Jq],[Je,Jb,Jc,Jd,Ja,Jo,Vx],[Je,Jb,Jc,Jd,Ja,Jo,JK],[Je,Jb,Jc,Jd,Ja,Jo,Ko],[Je,Jb,Jc,Jd,Ja,JK],[Je,Jb,Jc,Jd,Ja,Jp,Vz],[Je,Jb,Jc,Jd,Ja,Jp,JL],[Je,Jb,Jc,Jd,Ja,Jp,Ko],[Je,Jb,Jc,Jd,Ja,JL],[Je,Jb,Jc,Jd,Ja,Ko],[Je,Jb,Jc,Ks,Ja],[Je,Jb,Jc,KS,Ja],[Je,Jb,Jc,Jh,Ja,Jp],[Je,Jb,Jc,Jm,Ja,Jp],[Je,Jb,Kr,Jd,Ja],[Je,Jb,KG,Jd,Ja],[Je,Jb,Jg,Jd,Ja,Jo],[Je,Jb,Jd,Jm,Ja,Jo],[Je,Ji,Jc,Jk,Jd,Ja],[Je,Jc,Jk,Jd,Ja],[Je,Jc,Jg,Jd,Jh,Ja],[Je,Jc,Jg,Jd,Ja,Ju],[Je,Jc,Jd,Jh,Ja,Ju],[QA,Jb,Jc,Jd,Ja],[JS,Jb,Jc,Jd,Ja],[QB,Jb,Jc,Jd,Ja],[JT,Jb,Jc,Jd,Ja],[Jb,Ji,Jc,Jd,Ja,Jf],[Jb,Jw,Jc,Jd,Ja,Jf],[Jb,Jc,Jg,Jd,Ja,Jf],[Jb,Jc,Jx,Jd,Ja,Jf],[Jb,Jc,Jd,Jh,Ja,Jf],[Jb,Jc,Jd,Jm,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_3 : LevelN true s8_T 7 s8_d_7_3 := levelStep_fast (nl := 1206) (nx := s8_x_6) (decHints s8_P 1899 [0xb20413df2acb25df,0xd21df9b4df020b25,0xe52dffa3df6a3df2,0xf202a1df129e3df0,0xf45f0ab4df303639,0x027f39fcc203622d,0x65b65b65b65b6263,0xa3df63bb4df0365b,0x2cc3df5b03722df8,0xdcf534df0172df5b,0x8f3dffe0dfce0df3,0x0ed1df5b29f3df5b,0x0e03df28b6b1df5b,0xdfaa2df035b20352,0xfaa3df4e2df23cb4,0xf2dbe91df2013fc8,0x3df28b8c1df2039a,0x3db4df23245b2051,0xe3df3ba3df4e2df2,0xf203e7f23f91df27,0x5b05b03505bb5d1d,0x4df3c4dfeb4df303,0x2df2ca3df2c4df1c,0xdf1d3df03922df82,0x582df682df2020d3,0x3ad1df02f64df120,0x3dfcf3dfaafde0df,0xbdb54df12df3dfef,0x2031e1df2e1df2cd,0xdfa74df0fb0601b0,0x03030fb030703124,0x224df01b0301b303,0x0830df0cbd04df03,0x4df624dfb74df00c,0xdf00cf04df03035c,0xdfc74df00c00c084,0x14df03036c4df724,0xb00cdd2dfe04df40,0x0ceb00c04184df0e,0xf6b4df360114df20,0xfb51df1193dfd83d,0x234df10eb3df712d,0x0db03142df042df0,0xf036db00b03034df,0x12df07f364df293d,0x0335f252dfebcc1a,0x0b03cc564dfa15df,0x4df284df032b3df0,0x393df0365954df66,0x1b12dfd51df764df,0xdf01b3a9f90334df,0x14dfac03134df964,0x603a54dfa64df01a,0x65616160106106b0,0xf2c3df56167b4df5,0x106e9fc14df0742d,0x5050e9f0e9f5e9f0,0xdfc14df6050d74df,0x1501050505010fd2,0xd0e9f01f2df16010,0xb6303030e9f0d300,0xdf108b4df66b6166,0x2df6b0452df10493,0x010100b010101696,0xf4f10f52df13b3df,0x0023df1ac103cc10,0x0b9e1df9b4df16b1,0xc3df105c593df101,0xecf352df062df128,0xf62f030ab4df3610,0x6335f352df0cc1f4,0x6b66b66b6166b66b,0xf793df630bb4df36,0xb652df534df0f51d,0x1d04df6b03072df6,0x1dfb01df37b1df6b,0xb1024df6bf14dfd0,0x06b035058b121df6,0xf30bc4dfcb4df36b,0xf1993df9c4df8c4d,0x0584df120e8f061d,0xdf014df0303242f1,0xf3bc1df59f101f04,0x24df324df0bfc01d,0x72fb54df21424df5,0xb0421df521df1d0f,0xf6b103510b13df1b,0x2df139b2df03eb4d,0xdf10c12dfa93df6f,0x1db66f182df10752,0x0123df1bb03f01df,0xdf131313fb4df6b1,0x2df4c3dfb93df6f2,0x011df13e82df1085,0x9f5b3df010101015,0x31a1df05ff52df19,0xb3df00b03cc0db01,0xad600b0ad0db0db6,0xdac0534df0b0ad60,0xb0db7b3df09c2dfa,0xac911dfad050db0d,0xf10b120b0ad0b565,0x0b3dfc93df0bac4d,0xdf7a22df17f8b3df,0x010b17f82020ba22,0x0b00b0b54df0b10b,0x00e2df20b0202020,0x5f202eb11cfab3df,0xb010101030db0db2,0x2dfbb3df02f2df10,0xdb0db0782df101c2,0x1af2df20b0101030,0x025f1782df2cb3df,0x05523df0510ac10b,0x020b5d225df534df,0x3df024fac4df0b01,0xf05fdb3df1b3dfd9,0x584df062df35f299,0x64df2a1df27f184f,0x711dfb54df1376ff,0x34df0eb08283df03,0x8516f9f0325df1b7,0x2df0b64df10204df,0x4df834df8a5feb5b,0xdfd64df02c2df1b4,0xd54dfeb0eb0ebd12,0x0fb07383df0ebdb1,0x73f0425df1bc34df,0x6a2df0e74df20526,0x4df7b5ffb07824df,0xdf03c2df2d44dfd3,0x2f54dffb861df384,0x4df303070fb0fbdb,0xf05144df0525df06,0x030300c4df35623d,0xb1df954df244df03,0xdf164df3030b1df1,0x723df05444df0625,0x44df030307c4df35,0xa62dfb62df454df5,0x51bdc5dc5dc50303,0xba24df0404df8bdc,0x1d0dc053e44df508,0x50d50d50a54df5dc,0xf0604dfbb0d51b0d,0x053f44df50bbb24d,0x0fc0dfc050554df5,0xdf264df0c04483df,0x823df05054df0725,0x2df0f74df704df45,0xdf04c64dfd24df7a,0xdf854df154df46b2,0xdfe64df04d2df5d2,0xe12dffbf684df484,0xc20400c00c00c00c,0xdf28b8a2df25dc5d,0x0df0cf7e2df231e2,0x214df509c1df2043,0xf28b304d1df3d1df,0xdf28c4df3520923d,0xf2e04df3d8f235e2,0x239af7d1df20ac1d,0x9a2df2520a23df20,0x1cf2df232e2df20b,0xc1df21114df20fb2,0xf8bb03df28b02ebe,0x8b528b3913dfc14d,0xe2df9c4df35d23df,0x314df3f6f2f83df5,0x1df8d1df0b54df20,0xdf150d150de7f36d,0x2df133f2df1bb7b2,0x10282df10f12df9f,0xfd82dfc82df5d3df,0x10e23df1bb30530d,0xf137f2df131c4df5,0x10382dfdc3df022d,0x1013f01df14092df,0x0b8b2df1510f23df,0x102df2df134f2df1,0xb1fb882df122d3df,0xf1c03df4e3dfbb0e,0x233dfbb51bb3a13d,0x93df7f2df2c4df35,0xf106d3df3912df10,0x3f82df192df0b54d,0xdb00b583df0011df,0xb010205333df0510,0x2dfef2df3b54df10,0xdfeb1882dffb20bf,0x464df293df360ec1,0xf1c3df36a52df07f,0xbb642df621df864d,0x223df1d03df5e3df,0x3c4df3033df61bb3,0x15c3df8f2df9b2df,0x3c52dfb52dff64df,0x2df2d1ec3dffc3df,0x83df066f111df348,0x020133df10db00b6,0xf10bfb2df0f64df1,0xf0dbc22dffb05f2d,0x82df2023d3df4d3d,0x93df3600b0db0db9,0x222df4a1df174dff,0x81df674df474df36,0x8b613df28b3e1df7,0xf628b3c13dfd74df,0xfbc4dfaa2df3b23d,0xf584df2974df6e2d,0xf3f0df36a1df5a1d,0xc1dfdd2b74dfc74d,0xdb00b783df013f3f,0x584df1010c23df20,0xb03e2df20b0c2df0,0x84df184df0db1cfe,0xb0db0db0d1df1010,0xdf032f1df825df00,0xb94dfa94df07bea4,0xe0df494df7b594df,0xa4df213df9a4df02,0xa4df07ba2f925dfc,0xdf07bfa4df8e1df8,0xf0b4df7bc21dfaa4,0x06067b01b4df3e0d,0xdf0606713df5b4df,0x5dfbb4df323df8b4,0x94df794df0383fa2,0x032df171dfe94dfc,0xf162df9b4df1a4df,0x4fbc4dfcb4df462d,0xfcf9b4df6a4df039,0xf8a4df7a4df9a1df,0xf39b4dfba4dfaa4d,0xf0dfbaf9c4dfdb4d,0x3eaf03c4dfeb4df6,0xf211df2c4dffb4df,0x813df2f03df6261b,0x94df3d13df7b4df6,0x3132df2cf2d94df6,0x1dfac4df25a4df30,0xf305f0df3aa1df8a,0x1013df4a4df62c4d,0x4df3423df1e13df6,0xf22df3cf1994df89,0xf262dfac4df0a4df,0x11df309c4df3362d,0xf1d4df0d4df36404,0x4df093f1b232df4c,0x54bf5d4dfae1df4d,0xf58d4df0a7f7d4df,0x4dfdd4df36509d4d,0x0b2f1b332df5cfed,0xf3e4dfbe1df2e4df,0xe4df034f5e4df552,0xf6f4df4507e4df56,0xdf925df825dff05d,0x7f4df4f92df935f1,0xf4df4ba2dfadf4df,0xaf0cab2df0bf4df9,0xdf0eb6cfcc2dfa41,0x25dfaf4df0cfb832,0xc92df95054f4df97,0xff4dfef4dfcf4df0,0x5f4dfa0c832df6cf,0x1df8f4df90c272df,0x0215df405dfab08b,0xb705df505df2a2df,0xf0605dfabca2dfaa,0xf0dc2df1b2af930d,0x42df6bf125df4f4d,0xdf0372df1b930df2,0xf1b930df932df5f4,0x9b1df1b930df372d,0x25dfea2dfea2df30,0xf2df4df7f4df3afa,0xf505df3e32dfa71d,0x05df672df25b705d,0xda1df225dfe05dfd,0xff7fcaf3bd1df49f,0xd1df25b115df015d,0xb6ab1df5b315df3f,0xdf415dfcb0315dfc,0xdf515df1b2df0e15,0x830dfbb2df0cb615,0x4f4df0fc2df1bd5f,0xfdf1df381df025df,0xdf1b830df7cf8f4d,0xfbb1df1b830df472,0x5df30bb1df1b830d,0xfe5fdb2dfdb2dfa2,0x2df8cf1bf4df9f4d,0x25df305df205dfb3,0xf3862df762dfb4f2,0x15df3572df6b605d,0xf3cb1df16b615df5,0xdfc15df611df511d,0x30102063bf16bd15,0xfdb1c2df03225df1,0xf4df01d2dfad0bb7,0x3f15fff4dfef4dfc,0xfeb02ad0db33ffb3,0xf15df0db1ad0db15,2703094189]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (((s8_d_7_0 ++ s8_d_7_1) ++ s8_d_7_2) ++ s8_d_7_3)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append (LevelN_append (LevelN_append s8_l_7_0 s8_l_7_1) s8_l_7_2) s8_l_7_3)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 316 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[JZ,Jb,Jc,Jd,Ja],[Jj,Je,Jb,Jc,Jd,Ja],[Kb,Je,Jb,Jc,Jd,Ja],[Kc,Je,Jb,Jc,Jd,Ja],[Kg,Je,Jb,Jc,Jd,Ja],[Jn,Je,Jb,Jc,Jd,Ja],[J6,Je,Jb,Jc,Jd,Ja],[Jl,Je,Jb,Jc,Jd,Ja],[JJ,Je,Jb,Jc,Jd,Ja],[JF,Je,Jb,Jc,Jd,Ja],[Ql,Je,Jb,Jc,Jd,Ja],[Kl,Je,Jb,Jc,Jd,Ja],[J7,Je,Jb,Jc,Jd,Ja],[Je,Kt,Jb,Jc,Jd,Ja],[Je,K6,Jb,Jc,Jd,Ja],[Je,Jb,J2,Jc,Jd,Ja],[Je,Jb,Ji,Jc,Jd,Ja],[Je,Jb,Jc,KE,Jd,Ja],[Je,Jb,Jc,Jg,Jd,Ja],[Je,Jb,Jc,Jd,KI,Ja],[Je,Jb,Jc,Jd,Jh,Ja],[Je,Jb,Jc,Jd,Jm,Ja],[Je,Jb,Jc,Jd,Ja,Jf],[Je,Jb,Jc,Jd,Ja,Ju],[Je,Jb,Jc,Jd,Ja,Jo],[Je,Jb,Jc,Jd,Ja,Jp],[Jb,Jc,Jd,Ja,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 316) (nx := s8_x_7) (decHints s8_P 908 [0xfddd0f66d9c1b1df,0x00fe0f72f6d51f63,0x8f09fcbfe41df69d,0x1f82f71f81f366dd,0x01b060f9f73f57f6,0xbd0b21dfa1f3601b,0xd6d0cf4d2cff0f03,0xa2f50f36d0310f05,0x2f83f0303b1f91f0,0x3601b01b0605d6d9,0xf0f03cd0c21df67f,0x0e1f6dc6f2df41df,0xfc2f065f36d03d1f,0xdc1f80f0360f0370,0x051df39cfcf6e1f6,0xf541df441dfe91df,0xff2f32f95f36d71d,0x1b2af06022f12f85,0x309ca5f01b08a1df,0x3b5f02f0d21df87f,0x3381df34f58f21f0,0x3f0eb4d0a81df97f,0x0eb00fd5f04f77fd,0xf12fa7ff3f90fe3f,0x4f21f073f14feb11,0x92f1af0af03fc3f3,0x9c9a1df6eb024feb,0x8fa91df171dfc8f3,0xc0df26f4af36dbf8,0x0df06054f90f5aff,0xc7f01b0aa1df1b7e,0x44f052f9d0df309c,0x13f381dfa4f037af,0xd0b81dffd0df358f,0xe0df6d0df36f0fb2,0x3f84f0fb9d8e0df0,0xffb22f94f6af54f2,0xfc3fa4f13f0f9fd7,0x6f3e0dffb2e0df03,0xf61b01b06fbc1f04,0xf3cf9af0c8f56faa,0xd09cf5f0df34bf02,0xbf0df6f0df06063b,0xf0df4af56faaf3dd,0x08fcaf6afe7f0303,0x1b01b0630f7f391f,0x9af0d71dffaf76f6,0x01df3921df44f98f,0x0606063cd0d81df2,0xf3066f351f86f18f,0xf11fdaf032ffaf76,0x0601df501df3401d,0xff91dfe4f31b360f,0x91df4cf521df421d,0x1df36721df621dfb,0xf1b6d0df77f1bf21,0x1dfc4f471df1b696,0xb9c1b9c1b9c1b3e8,0x6511df0411df69c1,0xf5711df05611df60,0x1b3131df1b50811d,0xc1b3acf1b63bfd6f,0xdf69c1b9c1b9c1b9,0x52bf606b11df0a11,0xfbaf3650b4f542f0,0xdf3630d4f111df6c,0x3038feafcf0dff51,0x61b61b61b61b61b6,0xf5bf231df361b31b,0x531df10f6bf36fd3,0x06211df231df0d1f,0xba1df68f01b0601b,0xff4f631df300c72f,0xf74f64f3a1df2a1d,0xdfabf7bf9af04d0d,0xff2f78f48fe7ffc0,0x5f21f061fa6f0cda,0x091df8bf38af13fc,0xfbbf041df00cf0f0,0xf0c9bf13f21f341d,0xc1b9c1b9c0c0e31d,0xdf0df1b30751df69,0x5f6f065e6f60a8f6,0x93f1b3b7f651df1b,0x1df751df65b51df0,0xb911df61b061df41,0xf661dfa11df17f61,0x6faafd4f3d0fda1d,0x1df05f56fbafaaf5,0x71f5a1df66f95f4a,0xf84fe3fb8fabf7bf,0x7fa2f50fecfebf23,0x981df461dfd51df0,0x61df44f16fe5f3af,0xffbfa3fb2f491df8,0x17f69c1b9c1b9c65,0x901df1b306571df0,0xf1b641df05671df6,0x871df0655cf09e0d,0x511dfa8f6d2f1b35,0xba71dfb11df571df,0x1dfe71df61b28f61,0x6f4a1df05f363ffa,0xffaf76f38f3f0df2,0x82f6a1dffafeaf76,0xfa7ff3f7cf78f48f,0xfc71df841dfb6f94,0xfae0df02f01f981d,0x27f15fb1f8cfbe0d,0x5fccf181df70fc2f,0x01b061bf5bf0b3f7,0xf0b1df481df01b06,0x5f7cf5afb8f0dbe0,0x0e2f981df281df38,0x057f581dfdba01df,0x34f341dfbbf041df,0xdf681dfa4f8afa4f,0xf34fc5f0db83f1a1,0x81dfdb80fdcf781d,0x39c1b3dbf1f039f8,0x1b9c1b9c1b9c1b9c,0x1df6f0df661df39c,0xb01df1b366d18fe7,0x0e0df04f481df68f,0x6dce0dfb41df1b6d,0x11dfe6f6f5fe8f1b,0xdf361b32bf671df6,0x581dfa6f6a1df5a1,0xccfbd491dfd7f14f,0x1dff6fdc3dc6bfcd,0x91dfdc6d42f5cf71,0xebf31b021dfdc1b1,0x01df8cf08fcafecf,0xdf0bf491df291df4,0x1a1df681df9bfd01,0xf5d6d2e0df1af0af,0x41f39f391df1cff8,0x31df0d5d06fa0f2d,0xdf811dfb51df0d35,0xd1b19f0d6db4f871,0xff7ffbf31b121df0,0xf601df501df27f15,0xff01df011dfccf29,0xf24fdcf781dfe31d,0xdfd41df6d46f3e0d,0x0df4dfd39fbcfc41,0xdf3e1fe1fee0dffe,0x86ffa1dfbf0dfda1,0x1dfc01df1b381f6d,0xd8e0dfd5f0b1dfba,0xf6dde0df1bca1df6,0x000009c8c0df1b49]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
def s8_x_8 := toC16 s8_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_8 : 27 = s8_d_8.length := rfl
def s8_d_9 : List (List Nat) := [[Je,Jb,Jc,Jd,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_9 : LevelN true s8_T 9 s8_d_9 := levelStep_fast (nl := 27) (nx := s8_x_8) (decHints s8_P 30 [0x0f57f72ff9f9cb1f,0xd4d50f92f63f82fd,0xf73fdd00f71fe0f6,0xf61ffd91f51fbd81,0x1f10f2da1f9dcdf0,4]) s8_cfg s8_l_8 s8_n_8 rfl (by decide +kernel)
def s8_x_9 := toC16 s8_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_9 : 1 = s8_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 10 := lowSearch s8_B s8_l_9 (by decide +kernel)

def stop_T : Nat := 0x010501054d05eca0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,10,[4,3,0,2,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,10,[4,3,0,2,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,10,11,13,14,15,16,18,24,26,27,30,32,34,40,48,50,56],[0,1,2,3,4,6,8,9,12,17,19,20,21,22,23,25,28,29,31,33,35,36,37,38,39,41,42,43,44,45,46,47,49,51,52,53,54,55,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,1024,2048,8192,16384,32768,65536,262144,16777216,67108864,134217728,1073741824,4294967296,17179869184,1099511627776,281474976710656,1125899906842624,72057594037927936]
def stop_QM : List Nat := [1,2,4,8,16,64,256,512,4096,131072,524288,1048576,2097152,4194304,8388608,33554432,268435456,536870912,2147483648,8589934592,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 35184372088831 19 45 35184372088832 (ofL [35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824,32768,35184372088833,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_10 : List (List Nat) := [[Je,Jb,Jc,Jd,Ja,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [1]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18373277982509372255
def wit : Circuit := ⟨[⟨.and, [0,2]⟩,⟨.or, [6,5]⟩,⟨.or, [0,2]⟩,⟨.and, [1,3]⟩,⟨.or, [6,9]⟩,⟨.or, [4,5]⟩,⟨.and, [7,11]⟩,⟨.not, [11]⟩,⟨.or, [9,13]⟩,⟨.not, [10]⟩,⟨.or, [15,12]⟩,⟨.or, [14,8]⟩,⟨.and, [16,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 17) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133817__k13

theorem PEqualNP.Outside.V_meta_133817__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277982509372255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277982509372255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133817__k13.upper, PEqualNP.Outside.V_meta_133817__k13.lower⟩
