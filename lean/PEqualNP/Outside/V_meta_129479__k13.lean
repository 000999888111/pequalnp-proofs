import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129479__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem inv_inv {R} (a : Wire R) : inv (inv a) = a := by
  funext r
  simp [inv]
theorem constant_inv {R} {a : Wire R} (h : Constant (inv a)) : Constant a := by
  obtain ⟨b,hb⟩ := h
  refine ⟨!b,?_⟩
  rw [←inv_inv a,hb]
  rfl
theorem available_inv {R} {pool : List (Wire R)} {a : Wire R} (h : Available true pool (inv a)) :
    Available true pool a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (constant_inv h))
  · rw [inv_inv] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact fun hc => observe_proper b'.prop (constant_inv hc)
  · rw [obs]
    exact fun p bank hp ha => hL p bank hp (available_inv ha)

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP

def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w5:=0xffccffccffccffccffccffccffccffcc
def w6:=0xffff0000ffff0000ffff0000ffff0000
def w7:=0x50505050505050505050505050505050
def w8:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w9:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w10:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w11:=0xeecceecceecceecceecceecceecceecc
def w12:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w13:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w14:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w15:=0xecececececececececececececececec
def w16:=0x50f050f050f050f050f050f050f050f0
def w17:=0x5f005f005f005f005f005f005f005f00
def w18:=0xf500f500f500f500f500f500f500f500
def w19:=0xf000f000f000f000f000f000f000f00
def w20:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w21:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w22:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w23:=0x30303030303030303030303030303030
def w24:=0x55005500550055005500550055005500
def w25:=0xf000f000f000f000f000f000f000f000
def w26:=0xaaaa0000aaaa0000aaaa0000aaaa
def w27:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w28:=0xffffccccffffccccffffccccffffcccc
def w29:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w30:=0xcfcffcfccfcffcfccfcffcfccfcffcfc
def w31:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w32:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w33:=0xffffffa0ffffffa0ffffffa0ffffffa0
def w34:=0xeeeecccceeeecccceeeecccceeeecccc
def w35:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w36:=0x5f0000005f0000005f0000005f0000
def w37:=0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c
def w38:=0xefefccccefefccccefefccccefefcccc
def w39:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w40:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w41:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w42:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w43:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w44:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w45:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w46:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w47:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w48:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w49:=0xff00aa00ff00aa00ff00aa00ff00aa
def w50:=0x33330000333300003333000033330000
def w51:=0x5f5f00005f5f00005f5f00005f5f0000
def w52:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w53:=0xeeee0000eeee0000eeee0000eeee0000
def w54:=0xeeee0000eeee0000eeee0000eeee
def w55:=0xfafa0000fafa0000fafa0000fafa0000
def w56:=0xafaf0000afaf0000afaf0000afaf0000
def w57:=0x55550000555500005555000055550000
def w58:=0xf0f00000f0f00000f0f00000f0f0000
def w59:=0xcccceeeecccceeeecccceeeecccceeee
def w60:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w61:=0xfafa0000fafa0000fafa0000fafa
def w62:=0xffff5050ffff5050ffff5050ffff5050
def w63:=0xf0f00000f0f00000f0f00000f0f00000
def w64:=0xf0f00000f0f00000f0f00000f0f0
def w65:=0x22222222222222222222222222222222
def w66:=0xfafafafafafafafafafafafafafafafa
def w67:=0xff000000ff000000ff000000ff0000
def w68:=0x300fff00300fff00300fff00300fff0
def w69:=0xcccccc00cccccc00cccccc00cccccc
def w70:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w71:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w72:=0xfc000000fc000000fc000000fc0000
def w73:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w74:=0xff000000ff000000ff000000ff000000
def w75:=0x3ff00f003ff00f003ff00f003ff00f0
def w76:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w77:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w78:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w79:=0x22ff222222ff222222ff222222ff2222
def w80:=0xff330000ff330000ff330000ff330000
def w81:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w82:=0x22aa222222aa222222aa222222aa2222
def w83:=0xffff0000ffff0000ffff0000ffff00
def w84:=0xfc000000fc000000fc000000fc000000
def w85:=0xfc00f000fc00f000fc00f000fc00f0
def w86:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w87:=0xf0fffff0f0fffff0f0fffff0f0fffff0
def w88:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w89:=0x22002222220022222200222222002222
def w90:=0xfcf0fff0fcf0fff0fcf0fff0fcf0fff0
def w91:=0xcc00cccccc00cccccc00cccccc00cccc
def w92:=0xeecceeeeeecceeeeeecceeeeeecceeee
def w93:=0xfc00f0f0fc00f0f0fc00f0f0fc00f0f0
def w94:=0x2200ff002200ff002200ff002200ff00
def w95:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w96:=0xfff00000fff00000fff00000fff00000
def w97:=0xee22ee22ee22ee22ee22ee22ee22ee22
def w98:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w99:=0x22ee22ee22ee22ee22ee22ee22ee22ee
def w100:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w101:=0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0
def w102:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w103:=0xccffcc00ccffcc00ccffcc00ccffcc
def w104:=0xfcfff0f0fcfff0f0fcfff0f0fcfff0f0
def w105:=0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w106:=0xf0000000f0000000f0000000f0000
def w107:=0xff000000ff000000ff000000ff00
def w108:=0xf0fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0
def w109:=0xffccff00ffccff00ffccff00ffccff00
def w110:=0xfc00f000fc00f000fc00f000fc00f000
def w111:=0xfdf0fdf0fdf0fdf0fdf0fdf0fdf0fdf0
def w112:=0xfdfdf0f0fdfdf0f0fdfdf0f0fdfdf0f0
def w113:=0xf0000000f0000000f0000000f000000
def w114:=0xffccccccffccccccffccccccffcccccc
def w115:=0x3300ff003300ff003300ff003300ff00
def w116:=0xfcf00000fcf00000fcf00000fcf0
def w117:=0x33003300330033003300330033003300
def w118:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w119:=0x33ff000033ff000033ff000033ff0000
def w120:=0x3030f0f03030f0f03030f0f03030f0f0
def w121:=0xffddff00ffddff00ffddff00ffddff00
def w122:=0xff00ffccff00ffccff00ffccff00ffcc
def w123:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w124:=0xcccc0000cccc0000cccc0000cccc0000
def w125:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w126:=0xff002200ff002200ff002200ff0022
def w127:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w128:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w129:=0xff002200ff002200ff002200ff002200
def w130:=0xff003300ff003300ff003300ff003300
def w131:=0xff00f000ff00f000ff00f000ff00f000
def w132:=0xffffff00ffffff00ffffff00ffffff00
def w133:=0xff030000ff030000ff030000ff030000
def w134:=0xaa222222aa222222aa222222aa222222
def w135:=0xffcc00ccffcc00ccffcc00ccffcc00cc
def w136:=0x2222eeee2222eeee2222eeee2222eeee
def w137:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w138:=0x300ff000300ff000300ff000300ff00
def w139:=0xcc000000cc000000cc000000cc000000
def w140:=0xffff00ccffff00ccffff00ccffff00cc
def w141:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w142:=0xf3ff0000f3ff0000f3ff0000f3ff0000
def w143:=0x33ff30f033ff30f033ff30f033ff30f0
def w144:=0x30f030f030f030f030f030f030f030f0
def w145:=0xff33f030ff33f030ff33f030ff33f030
def w146:=0xfcf00000fcf00000fcf00000fcf00000
def w147:=0xccffcc00ccffcc00ccffcc00ccffcc00
def w148:=0xccff0000ccff0000ccff0000ccff0000
def w149:=0xff220000ff220000ff220000ff220000
def w150:=0xff00f000ff00f000ff00f000ff00f0
def w151:=0xfffcff00fffcff00fffcff00fffcff00
def w152:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w153:=0x3ff000003ff000003ff000003ff0000
def w154:=0x33ff330033ff330033ff330033ff3300
def w155:=0x3330fff03330fff03330fff03330fff0
def w156:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w157:=0x333f0000333f0000333f0000333f0000
def w158:=0x3f3300003f3300003f3300003f330000
def w159:=0xccffccccccffccccccffccccccffcccc
def w160:=0x22ff000022ff000022ff000022ff0000
def w161:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w162:=0xfff30000fff30000fff30000fff30000
def w163:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w164:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w165:=0xc000c000c000c000c000c000c000c00
def w166:=0xc0c00000c0c00000c0c00000c0c0000
def w167:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w168:=0xcccc00cccccc00cccccc00cccccc00cc
def w169:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w170:=0xaaaa2222aaaa2222aaaa2222aaaa2222
def w171:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w172:=0xcccc0000cccc0000cccc0000cccc
def w173:=0xc000c000c000c000c000c000c000c
def w174:=0xcc000000cc000000cc000000cc0000
def w175:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w176:=0xdddd0000dddd0000dddd0000dddd0000
def w177:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w178:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w179:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w180:=0xcccccc00cccccc00cccccc00cccccc00
def w181:=0xffff2222ffff2222ffff2222ffff2222
def w182:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w183:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w184:=0xff00cc00ff00cc00ff00cc00ff00cc
def w185:=0xfcfc0000fcfc0000fcfc0000fcfc
def w186:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w187:=0xf000f000f000f000f000f000f000f0
def w188:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w189:=0xffaaffaa33223322ffaaffaa33223322
def w190:=0xffffffff00000000ffffffff00000000
def w191:=0xffaa0000ffaa0000ffaa0000ffaa
def w192:=0xcccccccc00000000cccccccc
def w193:=0xff55ffaaff55ffaaff55ffaaff55ffaa
def w194:=0x550055cc88cc8800550055cc88cc88
def w195:=0xffaaffaa00000000ffaaffaa00000000
def w196:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w197:=0xffff0000ff330000ffff0000ff330000
def w198:=0xffff0000ff000000ffff0000ff000000
def w199:=0xffaa0000ff000000ffaa0000ff00
def w200:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w201:=0xffaaffaaff00ff00ffaaffaaff00ff00
def w202:=0xffaaffaaff22ffaaffaaffaaff22ffaa
def w203:=0xffa00000ffa00000ffa00000ffa0
def w204:=0xffaaffa0ffa0ffa0ffaaffa0ffa0ffa0
def w205:=0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w206:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w207:=0xffaaffaa00aa0000ffaaffaa00aa0000
def w208:=0x550055ffaaffaa00550055ffaaffaa
def w209:=0x55550000ffff000055550000ffff0000
def w210:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w211:=0xffff0505ffff0000ffff0505ffff0000
def w212:=0xffaaffaaff00ffaaffaaffaaff00ffaa
def w213:=0xffff5555ff005500ffff5555ff005500
def w214:=0xaaaaaaaaccccccccaaaaaaaacccccccc
def w215:=0xffff0055ff000000ffff0055ff000000
def w216:=0xffff555500000000ffff555500000000
def w217:=0xff55ff55ff00ff00ff55ff55ff00ff00
def w218:=0xffff5555ffff0000ffff5555ffff0000
def w219:=0xa0a08080a0a00000a0a08080a0a
def w220:=0xfffff0f0f3f3f0f0fffff0f0f3f3f0f0
def w221:=0xa0a0a0a0a0a00000a0a0a0a0a0a
def w222:=0xffffffffcc88cc88ffffffffcc88cc88
def w223:=0x8888cccccccc00008888cccccccc
def w224:=0xfff5fff0ff00ff00fff5fff0ff00ff00
def w225:=0xff005500ff000000ff005500ff0000
def w226:=0x55555555550055005555555555005500
def w227:=0x88888888cccccccc88888888cccccccc
def w228:=0xcc00cc00cccccccccc00cc00cccccccc
def w229:=0x55555555000000005555555500000000
def w230:=0x55555555aaaaaaaa55555555aaaaaaaa
def w231:=0xffff5555ffffaaaaffff5555ffffaaaa
def w232:=0xffaa0000ff220000ffaa0000ff22
def w233:=0xffaaffaaff22ff22ffaaffaaff22ff22
def w234:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w235:=0xcc00cc88cccccccccc00cc88cccccccc
def w236:=0x44444444cccccccc44444444cccccccc
def w237:=0xfffffafafafafafafffffafafafafafa
def w238:=0xffffffffffff0000ffffffffffff0000
def w239:=0xffffffffff00ff00ffffffffff00ff00
def w240:=0x440044cccccccc00440044cccccccc
def w241:=0x550055000000000055005500000000
def w242:=0xfffffafaf5f5f0f0fffffafaf5f5f0f0
def w243:=0xffffaaaaffff0000ffffaaaaffff0000
def w244:=0xff55ff55ffaaffaaff55ff55ffaaffaa
def w245:=0xfffffafafbfbfafafffffafafbfbfafa
def w246:=0xffffffaaff00ff00ffffffaaff00ff00
def w247:=0xaaaacccceeee0000aaaacccceeee
def w248:=0xff00ffaaffccffeeff00ffaaffccffee
def w249:=0xcc88cc8800000000cc88cc88
def w250:=0xaa00aa00ee00ee00aa00aa00ee00ee
def w251:=0xffffffaa33333322ffffffaa33333322
def w252:=0xfffaf0f0fff0f0f0fffaf0f0fff0f0f0
def w253:=0xffffffaaffffffaaffffffaaffffffaa
def w254:=0xcccc0000cccccccccccc0000cccccccc
def w255:=0x8888cccc8888cccc8888cccc8888cccc
def w256:=0xffff0000ff000000ffff0000ff00
def w257:=0xaaaa555500000000aaaa555500000000
def w258:=0x55005500aa00aa0055005500aa00aa
def w259:=0xf0f05050a0a00000f0f05050a0a0000
def w260:=0xffffffaaffffff00ffffffaaffffff00
def w261:=0xaaaaaaaa66666666aaaaaaaa66666666
def w262:=0x44cccc00cccccc0044cccc00cccccc
def w263:=0xffffffaaff55ff00ffffffaaff55ff00
def w264:=0x55550000aaaa000055550000aaaa
def w265:=0xcc00cc0000000000cc00cc
def w266:=0xff00550000000000ff005500000000
def w267:=0xfffffafafffffafafffffafafffffafa
def w268:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w269:=0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w270:=0xffffffaaffffff22ffffffaaffffff22
def w271:=0xffff00aaffff00aaffff00aaffff00aa
def w272:=0xffffffaaff33ff22ffffffaaff33ff22
def w273:=0xcccc000000000000cccc
def w274:=0xff00ffffff00ff00ff00ffffff00ff00
def w275:=0xaaaaaaaa00000000aaaaaaaa
def w276:=0xffff5555ffff5500ffff5555ffff5500
def w277:=0xa0a0f0f000000000a0a0f0f00000000
def w278:=0xffff000000000000ffff0000
def w279:=0xaaaaaaaa00000000aaaaaaaa00000000
def w280:=0xffffffff00000000ffffffff0000
def w281:=0x55005500ff00ff0055005500ff00ff00
def w282:=0xffffffffaaaa0000ffffffffaaaa0000
def w283:=0xffffff55ff00ff00ffffff55ff00ff00
def w284:=0xf0f00000a0a00000f0f00000a0a
def w285:=0xff55ff5500000000ff55ff5500000000
def w286:=0xffffcccccccc0000ffffcccccccc
def w287:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w288:=0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
def w289:=0xffff000000000000ffff00000000
def w290:=0xffffffff00ff0000ffffffff00ff0000
def w291:=0xff00ffaaff00ff00ff00ffaaff00ff00
def w292:=0xffffffff00aa00aaffffffff00aa00aa
def w293:=0xff00ff0000000000ff00ff00000000
def w294:=0xffaaffaa00000000ffaaffaa
def w295:=0xffff5555aaaa0000ffff5555aaaa0000
def w296:=0xffffaaaa55550000ffffaaaa55550000
def w297:=0xffffff55ffffff00ffffff55ffffff00
def w298:=0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa
def w299:=0xaa000000aa000000aa000000aa
def w300:=0xffffaaaa00000000ffffaaaa00000000
def w301:=0xff005500ff005500ff005500ff005500
def w302:=0xffaa0000ff000000ffaa0000ff000000
def w303:=0x55555555ffff000055555555ffff0000
def w304:=0xaaaa0000eeee0000aaaa0000eeee
def w305:=0xffffff00ff33ff00ffffff00ff33ff00
def w306:=0xffffff00ff00ff00ffffff00ff00ff00
def w307:=0xffffffaa00000000ffffffaa00000000
def w308:=0xffffffff8888ccccffffffff8888cccc
def w309:=0xaaaa8888aaaa0000aaaa8888aaaa
def w310:=0xffffffffff00ffaaffffffffff00ffaa
def w311:=0xcccccccccc88cc88cccccccccc88cc88
def w312:=0xffffaaaaff00aa00ffffaaaaff00aa00
def w313:=0x55555555555500005555555555550000
def w314:=0xcc88cc88cccccccccc88cc88cccccccc
def w315:=0xffffaaaabbbbaaaaffffaaaabbbbaaaa
def w316:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w317:=0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a
def w318:=0xffaaffaaffaa0000ffaaffaaffaa0000
def w319:=0xff55ff55ff550000ff55ff55ff550000
def w320:=0xffaaffaaffaaff00ffaaffaaffaaff00
def w321:=0xff55ff55ff55ff00ff55ff55ff55ff00
def w322:=0xaaaaaaaaaa22aa22aaaaaaaaaa22aa22
def w323:=0xaaaaaaaaaaaa2222aaaaaaaaaaaa2222
def w324:=0xaaaaaaaaffff0000aaaaaaaaffff0000
def w325:=0xaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaee
def w326:=0xaaaaaaaaaaaaeeeeaaaaaaaaaaaaeeee
def w327:=0x880088cccccccc00880088cccccccc
def w328:=0xffffffff0000aaaaffffffff0000aaaa
def w329:=0x444444440000000044444444
def w330:=0xaaaaaaaa22222222aaaaaaaa22222222
def w331:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w332:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w333:=0xffff0000ffaa0000ffff0000ffaa
def w334:=0x888888880000000088888888
def w335:=0xcccccc00cccccccccccccc00cccccccc
def w336:=0xffaaffaaffeeffeeffaaffaaffeeffee
def w337:=0xffffffffffaaffaaffffffffffaaffaa
def w338:=0x55555555005500005555555500550000
def w339:=0x55550000ddddcccc55550000ddddcccc
def w340:=0xcccccc88cccccc88cccccc88cccccc88
def w341:=0xffffaaaa00000000ffffaaaa
def w342:=0x5050505000000000505050500000000
def w343:=0xaaaaaaaa2222aaaaaaaaaaaa2222aaaa
def w344:=0x4444cccccccc00004444cccccccc
def w345:=0xcccc8888cccccccccccc8888cccccccc
def w346:=0x88880000cccccccc88880000cccccccc
def w347:=0x5555ffff000000005555ffff00000000
def w348:=0x44440000cccccccc44440000cccccccc
def w349:=0x55000000ff00000055000000ff0000
def w350:=0xf0f0f0f0f4f4f4f4f0f0f0f0f4f4f4f4
def w351:=0xffff0000ffff00ccffff0000ffff00cc
def w352:=0xffffffff0000ccccffffffff0000cccc
def w353:=0xffff005500000000ffff005500000000
def w354:=0x8888cccc000000008888cccc
def w355:=0xcccc4444cccccccccccc4444cccccccc
def w356:=0xffffffffcccc0000ffffffffcccc0000
def w357:=0xffff0000ccccccccffff0000cccccccc
def w358:=0xaaaaaaaaeeeeaaaaaaaaaaaaeeeeaaaa
def w359:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w360:=0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa
def w361:=0xa0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a
def w362:=0xa0a0f0f0a0a0a0a0a0a0f0f0a0a0a0a
def w363:=0xffffffff55550000ffffffff55550000
def w364:=0xffffaaaaffff2222ffffaaaaffff2222
def w365:=0x55555555555555005555555555555500
def w366:=0x55550055555500005555005555550000
def w367:=0x55555050505050505555505050505050
def w368:=0xf5f5f0f000000000f5f5f0f000000000
def w369:=0x888888888888cccc888888888888cccc
def w370:=0xcc00cc00cc88cc88cc00cc00cc88cc88
def w371:=0xcc0000cccccccc00cc0000cccccccc
def w372:=0xff00ff00aa00aa00ff00ff00aa00aa
def w373:=0x550055005500000055005500550000
def w374:=0xcc44cc44cccccccccc44cc44cccccccc
def w375:=0x880088008800880088008800880088
def w376:=0xffff0000ffff00aaffff0000ffff00aa
def w377:=0xaa00aacceeccee00aa00aacceeccee
def w378:=0xff00ff00ff000000ff00ff00ff0000
def w379:=0xffffaaaa33332222ffffaaaa33332222
def w380:=0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a
def w381:=0xff00ff00ff00ffaaff00ff00ff00ffaa
def w382:=0xffff0000aaaa0000ffff0000aaaa
def w383:=0xff00000000000000ff00000000
def w384:=0xffff0000ffffccccffff0000ffffcccc
def w385:=0xffff0000ffffaaaaffff0000ffffaaaa
def w386:=0xaaaa000000000000aaaa00000000
def w387:=0xaaaa0000aaaaaaaaaaaa0000aaaaaaaa
def w388:=0xffff000033330000ffff000033330000
def w389:=0xaaaaffff00000000aaaaffff00000000
def w390:=0xaaaa0000ffff0000aaaa0000ffff0000
def w391:=0xffff000000000000ffff000000000000
def w392:=0xff00ff00ffaaffaaff00ff00ffaaffaa
def w393:=0xff00ffff00000000ff00ffff00000000
def w394:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w395:=0xffffffffffffaaaaffffffffffffaaaa
def w396:=0xffffffffffffff00ffffffffffffff00
def w397:=0x5555000000000000555500000000
def w398:=0xcccc000000000000cccc0000
def w399:=0xff00ff00ffccffccff00ff00ffccffcc
def w400:=0xffff00ffffff0000ffff00ffffff0000
def w401:=0xcccccccccccc0000cccccccccccc
def w402:=0xaa00aa0000000000aa00aa00000000
def w403:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w404:=0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa
def w405:=0xaa00aa0000000000aa00aa
def w406:=0xaaaa000000000000aaaa
def s1_T : Nat := 0xacacacacacacacacacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,0)) (RL (3,0))) (RL (2,6))) (RN (RL (7,6)) (RL (5,1)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w1,w2],[1,2,3,4,5])]
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 63 (rfl)
def s2_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,6,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (3,2)) (RL (14,10))) (RL (6,2))) (RN (RN (RL (13,12)) (RL (3,1))) (RL (14,12)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D2 : BTree StP := BL []
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := levelEmpty
noncomputable def s2_G3x0:=[([w0,w1,w2,w3],[1,2,3,4,6,5])]
noncomputable def s2_D3 : BTree StP := (BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 5 (rfl)
def s3_T : Nat := 0xaaaaeac8aaaaeac8aaaaeac8aaaaeac8
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0xf000f000f000f000f000f000f000f0,3,[0,1,4]),(0xffff0000ffff0000ffff0000ffff,4,[0,1,2,3])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s3_t : Tabs := (2,12,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (6,4)) (RL (13,5))) (RL (9,1))) (RN (RN (RL (23,22)) (RL (14,10))) (RL (3,1)))) (RN (RN (RN (RL (9,8)) (RL (14,30))) (RL (17,1))) (RN (RN (RL (6,2)) (RL (17,16))) (RL (14,12))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0:=[([w0,w4,w5,w6],[3,6,10,12,1])]
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
noncomputable def s3_G4x0:=[([w7,w0,w1,w3,w6],[6,10,7,8,2,11,13]),([w8,w0,w1,w2,w6],[6,10,7,8,2,5,13]),([w0,w4,w1,w3,w6],[2,3,5,6,10,4,7,8,11,0]),([w0,w1,w2,w5,w6],[3,4,6,10,12,5,7,8,9,0])]
noncomputable def s3_D4 : BTree StP := (BL s3_G4x0)
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LL s3_B s3_W s3_I3 s3_C4x0)
noncomputable def s3_G5x0:=[([w0,w1,w2,w3,w6],[2,3,4,5,6,10,7,8,9,0,13,14])]
noncomputable def s3_D5 : BTree StP := (BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
theorem s3_L : LowN true s3_R s3_T 6 := lowSearchT s3_B s3_I5 48 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (5,7)) (RL (5,4)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w0,w1,w2],[1,2,3,4])]
noncomputable def s4_D2 : BTree StP := (BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x24e024e024e024e024e024e024e024e
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[1,0,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s4_B s4_L rfl,mkSlice (w:=0) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s5_t : Tabs := (2,8,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,0)) (RL (6,7))) (RN (RL (1,5)) (RL (3,7)))) (RN (RN (RL (1,0)) (RL (3,11))) (RN (RL (9,11)) (RL (6,14))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w9,w0,w1,w3],[1,4,6,8,2]),([w10,w0,w1,w2],[2,5,3,7,1])]
noncomputable def s5_D3 : BTree StP := (BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w0,w1,w2,w3],[1,2,3,6,4,8,5,7,0,10,9])]
noncomputable def s5_D4 : BTree StP := (BL s5_G4x0)
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 5 (rfl)
def s6_T : Nat := 0x66666666666666666666666666666666
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0:=[([w0,w1],[1,2,3,4])]
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 (rfl)
def s7_T : Nat := 0x7a807a807a807a807a807a807a807a8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x22222222222222222222222222222222,3,[2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3,[1,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s6_B s6_L rfl,mkSlice (w:=1) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s7_t : Tabs := (2,6,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (5,4)) (RL (10,14))) (RL (3,1))) (RN (RN (RL (10,11)) (RL (9,11))) (RL (5,1)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D4 : BTree StP := BL []
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := levelEmpty
noncomputable def s7_G5x0:=[([w0,w1,w2,w3],[1,2,3,4,5,6,7,8])]
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0xa8eca8eca8eca8eca8eca8eca8eca8ec
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (2,0)) (RL (2,10))) (RN (RL (5,4)) (RL (11,1)))) (RN (RN (RL (11,10)) (RL (2,4))) (RN (RL (5,1)) (RL (5,9))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w1,w2,w3],[1,2,3,4,5,6,7,8])]
noncomputable def s8_D3 : BTree StP := (BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x1afc1afc1afc1afc1afc1afc1afc1afc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,3,[2,1,3]),(0x22222222222222222222222222222222,3,[2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3]),(0x33003300330033003300330033003300,3,[0,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s4_B s4_L rfl,mkSlice (w:=1) s9_B s6_B s6_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=8) s9_B s6_B s6_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RN (RL (3,[])) (RL (2,[]))))
def s9_t : Tabs := (4,15,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (9,8)) (RL (12,13))) (RN (RL (5,13)) (RL (5,0)))) (RN (RN (RL (11,15)) (RL (9,1))) (RN (RL (3,1)) (RL (5,1))))) (RN (RN (RN (RL (4,0)) (RL (12,8))) (RN (RL (12,14)) (RL (6,14)))) (RN (RN (RL (2,10)) (RL (4,1))) (RL (11,10))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w11,w2,w12,w3],[4,6,7,14,18]),([w13,w14,w11,w2],[3,2,16])]
noncomputable def s9_D3 : BTree StP := (BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w0,w15,w2,w3],[2,5,6,7,11,10,16,18]),([w0,w1,w2,w12,w3],[4,5,6,7,3,18,16]),([w13,w1,w2,w12,w3],[6,7,4,14,9,3,8,5,0,18]),([w16,w13,w1,w2,w3],[6,7,4,14,8,3,9,1,11,18])]
noncomputable def s9_G4x1:=[([w17,w0,w1,w2,w3],[2,6,7,1,10,5,12,18,16]),([w0,w1,w2,w18,w3],[2,6,7,9,10,11,13,18,16]),([w0,w11,w2,w3],[2,3,4,6,7,14,16,18]),([w13,w11,w2,w3],[3,2,4,6,7,8,14,0,16,18]),([w19,w0,w20,w2,w3],[8,9,5,2,14,4,17]),([w0,w20,w2,w3],[2,5,4,6,7,8,9,15,17])]
noncomputable def s9_D4 : BTree StP := (BN (BL s9_G4x0) (BL s9_G4x1))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LL s9_B s9_W s9_I3 s9_C4x1))
noncomputable def s9_G5x0:=[([w21,w0,w1,w2,w3],[4,5,6,7,2,10,9,16,0,18,17]),([w9,w0,w1,w2,w3],[5,6,7,11,2,10,8,16,0,18,17]),([w0,w1,w2,w22,w3],[4,8,5,9,3,1,11,17,16,19]),([w23,w0,w1,w2,w3],[4,5,8,9,3,6,17,16,19])]
noncomputable def s9_G5x1:=[([w13,w0,w1,w2,w3],[2,3,6,7,4,14,8,16,0,18,19]),([w13,w1,w2,w3],[3,6,7,8,9,4,14,0,17,18,16]),([w24,w1,w2,w3],[6,7,5,8,9,11,4,16,17]),([w0,w1,w25,w2,w3],[6,7,9,2,4,11,15,5,17,19,16,18]),([w19,w0,w1,w2,w3],[6,8,7,9,5,2,14,15,0,17,19,16,18])]
noncomputable def s9_D5 : BTree StP := (BN (BL s9_G5x0) (BL s9_G5x1))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1))
noncomputable def s9_G6x0:=[([w0,w1,w2,w3],[2,3,4,5,6,7,8,9,0,16,17])]
noncomputable def s9_D6 : BTree StP := (BL s9_G6x0)
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_C6x0)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 5 (rfl)
def s10_T : Nat := 0x1faeac001faeac001faeac001faeac
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,4,2,3]),(0x33333333333333333333333333333333,6,[0,2,3,4]),(0xcccccccccccccccccccccccccccccccc,4,[4,2,3,0]),(0x2020202020202020202020202020202,3,[3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,1,4,2]),(0x550055005500550055005500550055,3,[4,1,2]),(0x220022002200220022002200220022,3,[2,4]),(0x300030003000300030003000300030,3,[0,4]),(0xff000000ff000000ff000000ff,3,[0,1,2])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s5_B s5_L rfl,mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSliceN (w:=2) s10_B s8_B s8_L rfl,mkSlice (w:=1) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,mkSlice (w:=0) s10_B s4_B s4_L rfl,mkSlice (w:=1) s10_B s6_B s6_L rfl,mkSlice (w:=4) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s1_B s1_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (4,[])) (RL (4,[(2,0,2)]))) (RL (4,[(0,0,3),(1,4,1)]))) (RN (RN (RL (0,[])) (RL (4,[(2,3,2)]))) (RL (4,[(2,0,3)])))) (RN (RN (RN (RL (3,[])) (RL (4,[(3,1,2)]))) (RL (0,[(3,3,1)]))) (RN (RL (2,[])) (RL (7,[]))))) (RN (RN (RN (RN (RL (1,[])) (RL (4,[(1,1,2)]))) (RL (5,[]))) (RN (RN (RL (8,[])) (RL (4,[(2,3,2),(1,4,1)]))) (RL (4,[(0,0,2)])))) (RN (RN (RN (RL (6,[])) (RL (4,[(0,3,2)]))) (RL (4,[(0,0,3),(1,4,2)]))) (RN (RL (4,[(0,0,3)])) (RL (4,[(0,0,2),(1,4,1)]))))))
def s10_t : Tabs := (22,28,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (9,1))) (RN (RL (19,27)) (RL (7,22)))) (RN (RN (RL (10,26)) (RL (18,22))) (RL (9,8)))) (RN (RN (RN (RL (2,6)) (RL (5,1))) (RN (RL (20,28)) (RL (13,25)))) (RN (RN (RL (17,21)) (RL (5,0))) (RL (10,8))))) (RN (RN (RN (RN (RL (5,4)) (RL (16,0))) (RN (RL (20,22)) (RL (10,27)))) (RN (RN (RL (5,21)) (RL (3,6))) (RL (20,21)))) (RN (RN (RN (RL (16,24)) (RL (10,24))) (RN (RL (3,1)) (RL (2,22)))) (RN (RN (RL (15,14)) (RL (20,4))) (RL (10,14)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w26,w27,w3,w6,w28],[7,11,17,19,16,31]),([w29,w0,w30,w3,w6],[9,14,17,2,11,31])]
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w26,w31,w2,w3,w6,w28],[7,11,17,19,14,2,0,31,34]),([w0,w1,w2,w32,w6,w33],[3,8,10,1,9,21,11,6,13,17,38,31]),([w0,w34,w2,w3,w6,w35],[8,9,10,13,17,11,24,31,34])]
noncomputable def s10_G5x1:=[([w26,w1,w27,w3,w6],[7,9,12,17,16,5,1,19,31,0,32]),([w0,w27,w3,w6,w28],[7,8,11,17,16,1,5,19,31,0,32,35]),([w36,w0,w1,w2,w32,w6],[8,10,21,15,16,6,13,17,9,38,31,39]),([w37,w0,w34,w2,w3,w6],[8,9,24,11,13,10,7,17,31,33])]
noncomputable def s10_G5x2:=[([w0,w38,w2,w3,w6],[3,9,24,2,11,19,8,17,31,34]),([w34,w2,w3,w6,w39],[7,9,8,17,19,13,11,24,31,34]),([w40,w1,w2,w3,w6],[7,9,10,17,1,19,11,31,34]),([w26,w0,w41,w2,w3,w6],[3,9,10,17,19,11,24,8,31]),([w29,w0,w1,w3,w6],[9,10,14,3,17,12,2,11,43,0,31])]
noncomputable def s10_D5 : BTree StP := (BN (BL s10_G5x0) (BN (BL s10_G5x1) (BL s10_G5x2)))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LN (LL s10_B s10_W s10_I4 s10_C5x1) (LL s10_B s10_W s10_I4 s10_C5x2)))
noncomputable def s10_G6x0:=[([w0,w1,w27,w3,w6],[5,7,16,8,9,12,11,17,1,31,0,32]),([w42,w0,w1,w3,w6],[3,8,9,10,7,14,11,12,17,32,31]),([w43,w0,w1,w2,w3,w6,w28],[3,9,7,17,13,5,11,19,1,31,35]),([w0,w44,w2,w3,w6],[3,8,9,10,7,14,11,12,17,31,50]),([w0,w1,w2,w45,w6],[7,16,8,10,14,15,31,49,43]),([w46,w1,w2,w3,w6],[3,9,10,14,24,7,11,12,17,43,31,34]),([w47,w1,w2,w3,w6],[3,6,9,10,14,12,17,11,21,43,7,33,34]),([w0,w41,w2,w3,w6],[6,9,10,14,19,11,12,21,17,24,43,0,34,31])]
noncomputable def s10_G6x1:=[([w48,w0,w1,w2,w3,w6,w28],[3,9,7,17,8,13,5,11,19,12,14,31,35]),([w49,w0,w1,w2,w6],[3,7,8,10,11,14,15,17,31,32]),([w26,w0,w1,w2,w3,w6,w28],[3,9,17,19,14,10,5,11,7,8,12,31,0,33,35]),([w50,w0,w2,w22,w3,w6],[11,17,13,14,31,43,30])]
noncomputable def s10_G6x2:=[([w51,w0,w1,w2,w3,w6],[8,9,10,12,6,11,17,13,7,31,34,33]),([w48,w0,w1,w2,w3,w6,w35],[9,10,12,11,7,8,17,13,24,14,0,31,34]),([w26,w50,w0,w1,w2,w3,w6],[3,9,7,11,12,17,1,5,19,8,10,31,33]),([w26,w0,w1,w2,w3,w6,w35],[9,10,12,17,7,11,24,21,3,8,31,33,43]),([w23,w0,w2,w3,w6,w28],[11,17,13,14,31,43,30]),([w50,w0,w2,w3,w6,w28],[3,11,17,13,14,7,15,5,10,19,31,34,43]),([w50,w52,w0,w1,w2,w3,w6],[3,11,17,7,12,5,15,10,31,34,43])]
noncomputable def s10_G6x3:=[([w0,w31,w2,w3,w6,w28],[3,11,17,5,8,10,19,7,32,20,0,31,33,35,30,34])]
noncomputable def s10_G6x4:=[([w0,w1,w53,w2,w3,w6],[3,9,12,7,11,18,1,17,31,20,34,33]),([w54,w0,w1,w2,w3,w6],[3,8,9,10,7,14,12,17,11,32,31]),([w0,w1,w2,w55,w3,w6],[3,8,10,11,7,14,17,15,31,32]),([w0,w56,w1,w2,w3,w6],[3,9,10,7,11,24,12,17,14,31,34,0]),([w26,w7,w1,w2,w3,w6],[9,10,12,7,24,11,17,19,14,8,32,31,33,34]),([w48,w1,w2,w3,w6,w39],[3,9,10,7,17,8,13,11,5,31,0,34]),([w26,w57,w1,w2,w3,w6],[3,9,10,12,17,21,8,11,31,32,0,33]),([w26,w58,w0,w1,w2,w3,w6],[9,10,12,11,3,17,19,24,7,8,0,31,33])]
noncomputable def s10_G6x5:=[([w0,w15,w2,w3,w6],[3,8,9,10,12,11,13,17,21,31,37,33]),([w0,w1,w34,w2,w3,w6],[3,11,13,7,17,32,35,31,33,43]),([w0,w34,w2,w3,w6],[7,8,9,10,24,11,13,19,17,25,0,31,44,33,34,35]),([w0,w1,w59,w2,w3,w6],[3,8,11,7,14,17,31,10,32,35])]
noncomputable def s10_G6x6:=[([w26,w1,w31,w2,w3,w6],[3,9,5,12,11,18,8,14,7,17,2,31,0,32,33,34]),([w0,w1,w2,w32,w6],[3,6,8,9,10,15,13,17,21,31,0,33,38,36]),([w0,w1,w2,w3,w6,w60],[3,9,10,7,12,17,11,31,40,33]),([w61,w0,w1,w2,w3,w6],[7,8,10,11,14,17,12,19,15,22,31,32]),([w0,w1,w2,w3,w6,w62],[7,9,10,13,12,14,17,19,11,32,31]),([w0,w1,w63,w3,w6,w35],[9,10,13,12,14,17,11,43,31,0]),([w64,w58,w0,w1,w3,w6],[8,9,10,14,17,21,16,12,31,43,0])]
noncomputable def s10_D6 : BTree StP := (BN (BN (BN (BL s10_G6x0) (BL s10_G6x1)) (BL s10_G6x2)) (BN (BN (BL s10_G6x3) (BL s10_G6x4)) (BN (BL s10_G6x5) (BL s10_G6x6))))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x6 : K true s10_T s10_t 5 s10_D5 s10_G6x6 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LL s10_B s10_W s10_I5 s10_C6x1)) (LL s10_B s10_W s10_I5 s10_C6x2)) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x3) (LL s10_B s10_W s10_I5 s10_C6x4)) (LN (LL s10_B s10_W s10_I5 s10_C6x5) (LL s10_B s10_W s10_I5 s10_C6x6))))
noncomputable def s10_G7x0:=[([w0,w1,w31,w2,w3,w6],[3,5,9,11,7,18,8,12,31,17,0,10,32,30]),([w65,w0,w1,w2,w3,w6],[3,11,7,17,10,8,15,32,12,31,33,30]),([w0,w1,w2,w66,w3,w6],[5,10,11,15,8,7,14,17,4,19,32,3,13,22,0,31]),([w7,w0,w1,w2,w3,w6],[9,10,24,11,12,7,13,17,19,32,3,8,23,0,31]),([w0,w1,w2,w3,w6,w39],[3,10,11,7,15,17,14,12,32,8,25,0,31,33,29]),([w57,w0,w1,w2,w3,w6],[3,9,10,12,11,8,21,17,32,14,26,31,0,33]),([w64,w0,w1,w2,w3,w6],[8,9,10,14,7,12,11,17,13,31,3,28,0,49,43,30]),([w58,w0,w1,w2,w3,w6],[9,10,14,11,6,3,12,19,17,24,43,0,7,28,31,34,30,33])]
noncomputable def s10_G7x1:=[([w0,w1,w2,w3,w6,w28],[3,8,9,17,7,14,5,10,13,11,19,0,43,12,31,46,30,33,35]),([w0,w1,w63,w2,w3,w6],[9,10,13,12,14,11,3,17,31,7,27,48,0,43])]
noncomputable def s10_G7x2:=[([w21,w0,w1,w2,w3,w6],[6,9,10,3,13,11,12,17,21,31,7,8,22,0,36,33,30]),([w9,w0,w1,w2,w3,w6],[9,10,12,11,3,8,17,21,31,7,13,23,41,33]),([w48,w0,w1,w2,w3,w6],[3,9,10,7,11,5,8,12,24,13,17,0,33,14,25,42,31,34,30,43]),([w26,w0,w1,w2,w3,w6],[3,9,10,12,17,7,14,5,11,24,19,0,33,8,26,45,31,43]),([w0,w1,w2,w22,w3,w6],[5,8,9,13,11,3,10,17,14,31,12,43,0,30]),([w23,w0,w1,w2,w3,w6],[5,8,9,11,14,3,12,13,17,43,10,31,0,30]),([w50,w0,w1,w2,w3,w6],[3,11,13,7,17,14,12,5,15,0,43,10,31,30,47,34,33]),([w0,w1,w2,w3,w6,w35],[9,10,13,12,14,17,7,24,11,21,43,3,27,0,31,33])]
noncomputable def s10_D7 : BTree StP := (BN (BL s10_G7x0) (BN (BL s10_G7x1) (BL s10_G7x2)))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x2 : K true s10_T s10_t 6 s10_D6 s10_G7x2 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LN (LL s10_B s10_W s10_I6 s10_C7x1) (LL s10_B s10_W s10_I6 s10_C7x2)))
noncomputable def s10_G8x0:=[([w0,w1,w2,w3,w6],[3,5,6,8,9,10,11,7,12,14,0,13,17,29,30])]
noncomputable def s10_D8 : BTree StP := (BL s10_G8x0)
set_option maxHeartbeats 0 in theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := rfl
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LL s10_B s10_W s10_I7 s10_C8x0)
theorem s10_L : LowN true s10_R s10_T 9 := lowSearchT s10_B s10_I8 48 (rfl)
def s11_T : Nat := 0x2ce02ce02ce02ce02ce02ce02ce02ce0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x44444444444444444444444444444444,3,[2,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,3,[1,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s11_B s6_B s6_L rfl,mkSlice (w:=9) s11_B s6_B s6_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s11_t : Tabs := (2,4,s11_C.map (mkCut true s11_Z),(RN (RN (RL (6,4)) (RL (6,14))) (RN (RL (11,9)) (RL (11,3)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0:=[([w0,w1,w2,w3],[1,2,3,4,5,6])]
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 5 (rfl)
def s12_T : Nat := 0xaee0aee0aee0aee0aee0aee0aee0aee
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (2,10))) (RN (RL (9,13)) (RL (5,0)))) (RN (RN (RL (2,0)) (RL (5,13))) (RN (RL (11,10)) (RL (2,4))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w0,w1,w2,w3],[1,2,3,4,5,6,7,8])]
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0x2cceee002cceee002cceee002cceee0
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,2,18)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0x22222222222222222222222222222222,3,[3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4]),(0x4040404040404040404040404040404,3,[3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[1,0,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,3,[1,2,4]),(0xf000f000f000f000f000f000f000f00,3,[0,1,4]),(0xa0a00000a0a00000a0a00000a0a0000,3,[1,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s9_B s9_L rfl,mkSlice (w:=1) s13_B s4_B s4_L rfl,mkSlice (w:=0) s13_B s11_B s11_L rfl,mkSlice (w:=2) s13_B s6_B s6_L rfl,mkSlice (w:=4) s13_B s12_B s12_L rfl,mkSlice (w:=1) s13_B s1_B s1_L rfl,mkSlice (w:=8) s13_B s4_B s4_L rfl,mkSlice (w:=17) s13_B s6_B s6_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,2),(3,4,3)]))) (RN (RL (6,[])) (RL (0,[(0,0,3),(3,4,2)])))) (RN (RN (RL (7,[])) (RL (0,[(0,0,3),(1,4,1)]))) (RN (RL (0,[(0,0,2),(1,4,1)])) (RL (0,[(0,2,3)]))))) (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,2),(3,4,3),(1,5,1)]))) (RN (RL (0,[(1,0,1),(0,4,3),(1,1,5)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (5,[])) (RL (0,[(0,0,3),(1,4,1),(0,5,3)]))) (RN (RL (0,[(0,0,2),(1,1,2)])) (RL (0,[(3,2,3),(1,4,0)])))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,2),(3,4,3)]))) (RN (RL (0,[(1,0,1),(0,4,3)])) (RL (0,[(3,0,3)])))) (RN (RN (RL (4,[])) (RL (0,[(0,0,3),(1,4,1),(1,4,2)]))) (RN (RL (0,[(0,0,2),(3,4,3)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,3)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (0,[(1,0,1),(1,1,2),(0,4,3)])) (RL (0,[(0,0,3),(1,4,2)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(3,2,3),(1,4,1)])))))))
def s13_t : Tabs := (32,42,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (13,21))) (RL (18,17))) (RN (RN (RL (25,24)) (RL (9,27))) (RL (5,29)))) (RN (RN (RN (RL (25,29)) (RL (14,2))) (RL (14,26))) (RN (RL (18,16)) (RL (25,21))))) (RN (RN (RN (RN (RL (5,4)) (RL (14,30))) (RL (5,1))) (RN (RL (9,1)) (RL (7,3)))) (RN (RN (RN (RL (10,26)) (RL (22,26))) (RL (14,12))) (RN (RL (25,17)) (RL (18,3)))))) (RN (RN (RN (RN (RN (RL (25,27)) (RL (6,12))) (RL (13,29))) (RN (RN (RL (23,31)) (RL (22,30))) (RL (23,21)))) (RN (RN (RN (RL (10,2)) (RL (10,0))) (RL (13,1))) (RN (RL (18,2)) (RL (18,26))))) (RN (RN (RN (RN (RL (6,2)) (RL (18,24))) (RL (22,20))) (RN (RL (10,8)) (RL (5,3)))) (RN (RN (RN (RL (5,21)) (RL (6,20))) (RL (9,17))) (RN (RL (9,8)) (RL (5,17))))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w67,w68,w0,w1],[23,26,5,10,14,4,8]),([w69,w0,w70,w71],[5,14,23,4,11,47]),([w72,w68,w0,w1],[23,26,5,14,10,4,8])]
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w65,w1,w73,w3,w6],[7,8,1,3,9,12,47]),([w0,w1,w70,w74,w71],[5,14,23,4,28,0,47,45]),([w75,w0,w1,w3,w6],[3,4,5,8,7,23,26,16]),([w76,w1,w73,w3,w6],[3,4,5,7,8,13,9,12,2]),([w77,w1,w78,w3,w6],[2,1,3,9,4,8,51])]
noncomputable def s13_G4x1:=[([w19,w79,w1,w2,w6],[1,7,8,9,10,12,5]),([w58,w0,w1,w80,w71],[2,3,4,15,1,9,51]),([w19,w0,w1,w80,w35],[2,3,1,4,9,19,51,48]),([w81,w1,w73,w3,w6],[1,3,4,9,11,12,47]),([w82,w1,w73,w3,w6],[3,4,5,7,11,18,6,25,47])]
noncomputable def s13_G4x2:=[([w69,w19,w65,w2,w6],[8,14,6,15,1,3,9,12,5,17]),([w83,w65,w1,w2,w3],[4,7,5,18,1,3,9,12,47]),([w79,w1,w73,w3,w6],[3,4,5,7,8,12,13,9]),([w0,w1,w84,w70,w71],[23,14,8,27,10,26,4,5,28,30,0,45]),([w69,w0,w2,w70,w3],[3,4,26,8,6,14,9,2,0,45]),([w85,w0,w1,w70,w3],[8,7,26,12,4,11,6,10,53]),([w0,w86,w1,w73,w6],[4,7,8,12,26,6,10,5]),([w83,w0,w1,w87,w3],[1,3,2,8,4,5,16,12,51])]
noncomputable def s13_G4x3:=[([w69,w65,w2,w71,w6],[8,14,1,3,9,6,11,4,17,47]),([w79,w1,w88,w3,w6],[3,4,5,7,11,12,13,9,25]),([w89,w1,w73,w3,w6],[4,5,7,11,3,9,12,13,25,2]),([w67,w0,w1,w70,w71],[23,4,26,7,28,0,47,45,49]),([w72,w0,w1,w70,w71],[23,27,26,5,10,4,7,14,28,0,45]),([w68,w0,w1,w70,w3],[23,26,10,3,14,27,5,9,31,0,45]),([w67,w0,w1,w90,w6],[4,12,5,13,10,7,49,45]),([w91,w92,w2,w3,w6],[4,7,11,5,3,9,18,6,1,25])]
noncomputable def s13_G4x4:=[([w79,w1,w2,w71,w6],[1,13,3,7,8,6,15,4,47]),([w68,w0,w1,w3,w6],[3,5,23,26,9,27,10,14,0,45]),([w69,w0,w22,w71,w6],[3,14,4,15,9,23,5,12,0,47]),([w0,w1,w93,w3,w6],[3,4,5,11,12,26,9,15]),([w1,w92,w73,w3,w6],[4,7,11,5,3,18,6,1,25,51,47])]
noncomputable def s13_D4 : BTree StP := (BN (BN (BN (BL s13_G4x0) (BL s13_G4x1)) (BL s13_G4x2)) (BN (BL s13_G4x3) (BL s13_G4x4)))
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x1 : K true s13_T s13_t 3 s13_D3 s13_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x2 : K true s13_T s13_t 3 s13_D3 s13_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x3 : K true s13_T s13_t 3 s13_D3 s13_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x4 : K true s13_T s13_t 3 s13_D3 s13_G4x4 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x0) (LL s13_B s13_W s13_I3 s13_C4x1)) (LL s13_B s13_W s13_I3 s13_C4x2)) (LN (LL s13_B s13_W s13_I3 s13_C4x3) (LL s13_B s13_W s13_I3 s13_C4x4)))
noncomputable def s13_G5x0:=[([w94,w65,w1,w2,w3,w6],[4,5,18,14,10,17,46,45]),([w0,w1,w70,w3,w71],[5,14,23,26,27,10,28,0,45,50,48]),([w95,w1,w2,w3,w96,w6],[1,2,3,14,47,48,51])]
noncomputable def s13_G5x1:=[([w1,w97,w2,w3,w6],[4,5,7,11,3,8,15,45,46,47]),([w65,w1,w98,w3,w6],[4,5,7,11,14,15,17,45,46]),([w99,w1,w2,w3,w6],[4,7,11,3,5,14,15,45,46,47]),([w65,w1,w100,w3,w6],[4,5,8,10,11,18,45,46,47]),([w69,w65,w2,w3,w6],[4,5,11,14,18,1,3,9,15,17,0,46,45]),([w0,w1,w98,w3,w6],[3,5,7,23,10,9,26,27,11,14,45,48]),([w0,w1,w100,w3,w6],[4,5,8,11,23,26,10,18,45,47]),([w76,w1,w98,w3,w6],[1,4,5,7,11,13,14,15,45,49]),([w0,w1,w101,w3,w6],[1,3,4,5,8,11,9,10,14,13,49,46]),([w0,w102,w1,w73,w3,w6],[3,4,7,8,5,1,9,2,11,34,6,17,0,47,48]),([w103,w0,w1,w2,w3,w6],[2,3,5,4,8,6,23,16,9,10,34,51]),([w10,w0,w1,w78,w3,w6],[3,4,14,2,23,10,51,0,49]),([w0,w1,w104,w3,w6],[4,5,10,26,12,18,3,6,9,8,45]),([w0,w1,w90,w3,w6],[4,5,7,12,15,13,14,45,49,0]),([w0,w1,w105,w3,w6],[1,3,4,5,7,10,8,9,47,46,48,51])]
noncomputable def s13_G5x2:=[([w106,w65,w1,w2,w3,w6],[1,3,4,5,7,8,9,12,14,0,45,47,46]),([w65,w1,w78,w3,w6],[4,5,10,14,18,15,1,3,12,16,47]),([w65,w1,w73,w3,w6],[4,5,7,8,11,10,1,3,9,12,47]),([w107,w77,w1,w2,w3,w6],[2,3,4,5,1,9,12,16,8,11,0,51]),([w0,w1,w108,w3,w6],[2,3,4,5,11,9,23,15,38,46,51]),([w81,w1,w2,w3,w109,w6],[1,3,4,5,8,7,10,2,46,45]),([w0,w1,w110,w100,w3,w6],[3,8,12,26,9,18,4,5,11,14,45,46,48]),([w0,w1,w73,w3,w6],[3,4,5,7,8,10,13,11,47,0,51])]
noncomputable def s13_G5x3:=[([w65,w1,w111,w3,w6],[4,5,7,11,14,15,17,45,46]),([w65,w1,w112,w3,w6],[4,5,8,10,11,18,45,46,47]),([w113,w65,w1,w2,w3,w6],[1,3,9,8,10,12,6,14,5,7,47,45,46]),([w19,w65,w1,w2,w74,w6],[1,3,9,8,10,12,14,6,5,7,0,47]),([w65,w2,w74,w3,w114,w6],[3,9,4,5,1,12,8,7,11,14,24,10,46]),([w115,w0,w1,w100,w3,w6],[3,4,5,8,12,26,9,18,11])]
noncomputable def s13_G5x4:=[([w0,w1,w2,w84,w70,w3],[4,26,3,12,8,11,9,14,7,10,33,0,45,52,48]),([w116,w0,w1,w98,w3,w6],[3,11,13,9,23,15,4,14,17,48,45,49]),([w117,w0,w1,w73,w3,w6],[3,4,5,18,9,7,1,10,2,6,26,38,11])]
noncomputable def s13_G5x5:=[([w65,w115,w1,w2,w3,w6],[4,5,18,14,10,17,46,45]),([w118,w0,w2,w3,w6],[1,2,3,9,5,34,7,19,36,14,45]),([w95,w1,w2,w74,w71,w6],[1,2,3,8,14,13,4,47,48,51])]
noncomputable def s13_G5x6:=[([w67,w89,w1,w2,w3,w6],[4,5,12,13,3,9,7,11,25,2,10,14,0,45,46]),([w119,w0,w1,w2,w71,w6],[1,3,13,9,15,6,7,35,17,49,47,48]),([w81,w1,w100,w3,w6],[1,3,4,5,8,10,11,18,45,46,47]),([w81,w115,w1,w2,w3,w6],[1,3,4,5,18,14,10,17,46,45]),([w120,w115,w0,w1,w3,w6],[1,4,5,8,3,9,18,10,13,17,46,45])]
noncomputable def s13_G5x7:=[([w65,w1,w2,w3,w121,w6],[4,5,8,7,10,2,46,45]),([w65,w1,w2,w3,w109,w6],[4,5,8,7,10,2,46,45]),([w65,w1,w2,w3,w122,w6],[4,8,7,5,6,19,2,46,45]),([w0,w1,w2,w123,w3,w6],[3,4,11,23,9,26,18,5,8,15,29,51,45]),([w0,w1,w100,w3,w109,w6],[1,3,4,5,8,9,12,18,11,40,64]),([w0,w1,w2,w74,w109,w6],[1,2,3,9,4,5,8,15,51]),([w0,w124,w1,w2,w125,w3],[3,8,10,1,7,9,12,47,45,48,49]),([w19,w0,w91,w1,w2,w6],[3,7,8,4,19,10,13,5,17,51,45])]
noncomputable def s13_G5x8:=[([w67,w65,w1,w2,w71,w6],[1,3,13,7,10,6,18,4,8,11,0,47]),([w0,w124,w1,w70,w100,w3],[10,11,12,45,65,47])]
noncomputable def s13_G5x9:=[([w126,w65,w1,w2,w3,w6],[4,8,7,5,6,19,2,46,45]),([w1,w127,w2,w3,w6],[1,3,5,7,8,10,11,13,9,19,12,46]),([w67,w65,w1,w2,w74,w3],[4,5,1,3,9,8,14,12,7,18,47]),([w0,w1,w128,w3,w6,w35],[3,23,26,4,8,18,16,5,11,28,15,0,45]),([w58,w0,w102,w1,w71,w6],[3,1,5,8,11,35,15,10,17,45,51,47]),([w19,w0,w102,w1,w6,w35],[5,1,10,8,19,35,11,26,2,37,45]),([w10,w58,w0,w1,w71,w6],[4,15,2,23,10,5,8,1,39,0,45]),([w10,w19,w0,w1,w6,w35],[2,4,8,5,19,23,10,11,1,0,45])]
noncomputable def s13_G5x10:=[([w19,w65,w1,w3,w6,w35],[1,3,4,8,12,16,18,7,21,22,0,47])]
noncomputable def s13_G5x11:=[([w65,w1,w2,w129,w3,w6],[4,5,8,1,3,9,18,13,6,2,46,45]),([w65,w1,w2,w130,w3,w6],[4,5,18,14,6,2,46,45]),([w19,w65,w1,w3,w71,w6],[7,8,1,3,9,12,4,19,14,47]),([w58,w65,w1,w3,w71,w6],[1,3,4,9,10,8,19,7,12,18,47]),([w65,w1,w2,w131,w3,w6],[4,5,8,1,3,9,18,23,47]),([w65,w1,w2,w74,w3,w132],[4,5,1,3,9,12,7,11,18,0,47]),([w65,w1,w2,w74,w3,w6],[4,5,1,3,11,7,12,16,47,45,46]),([w67,w65,w1,w88,w3,w6],[3,12,4,5,13,9,11,14,0,47,45]),([w0,w1,w2,w3,w133,w6],[3,4,5,23,9,26,8,2,51,47]),([w0,w1,w2,w70,w74,w3],[3,4,23,8,9,26,14,0,47,51,45,48]),([w77,w1,w2,w74,w3,w6],[2,1,3,9,4,5,8,15,51]),([w69,w19,w0,w1,w2,w6],[3,8,14,6,15,4,19,1,2,5,10,42,0]),([w134,w1,w2,w74,w3,w6],[2,4,5,9,8,11,14,24,15,18,49]),([w0,w1,w73,w74,w3,w6],[1,2,3,9,4,6,7,47]),([w67,w1,w92,w2,w3,w6],[4,3,2,5,7,11,1,18,6,25,14,10,0,47,45,51])]
noncomputable def s13_G5x12:=[([w69,w65,w2,w74,w3,w6],[4,5,3,9,1,8,11,12,14,24,15,17,18,45]),([w0,w1,w78,w3,w5,w6],[3,8,19,9,2,10,23,1,15,36,51]),([w0,w1,w2,w3,w135,w6],[2,3,5,8,9,10,23,19,6,36,51]),([w0,w1,w100,w74,w3,w6],[1,3,4,5,9,11,12,18,47,45,46])]
noncomputable def s13_G5x13:=[([w136,w1,w2,w3,w6],[4,8,10,3,5,9,6,18,45,46]),([w79,w1,w2,w3,w6],[1,3,4,5,7,8,6,15,13,9,12,0,45]),([w0,w1,w70,w100,w3],[10,26,12,11,4,8,18,45,0,53,48]),([w137,w1,w2,w74,w3,w6],[3,4,5,26,9,23,7,11,47,45,46]),([w81,w1,w2,w74,w3,w6],[1,3,4,5,9,11,12,18,47,45,46]),([w0,w124,w1,w2,w3,w96],[3,8,10,1,14,9,12,47,48,45,51]),([w0,w124,w1,w73,w3,w6],[3,4,11,10,5,9,1,7,0,47,45]),([w0,w91,w1,w73,w3,w6],[3,4,5,7,11,18,6,13,25,17,0,47,51])]
noncomputable def s13_G5x14:=[([w107,w67,w65,w1,w2,w3],[4,1,3,12,16,8,14,5,7,11,18,0,47]),([w67,w0,w1,w22,w71,w6],[3,4,5,23,26,7,11,9,14,29,0,47,45]),([w138,w0,w1,w2,w70,w3],[26,12,3,9,8,10,14,30,7,11,25,45,48]),([w0,w1,w2,w80,w71,w6],[2,3,1,9,15,6,5,4,0,51,48]),([w58,w0,w1,w2,w3,w80],[2,1,3,9,15,4,14,5,0,51,47,48]),([w83,w0,w1,w2,w3],[1,3,4,7,8,5,12,16,0,49,51])]
noncomputable def s13_G5x15:=[([w1,w127,w2,w3,w71,w6],[1,7,8,13,3,10,14,12,19,45]),([w67,w137,w1,w2,w3,w6],[3,4,26,23,5,9,8,11,47,45,46,48]),([w0,w102,w1,w98,w71,w6],[7,1,14,13,10,23,45,49]),([w0,w139,w1,w2,w71,w6],[3,1,8,14,13,10,9,2,7,6,30,49,45]),([w67,w81,w1,w2,w3,w6],[1,3,4,5,9,11,8,12,0,47,45,46]),([w69,w0,w1,w2,w71,w6],[3,8,14,2,42,5,6,11,9,0,47,49]),([w67,w82,w1,w2,w3,w6],[3,4,5,7,11,18,6,25,8,15,0,45,46,47])]
noncomputable def s13_G5x16:=[([w19,w119,w0,w1,w2,w6],[1,3,9,13,15,6,7,35,5,49,47,48]),([w77,w1,w2,w3,w6,w140],[2,3,5,9,11,23,19,15,13,51]),([w69,w50,w0,w2,w3,w6],[3,4,5,11,9,12,15,8,13,47]),([w95,w1,w2,w74,w3,w6],[1,2,3,4,5,47,51]),([w141,w1,w2,w74,w3,w6],[1,2,3,4,5,6,7,47]),([w141,w91,w1,w2,w3,w6],[3,4,5,7,11,18,6,1,13,25,0,47,45]),([w0,w91,w1,w88,w3,w6],[3,4,5,7,11,18,13,25,17,51,45,47])]
noncomputable def s13_G5x17:=[([w67,w65,w1,w2,w3,w6],[4,5,1,3,9,11,8,12,0,47,45,46]),([w67,w65,w1,w73,w3,w6],[3,12,13,9,4,5,7,8,11,25,0,47]),([w65,w1,w2,w73,w3,w6],[7,8,10,1,3,9,12,4,47]),([w67,w76,w1,w2,w3,w6],[3,4,13,5,12,9,7,15,0,49,45])]
noncomputable def s13_G5x18:=[([w0,w1,w22,w74,w71,w6],[3,5,23,9,4,14,7,28,0,47,49,45]),([w0,w1,w2,w142,w3,w6],[4,5,26,23,10,6,7,46,45]),([w67,w0,w1,w98,w3,w6],[3,4,13,23,5,9,7,15,49,45,48]),([w143,w0,w1,w2,w3,w6],[1,3,5,8,7,15,6,4,9,13,17,37,45,46]),([w0,w1,w2,w3,w80,w35],[2,3,15,1,9,5,14,4,0,51,46,47,48]),([w67,w0,w1,w100,w3,w6],[1,3,4,5,9,11,8,12,0,47,45,46])]
noncomputable def s13_G5x19:=[([w144,w119,w0,w1,w3,w6],[1,4,5,15,6,13,7,49,45]),([w0,w1,w2,w3,w145,w6],[2,3,4,5,15,6,23,9,45,46]),([w141,w1,w73,w3,w6],[1,2,3,4,5,7,11,18,6,25,0,51,47])]
noncomputable def s13_G5x20:=[([w0,w1,w70,w100,w3,w6],[3,10,11,23,9,47,45]),([w0,w1,w146,w98,w3,w6],[3,11,13,9,23,15,5,14,17,48,45,46,49]),([w0,w1,w147,w2,w3,w6],[1,3,4,7,11,5,13,9,15,34,49,45,48]),([w0,w1,w148,w104,w3,w6],[10,26,12,6,45,61]),([w50,w0,w91,w2,w3,w6],[3,4,5,11,9,1,15,18,2,47])]
noncomputable def s13_G5x21:=[([w65,w1,w2,w3,w149,w6],[4,5,15,6,14,2,46,45]),([w65,w1,w2,w3,w80,w6],[4,5,15,6,14,2,46,45]),([w150,w65,w1,w2,w3,w6],[5,8,7,1,3,12,16,22,0,47]),([w0,w1,w2,w70,w3,w151],[26,3,12,9,7,10,18,1,30,8,11,33,45,48]),([w0,w1,w2,w3,w80,w6],[1,2,4,5,15,6,14,46,45]),([w119,w0,w1,w98,w3,w6],[1,3,4,5,9,11,13,15,34,49]),([w0,w1,w2,w146,w3,w6],[3,11,13,10,9,23,14,17,2,48,45,47]),([w77,w1,w2,w3,w80,w6],[2,1,3,9,4,5,11,15,51]),([w0,w1,w2,w74,w152,w6],[1,2,3,9,4,5,14,10,51])]
noncomputable def s13_G5x22:=[([w65,w1,w2,w125,w3,w6],[4,10,1,3,6,9,7,12,8,21,0,45,47,46]),([w153,w0,w1,w2,w3,w6],[4,11,23,13,7,18,6,29,5,49,45,47]),([w119,w0,w1,w2,w3,w6],[1,3,4,5,9,11,13,15,34,49]),([w154,w0,w1,w2,w3,w6],[1,3,4,5,7,9,15,13,11,36,49]),([w85,w0,w1,w100,w3,w6],[3,8,12,26,9,18,5,4,11,0,48])]
noncomputable def s13_G5x23:=[([w67,w79,w1,w2,w3,w6],[4,12,13,5,3,9,7,8,11,25,15,0,45]),([w69,w0,w2,w22,w3,w6],[3,8,6,9,23,15,4,14,5,2,12,0,47]),([w155,w0,w1,w2,w3,w6],[1,3,10,18,14,9,12,30,17,45,46,48])]
noncomputable def s13_G5x24:=[([w19,w0,w1,w2,w80,w6],[2,1,3,9,4,14,5,0,51,48]),([w0,w91,w1,w2,w71,w6],[3,7,8,6,15,10,13,26,4,51,45])]
noncomputable def s13_G5x25:=[([w150,w0,w1,w22,w3,w6],[3,8,7,5,23,26,16,4,11,32,6,19,47]),([w67,w0,w1,w2,w70,w3],[3,4,23,26,7,9,18,32,0,47,49,45]),([w72,w0,w1,w2,w70,w3],[4,26,12,3,7,11,9,18,8,10,25,0,45,52,48]),([w156,w0,w1,w2,w3,w6],[3,4,5,8,23,9,6,2,15,7,45]),([w50,w0,w1,w73,w3,w6],[3,4,5,11,9,1,12,18,0,47,51]),([w157,w0,w1,w2,w3,w6],[1,3,5,9,10,13,19,11,8,17,45,47]),([w158,w0,w1,w2,w3,w6],[1,2,3,9,4,5,10,11,51,47]),([w0,w1,w159,w73,w3,w6],[3,4,5,7,11,18,6,13,25,17,0,51,47])]
noncomputable def s13_G5x26:=[([w65,w160,w1,w2,w3,w6],[4,5,15,6,7,17,46,45]),([w65,w1,w2,w74,w71,w6],[1,3,8,14,9,10,6,11,4,7,0,47]),([w65,w1,w2,w3,w161,w6],[8,11,10,14,1,3,4,47,45,46]),([w67,w0,w86,w1,w2,w6],[4,12,26,7,6,5,10,0,49,45,47])]
noncomputable def s13_G5x27:=[([w65,w1,w2,w3,w96,w6],[4,5,6,3,9,12,20,7,47]),([w0,w1,w2,w3,w162,w6],[3,4,5,11,23,9,10,2,7]),([w76,w1,w2,w3,w6,w163],[1,4,5,11,30,13,7,49,45]),([w76,w1,w2,w3,w6,w132],[3,4,5,13,9,12,1,7,11,49]),([w0,w1,w98,w3,w6,w163],[1,3,4,5,9,11,13,15,34,49]),([w0,w1,w98,w3,w6,w132],[3,4,5,13,9,23,7,11,49,45,46])]
noncomputable def s13_G5x28:=[([w65,w119,w1,w2,w3,w6],[4,5,15,6,7,17,46,45]),([w67,w19,w65,w1,w2,w6],[1,3,7,18,9,10,12,5,8,13,0,47]),([w0,w1,w70,w3,w71,w6],[3,23,26,27,5,9,28,0,47,45,49]),([w76,w119,w1,w2,w3,w6],[1,4,5,15,6,13,7,49,45]),([w67,w115,w0,w1,w2,w6],[3,4,12,26,5,9,10,18,30,15,49])]
noncomputable def s13_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s13_G5x0) (BN (BL s13_G5x1) (BL s13_G5x2))) (BN (BN (BL s13_G5x3) (BL s13_G5x4)) (BL s13_G5x5))) (BN (BL s13_G5x6) (BN (BL s13_G5x7) (BL s13_G5x8)))) (BN (BN (BL s13_G5x9) (BN (BL s13_G5x10) (BN (BL s13_G5x11) (BL s13_G5x12)))) (BN (BL s13_G5x13) (BL s13_G5x14)))) (BN (BN (BN (BL s13_G5x15) (BL s13_G5x16)) (BN (BN (BN (BL s13_G5x17) (BL s13_G5x18)) (BL s13_G5x19)) (BN (BL s13_G5x20) (BN (BL s13_G5x21) (BL s13_G5x22))))) (BN (BN (BL s13_G5x23) (BN (BL s13_G5x24) (BL s13_G5x25))) (BN (BL s13_G5x26) (BN (BL s13_G5x27) (BL s13_G5x28))))))
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x1 : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x2 : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x3 : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x4 : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x5 : K true s13_T s13_t 4 s13_D4 s13_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x6 : K true s13_T s13_t 4 s13_D4 s13_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x7 : K true s13_T s13_t 4 s13_D4 s13_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x8 : K true s13_T s13_t 4 s13_D4 s13_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x9 : K true s13_T s13_t 4 s13_D4 s13_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x10 : K true s13_T s13_t 4 s13_D4 s13_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x11 : K true s13_T s13_t 4 s13_D4 s13_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x12 : K true s13_T s13_t 4 s13_D4 s13_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x13 : K true s13_T s13_t 4 s13_D4 s13_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x14 : K true s13_T s13_t 4 s13_D4 s13_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x15 : K true s13_T s13_t 4 s13_D4 s13_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x16 : K true s13_T s13_t 4 s13_D4 s13_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x17 : K true s13_T s13_t 4 s13_D4 s13_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x18 : K true s13_T s13_t 4 s13_D4 s13_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x19 : K true s13_T s13_t 4 s13_D4 s13_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x20 : K true s13_T s13_t 4 s13_D4 s13_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x21 : K true s13_T s13_t 4 s13_D4 s13_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x22 : K true s13_T s13_t 4 s13_D4 s13_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x23 : K true s13_T s13_t 4 s13_D4 s13_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x24 : K true s13_T s13_t 4 s13_D4 s13_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x25 : K true s13_T s13_t 4 s13_D4 s13_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x26 : K true s13_T s13_t 4 s13_D4 s13_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x27 : K true s13_T s13_t 4 s13_D4 s13_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x28 : K true s13_T s13_t 4 s13_D4 s13_G5x28 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x0) (LN (LL s13_B s13_W s13_I4 s13_C5x1) (LL s13_B s13_W s13_I4 s13_C5x2))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x3) (LL s13_B s13_W s13_I4 s13_C5x4)) (LL s13_B s13_W s13_I4 s13_C5x5))) (LN (LL s13_B s13_W s13_I4 s13_C5x6) (LN (LL s13_B s13_W s13_I4 s13_C5x7) (LL s13_B s13_W s13_I4 s13_C5x8)))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x9) (LN (LL s13_B s13_W s13_I4 s13_C5x10) (LN (LL s13_B s13_W s13_I4 s13_C5x11) (LL s13_B s13_W s13_I4 s13_C5x12)))) (LN (LL s13_B s13_W s13_I4 s13_C5x13) (LL s13_B s13_W s13_I4 s13_C5x14)))) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x15) (LL s13_B s13_W s13_I4 s13_C5x16)) (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x17) (LL s13_B s13_W s13_I4 s13_C5x18)) (LL s13_B s13_W s13_I4 s13_C5x19)) (LN (LL s13_B s13_W s13_I4 s13_C5x20) (LN (LL s13_B s13_W s13_I4 s13_C5x21) (LL s13_B s13_W s13_I4 s13_C5x22))))) (LN (LN (LL s13_B s13_W s13_I4 s13_C5x23) (LN (LL s13_B s13_W s13_I4 s13_C5x24) (LL s13_B s13_W s13_I4 s13_C5x25))) (LN (LL s13_B s13_W s13_I4 s13_C5x26) (LN (LL s13_B s13_W s13_I4 s13_C5x27) (LL s13_B s13_W s13_I4 s13_C5x28))))))
noncomputable def s13_G6x0:=[([w164,w0,w1,w2,w74,w3,w6],[3,5,23,9,19,8,11,6,14,4,7,0,47,45,46]),([w67,w141,w1,w2,w3,w6],[1,4,5,2,3,7,11,18,6,13,0,25,14,51,47,45])]
noncomputable def s13_G6x1:=[([w65,w102,w1,w2,w3,w6],[4,7,8,5,11,15,12,17,45,0,46,47]),([w10,w65,w1,w2,w3,w6],[4,5,7,11,14,15,45,1,2,0,46,47]),([w67,w0,w1,w2,w22,w3,w6],[3,4,23,9,26,11,18,6,5,8,0,47,45,51,48]),([w165,w0,w1,w2,w3,w6],[7,8,4,5,11,26,23,10,2,45,0,46,47]),([w166,w0,w1,w2,w3,w6],[30,4,5,8,23,18,47,46,0,45,49,51]),([w76,w102,w1,w2,w3,w6],[4,7,5,1,11,13,15,45,12,0,49,47]),([w10,w0,w1,w2,w3,w6],[4,5,7,2,11,12,14,15,45,1,46,0,47]),([w0,w1,w98,w3,w6],[3,4,5,7,11,13,9,23,14,15,0,55,45,46,48,49]),([w0,w139,w1,w2,w3,w6],[3,4,5,1,8,11,9,14,13,15,2,7,34,10,0,49,45,46,47,48]),([w10,w77,w1,w2,w3,w6],[4,5,14,3,2,11,9,23,15,1,45,0,51,47]),([w107,w10,w0,w1,w2,w3,w6],[3,4,5,2,23,14,11,10,0,51,49,45,46]),([w0,w1,w100,w3,w6],[1,3,4,5,8,11,9,12,18,0,40,45,47,46,48,63]),([w0,w86,w1,w2,w3,w6],[4,7,12,26,5,15,45,0,49,47,56]),([w0,w167,w1,w2,w3,w6],[3,4,5,10,14,11,2,9,12,1,45,51,0,47]),([w69,w0,w1,w2,w3,w6],[3,4,5,14,18,6,15,2,9,0,46,45,49,59,48])]
noncomputable def s13_G6x2:=[([w107,w65,w1,w2,w3,w6],[4,5,1,3,8,10,12,16,14,15,7,11,25,0,47,45,46]),([w76,w1,w2,w3,w6],[3,4,5,7,11,13,9,12,15,45,2,0,49]),([w10,w0,w102,w2,w3,w6],[3,4,5,2,9,23,1,13,49,51,45]),([w0,w102,w1,w98,w3,w6],[3,7,4,5,1,11,14,9,13,15,34,23,0,46,45,49,55]),([w77,w1,w2,w3,w6],[2,1,3,4,5,8,11,9,15,45,0,51]),([w106,w0,w1,w2,w3,w6],[3,13,4,5,7,8,10,11,14,47,0,51,45,46]),([w0,w168,w1,w2,w3,w6],[3,4,5,10,14,18,12,16,47,46,49,45]),([w0,w1,w78,w3,w6],[3,4,5,10,14,18,12,15,16,47,0,49]),([w0,w1,w73,w3,w6],[1,3,4,5,7,8,11,9,6,0,47,51,74,48])]
noncomputable def s13_G6x3:=[([w19,w65,w1,w2,w3,w6],[7,8,1,3,9,12,4,10,0,5,45,47]),([w58,w65,w1,w2,w3,w6],[10,1,3,9,4,8,12,18,5,45,0,47]),([w0,w1,w2,w74,w3,w5,w6],[3,5,9,19,2,23,8,6,1,10,11,34,0,51]),([w10,w58,w0,w1,w2,w3,w6],[3,2,9,11,23,4,8,15,5,1,0,45,47,48]),([w115,w0,w1,w2,w3,w6],[3,4,5,12,26,18,14,9,10,30,0,49,45,46,47,48]),([w113,w0,w1,w2,w3,w6],[1,2,3,9,4,8,10,11,14,19,5,7,49,0,47,45,46]),([w19,w0,w1,w2,w74,w6],[1,2,3,9,4,6,8,10,14,19,11,5,7,47,0,49]),([w0,w1,w2,w74,w3,w114,w6],[3,4,5,9,2,8,11,14,6,19,7,24,10,0,49,46])]
noncomputable def s13_G6x4:=[([w65,w1,w169,w2,w3,w6],[4,7,8,5,1,12,11,15,9,17,45,0,46,47]),([w58,w0,w102,w1,w2,w3,w6],[3,1,9,11,13,4,8,15,35,2,5,17,0,45,47,48]),([w10,w117,w0,w2,w3,w6],[3,4,5,2,23,26,1,11,45,51,0,49]),([w95,w1,w2,w3,w71,w6],[1,8,2,14,3,13,45,4,0,51,47,48])]
noncomputable def s13_G6x5:=[([w137,w1,w2,w3,w6],[3,4,5,7,8,11,26,23,9,45,0,47]),([w81,w1,w2,w3,w6],[1,3,4,5,8,11,9,12,18,45,0,47]),([w170,w1,w2,w3,w6],[2,4,5,8,20,18,45,47]),([w67,w50,w0,w1,w2,w3,w6],[3,4,5,1,9,11,12,14,18,0,47,45,51,56]),([w67,w0,w1,w159,w2,w3,w6],[3,4,5,7,11,18,6,13,25,10,14,0,51,73,45,46])]
noncomputable def s13_G6x6:=[([w0,w1,w2,w3,w171,w6],[1,2,3,5,10,9,11,19,8,45,51,47]),([w0,w1,w2,w3,w109,w6],[1,2,3,4,5,8,7,9,10,0,51,46,45,66,47]),([w0,w124,w1,w2,w74,w3,w6],[3,4,5,1,9,11,12,18,14,0,47,45,46,49]),([w0,w1,w2,w3,w122,w6],[2,3,4,8,7,20,9,5,6,19,47,0,46,45]),([w67,w0,w1,w2,w71,w6],[1,3,13,5,6,7,10,18,11,4,8,47,0,51,45])]
noncomputable def s13_G6x7:=[([w172,w65,w1,w2,w3,w6],[4,5,10,8,6,18,45,1,2,0,46]),([w0,w1,w2,w128,w3,w6],[4,7,8,23,13,11,15,45,29,0,49,47]),([w173,w0,w1,w2,w3,w6],[3,7,5,11,23,9,10,2,14,19,4,13,45,0,46,47]),([w174,w0,w1,w2,w3,w6],[3,4,5,2,11,9,23,15,14,38,10,13,46,0,51,45,47]),([w67,w0,w1,w2,w74,w3],[1,3,4,5,8,14,7,18,51,49,0,47])]
noncomputable def s13_G6x8:=[([w65,w1,w2,w3,w175,w6],[4,5,7,1,11,12,14,15,3,2,45,46,0,47]),([w65,w1,w176,w2,w3,w6],[4,10,11,5,1,8,18,45,0,46,47]),([w19,w0,w102,w1,w2,w6],[7,8,1,10,4,11,13,15,45,2,5,0,49]),([w120,w0,w124,w1,w3,w6],[10,4,5,1,8,18,45,46,0,47,51,63]),([w19,w0,w1,w3,w6,w35],[1,3,2,4,8,5,9,19,18,21,22,0,47,45,51])]
noncomputable def s13_G6x9:=[([w65,w1,w2,w74,w3,w6],[4,5,1,3,9,8,11,14,12,6,0,7,24,47,45,46]),([w144,w0,w102,w1,w3,w6],[7,4,5,1,11,13,15,49,2,45,0,47,55]),([w0,w102,w2,w3,w5,w6],[3,4,9,2,5,23,1,34,13,36,11,45,49,0]),([w10,w19,w0,w1,w2,w6],[3,8,14,2,23,4,9,10,11,15,5,1,45,0,51]),([w81,w124,w1,w2,w3,w6],[4,10,11,5,3,1,8,18,45,0,46,47]),([w0,w124,w1,w2,w3,w109,w6],[3,4,5,1,8,9,12,18,10,40,2,7,0,46,66,49,51]),([w0,w1,w2,w177,w3,w6],[1,2,3,5,7,8,9,19,45,47]),([w0,w1,w2,w130,w3,w6],[2,3,4,5,18,14,20,9,6,47,0,46,45]),([w19,w0,w1,w3,w71,w6],[1,3,8,9,4,14,19,51,49,0,47]),([w58,w0,w1,w3,w71,w6],[1,3,2,4,8,9,19,18,47,0,48,45]),([w0,w1,w2,w131,w3,w6],[1,2,3,4,5,8,35,9,11,6,47,0,45,46]),([w0,w1,w2,w74,w3,w132],[1,3,4,5,7,8,14,18,11,47,0,49,51]),([w67,w0,w1,w88,w3,w6],[3,13,4,5,7,11,18,6,14,47,0,51,45,74])]
noncomputable def s13_G6x10:=[([w107,w0,w1,w2,w3,w5,w6],[3,5,2,9,23,19,8,10,16,1,6,15,36,0,51]),([w10,w0,w1,w2,w74,w3,w6],[3,4,5,2,9,23,14,11,15,38,1,6,0,51,47]),([w0,w1,w2,w3,w96,w71,w6],[1,3,2,9,14,13,4,47,0,48,51]),([w69,w0,w1,w2,w74,w3,w6],[3,4,5,2,9,8,11,14,6,24,15,18,0,49,45])]
noncomputable def s13_G6x11:=[([w65,w124,w1,w2,w3,w6],[4,10,11,5,8,18,45,0,46,47]),([w0,w1,w2,w70,w3],[4,7,8,10,26,12,11,0,45,52]),([w0,w124,w1,w100,w3,w6],[3,10,11,4,5,1,8,9,12,18,40,0,46,45,47,63]),([w0,w178,w1,w2,w3,w6],[3,5,7,8,10,11,13,9,19,1,17,28,45,0,46,47,55]),([w0,w179,w1,w2,w3,w6],[3,5,8,10,35,12,16,19,47,28,46,45,49,51,63]),([w0,w180,w1,w2,w3,w6],[3,4,7,8,10,5,1,9,47,46,0,51,45]),([w0,w91,w1,w2,w3,w6],[3,4,5,7,8,6,15,13,9,26,0,46,51,45,56,48])]
noncomputable def s13_G6x12:=[([w65,w1,w2,w3,w6,w181],[4,5,10,1,8,13,6,18,3,2,45,0,46]),([w115,w0,w124,w1,w2,w3,w6],[3,4,5,1,8,9,12,18,10,40,13,14,0,46,67,51]),([w19,w0,w124,w1,w2,w3,w6],[3,1,8,9,12,10,5,18,45,0,47,48,51,49]),([w107,w67,w0,w1,w2,w3],[3,4,12,5,7,8,14,18,10,6,49,0,51])]
noncomputable def s13_G6x13:=[([w0,w102,w1,w2,w71,w6],[3,7,8,1,5,11,13,10,9,15,14,0,45,57,49,51]),([w10,w0,w1,w2,w71,w6],[3,8,14,2,10,5,11,23,9,15,4,1,45,0,51])]
noncomputable def s13_G6x14:=[([w67,w164,w0,w1,w2,w3,w6],[3,5,26,23,7,11,18,6,4,8,9,19,0,47,45,48]),([w10,w0,w1,w2,w3,w6,w140],[3,4,5,2,9,11,23,15,19,14,38,10,13,0,46,47]),([w67,w0,w124,w1,w2,w3,w6],[3,4,1,5,11,9,8,12,7,0,47,45,46,51]),([w0,w1,w2,w74,w3,w71,w6],[1,3,2,9,5,8,14,13,0,47,49,51]),([w0,w1,w2,w74,w3,w161,w6],[1,3,2,9,5,8,11,14,12,16,18,47,49]),([w67,w0,w1,w2,w74,w3,w6],[1,3,4,2,5,9,13,0,47]),([w67,w0,w91,w1,w2,w3,w6],[3,4,5,7,11,18,6,13,25,8,15,17,0,51,47,45,46])]
noncomputable def s13_G6x15:=[([w67,w65,w1,w2,w3,w6],[4,5,1,3,7,11,13,9,18,6,0,12,8,25,47,45,46]),([w0,w1,w22,w3,w71,w6],[3,7,5,23,27,9,26,14,0,45,28,29,47,48,49]),([w0,w102,w1,w2,w98,w3,w6],[3,7,8,1,9,11,13,14,23,0,45,49,55]),([w0,w1,w2,w98,w3,w6],[3,7,11,13,9,23,14,15,45,4,17,48,0,47]),([w0,w1,w2,w100,w3,w6],[1,8,9,11,12,18,45,4,48,47,49,51]),([w67,w0,w1,w2,w3,w6],[3,4,13,5,7,11,18,6,8,47,0,51,45,46]),([w67,w0,w1,w73,w3,w6],[1,3,4,5,7,11,9,18,13,6,0,25,8,51,74,47]),([w0,w1,w2,w73,w3,w6],[1,3,7,11,18,6,47,4,51,0,48])]
noncomputable def s13_G6x16:=[([w0,w1,w22,w3,w6,w35],[3,11,4,8,5,23,26,16,18,28,32,45,0,47]),([w0,w124,w1,w2,w3,w71,w6],[3,1,8,10,9,12,4,18,0,45,47,48,46,51]),([w95,w1,w2,w3,w6],[1,2,3,4,5,7,8,6,9,45,0,47,51]),([w0,w178,w1,w2,w3,w71,w6],[3,7,8,13,14,17,19,45,48,51,47,46]),([w141,w1,w2,w3,w6],[1,2,3,4,5,7,11,9,14,45,0,47,51])]
noncomputable def s13_G6x17:=[([w0,w1,w2,w70,w3,w6],[3,4,10,23,11,26,9,0,45,32,47,49,51]),([w119,w0,w1,w2,w3,w6],[1,3,4,5,15,6,9,13,7,12,35,0,49,47,46,56,48]),([w10,w0,w1,w2,w3,w80,w6],[3,4,5,2,9,11,23,15,14,38,1,6,0,46,47,59]),([w0,w1,w2,w3,w80,w6],[2,1,3,4,5,15,9,6,14,0,46,51,47,59,48]),([w0,w1,w148,w2,w3,w6],[4,10,26,12,6,5,18,45,0,60,49,47]),([w0,w1,w2,w3,w152,w6],[1,2,3,4,5,14,9,15,45,51,0,47,59]),([w0,w1,w2,w125,w3,w6],[1,3,4,10,11,7,13,9,19,8,21,47,0,51,45,46]),([w150,w0,w1,w2,w3,w6],[1,3,5,8,35,11,6,47,22,0,51,45,46])]
noncomputable def s13_G6x18:=[([w182,w0,w1,w2,w3,w6],[3,4,5,8,23,26,9,11,15,45,0,51,47]),([w0,w1,w2,w22,w74,w3,w6],[3,9,23,4,8,11,6,14,5,7,0,47,45,48,49]),([w0,w1,w2,w183,w3,w6],[2,3,11,9,23,15,45,5,48,51]),([w0,w124,w1,w2,w100,w3,w6],[3,10,11,9,1,8,47,45,46]),([w184,w0,w1,w2,w3,w6],[2,3,5,4,7,20,9,14,40,45,47]),([w50,w0,w1,w2,w74,w3,w6],[3,4,5,9,1,11,7,12,8,0,47,45,49,59])]
noncomputable def s13_G6x19:=[([w65,w1,w2,w3,w71,w6],[7,8,1,3,5,10,13,9,14,12,0,4,45,47]),([w185,w0,w1,w2,w3],[4,5,7,8,23,26,45,47]),([w119,w0,w102,w1,w2,w3,w6],[3,4,5,1,9,11,13,15,7,34,6,12,0,46,56,47]),([w0,w102,w1,w2,w3,w71,w6],[3,7,8,1,13,14,45,49,51,47,48]),([w117,w0,w1,w2,w3,w6,w132],[3,4,5,9,1,26,18,6,15,0,49,51]),([w0,w1,w2,w74,w71,w6],[1,3,2,5,8,14,9,6,10,11,13,0,47,49,51]),([w0,w1,w2,w3,w161,w6],[1,3,11,14,18,12,9,6,47,4,48,0,45,46])]
noncomputable def s13_G6x20:=[([w65,w1,w2,w3,w6,w35],[10,11,1,3,5,8,12,16,18,4,45,0,47]),([w0,w102,w1,w2,w3,w6,w35],[3,1,11,5,8,35,9,15,2,4,13,17,0,45,46,47,48]),([w10,w0,w1,w2,w3,w6,w35],[3,2,11,5,8,9,23,15,4,1,0,45,46,47,48]),([w67,w117,w0,w1,w2,w3,w6],[3,4,5,1,9,26,18,6,2,10,38,11,0,49,45])]
noncomputable def s13_G6x21:=[([w65,w1,w2,w3,w6,w132],[4,5,1,3,9,12,7,10,18,15,8,11,24,0,47,45,46]),([w0,w102,w1,w2,w3,w6,w163],[3,4,5,1,9,11,13,15,2,7,34,10,0,49,47]),([w0,w102,w1,w2,w3,w6,w132],[3,4,5,1,9,7,13,15,2,11,10,36,0,49,47]),([w67,w0,w102,w1,w2,w3,w6],[3,4,1,5,7,9,13,11,2,15,34,6,0,49,45,47]),([w0,w1,w2,w3,w96,w6],[1,2,3,4,5,10,9,11,14,47,0,51,45,46]),([w67,w19,w0,w1,w2,w6],[3,13,4,7,18,10,6,19,11,5,8,47,0,51,45])]
noncomputable def s13_D6 : BTree StP := (BN (BN (BN (BN (BN (BL s13_G6x0) (BN (BL s13_G6x1) (BL s13_G6x2))) (BN (BL s13_G6x3) (BL s13_G6x4))) (BN (BL s13_G6x5) (BL s13_G6x6))) (BN (BN (BL s13_G6x7) (BN (BL s13_G6x8) (BN (BL s13_G6x9) (BL s13_G6x10)))) (BN (BL s13_G6x11) (BL s13_G6x12)))) (BN (BN (BN (BL s13_G6x13) (BL s13_G6x14)) (BN (BN (BL s13_G6x15) (BL s13_G6x16)) (BL s13_G6x17))) (BN (BL s13_G6x18) (BN (BN (BL s13_G6x19) (BL s13_G6x20)) (BL s13_G6x21)))))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x2 : K true s13_T s13_t 5 s13_D5 s13_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x3 : K true s13_T s13_t 5 s13_D5 s13_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x4 : K true s13_T s13_t 5 s13_D5 s13_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x5 : K true s13_T s13_t 5 s13_D5 s13_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x6 : K true s13_T s13_t 5 s13_D5 s13_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x7 : K true s13_T s13_t 5 s13_D5 s13_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x8 : K true s13_T s13_t 5 s13_D5 s13_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x9 : K true s13_T s13_t 5 s13_D5 s13_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x10 : K true s13_T s13_t 5 s13_D5 s13_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x11 : K true s13_T s13_t 5 s13_D5 s13_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x12 : K true s13_T s13_t 5 s13_D5 s13_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x13 : K true s13_T s13_t 5 s13_D5 s13_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x14 : K true s13_T s13_t 5 s13_D5 s13_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x15 : K true s13_T s13_t 5 s13_D5 s13_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x16 : K true s13_T s13_t 5 s13_D5 s13_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x17 : K true s13_T s13_t 5 s13_D5 s13_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x18 : K true s13_T s13_t 5 s13_D5 s13_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x19 : K true s13_T s13_t 5 s13_D5 s13_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x20 : K true s13_T s13_t 5 s13_D5 s13_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x21 : K true s13_T s13_t 5 s13_D5 s13_G6x21 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LN (LL s13_B s13_W s13_I5 s13_C6x1) (LL s13_B s13_W s13_I5 s13_C6x2))) (LN (LL s13_B s13_W s13_I5 s13_C6x3) (LL s13_B s13_W s13_I5 s13_C6x4))) (LN (LL s13_B s13_W s13_I5 s13_C6x5) (LL s13_B s13_W s13_I5 s13_C6x6))) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x7) (LN (LL s13_B s13_W s13_I5 s13_C6x8) (LN (LL s13_B s13_W s13_I5 s13_C6x9) (LL s13_B s13_W s13_I5 s13_C6x10)))) (LN (LL s13_B s13_W s13_I5 s13_C6x11) (LL s13_B s13_W s13_I5 s13_C6x12)))) (LN (LN (LN (LL s13_B s13_W s13_I5 s13_C6x13) (LL s13_B s13_W s13_I5 s13_C6x14)) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x15) (LL s13_B s13_W s13_I5 s13_C6x16)) (LL s13_B s13_W s13_I5 s13_C6x17))) (LN (LL s13_B s13_W s13_I5 s13_C6x18) (LN (LN (LL s13_B s13_W s13_I5 s13_C6x19) (LL s13_B s13_W s13_I5 s13_C6x20)) (LL s13_B s13_W s13_I5 s13_C6x21)))))
noncomputable def s13_G7x0:=[([w65,w1,w2,w3,w6],[4,5,7,8,10,11,1,3,9,12,0,13,45,43]),([w0,w102,w1,w2,w3,w6],[3,4,7,8,5,1,11,9,0,13,15,2,34,45,49,54,46,47,44]),([w10,w0,w1,w2,w3,w6],[3,4,5,8,14,11,2,9,23,0,15,38,45,46,51,54,47,58]),([w117,w0,w1,w2,w3,w6],[3,4,5,18,9,1,10,6,26,45,2,38,0,49,54,47]),([w19,w0,w1,w2,w3,w6],[1,2,3,7,8,9,4,10,19,0,5,45,47,44,49,51,70]),([w58,w0,w1,w2,w3,w6],[1,2,3,10,9,11,4,8,35,19,47,0,5,45,44]),([w107,w0,w1,w2,w3,w6],[3,4,12,5,8,10,16,14,15,47,0,7,25,49,71,44,45])]
noncomputable def s13_G7x1:=[([w164,w0,w1,w2,w3,w6],[3,7,8,11,5,26,9,23,19,45,0,4,47,43,44]),([w0,w1,w2,w3,w5,w6],[3,5,8,9,2,19,10,23,6,45,0,1,11,34,51,47]),([w0,w124,w1,w2,w3,w6],[3,4,10,11,5,1,8,9,0,12,18,45,40,47,46,62,44]),([w172,w0,w1,w2,w3,w6],[3,4,5,6,2,8,9,20,18,47,41,0,45,46,62]),([w0,w1,w2,w74,w3,w6],[1,2,3,4,5,9,8,11,14,0,6,7,24,47,49,71,45])]
noncomputable def s13_G7x2:=[([w0,w1,w2,w22,w3,w6],[3,7,10,11,9,8,23,4,26,0,45,5,47,44]),([w0,w1,w2,w3,w6,w28],[3,5,11,9,2,19,7,20,14,45,1,8,40,0,47]),([w50,w0,w1,w2,w3,w6],[3,4,5,11,9,1,7,15,12,14,45,41,0,47,62,68]),([w0,w1,w2,w3,w71,w6],[1,3,7,2,8,9,5,10,0,13,14,4,45,47,44,51,69]),([w0,w1,w2,w3,w6,w35],[1,3,10,11,16,8,12,5,35,0,47,4,45,44]),([w0,w1,w2,w3,w6,w132],[1,3,4,5,9,7,10,18,15,47,0,8,11,24,51,45]),([w67,w0,w1,w2,w3,w6],[1,3,4,5,7,11,13,9,0,18,6,25,47,51,72,45,71,44])]
noncomputable def s13_D7 : BTree StP := (BN (BN (BL s13_G7x0) (BL s13_G7x1)) (BL s13_G7x2))
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x1 : K true s13_T s13_t 6 s13_D6 s13_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C7x2 : K true s13_T s13_t 6 s13_D6 s13_G7x2 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LN (LN (LL s13_B s13_W s13_I6 s13_C7x0) (LL s13_B s13_W s13_I6 s13_C7x1)) (LL s13_B s13_W s13_I6 s13_C7x2))
noncomputable def s13_G8x0:=[([w0,w1,w2,w3,w6],[1,2,3,4,5,7,8,10,9,11,0,43,44])]
noncomputable def s13_D8 : BTree StP := (BL s13_G8x0)
set_option maxHeartbeats 0 in theorem s13_C8x0 : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_C8x0)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 48 (rfl)
def s14_T : Nat := 0xae00ae00ae00ae00ae00ae00ae00ae0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x22222222222222222222222222222222,3,[2,3]),(0x88888888888888888888888888888888,3,[2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s6_B s6_L rfl,mkSlice (w:=3) s14_B s6_B s6_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s14_t : Tabs := (2,12,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (6,4)) (RL (9,3))) (RL (9,13))) (RN (RN (RL (11,10)) (RL (9,15))) (RL (9,1)))) (RN (RN (RN (RL (5,4)) (RL (6,10))) (RL (6,14))) (RN (RN (RL (6,2)) (RL (5,13))) (RL (5,1))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w186,w1,w2,w3],[2,3,4,6,7,8]),([w95,w1,w2,w3],[2,3,4,5,6,12]),([w187,w19,w0,w1],[2,3,1,4,5,9,8,10])]
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
set_option maxHeartbeats 0 in theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
noncomputable def s14_G4x0:=[([w0,w1,w25,w2,w3],[2,1,3,4,7,5,6,8,9,10,0,13,14]),([w0,w1,w2,w3,w71],[2,1,3,5,6,4,7,10,11,12,0,13,14]),([w187,w0,w1,w2,w3],[2,3,1,5,7,4,6,9,11,0,13,14]),([w19,w0,w1,w2,w3],[2,3,4,6,8,12,5,7,0,13,14])]
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
set_option maxHeartbeats 0 in theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
noncomputable def s14_G5x0:=[([w0,w1,w2,w3],[2,3,4,5,6,7,0,13,14])]
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 5 (rfl)
def s15_T : Nat := 0x2eccc0002eccc0002eccc0002eccc0
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[1,0,4,3]),(0x4040404040404040404040404040404,3,[3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,4,2]),(0x440044004400440044004400440044,3,[2,4]),(0xff000000ff000000ff000000ff0000,3,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s15_B s7_B s7_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=2) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=2) s15_B s6_B s6_L rfl,mkSlice (w:=16) s15_B s4_B s4_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (4,[]))) (RN (RL (0,[])) (RL (0,[(0,0,3)])))) (RN (RN (RL (3,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[])) (RL (5,[])))))
def s15_t : Tabs := (8,14,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (6,4)) (RL (19,23))) (RN (RL (21,29)) (RL (21,22)))) (RN (RN (RL (6,2)) (RL (18,16))) (RL (17,1)))) (RN (RN (RN (RL (17,16)) (RL (21,20))) (RN (RL (6,22)) (RL (17,23)))) (RN (RN (RL (10,2)) (RL (18,26))) (RL (11,9))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0:=[([w1,w176,w2,w3,w6],[1,3,4,11,5,9,12,19,15])]
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
noncomputable def s15_G6x0:=[([w65,w1,w2,w3,w6],[3,4,5,7,1,2,11,9,10,19,0,15,17]),([w48,w1,w2,w3,w6],[1,3,4,5,2,9,11,19,13,15,17]),([w164,w0,w1,w3,w6],[4,5,1,3,9,14,19,11,15,20]),([w0,w124,w1,w2,w3,w6],[3,4,5,9,1,7,8,12,19,15,21,22]),([w172,w0,w1,w2,w3,w6],[2,3,4,5,9,11,7,1,13,14,15,22,17])]
noncomputable def s15_D6 : BTree StP := (BL s15_G6x0)
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
noncomputable def s15_G7x0:=[([w0,w1,w2,w3,w6],[1,2,3,4,5,6,7,9,11,0,15,16,17,18])]
noncomputable def s15_D7 : BTree StP := (BL s15_G7x0)
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LL s15_B s15_W s15_I6 s15_C7x0)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchT s15_B s15_I7 48 (rfl)
def stop_T : Nat := 0x55555f5a00084c0855555f5a00084c08
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,2,10),(4,10,26),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,6,[5,3,1,2,4]),(0xcccccccccccccccccccccccccccccccc,9,[5,3,4,2,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[1,5,3,0,4]),(0x4040404040404040404040404040404,3,[5,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[1,5,4,2,0]),(0xcc00cc00cc00cc00cc00cc00cc00cc,6,[5,4,2,0]),(0xa000a000a000a000a000a000a000a,3,[1,5,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0,4,2,5]),(0xf000f000f000f000f000f000f000f00,4,[5,1,0,4]),(0x5555000055550000555500005555,4,[3,5,2,1]),(0xff000000ff000000ff000000ff,6,[5,1,0,2]),(0xc0000000c0000000c0000000c0000,3,[0,5]),(0xcccccccc00000000cccccccc,5,[0,3,2,4]),(0xc0c0c0c000000000c0c0c0c,3,[0,3,4]),(0xcccc000000000000cccc,3,[3,0,2]),(0x30003000000000003000300000000,3,[0,4]),(0xc000c00000000000c000c00000000,3,[0,4]),(0x33000000000000003300000000,3,[0,2]),(0xcc00000000000000cc00000000,3,[0,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s3_B s3_L rfl,mkSlice (w:=2) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=2) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=2) stop_B s7_B s7_L rfl,mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSliceN (w:=10) stop_B s8_B s8_L rfl,mkSlice (w:=8) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=18) stop_B s6_B s6_L rfl,mkSlice (w:=2) stop_B s5_B s5_L rfl,mkSlice (w:=2) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s4_B s4_L rfl,mkSlice (w:=32) stop_B s6_B s6_L rfl,mkSlice (w:=34) stop_B s6_B s6_L rfl,mkSlice (w:=32) stop_B s6_B s6_L rfl,mkSlice (w:=34) stop_B s6_B s6_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (2,[(0,3,1),(1,5,2)]))) (RN (RL (2,[(0,3,4),(3,5,1)])) (RL (1,[(3,1,2)])))) (RN (RN (RL (18,[])) (RL (1,[(3,4,0),(1,5,1)]))) (RN (RL (1,[(2,4,2),(1,5,1),(3,4,0)])) (RL (1,[(1,2,0)]))))) (RN (RN (RN (RL (9,[])) (RL (2,[(0,3,1),(1,3,1),(3,5,6)]))) (RN (RL (2,[(1,3,4),(0,3,1),(3,6,0)])) (RL (1,[(0,2,0),(1,4,5)])))) (RN (RN (RL (2,[(1,3,2),(0,5,1)])) (RL (2,[(2,0,1),(3,5,4),(1,3,6)]))) (RN (RL (2,[(3,3,4),(3,5,0)])) (RL (2,[(3,4,1),(3,5,0)])))))) (RN (RN (RN (RN (RL (1,[(1,4,1),(2,4,1)])) (RL (2,[(0,3,1),(1,5,2),(2,6,4)]))) (RN (RL (14,[])) (RL (1,[(1,1,0),(0,2,5)])))) (RN (RN (RL (2,[(1,3,2),(2,0,1),(3,2,4)])) (RL (1,[(3,4,0),(1,1,0),(0,2,6)]))) (RN (RL (2,[(2,3,4),(1,3,1)])) (RL (1,[(2,2,0),(1,5,4)]))))) (RN (RN (RN (RL (0,[(0,2,1)])) (RL (1,[(2,4,0)]))) (RN (RL (2,[(1,3,4),(0,5,1),(1,2,6)])) (RL (1,[(0,2,0),(1,3,5),(1,4,6)])))) (RN (RN (RL (2,[(2,3,2),(3,5,1)])) (RL (2,[(2,0,1),(0,4,1),(1,2,6)]))) (RL (2,[(3,3,4),(0,3,1)])))))) (RN (RN (RN (RN (RN (RL (2,[(1,3,2)])) (RL (2,[(0,3,1),(1,5,2),(3,5,4)]))) (RN (RL (2,[(0,3,4),(1,3,4),(3,5,6)])) (RL (1,[(1,1,0),(0,4,5)])))) (RN (RN (RL (4,[(2,0,1),(3,5,4)])) (RL (2,[(3,3,1),(2,0,1)]))) (RN (RL (1,[(2,4,2),(3,5,0)])) (RL (1,[(1,2,0),(3,4,5)]))))) (RN (RN (RN (RL (4,[(0,4,1)])) (RL (2,[(0,3,1),(3,2,4)]))) (RN (RL (2,[(1,3,4),(2,3,1),(3,6,5)])) (RL (2,[(0,4,1),(2,0,5)])))) (RN (RN (RL (1,[(2,4,1)])) (RL (2,[(2,0,1),(3,2,4)]))) (RL (2,[(3,3,4),(1,5,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,3,1),(3,5,1)]))) (RN (RL (2,[(1,3,4)])) (RL (2,[(3,2,1)])))) (RN (RN (RL (1,[(1,4,1),(1,1,0)])) (RL (2,[(2,0,1),(3,5,3)]))) (RN (RL (2,[(2,3,4),(3,3,1),(3,6,0)])) (RL (1,[(3,2,0)]))))) (RN (RN (RN (RL (1,[(1,4,1),(3,4,0),(1,1,0)])) (RL (1,[(3,4,0)]))) (RN (RL (1,[(2,4,2),(1,5,1)])) (RL (10,[(3,2,3)])))) (RN (RN (RL (2,[(2,3,2),(1,2,4)])) (RL (1,[(1,1,2)]))) (RL (2,[(0,3,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,4,0),(1,5,1),(2,6,2)]))) (RN (RL (2,[(0,3,4),(1,3,4)])) (RL (1,[(1,1,0)])))) (RN (RN (RL (4,[(2,0,1)])) (RL (2,[(3,3,1),(1,5,4)]))) (RN (RL (1,[(2,4,2),(1,5,0)])) (RL (2,[(1,4,1),(0,3,5)]))))) (RN (RN (RN (RL (2,[(1,3,2),(0,3,1)])) (RL (2,[(0,3,1),(2,0,1),(1,6,5)]))) (RN (RL (1,[(1,4,2),(0,4,0),(1,6,1)])) (RL (1,[(0,2,0),(2,4,5)])))) (RN (RN (RL (4,[(3,4,1)])) (RL (2,[(2,0,1),(3,5,4),(1,2,6)]))) (RL (2,[(3,3,4),(2,0,1)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (2,[(0,3,1),(1,5,4)]))) (RN (RL (2,[(0,3,4),(3,3,1),(1,6,5)])) (RL (1,[(1,1,0),(3,2,5)])))) (RN (RN (RL (2,[(1,3,2),(3,2,4)])) (RL (2,[(2,0,1)]))) (RN (RL (2,[(2,3,4),(3,3,1)])) (RL (1,[(2,2,0),(3,5,4)]))))) (RN (RN (RN (RL (12,[])) (RL (1,[(2,4,0),(3,4,0)]))) (RN (RL (1,[(2,4,2)])) (RL (1,[(0,2,0),(1,3,5),(2,4,6)])))) (RN (RN (RL (2,[(2,3,2),(2,0,1)])) (RL (2,[(2,0,1),(3,4,1),(1,5,6)]))) (RL (2,[(3,3,4),(2,0,1),(1,6,5)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (2,[(0,3,1),(1,5,2),(2,0,1)]))) (RN (RL (1,[(0,4,2),(1,4,2),(3,5,6),(1,7,1)])) (RL (1,[(1,1,0),(3,4,5)])))) (RN (RN (RL (0,[(2,2,0)])) (RL (2,[(3,3,1),(3,2,4)]))) (RN (RL (1,[(2,4,2),(3,4,2)])) (RL (1,[(2,2,0)]))))) (RN (RN (RN (RL (8,[])) (RL (1,[(1,4,0)]))) (RN (RL (2,[(1,3,4),(2,0,1)])) (RL (10,[(0,2,3)])))) (RN (RN (RL (2,[(2,3,2),(0,5,1)])) (RL (2,[(2,0,1),(0,4,1),(1,3,6)]))) (RL (2,[(3,3,4),(1,5,2),(0,3,1)]))))) (RN (RN (RN (RN (RL (1,[(1,4,1),(2,4,1),(2,5,2)])) (RL (1,[(0,4,0),(1,4,0),(3,5,6)]))) (RN (RL (2,[(1,3,4),(0,3,1)])) (RL (1,[(0,2,0)])))) (RN (RN (RL (1,[(1,4,1),(1,1,0),(0,2,6)])) (RL (2,[(2,0,1),(1,5,4)]))) (RN (RL (2,[(3,3,4)])) (RL (2,[(3,4,1),(1,5,3)]))))) (RN (RN (RN (RL (4,[(0,0,4)])) (RL (2,[(3,3,1),(3,5,0)]))) (RN (RL (2,[(2,3,4),(1,5,2),(1,3,1)])) (RL (1,[(0,2,0),(1,1,5)])))) (RN (RN (RL (2,[(0,3,4)])) (RL (2,[(1,2,4),(1,2,1),(0,3,6)]))) (RL (2,[(0,3,1),(3,5,0),(1,5,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,4,0),(1,5,1)]))) (RN (RL (2,[(0,3,4),(3,5,1),(2,0,1)])) (RL (2,[(1,2,1)])))) (RN (RN (RL (1,[(1,4,1),(0,5,0)])) (RL (2,[(3,3,1),(1,5,2)]))) (RN (RL (2,[(2,3,4),(1,5,2),(2,0,1)])) (RL (1,[(1,2,0),(0,4,5)]))))) (RN (RN (RN (RL (13,[])) (RL (2,[(0,3,1),(2,0,1)]))) (RN (RL (2,[(1,3,4),(0,3,1),(1,6,2)])) (RL (2,[(0,4,1),(1,3,5)])))) (RN (RN (RL (2,[(1,3,2),(3,5,1)])) (RL (2,[(2,0,1),(3,5,4),(2,3,6)]))) (RL (1,[(3,4,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (2,[(1,3,2),(2,3,2)])) (RL (2,[(0,3,1),(3,5,2)]))) (RN (RL (2,[(0,3,4),(3,3,1)])) (RL (2,[(1,2,1),(3,4,5)])))) (RN (RN (RL (1,[(1,4,1),(3,1,2)])) (RL (1,[(3,4,0),(2,2,0)]))) (RN (RL (0,[(3,3,0)])) (RL (2,[(2,4,1),(3,5,3)]))))) (RN (RN (RN (RL (16,[])) (RL (2,[(2,3,1)]))) (RN (RL (12,[(3,3,1)])) (RL (10,[(2,2,3)])))) (RN (RN (RL (1,[(2,4,1),(3,4,0)])) (RL (2,[(2,0,1),(3,4,1)]))) (RL (2,[(3,3,4),(0,3,1),(1,6,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(0,4,0),(1,5,1),(1,4,0)]))) (RN (RL (1,[(0,4,2),(1,4,2),(3,5,6)])) (RL (2,[(1,2,1),(3,3,5)])))) (RN (RN (RL (5,[])) (RL (2,[(3,3,1),(1,2,4)]))) (RN (RL (2,[(2,3,4),(3,3,4)])) (RL (2,[(2,4,1)]))))) (RN (RN (RN (RL (15,[])) (RL (2,[(1,3,1)]))) (RN (RL (1,[(1,4,2),(3,4,0)])) (RL (1,[(0,2,0),(1,3,5)])))) (RN (RN (RL (2,[(2,3,2)])) (RL (2,[(2,0,1),(0,4,1)]))) (RL (1,[(3,4,2),(1,5,1)]))))) (RN (RN (RN (RN (RL (2,[(1,3,2),(2,3,2),(2,0,1)])) (RL (1,[(0,4,0),(1,4,0)]))) (RN (RL (1,[(1,4,2)])) (RL (2,[(3,2,1),(3,5,0)])))) (RN (RN (RL (2,[(1,3,2),(1,2,1),(0,5,6)])) (RL (2,[(2,0,1),(3,5,3),(1,6,2)]))) (RN (RL (2,[(2,3,4),(2,0,1)])) (RL (2,[(3,4,1)]))))) (RN (RN (RN (RL (1,[(1,4,1),(3,4,0),(1,1,0),(0,2,7)])) (RL (2,[(3,3,1)]))) (RN (RL (2,[(2,3,4),(1,5,2)])) (RL (2,[(0,4,1),(1,2,5)])))) (RN (RN (RL (1,[(2,4,1),(1,1,2)])) (RL (2,[(1,2,4),(1,2,1)]))) (RL (2,[(0,3,1),(3,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,4,1)])) (RL (2,[(0,3,1),(1,5,2),(1,5,4)]))) (RN (RL (1,[(0,4,2),(1,4,2)])) (RL (2,[(1,2,1),(0,3,5)])))) (RN (RN (RL (2,[(1,3,2),(2,0,1)])) (RL (2,[(3,3,1),(3,5,4)]))) (RN (RL (2,[(2,3,4),(3,5,1)])) (RL (2,[(1,4,1),(3,3,5)]))))) (RN (RN (RN (RL (1,[(1,4,1),(0,4,0)])) (RL (2,[(0,3,1),(1,2,4)]))) (RN (RL (2,[(1,3,4),(2,3,1)])) (RL (2,[(0,4,1),(2,3,5)])))) (RN (RN (RL (4,[(3,2,1)])) (RL (2,[(2,0,1),(1,2,4)]))) (RL (2,[(3,3,4),(3,5,1)]))))) (RN (RN (RN (RN (RL (17,[])) (RL (2,[(0,3,1),(3,5,4)]))) (RN (RL (2,[(0,3,4),(2,0,1)])) (RL (1,[(3,1,0)])))) (RN (RN (RL (2,[(1,3,2),(1,2,1)])) (RL (2,[(2,0,1),(1,5,3)]))) (RN (RL (1,[(2,4,2),(3,4,0)])) (RL (1,[(2,2,0),(3,5,4),(1,6,1)]))))) (RN (RN (RN (RL (1,[(1,4,1),(3,4,0)])) (RL (2,[(2,3,1),(3,3,1)]))) (RN (RL (2,[(2,3,4)])) (RL (12,[(2,0,2)])))) (RN (RN (RL (2,[(2,3,2),(2,0,1),(1,2,4)])) (RL (2,[(1,2,4)]))) (RL (1,[(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(0,3,1),(1,5,2),(0,6,4)]))) (RN (RL (2,[(0,3,4),(1,3,4),(2,0,1)])) (RL (2,[(1,2,1),(0,4,5)])))) (RN (RN (RL (2,[(1,3,2),(2,0,1),(3,6,5)])) (RL (1,[(3,4,0),(1,1,0)]))) (RN (RL (2,[(2,3,4),(3,3,4),(2,0,1)])) (RL (2,[(2,4,1),(1,5,3)]))))) (RN (RN (RN (RL (1,[(1,4,1),(0,4,0),(1,6,1)])) (RL (1,[(1,4,0),(3,3,5)]))) (RN (RL (2,[(1,3,4),(0,5,1)])) (RL (10,[(1,2,3)])))) (RN (RN (RL (1,[(2,4,1),(3,5,0)])) (RL (2,[(2,0,1),(0,4,1),(2,3,6)]))) (RL (2,[(3,3,4),(1,5,2),(2,0,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (2,[(0,3,1),(1,3,1)]))) (RN (RL (1,[(1,4,2),(0,4,0)])) (RL (2,[(0,4,1)])))) (RN (RN (RL (2,[(1,3,2),(1,2,1),(0,4,6)])) (RL (2,[(2,0,1),(3,5,4)]))) (RN (RL (1,[(3,4,2)])) (RL (2,[(3,4,1),(3,5,3)]))))) (RN (RN (RN (RL (2,[(1,3,2),(0,0,5)])) (RL (2,[(3,3,1),(3,5,0),(1,5,4)]))) (RN (RL (2,[(2,3,4),(1,5,2),(3,3,1)])) (RL (2,[(1,4,1)])))) (RN (RN (RL (1,[(0,4,2)])) (RL (2,[(3,2,4)]))) (RL (2,[(0,3,1),(3,5,0),(1,5,4)])))))))))
def stop_t : Tabs := (241,74,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (10,8)) (RL (3,17))) (RL (33,9))) (RN (RL (14,12)) (RL (48,24)))) (RN (RN (RN (RL (11,15)) (RL (36,22))) (RL (56,32))) (RN (RL (33,37)) (RL (52,53))))) (RN (RN (RN (RN (RL (10,26)) (RL (3,7))) (RL (3,1))) (RN (RL (48,32)) (RL (52,37)))) (RN (RN (RL (40,32)) (RL (36,12))) (RN (RL (36,6)) (RL (3,32)))))) (RN (RN (RN (RN (RN (RL (36,32)) (RL (33,17))) (RL (10,34))) (RN (RL (19,23)) (RL (11,26)))) (RN (RN (RL (19,17)) (RL (60,30))) (RN (RL (50,34)) (RL (36,53))))) (RN (RN (RN (RN (RL (14,15)) (RL (3,6))) (RL (41,9))) (RN (RL (14,7)) (RL (10,27)))) (RN (RN (RL (19,18)) (RL (33,57))) (RN (RL (62,63)) (RL (11,9))))))) (RN (RN (RN (RN (RN (RN (RL (33,32)) (RL (19,1))) (RL (19,26))) (RN (RL (14,6)) (RL (38,6)))) (RN (RN (RN (RL (58,26)) (RL (3,51))) (RL (35,51))) (RN (RL (48,16)) (RL (33,0))))) (RN (RN (RN (RN (RL (36,4)) (RL (19,59))) (RL (40,9))) (RN (RL (33,1)) (RL (3,2)))) (RN (RN (RL (14,30)) (RL (11,1))) (RN (RL (42,32)) (RL (10,9)))))) (RN (RN (RN (RN (RN (RL (10,2)) (RL (48,0))) (RL (40,8))) (RN (RL (56,57)) (RL (41,57)))) (RN (RN (RL (19,27)) (RL (44,12))) (RN (RL (11,2)) (RL (10,18))))) (RN (RN (RN (RN (RL (33,49)) (RL (10,15))) (RL (14,47))) (RN (RL (36,45)) (RL (48,17)))) (RN (RN (RL (19,51)) (RL (52,20))) (RN (RL (11,27)) (RL (3,0)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w0,w2,w188,w189,w6,w190],[3,6,5,15,17,19,21,86,87,90]),([w191,w67,w0,w2,w189,w190],[3,11,39,26,19,12,25,8,34,86]),([w192,w40,w0,w2,w193,w190],[3,9,51,5,12,16,86])]
noncomputable def stop_G5x1:=[([w194,w0,w2,w3,w195,w6],[3,5,8,25,19,86,87]),([w0,w2,w189,w196,w197,w190],[3,8,39,26,21,19,1,14,17,86]),([w0,w2,w189,w196,w198,w190],[3,8,14,19,11,7,4,21,25,86]),([w199,w0,w1,w200,w201,w190],[6,7,11,17,25,36,3,10,86]),([w0,w2,w189,w202,w6,w190],[5,9,15,12,8,3,17,19,86,96]),([w203,w0,w1,w204,w205,w190],[11,39,50,17,20,2,14,12,289,92])]
noncomputable def stop_D5 : BTree StP := (BN (BL stop_G5x0) (BL stop_G5x1))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1))
noncomputable def stop_G6x0:=[([w0,w206,w2,w195,w201,w6,w190],[3,5,7,8,12,19,6,25,86,87]),([w0,w1,w2,w207,w196,w6,w190],[3,19,5,16,26,8,86,90]),([w0,w1,w2,w195,w196,w198,w190],[3,8,14,19,7,4,6,25,21,86,87]),([w208,w0,w1,w2,w3,w195,w6],[1,3,5,8,25,19,86,87,82]),([w199,w209,w0,w1,w2,w201,w190],[1,6,7,19,25,11,15,10,12,8,38,5,91,101]),([w210,w0,w1,w3,w6,w211,w190],[1,6,7,9,11,12,16,4,19,31,13,15,82]),([w0,w1,w2,w195,w212,w6,w190],[8,9,7,14,18,25,50,6,39,21,96,310])]
noncomputable def stop_G6x1:=[([w0,w1,w2,w196,w6,w213,w190],[3,19,5,10,33,21,35,86,90]),([w0,w214,w2,w3,w196,w6,w190],[1,3,5,6,9,21,7,36,8,19,4,86]),([w192,w0,w2,w188,w6,w190],[3,12,32,7,9,21,11,39,17,6,18,15,14,10,86]),([w0,w1,w2,w196,w6,w215,w190],[1,3,19,33,7,11,49,86,90]),([w192,w0,w2,w188,w6,w216,w190],[3,5,9,12,13,15,20,21,19,55,90])]
noncomputable def stop_G6x2:=[([w8,w0,w206,w2,w195,w6,w190],[3,5,1,8,19,13,6,23,25,82,87]),([w192,w191,w8,w0,w2,w6,w190],[3,19,13,7,12,20,18,11,22,26,5,10,86,80]),([w0,w214,w2,w3,w6,w39,w190],[9,12,13,3,11,8,15,32,5,19,86,92]),([w0,w1,w2,w217,w218,w132,w190],[1,3,7,13,16,9,11,39,15,19,40,82,101,87]),([w192,w219,w0,w3,w6,w220,w190],[12,32,39,26,37,17,18,14,9,20,29,66,92]),([w192,w221,w0,w3,w6,w205,w190],[12,32,11,39,17,6,18,14,9,20,29,67,92])]
noncomputable def stop_G6x3:=[([w0,w2,w3,w195,w6,w222],[3,5,11,17,8,25,19,96,22,87,0,86]),([w67,w0,w2,w189,w196,w6,w190],[3,39,26,19,11,5,12,20,8,25,34,0,86]),([w223,w0,w2,w188,w6,w216,w190],[3,5,9,12,13,15,20,21,19,55,90]),([w0,w1,w200,w224,w6,w190],[8,14,9,12,16,2,31,36,86,82]),([w225,w226,w0,w1,w2,w6,w190],[1,3,5,9,10,11,12,39,19,86,82])]
noncomputable def stop_G6x4:=[([w191,w8,w0,w206,w2,w6,w190],[3,6,11,16,1,19,13,21,23,9,22,82]),([w192,w0,w2,w188,w196,w6,w190],[3,19,1,6,12,7,86,0,90,87]),([w40,w0,w1,w2,w193,w190],[3,9,6,51,37,10,5,12,17,53,18,11,16,14,86,0,80,145]),([w223,w0,w2,w188,w6,w190],[3,12,15,21,22,37,9,13,32,20,6,19,90,85]),([w227,w0,w2,w188,w6,w190],[3,11,12,15,21,22,9,32,17,6,7,18,14,86,90])]
noncomputable def stop_G6x5:=[([w0,w206,w2,w188,w6,w190],[1,3,6,12,19,22,90,86,87]),([w191,w0,w1,w2,w201,w6,w190],[1,6,7,9,12,20,10,11,19,5,86,92]),([w191,w0,w1,w2,w217,w6,w190],[1,3,7,16,11,19,39,21,9,86,82]),([w192,w191,w67,w0,w2,w196,w190],[3,19,1,39,26,11,12,21,9,8,10,0,86]),([w199,w0,w1,w2,w201,w6,w190],[1,7,10,19,11,20,6,9,86,87,101]),([w0,w228,w2,w188,w6,w190],[1,3,10,21,19,39,86,90,87]),([w210,w0,w1,w188,w6,w190],[1,9,21,22,18,7,11,32,6,12,19,16,5,86,169]),([w0,w1,w204,w6,w205,w190],[11,12,39,20,14,17,50,67,92,289,0,91])]
noncomputable def stop_G6x6:=[([w226,w0,w1,w2,w188,w6,w190],[1,3,10,12,19,11,33,15,9,86,90]),([w192,w229,w0,w2,w188,w6,w190],[3,12,19,21,32,15,9,86,81]),([w192,w199,w0,w2,w201,w6,w190],[7,19,25,1,11,15,33,26,8,10,12,86]),([w230,w0,w1,w2,w3,w6,w231],[1,12,19,11,18,25,56,10,5,3,86]),([w230,w0,w1,w2,w3,w6,w218],[1,3,11,12,16,4,9,21,19,25,86,82]),([w192,w232,w0,w2,w233,w6,w190],[7,19,25,15,12,21,8,10,86,164])]
noncomputable def stop_G6x7:=[([w26,w0,w2,w3,w189,w6,w190],[3,6,12,11,9,17,22,5,21,20,8,19,33,0,86]),([w191,w0,w2,w3,w189,w6,w190],[1,3,12,20,39,26,11,9,21,5,19,25,0,86]),([w229,w227,w0,w2,w188,w6,w190],[3,21,9,32,1,11,22,15,16,19,6,86,90]),([w192,w0,w234,w2,w188,w6,w190],[3,12,13,19,21,32,22,9,11,20,16,113]),([w0,w235,w2,w188,w6,w190],[1,3,21,22,19,10,86,90,87]),([w199,w236,w0,w2,w201,w6,w190],[1,6,7,19,25,11,15,10,5,12,86,101]),([w0,w1,w3,w205,w237,w190,w238],[11,12,5,67,13,9,20,25,32,17,18,43,92,86,91])]
noncomputable def stop_G6x8:=[([w192,w0,w2,w195,w196,w6,w239],[3,8,19,1,12,21,6,11,39,44,10,22,86,101]),([w240,w0,w2,w195,w196,w6,w239],[3,8,19,7,12,6,14,35,49,25,10,22,86]),([w241,w226,w0,w1,w2,w198,w190],[1,3,8,19,14,10,39,11,21,30,35,86])]
noncomputable def stop_G6x9:=[([w0,w1,w200,w3,w6,w242,w190],[6,7,11,12,17,14,18,36,32,10,25,31,91,185]),([w0,w1,w200,w3,w218,w190],[7,9,3,13,16,1,4,11,22,86,82]),([w199,w0,w1,w2,w201,w243,w190],[1,6,7,19,11,15,10,25,8,12,38,91,101]),([w230,w0,w1,w2,w3,w244,w6],[1,5,9,11,25,8,10,12,13,3,19,18,86,101]),([w192,w0,w3,w6,w220,w245,w190],[5,12,39,37,26,17,18,32,4,14,3,20,29,66,92,86]),([w192,w0,w3,w6,w205,w237,w190],[5,12,11,39,17,6,18,32,4,14,3,20,29,67,92,86])]
noncomputable def stop_G6x10:=[([w191,w67,w0,w1,w2,w195,w190],[1,3,7,5,12,6,19,21,25,8,16,29,86,90]),([w199,w0,w1,w2,w201,w39,w190],[1,6,19,11,8,10,12,15,25,31,32,91,86])]
noncomputable def stop_G6x11:=[([w240,w8,w0,w2,w196,w6,w190],[3,19,5,8,18,7,12,21,86,82,83]),([w0,w1,w2,w188,w195,w6,w190],[3,12,5,15,6,19,21,25,86,87,90]),([w199,w0,w1,w2,w246,w190],[11,19,20,33,25,7,12,8,15,90,91,164,97]),([w192,w247,w0,w2,w188,w6,w190],[3,5,9,12,15,21,19,86,90]),([w192,w0,w2,w188,w248,w6,w190],[3,15,9,22,12,1,19,86,90])]
noncomputable def stop_G6x12:=[([w249,w8,w0,w2,w196,w6,w190],[3,19,5,8,6,22,11,21,7,4,86,87]),([w192,w250,w0,w2,w196,w6,w190],[3,19,5,12,8,7,21,16,86,101]),([w0,w2,w189,w196,w6,w190,w239],[3,5,19,11,7,12,8,21,26,25,23,86,0,101]),([w0,w2,w3,w196,w6,w251,w190],[3,5,39,6,17,8,9,7,19,4,86,90]),([w0,w1,w201,w252,w6,w190],[10,11,15,19,21,18,14,17,7,26,86,210,91])]
noncomputable def stop_G6x13:=[([w192,w8,w0,w2,w6,w253,w190],[3,19,5,8,7,12,18,21,10,86]),([w8,w0,w254,w2,w196,w6,w190],[3,19,8,11,16,26,5,13,90,85]),([w255,w0,w2,w201,w6,w190],[6,7,11,19,32,21,25,1,10,29,96,91])]
noncomputable def stop_G6x14:=[([w0,w2,w3,w189,w6,w39,w190],[1,3,6,12,19,4,22,8,20,32,5,9,33,17,86]),([w229,w0,w1,w2,w196,w198,w190],[3,12,19,21,4,39,7,6,14,86,104]),([w0,w2,w3,w189,w196,w6,w190],[3,5,6,39,8,9,1,7,21,19,4,17,86]),([w0,w2,w189,w233,w196,w6,w190],[3,8,39,26,21,25,19,86,111]),([w0,w2,w3,w189,w6,w253,w190],[3,39,1,5,9,8,26,7,19,21,25,4,86,101]),([w256,w0,w1,w2,w201,w190],[3,8,10,12,19,33,21,96,87,86]),([w208,w0,w1,w2,w3,w6],[1,3,5,8,19,25,86,82,87])]
noncomputable def stop_G6x15:=[([w40,w257,w0,w1,w2,w3,w190],[3,9,12,51,13,5,10,22,6,86,144]),([w192,w40,w0,w2,w3,w190],[3,9,5,12,51,53,6,37,17,13,22,14,18,16,86,0]),([w192,w230,w0,w2,w3,w6],[8,12,19,18,25,21,13,3,100,101,86]),([w210,w230,w0,w1,w3,w6],[1,11,5,12,19,40,18,21,8,86,219])]
noncomputable def stop_G6x16:=[([w192,w0,w2,w196,w197,w190],[3,8,19,14,4,1,39,26,46,21,10,86,0,96]),([w192,w0,w2,w196,w198,w190],[3,8,19,14,4,1,39,6,11,21,10,86,0,96]),([w258,w230,w0,w1,w2,w3,w6],[1,5,9,11,38,21,3,56,10,12,19,25,86]),([w192,w0,w2,w202,w6,w190],[5,9,12,15,39,1,6,21,19,29,86,0,96,113]),([w192,w0,w2,w212,w6,w190],[5,9,39,37,6,8,19,11,21,96,29,86,113])]
noncomputable def stop_G6x17:=[([w259,w210,w0,w1,w3,w6,w190],[1,5,13,22,31,21,18,11,16,9,7,12,180,179]),([w236,w0,w2,w201,w6,w260,w190],[1,6,15,10,19,3,11,12,25,21,86,101]),([w261,w0,w2,w3,w6,w190],[3,12,32,9,13,5,25,4,19,96,86,101])]
noncomputable def stop_G6x18:=[([w262,w0,w2,w201,w6,w190],[1,6,15,19,21,25,11,10,86,60,29,96,91,87])]
noncomputable def stop_G6x19:=[([w8,w0,w2,w189,w196,w6,w190],[3,8,22,26,19,21,11,17,86]),([w192,w0,w2,w201,w196,w6,w190],[3,5,9,21,7,12,20,10,19,86,92]),([w192,w0,w2,w217,w196,w6,w190],[3,19,5,12,7,21,20,16,86,101]),([w240,w0,w2,w201,w196,w6,w190],[1,3,5,6,9,21,7,12,8,19,10,86,101]),([w0,w1,w2,w6,w263,w190],[6,8,12,20,10,7,14,18,86,87,91]),([w0,w1,w2,w198,w246,w190],[11,19,33,8,4,14,25,86,12,29,97,91]),([w264,w230,w0,w1,w2,w3,w6],[1,9,12,56,11,25,13,10,19,21,3,86,101]),([w221,w0,w1,w3,w205,w190,w238],[11,12,17,67,18,32,14,3,20,6,13,8,43,92,86,294])]
noncomputable def stop_G6x20:=[([w192,w0,w2,w233,w196,w6,w190],[3,5,9,21,1,39,26,7,8,19,10,86,111]),([w265,w0,w2,w189,w196,w6,w190],[3,8,19,39,26,21,12,1,23,11,17,29,0,86,101])]
noncomputable def stop_G6x21:=[([w226,w0,w1,w2,w196,w198,w190],[1,3,8,10,19,14,33,11,21,35,30,86]),([w192,w0,w2,w201,w6,w39,w190],[12,19,3,8,15,32,5,10,25,86,92]),([w192,w0,w2,w6,w39,w246,w190],[3,9,1,6,15,19,5,90,86]),([w192,w266,w0,w2,w188,w6,w190],[3,15,9,12,1,22,19,86,90]),([w192,w0,w200,w3,w6,w267,w190],[12,13,6,17,9,7,57,25,90,178,86,147]),([w0,w1,w200,w201,w6,w190],[6,7,8,11,12,25,17,14,18,10,54,3,36,86,0,91]),([w0,w1,w2,w268,w218,w190],[3,9,7,13,16,1,4,11,22,86,82])]
noncomputable def stop_G6x22:=[([w226,w269,w1,w2,w196,w6,w190],[1,3,8,10,9,21,33,11,12,19,35,30,86]),([w226,w0,w1,w2,w201,w6,w190],[1,3,8,10,12,19,11,33,21,9,86]),([w226,w1,w2,w196,w198,w190],[3,8,10,15,19,14,33,21,86,87,96]),([w192,w0,w2,w233,w6,w39,w190],[3,12,19,8,15,32,5,9,10,86,101]),([w266,w0,w1,w2,w6,w213,w190],[3,19,5,10,39,21,86,90]),([w192,w0,w2,w233,w6,w270,w190],[7,19,3,12,8,5,25,10,21,86,101])]
noncomputable def stop_G6x23:=[([w192,w8,w0,w2,w271,w132,w190],[3,19,13,5,7,12,18,86,90]),([w192,w40,w0,w2,w3,w39,w190],[3,9,12,13,6,32,51,86,90,91]),([w192,w0,w2,w6,w39,w272,w190],[3,9,1,6,15,19,5,90,86]),([w192,w0,w2,w201,w6,w260,w190],[15,19,3,1,33,11,26,12,10,25,21,86,101])]
noncomputable def stop_G6x24:=[([w0,w206,w2,w201,w6,w190],[1,3,5,10,12,9,11,33,8,19,86,97]),([w0,w1,w2,w201,w198,w190],[1,3,8,10,14,19,33,11,86,12,35,96,87]),([w199,w57,w0,w1,w2,w201,w190],[1,6,9,3,7,10,11,21,32,15,5,27,0,86,97]),([w256,w269,w0,w1,w2,w201,w190],[3,8,9,10,11,39,21,63,15,19,35,86])]
noncomputable def stop_G6x25:=[([w192,w49,w0,w2,w196,w6,w190],[3,19,5,8,13,20,1,6,22,4,90,82]),([w0,w206,w2,w196,w198,w190],[3,10,12,19,21,1,33,11,14,30,45,86,97]),([w256,w269,w0,w1,w2,w196,w190],[1,3,8,10,9,21,33,11,12,19,35,30,86]),([w210,w0,w1,w201,w6,w190],[1,8,19,33,11,50,14,25,21,96,86,85]),([w230,w227,w0,w2,w3,w6],[1,3,12,21,11,4,9,5,25,19,86,82]),([w273,w0,w2,w233,w6,w190],[9,3,8,39,26,21,19,96,5,29,147])]
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BL stop_G6x7))) (BN (BN (BN (BN (BN (BL stop_G6x8) (BL stop_G6x9)) (BL stop_G6x10)) (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13))) (BN (BL stop_G6x14) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BL stop_G6x17)))) (BN (BN (BL stop_G6x18) (BN (BL stop_G6x19) (BL stop_G6x20))) (BN (BN (BL stop_G6x21) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BL stop_G6x24) (BL stop_G6x25))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LL stop_B stop_W stop_I5 stop_C6x7))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)) (LL stop_B stop_W stop_I5 stop_C6x10)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LL stop_B stop_W stop_I5 stop_C6x17)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LN (LL stop_B stop_W stop_I5 stop_C6x19) (LL stop_B stop_W stop_I5 stop_C6x20))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x21) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25))))))
noncomputable def stop_G7x0:=[([w67,w0,w206,w2,w196,w6,w190],[3,19,6,16,1,5,12,20,11,86,4,34,41,97,0,82,99]),([w192,w67,w0,w2,w196,w6,w190],[3,19,1,39,5,12,26,18,11,32,86,8,10,34,41,0,115,113]),([w0,w1,w2,w274,w196,w6,w190],[1,3,19,12,16,48,11,90,86,80]),([w26,w226,w0,w1,w2,w3,w6,w190],[1,3,10,12,9,39,13,37,5,15,19,21,8,0,86,90]),([w275,w229,w0,w1,w2,w3,w6,w218],[1,3,12,9,11,4,21,10,16,39,19,7,86,0,82]),([w226,w0,w1,w2,w3,w6,w276,w190],[1,3,10,12,9,39,13,11,5,19,86,0,82,273])]
noncomputable def stop_G7x1:=[([w8,w0,w1,w2,w195,w196,w6,w190],[3,5,1,19,8,6,7,12,18,25,21,29,0,82,86,83]),([w229,w0,w1,w2,w188,w6,w190],[1,3,12,21,9,13,32,15,22,11,16,7,19,0,86,170,90,85,171,87]),([w277,w0,w1,w200,w3,w6,w190],[7,8,14,12,2,13,9,6,10,18,86,147,188,82,190,91]),([w229,w0,w1,w2,w217,w6,w132,w190],[1,3,19,5,13,7,16,11,39,10,86,0,82,101,87])]
noncomputable def stop_G7x2:=[([w67,w0,w1,w2,w201,w6,w190],[9,10,11,15,48,19,86,8,97,91,90]),([w278,w0,w1,w2,w201,w6,w190],[11,12,15,19,25,6,8,21,96,10,29,91,101,95,87]),([w256,w279,w0,w1,w2,w3,w190],[5,9,13,8,25,12,10,44,3,19,100,16,86,0,164]),([w192,w229,w0,w2,w3,w6,w238],[3,12,9,8,7,13,39,21,19,22,96,6,10,101,86,113]),([w280,w0,w1,w2,w3,w190],[1,3,9,5,12,67,13,32,96,73,86,101])]
noncomputable def stop_G7x3:=[([w191,w8,w0,w1,w2,w196,w6,w190],[3,6,11,16,19,1,12,20,22,9,80,0,82,89]),([w26,w241,w0,w1,w2,w3,w6,w190],[1,3,9,5,10,22,37,21,20,6,8,19,13,86,87,90]),([w191,w241,w0,w1,w2,w3,w6,w190],[1,3,9,21,10,22,11,15,6,19,0,86,87,90]),([w192,w0,w2,w188,w6,w190],[3,12,15,21,9,13,32,20,1,22,11,19,0,90,86,172,113]),([w26,w229,w227,w0,w2,w3,w6,w190],[3,12,9,13,1,5,21,37,16,39,15,19,6,0,86,90,82]),([w26,w227,w0,w2,w3,w6,w190],[9,12,37,39,5,15,13,19,21,86,113,0,183,90,82]),([w236,w281,w0,w2,w6,w190],[1,5,6,7,12,10,15,11,18,14,86,85,101]),([w230,w0,w1,w2,w3,w6,w190],[1,8,12,19,13,25,21,18,100,86,101,0,85,217])]
noncomputable def stop_G7x4:=[([w67,w229,w0,w1,w2,w196,w6,w190],[1,3,19,5,4,16,7,11,39,6,41,86,82,90,85]),([w191,w67,w0,w1,w2,w196,w190],[1,3,6,16,19,7,5,41,11,47,9,90,8,0,97,86]),([w0,w1,w2,w195,w196,w6,w190,w239],[1,3,5,19,7,8,12,11,21,25,23,0,86,87,101,82]),([w192,w0,w2,w3,w6,w282],[1,3,5,12,6,8,9,11,18,19,96,86,101]),([w0,w1,w2,w3,w6,w283,w190],[1,3,21,39,19,11,86,90,87,101]),([w0,w1,w2,w3,w6,w213,w190],[1,3,5,10,13,20,9,39,37,21,19,86,12,0,90]),([w209,w0,w1,w2,w201,w6,w190],[1,6,7,12,19,10,25,11,15,8,38,91,101,0,207,95,87]),([w284,w210,w0,w1,w3,w6,w190],[1,6,12,31,2,13,16,11,19,5,39,18,86,100,82,180,90])]
noncomputable def stop_G7x5:=[([w26,w229,w1,w2,w3,w196,w6,w190],[1,3,9,5,21,12,22,15,37,16,20,8,19,7,33,86,85,90]),([w0,w2,w3,w6,w190,w222],[3,5,12,11,16,17,8,9,13,43,19,96,6,86]),([w0,w1,w2,w195,w201,w196,w6,w190],[1,3,5,7,19,21,20,25,6,8,11,0,87,86,95,101]),([w192,w8,w0,w2,w3,w285,w6,w190],[3,5,19,8,13,7,18,21,12,86,81,92]),([w279,w0,w1,w2,w268,w6,w190],[1,5,9,8,25,7,6,10,11,19,86,16,91,0,193,192]),([w269,w0,w1,w2,w6,w132,w190],[10,11,19,12,15,13,39,18,9,86,8,91,265])]
noncomputable def stop_G7x6:=[([w279,w1,w2,w3,w196,w6,w39,w190],[1,3,6,10,8,9,20,7,32,15,5,13,19,25,86,82,90]),([w229,w279,w0,w1,w2,w3,w6,w132],[1,9,5,12,6,10,16,25,37,22,11,19,38,39,40,91,82,77]),([w286,w0,w2,w3,w6,w190],[3,5,11,12,26,17,9,13,32,19,86,10,68,261,101])]
noncomputable def stop_G7x7:=[([w191,w8,w0,w1,w2,w6,w190],[3,6,11,17,16,13,19,7,12,18,90,5,80,0,86]),([w192,w0,w2,w3,w195,w196,w6,w190],[3,5,8,9,7,12,1,26,11,21,25,19,4,0,86,87,101]),([w240,w0,w2,w3,w195,w196,w6,w190],[3,5,1,8,9,6,7,12,11,21,25,19,4,22,0,86,108,101]),([w0,w1,w2,w188,w6,w190,w287],[1,9,21,18,11,22,32,16,19,86,15,169,0,85,90,80,87]),([w0,w214,w2,w3,w6,w190],[5,7,9,11,12,36,13,17,16,15,8,19,25,101,221,86,113,102,160]),([w288,w0,w1,w3,w6,w205,w190],[11,12,39,32,17,50,18,14,92,9,20,67,71,289,0,91,86,101,282]),([w221,w0,w1,w3,w6,w205,w190],[6,11,12,32,17,13,39,3,20,14,18,67,72,91,0,293,292,92,284,294,86])]
noncomputable def stop_G7x8:=[([w289,w8,w0,w1,w2,w196,w6,w190],[3,19,11,16,26,1,13,8,90,0,80,82,85,83]),([w26,w0,w206,w2,w3,w6,w190],[3,10,12,22,9,13,19,90,8,86,0,80]),([w279,w0,w206,w2,w3,w6,w190],[5,9,8,25,7,6,10,19,96,99,0,86,94,82]),([w191,w0,w206,w2,w3,w6,w190],[1,3,7,10,12,22,9,21,19,90,5,41,0,86]),([w0,w1,w2,w196,w6,w190,w290],[1,3,5,9,7,18,8,12,16,26,11,19,90,0,86,91]),([w0,w1,w2,w291,w6,w190],[1,12,19,20,6,13,25,11,90,55,85,101]),([w26,w210,w0,w1,w3,w6,w190],[1,9,13,22,5,37,31,21,16,18,86,8,0,180,179]),([w192,w26,w229,w0,w2,w3,w6,w190],[3,12,9,13,5,21,15,19,8,86,0,92,81])]
noncomputable def stop_G7x9:=[([w192,w26,w0,w2,w3,w196,w6,w190],[3,9,1,6,5,12,22,21,37,20,8,10,19,4,33,0,86]),([w192,w279,w0,w2,w3,w196,w6,w190],[3,5,8,9,12,1,6,7,36,11,21,25,10,19,4,22,0,86,92]),([w191,w229,w0,w1,w2,w3,w6,w190],[1,3,12,9,21,7,16,11,39,19,6,41,86,0,82,85,90]),([w192,w191,w0,w2,w3,w196,w6,w190],[3,9,1,39,26,21,7,12,5,19,0,90,86]),([w192,w26,w0,w2,w3,w6,w216,w190],[3,12,9,13,5,15,21,37,19,32,86,0,90]),([w192,w26,w0,w234,w2,w3,w6,w190],[3,12,9,13,5,22,44,21,15,1,19,8,16,0,86,101]),([w26,w0,w228,w2,w3,w6,w190],[1,3,10,12,9,39,13,11,19,86,8,90,0,101]),([w230,w1,w2,w3,w6,w190],[1,13,38,14,21,3,18,25,86,61,96,101]),([w279,w0,w1,w2,w3,w198,w190],[1,8,14,9,25,7,6,10,11,100,22,91,0,86]),([w192,w0,w2,w3,w6,w218,w190],[3,12,9,1,39,18,19,86,90,101])]
noncomputable def stop_G7x10:=[([w0,w1,w2,w196,w6,w190,w292],[3,5,1,9,7,18,16,21,22,19,86,6,82]),([w0,w206,w2,w3,w195,w6,w190],[1,3,5,7,12,8,6,9,25,19,96,45,0,86,82,108]),([w0,w1,w2,w188,w6,w190],[3,6,7,11,12,13,16,19,18,90,0,85,80,86]),([w192,w279,w0,w2,w3,w6,w39,w190],[9,12,13,3,8,32,15,25,5,10,19,22,0,86,92]),([w293,w0,w1,w2,w188,w6,w190],[1,3,21,19,10,39,86,90,0,87,101]),([w199,w0,w1,w2,w201,w6,w190],[1,6,7,19,25,11,15,10,12,21,33,41,0,86,211,87,164,91,95,205])]
noncomputable def stop_G7x11:=[([w294,w8,w0,w1,w2,w196,w6,w190],[3,19,5,11,6,21,7,12,18,29,30,86,0,82,83]),([w0,w1,w2,w3,w6,w295,w190],[5,9,12,16,13,21,19,22,86,51,147,149,85,138]),([w0,w1,w2,w3,w6,w296,w190],[1,6,8,9,12,20,10,7,25,11,19,86,5,91,0,159,75]),([w0,w1,w2,w201,w6,w132,w190],[1,9,10,3,5,6,37,39,32,11,19,86,8,97,90]),([w0,w1,w2,w217,w6,w132,w190],[1,3,19,15,16,44,13,5,11,86,97,101,82,90])]
noncomputable def stop_G7x12:=[([w0,w1,w2,w3,w195,w6,w39,w190],[1,3,12,6,19,8,20,32,4,25,5,9,29,35,82,86,90,85]),([w0,w1,w2,w3,w195,w6,w253,w190],[1,3,6,7,8,5,19,11,25,21,4,86,87,92]),([w279,w0,w1,w2,w3,w6,w260,w190],[1,9,5,8,3,6,7,10,11,25,19,21,39,86,87,101,91]),([w279,w0,w1,w2,w201,w6,w260,w190],[1,19,6,7,10,25,8,37,5,3,12,38,21,33,0,86,91,87]),([w199,w0,w1,w2,w3,w201,w6,w190],[1,7,9,10,11,15,19,6,21,12,86,87,101]),([w210,w279,w0,w1,w3,w6,w190],[1,5,8,13,19,25,7,6,18,86,16,29,100,0,180]),([w229,w0,w1,w2,w3,w6,w297,w190],[1,3,5,9,7,16,21,39,25,19,10,4,86,82,87,101]),([w192,w141,w0,w2,w3,w6,w190],[9,52,1,39,37,21,19,86,34,90,113,167]),([w192,w298,w0,w2,w3,w6,w190],[5,9,12,8,39,37,13,19,96,29,113,0,86])]
noncomputable def stop_G7x13:=[([w26,w0,w206,w2,w3,w196,w6,w190],[3,6,9,1,5,10,21,22,20,8,19,13,86,90,87]),([w279,w0,w206,w2,w3,w196,w6,w190],[3,5,1,8,9,6,10,7,21,25,19,13,86,82,87,92]),([w191,w0,w206,w2,w3,w196,w6,w190],[3,6,9,1,11,10,20,21,22,19,86,0,87,89])]
noncomputable def stop_G7x14:=[([w0,w1,w2,w188,w196,w6,w190],[1,3,6,19,12,7,22,11,90,0,80,86,87]),([w279,w0,w1,w2,w3,w6,w253,w190],[1,3,5,8,9,6,10,7,25,19,21,86,82,87,92,91]),([w0,w2,w3,w196,w6,w190,w222],[3,5,10,11,19,17,21,16,8,96,6,13,86,0,87,78]),([w0,w206,w2,w3,w195,w196,w6,w190],[3,5,1,8,19,6,7,11,21,25,86,87,0,92]),([w192,w191,w0,w2,w3,w6,w190],[3,7,12,9,21,1,39,11,26,19,86,5,41,0,90]),([w192,w299,w0,w2,w3,w6,w190],[19,12,22,37,13,25,6,3,18,90,8,86,0,85]),([w192,w8,w0,w2,w6,w132,w190],[3,19,1,22,5,13,7,12,26,11,18,32,8,10,86,0,134]),([w192,w26,w0,w2,w3,w6,w190],[3,12,9,22,37,13,6,19,86,8,90,0,85]),([w192,w0,w2,w3,w6,w300,w39,w190],[3,12,13,19,15,1,6,25,5,9,90,86,0]),([w192,w26,w0,w2,w301,w6,w190],[3,12,22,37,9,13,6,19,18,86,8,90,85,167]),([w26,w0,w1,w2,w3,w217,w6,w190],[1,3,16,39,9,11,5,15,20,19,12,86,82,87]),([w279,w0,w1,w200,w3,w6,w190],[8,14,11,12,25,6,7,17,18,10,54,36,86,16,0,91,185,188])]
noncomputable def stop_G7x15:=[([w0,w1,w2,w188,w6,w216,w190],[3,5,12,15,37,9,13,20,21,22,19,90,55,0,85]),([w0,w1,w2,w302,w201,w6,w190],[1,6,15,19,10,25,21,11,86,60,0,210,91,205,87,85,95]),([w226,w279,w0,w1,w2,w3,w6,w190],[5,9,8,13,3,12,10,15,25,44,19,86,0,100,101,125]),([w303,w0,w1,w2,w3,w6,w190],[8,9,10,12,3,13,48,21,19,96,101,147]),([w192,w304,w0,w2,w3,w6,w190],[3,12,9,21,13,18,19,86,101,90])]
noncomputable def stop_G7x16:=[([w191,w0,w1,w2,w6,w190,w239],[1,3,19,10,12,11,33,9,86,5,23,4,90,80,91]),([w192,w0,w2,w3,w188,w6,w190],[3,5,20,9,1,22,11,21,36,19,90,86,0,113]),([w223,w26,w0,w2,w3,w6,w190],[3,12,22,37,9,13,6,19,86,32,90,0,85]),([w255,w279,w0,w2,w3,w6,w190],[9,11,12,32,6,7,25,8,13,19,21,96,16,29,91,0,186]),([w0,w1,w2,w3,w217,w6,w218,w190],[1,3,7,16,11,15,39,9,21,13,19,40,0,82,87,101]),([w192,w0,w2,w6,w305,w190],[3,5,12,9,13,1,39,26,37,32,19,86,29,66,253]),([w192,w0,w2,w6,w306,w190],[3,5,12,9,13,1,39,11,6,32,19,86,29,67,259])]
noncomputable def stop_G7x17:=[([w0,w1,w2,w3,w196,w6,w300,w190],[1,3,5,6,8,9,20,36,25,13,19,86,90,82,87]),([w0,w1,w2,w3,w196,w6,w307,w190],[1,3,8,6,7,19,11,25,4,86,87,90]),([w223,w26,w0,w2,w3,w6,w216,w190],[3,12,9,13,5,15,21,37,19,32,86,0,90]),([w0,w2,w3,w6,w190,w308],[3,12,32,11,16,17,9,13,21,29,19,96,6,86]),([w192,w309,w0,w2,w3,w6,w190],[3,5,12,9,13,1,39,26,37,32,19,86,29,66,252])]
noncomputable def stop_G7x18:=[([w26,w0,w1,w2,w196,w6,w190,w239],[1,3,19,10,12,33,5,37,21,9,8,35,0,86,90,85,80]),([w279,w0,w1,w2,w196,w6,w190,w239],[1,3,8,19,12,21,10,11,7,25,36,86,92,82,91,87]),([w191,w0,w1,w2,w196,w6,w190,w239],[1,3,19,7,12,33,11,9,5,23,49,0,90,86,80]),([w229,w0,w1,w2,w3,w188,w6,w190],[1,3,5,9,21,15,39,11,7,16,19,86,87,85]),([w0,w1,w2,w188,w6,w190,w239],[1,3,5,15,19,10,11,21,33,9,86,90,0,80,85,101]),([w227,w0,w2,w3,w6,w218,w190],[1,3,12,15,16,9,21,11,39,18,19,86,234,101,82]),([w0,w1,w3,w205,w190,w238],[3,9,11,12,20,17,67,32,13,18,14,86,6,43,0,92,101])]
noncomputable def stop_G7x19:=[([w8,w229,w0,w1,w2,w6,w132,w190],[1,3,19,5,13,16,11,18,39,7,6,86,82,90]),([w0,w1,w2,w188,w6,w190,w310],[1,3,15,21,19,11,22,32,10,9,90,12,86,0,80]),([w229,w0,w1,w2,w3,w218,w132,w190],[1,3,9,12,21,7,16,11,39,10,86,0,147,90])]
noncomputable def stop_G7x20:=[([w0,w311,w2,w3,w196,w6,w190],[1,3,5,6,9,10,7,21,19,86,13,82,78]),([w8,w0,w1,w2,w271,w132,w190],[3,19,6,11,90,91,82,0,80]),([w210,w0,w1,w3,w6,w39,w190],[1,3,6,12,11,16,19,18,20,39,86,5,82]),([w0,w1,w2,w3,w6,w312,w190],[1,8,9,15,36,20,19,32,11,90,86,91,101]),([w0,w1,w2,w3,w6,w246,w190],[1,5,19,20,39,11,25,8,7,90,87,91,80,101,85]),([w0,w1,w2,w301,w6,w216,w190],[3,5,12,13,19,22,21,18,86,90,85]),([w0,w1,w2,w201,w6,w243,w190],[1,6,7,12,19,10,8,11,15,25,38,91,101,0,206,95,87]),([w0,w1,w2,w201,w6,w260,w190],[1,6,15,19,10,3,12,8,14,37,33,11,60,87,86,0,97,85,205,101,91]),([w192,w226,w0,w2,w3,w6,w190],[3,5,12,8,9,13,1,39,11,44,19,96,10,86]),([w192,w313,w0,w2,w3,w6,w190],[3,8,12,9,13,1,39,26,11,21,19,96,10,147,94])]
noncomputable def stop_G7x21:=[([w0,w1,w2,w201,w196,w6,w190],[1,3,5,6,9,10,7,21,12,20,11,19,0,97,86,85,98,92]),([w0,w1,w2,w217,w196,w6,w190],[1,3,19,5,12,16,7,13,20,21,39,11,82,0,86,101,87]),([w0,w314,w2,w3,w196,w6,w190],[1,3,5,19,21,7,86,4,82,87,78,101]),([w192,w0,w2,w3,w6,w315,w190],[3,5,12,8,9,13,1,39,11,6,19,86,29,251]),([w192,w0,w2,w3,w6,w316,w190],[3,5,12,8,9,13,1,39,11,6,19,86,29,257])]
noncomputable def stop_G7x22:=[([w210,w0,w1,w3,w196,w6,w190],[1,3,5,6,9,21,16,7,12,86,13,33,82,100]),([w317,w0,w1,w3,w196,w6,w190],[1,3,5,6,9,10,7,21,19,86,13,82,100]),([w0,w1,w2,w201,w6,w39,w190],[1,6,12,19,10,11,15,8,25,31,32,5,51,91,0,86,156,92,87,157]),([w0,w228,w2,w3,w6,w39,w190],[1,3,12,36,13,19,11,22,9,86,5,90]),([w275,w192,w229,w0,w2,w3,w6],[3,12,32,9,13,21,1,11,19,100,10,86,0,101])]
noncomputable def stop_G7x23:=[([w0,w206,w2,w3,w6,w39,w190],[1,3,6,12,13,19,10,20,8,32,9,82,5,86]),([w0,w206,w2,w3,w6,w253,w190],[3,6,9,5,10,7,1,11,19,86,13,21,82,107]),([w0,w1,w2,w3,w318,w6,w190],[1,3,10,12,8,19,6,11,4,21,16,9,96,90]),([w0,w1,w2,w3,w319,w6,w190],[1,3,7,13,52,22,19,18,11,90,96,82,85]),([w0,w1,w200,w3,w6,w267,w190],[6,11,12,13,8,14,9,7,16,17,57,25,36,18,90,0,176,86,188,147]),([w0,w1,w2,w3,w320,w6,w190],[1,3,5,7,10,9,6,11,27,19,90,86,85]),([w0,w1,w2,w3,w321,w6,w190],[1,3,7,10,27,22,19,11,32,9,86,12,82])]
noncomputable def stop_G7x24:=[([w192,w8,w0,w2,w196,w6,w190],[3,19,5,11,22,26,8,13,7,12,20,18,21,0,86,88,85,83,80]),([w192,w229,w0,w2,w3,w196,w6,w190],[3,5,9,21,12,1,7,39,11,16,19,4,8,22,86,0,101,94]),([w0,w1,w2,w6,w253,w190,w239],[1,3,19,10,12,11,33,86,21,23,90,101,80,91]),([w8,w0,w254,w2,w3,w6,w190],[3,5,16,8,19,13,48,7,18,86,12,0,90]),([w192,w322,w0,w2,w3,w6,w190],[5,9,13,8,15,19,4,86,10,23,113,96,101]),([w192,w323,w0,w2,w3,w6,w190],[3,5,12,8,19,13,1,39,11,26,9,96,10,86])]
noncomputable def stop_G7x25:=[([w8,w227,w0,w2,w3,w6,w190],[1,3,5,16,19,11,39,7,13,18,86,12,82]),([w0,w324,w1,w2,w3,w6,w190],[6,7,9,11,12,13,15,25,19,96,29,101,91]),([w192,w0,w325,w2,w3,w6,w190],[3,5,12,8,9,13,1,39,26,63,19,96,10,86]),([w192,w0,w326,w2,w3,w6,w190],[3,8,12,9,13,11,39,26,21,19,96,1,10,66,147])]
noncomputable def stop_G7x26:=[([w26,w0,w1,w2,w3,w195,w6,w190],[1,3,12,6,5,9,15,37,21,25,8,10,19,4,29,35,86,0,90,85,92]),([w191,w0,w1,w2,w3,w195,w6,w190],[1,7,9,12,6,21,11,15,25,19,5,10,26,29,49,0,86,90,92]),([w226,w1,w2,w3,w196,w6,w190],[1,3,5,7,10,9,21,15,44,19,86,13,82]),([w327,w8,w0,w2,w3,w6,w190],[1,3,5,16,19,6,11,13,7,18,86,12,82]),([w192,w48,w0,w2,w3,w39,w190],[3,12,13,19,1,6,11,22,8,32,9,86,0,146,90]),([w192,w26,w0,w2,w3,w39,w190],[3,9,12,1,6,13,22,8,11,5,15,32,90,86]),([w192,w229,w0,w2,w3,w6,w39,w190],[3,12,13,19,8,15,32,9,16,5,86,101,154,90]),([w0,w1,w2,w188,w6,w190,w328],[5,9,12,15,37,22,21,19,1,86,90,85]),([w223,w0,w2,w3,w6,w190],[1,3,12,21,39,9,13,32,19,96,86,101,90]),([w279,w0,w1,w2,w201,w6,w132,w190],[1,19,25,5,7,6,10,12,37,52,15,8,39,86,87]),([w227,w0,w2,w3,w6,w190],[1,7,12,16,19,14,3,11,39,18,15,86,82,101]),([w329,w330,w0,w2,w3,w6,w190],[3,5,12,8,18,11,19,1,13,17,25,86,10,46,101,0,96]),([w192,w269,w0,w2,w3,w6,w190],[5,9,13,8,15,19,4,86,10,23,113,96,101]),([w192,w331,w0,w2,w3,w6,w190],[3,5,12,9,13,1,39,11,26,32,19,86,29,258]),([w192,w332,w0,w2,w3,w6,w190],[5,9,12,8,13,7,11,19,39,96,10,86,113])]
noncomputable def stop_G7x27:=[([w333,w0,w1,w2,w3,w196,w190],[1,3,5,10,9,21,7,26,19,86,13,82,100]),([w334,w0,w234,w2,w3,w6,w190],[3,12,32,9,13,21,1,19,96,16,101,0,86]),([w192,w250,w0,w2,w3,w6,w190],[3,5,7,8,19,13,9,96,16,101,0,86]),([w0,w335,w2,w3,w6,w190],[1,3,6,12,13,16,19,11,18,86,90]),([w0,w254,w2,w3,w6,w190],[3,8,12,9,13,90,19,86,101,281])]
noncomputable def stop_G7x28:=[([w192,w0,w2,w3,w196,w6,w39,w190],[3,9,1,6,8,12,22,20,32,5,13,19,33,0,86,90,82]),([w229,w0,w206,w2,w3,w6,w190],[3,5,12,9,13,21,7,16,39,19,82,6,86,100]),([w192,w0,w2,w3,w196,w336,w6,w190],[3,5,9,21,39,26,1,11,7,8,19,4,10,0,86,101,108]),([w192,w0,w2,w3,w196,w6,w253,w190],[3,9,1,39,5,6,8,7,19,21,0,86,90]),([w0,w1,w2,w196,w198,w190,w239],[1,3,19,8,10,14,33,11,21,23,4,96,12,35,30,0,80,87,91]),([w0,w1,w2,w6,w39,w246,w190],[6,11,19,1,8,15,25,20,90,5,51,91,0,86]),([w269,w0,w1,w2,w201,w6,w190,w239],[3,8,11,9,10,63,39,21,15,19,4,6,35,0,86,91])]
noncomputable def stop_G7x29:=[([w191,w279,w0,w1,w2,w3,w6,w190],[1,9,12,6,15,11,10,19,25,86,0,91,90,82,92]),([w0,w206,w2,w196,w6,w190,w239],[3,19,21,1,10,12,20,11,33,86,23,30,45,0,97,82,99]),([w0,w2,w3,w189,w196,w6,w190],[3,5,39,26,1,9,8,7,12,20,11,21,19,25,0,4,86,114,111,101]),([w0,w1,w2,w3,w195,w6,w337],[1,3,5,8,19,6,26,25,86,4,15,0,82,87,108]),([w275,w229,w1,w2,w3,w6,w39],[1,9,12,6,10,8,11,32,19,86,5,7,56,82,91]),([w57,w0,w1,w2,w201,w6,w190],[1,6,9,12,10,7,8,11,19,86,15,0,196,85,95,97,98]),([w229,w0,w1,w2,w3,w198,w190],[3,8,13,9,14,7,39,4,21,86,100,0,91,243]),([w192,w256,w0,w2,w3,w190],[3,5,12,8,9,13,1,39,11,44,19,96,10,86]),([w338,w0,w1,w2,w3,w6,w190],[3,5,13,16,19,12,48,8,18,90,86])]
noncomputable def stop_G7x30:=[([w269,w1,w2,w196,w6,w190,w239],[1,3,5,19,10,13,15,7,20,23,8,33,11,34,9,12,6,96,0,87]),([w333,w0,w1,w2,w3,w190],[1,3,5,12,16,44,8,9,13,11,19,96,86]),([w192,w0,w234,w2,w3,w6,w39,w190],[3,12,13,19,6,8,39,32,15,1,5,9,16,86,101,90]),([w192,w0,w200,w3,w6,w190],[7,8,14,9,12,13,6,11,17,22,18,86,16,0,189]),([w339,w0,w2,w3,w6,w190],[1,3,5,10,12,8,9,13,22,11,19,86,197]),([w199,w279,w0,w1,w2,w3,w6,w190],[1,9,12,6,15,11,10,19,25,5,39,86,91,90,101,205]),([w199,w279,w0,w1,w2,w201,w6,w190],[1,19,25,7,6,11,15,10,21,8,12,38,33,0,86,101,95,91,205])]
noncomputable def stop_G7x31:=[([w8,w0,w1,w2,w196,w6,w190,w238],[3,11,19,8,16,1,26,21,13,18,9,5,80,82,85]),([w192,w0,w234,w2,w3,w196,w6,w190],[3,5,9,21,39,26,11,12,7,1,8,13,19,16,46,86,0,101]),([w269,w0,w1,w2,w196,w6,w190,w239],[1,3,8,19,10,21,33,11,4,9,12,35,6,30,0,86,91,87]),([w0,w1,w2,w201,w6,w190,w239],[1,3,8,15,19,11,10,33,21,96,12,35,6,0,86,87,85]),([w0,w1,w2,w201,w6,w190,w238],[1,19,8,10,11,25,48,21,3,96,6,147,101])]
noncomputable def stop_G7x32:=[([w294,w229,w0,w1,w2,w3,w6],[3,5,12,9,13,7,16,21,39,19,29,82,10,86]),([w265,w192,w0,w2,w196,w6,w190],[3,19,5,1,12,39,26,8,21,46,96,23,0,86,112,101,113]),([w226,w0,w1,w2,w196,w6,w190,w239],[1,3,19,8,10,11,21,33,12,35,16,30,0,86,85]),([w0,w340,w2,w3,w6,w190],[3,5,6,12,8,9,13,16,19,90,86]),([w236,w0,w2,w3,w6,w39,w190],[1,6,9,12,10,11,15,19,86,5,91,155]),([w341,w229,w0,w1,w2,w3,w6],[1,3,8,12,9,13,15,11,32,19,86,10,82,90]),([w342,w210,w0,w1,w3,w6,w190],[1,12,21,13,6,9,7,16,11,19,31,100,82,0,86,218]),([w192,w343,w0,w2,w3,w6,w190],[5,9,12,8,15,39,13,19,11,86,29,113,0,96])]
noncomputable def stop_G7x33:=[([w236,w0,w2,w3,w196,w6,w190],[1,3,5,6,9,10,7,21,11,8,19,96,86,85,94]),([w0,w1,w2,w3,w6,w300,w287],[1,5,12,19,16,11,18,6,39,25,82,15,10,91,86,90]),([w344,w0,w2,w3,w6,w39,w190],[9,12,13,15,19,90,5,91,86]),([w0,w345,w2,w3,w6,w190],[1,3,5,6,12,8,9,13,11,22,19,90,101]),([w229,w0,w1,w200,w3,w6,w190],[8,9,12,13,3,14,7,16,22,86,6,82,0,188]),([w192,w0,w2,w233,w6,w190],[7,8,12,19,25,1,39,15,26,21,46,101,0,10,248,86,113,111])]
noncomputable def stop_G7x34:=[([w67,w0,w1,w2,w195,w196,w6,w190],[1,3,19,5,12,7,47,6,18,11,25,8,16,34,26,29,0,86,90]),([w240,w0,w2,w3,w6,w190],[1,3,5,12,26,8,19,11,18,96,10,35,86,101]),([w327,w0,w2,w3,w6,w190],[1,3,7,12,16,14,13,19,20,11,22,18,86,82,101]),([w346,w0,w2,w3,w6,w190],[3,6,12,21,9,13,16,32,19,96,86,101]),([w40,w0,w1,w2,w3,w190],[1,3,9,5,6,12,51,10,37,13,16,86,0,143,80,144,85,91]),([w236,w0,w2,w3,w201,w6,w190],[1,5,6,7,9,10,11,21,19,8,96,86,85]),([w236,w0,w2,w3,w6,w243,w190],[1,6,7,9,12,10,13,8,11,19,86,202,85]),([w192,w0,w2,w201,w6,w190],[7,8,12,19,25,1,33,11,15,26,21,101,10,0,209,86,113]),([w230,w0,w1,w2,w3,w6],[1,5,9,10,12,38,11,18,25,21,56,19,13,86,0,219,85,101]),([w256,w229,w0,w1,w2,w3,w190],[3,8,13,9,12,39,16,21,19,100,10,86,164]),([w192,w0,w2,w3,w197,w190],[3,7,8,14,13,9,1,39,26,4,63,86,10,0,96]),([w192,w0,w2,w3,w198,w190],[3,7,8,14,13,9,1,39,11,44,4,86,10,0,96])]
noncomputable def stop_G7x35:=[([w49,w0,w1,w2,w196,w6,w190],[1,3,19,5,6,12,13,7,8,4,90,82,0,86]),([w249,w0,w2,w3,w6,w190],[3,5,12,8,9,13,1,6,11,22,19,96,16,86]),([w226,w1,w2,w196,w6,w190,w239],[1,3,19,5,15,10,11,12,33,8,96,23,16,0,86,87]),([w192,w347,w0,w2,w3,w6],[3,12,21,9,13,32,19,86,10,140,101]),([w192,w26,w247,w0,w2,w3,w6,w190],[3,12,9,13,5,15,21,22,19,32,86,0,90]),([w348,w0,w2,w3,w6,w190],[3,5,6,12,8,9,13,10,19,96,86,101]),([w349,w0,w1,w2,w201,w6,w190],[10,11,15,19,25,26,86,12,21,41,97,91]),([w230,w0,w1,w2,w3,w6,w287],[1,5,12,19,11,18,8,25,21,86,219,0,85,101]),([w275,w229,w227,w0,w2,w3,w6],[3,12,32,9,13,21,1,11,19,86,10,7,82,0]),([w192,w0,w350,w3,w6,w190],[3,5,8,12,19,11,39,17,26,18,96,16,86]),([w192,w0,w2,w3,w351,w190],[3,5,12,8,9,13,1,39,26,63,19,96,10,86]),([w192,w0,w2,w3,w6,w352],[3,8,11,12,39,13,19,29,26,21,9,96,86])]
noncomputable def stop_G7x36:=[([w0,w1,w2,w3,w201,w6,w243,w190],[1,6,7,9,10,11,15,19,8,52,86,101,87,90]),([w229,w230,w0,w1,w2,w3,w6],[1,3,12,21,9,11,13,16,5,19,25,4,82,0,86,85,217])]
noncomputable def stop_G7x37:=[([w0,w1,w2,w3,w196,w6,w216,w190],[1,3,5,9,21,22,12,37,19,33,86,90,85,87,92]),([w0,w1,w2,w3,w196,w6,w353,w190],[1,3,5,9,21,7,12,22,11,19,4,33,86,90,87,92]),([w8,w0,w1,w2,w285,w6,w132,w190],[1,3,19,5,13,7,16,11,18,12,22,6,86,82,90]),([w0,w1,w2,w3,w201,w6,w39,w190],[1,6,9,10,11,15,8,19,20,32,5,86,91,90,87]),([w344,w0,w2,w3,w6,w190],[1,5,9,12,20,8,13,7,25,19,96,91,101,152]),([w354,w0,w2,w3,w6,w190],[3,12,32,9,13,21,6,11,17,22,19,96,16,86]),([w229,w0,w1,w2,w268,w6,w190],[3,5,12,9,13,8,7,16,22,19,86,6,82,0,192]),([w273,w330,w0,w2,w3,w6,w190],[9,12,8,39,26,25,13,21,3,19,96,5,29,37,147,0])]
noncomputable def stop_G7x38:=[([w236,w0,w2,w201,w6,w190],[1,5,6,7,12,19,10,25,11,15,21,101,38,0,85,201,86]),([w0,w1,w3,w6,w205,w237,w190],[5,6,11,12,13,9,20,1,25,36,32,39,14,17,18,67,71,290,0,92,291,91,86])]
noncomputable def stop_G7x39:=[([w249,w0,w2,w3,w196,w6,w190],[3,5,9,6,21,7,39,1,11,19,8,96,10,13,0,86,101]),([w192,w8,w229,w0,w2,w3,w6,w190],[3,5,19,8,13,18,1,11,39,7,21,22,12,86,81]),([w0,w1,w2,w6,w246,w190],[5,11,12,19,20,33,13,7,25,8,15,101,29,163,0,91,90,97,86]),([w192,w0,w2,w268,w6,w190],[3,5,12,8,9,13,1,6,11,22,19,86,16,194])]
noncomputable def stop_G7x40:=[([w8,w0,w1,w2,w6,w253,w190],[3,19,6,1,5,8,7,20,13,18,21,82,87,0,80]),([w0,w2,w3,w189,w6,w190],[3,5,11,12,20,39,8,26,17,19,18,101,0,114,86,111]),([w240,w0,w2,w3,w196,w6,w190],[1,3,5,6,9,8,39,7,11,21,19,96,4,0,86,108]),([w0,w355,w2,w3,w6,w190],[1,9,12,22,13,11,25,19,90,55,85,101]),([w57,w0,w1,w2,w3,w218,w190],[1,3,13,22,9,7,21,11,4,86,5,0,90,82,101]),([w192,w0,w2,w3,w233,w6,w190],[5,7,9,1,39,21,19,8,96,10,101,86,0,113,111])]
noncomputable def stop_G7x41:=[([w192,w8,w0,w2,w3,w6,w271,w190],[3,19,6,11,13,7,22,8,18,5,12,0,86,90,91]),([w192,w8,w0,w2,w3,w6,w39,w190],[3,19,1,6,13,8,22,32,20,18,5,12,0,86,82,90]),([w227,w0,w2,w3,w6,w39,w190],[1,3,12,13,19,8,15,32,9,86,5,82,90,101]),([w192,w0,w2,w3,w6,w356],[1,3,8,12,39,9,13,26,37,21,19,96,29,65,86]),([w0,w2,w3,w357,w6,w190],[1,3,5,12,39,9,13,6,19,90,8,86])]
noncomputable def stop_G7x42:=[([w0,w1,w2,w196,w6,w39,w190,w239],[1,3,19,13,11,36,5,35,90,91,82,80]),([w192,w330,w0,w2,w3,w196,w6,w190],[3,5,8,9,39,26,1,12,7,21,25,11,13,19,10,0,86,111]),([w0,w340,w2,w3,w196,w6,w190],[1,3,6,8,16,19,11,90,13,86,87]),([w229,w255,w0,w2,w3,w6,w190],[3,12,32,9,13,21,7,16,22,19,86,6,82,100]),([w192,w0,w2,w3,w201,w6,w190],[5,7,9,1,39,11,6,21,19,8,96,10,86,0,113]),([w192,w0,w2,w3,w217,w6,w190],[3,5,7,8,19,13,9,96,16,101,0,86]),([w192,w0,w358,w2,w3,w6,w190],[3,8,12,9,13,1,39,11,26,21,19,96,29,86]),([w192,w0,w359,w2,w3,w6,w190],[3,5,12,9,13,52,1,39,11,6,19,86,90]),([w192,w0,w360,w2,w3,w6,w190],[3,8,12,9,13,1,39,11,6,21,19,96,29,68,86]),([w241,w226,w0,w1,w2,w6,w190,w239],[1,3,19,8,11,10,39,21,12,15,16,4,30,35,0,86])]
noncomputable def stop_G7x43:=[([w192,w0,w2,w3,w189,w196,w6,w190],[3,5,8,9,39,26,7,12,21,25,1,19,4,29,0,86,101,111]),([w361,w0,w1,w3,w6,w190],[1,3,5,8,10,12,11,39,19,18,16,86,96]),([w362,w0,w1,w3,w6,w190],[1,5,10,12,11,16,18,32,48,86,68,313,90])]
noncomputable def stop_G7x44:=[([w0,w1,w2,w3,w195,w6,w287],[1,3,12,21,16,6,9,4,26,19,25,86,33,10,82,101]),([w229,w0,w1,w2,w196,w6,w190,w239],[1,3,19,5,21,12,7,39,11,23,86,0,101,82,95,103]),([w192,w0,w2,w3,w6,w253,w190],[3,9,5,1,39,7,12,8,11,26,19,13,21,90,86,0,101]),([w0,w1,w2,w195,w196,w6,w239],[3,8,11,19,7,12,6,10,20,35,14,44,17,49,25,45,87,0,86,82]),([w256,w0,w1,w2,w196,w190,w239],[1,3,19,8,10,12,11,33,21,96,35,30,34,0,86,87,80]),([w192,w0,w2,w3,w6,w271,w190],[3,12,13,19,1,6,11,22,18,86,5,90]),([w40,w0,w1,w2,w3,w39,w190],[3,9,6,11,12,13,8,16,51,32,90,91,0,86]),([w229,w0,w1,w2,w3,w6,w363],[1,3,8,12,9,13,16,10,11,21,22,19,96,6,147]),([w0,w1,w2,w201,w6,w190,w287],[1,8,19,18,14,11,33,25,21,96,0,86,85,101,95,203,87,208]),([w192,w0,w2,w3,w6,w364,w190],[7,9,12,13,8,19,86,90,101,113]),([w256,w226,w0,w1,w2,w3,w190],[1,3,5,10,12,8,9,13,39,11,19,96,86])]
noncomputable def stop_G7x45:=[([w294,w0,w1,w2,w196,w6,w239],[1,3,19,8,12,6,10,33,21,96,35,30,86,87]),([w226,w0,w1,w2,w3,w6,w190],[1,3,5,12,16,44,8,9,13,11,19,96,86]),([w313,w0,w1,w2,w3,w6,w190],[1,3,10,12,19,22,13,11,9,90,86]),([w365,w0,w1,w2,w3,w6,w190],[3,11,12,16,44,13,19,37,9,90,86]),([w226,w269,w0,w1,w2,w3,w6,w190],[1,3,5,8,9,10,13,39,63,11,19,4,33,0,86]),([w226,w0,w1,w2,w3,w198,w190],[1,3,8,14,10,13,9,39,11,86,33,4,0,96]),([w366,w0,w1,w2,w3,w6,w190],[1,3,10,12,19,39,11,18,90,13,86,82]),([w367,w0,w1,w3,w6,w205,w190],[11,12,39,32,17,50,18,14,9,92,67,72,295,91,284])]
noncomputable def stop_G7x46:=[([w0,w1,w2,w3,w318,w196,w6,w190],[1,3,10,8,19,6,11,21,12,7,9,47,4,96,90,85]),([w192,w330,w0,w2,w3,w6,w39,w190],[3,12,6,13,19,8,39,32,15,25,5,9,11,10,0,86,101]),([w192,w26,w0,w2,w188,w6,w190],[3,9,12,22,37,5,15,21,19,90,55,32,0,86,113]),([w0,w1,w368,w200,w3,w6,w190],[8,12,2,14,31,16,9,36,13,86,6,82,0,185,188]),([w192,w0,w2,w3,w6,w243,w190],[9,12,13,1,6,3,19,86,90,101]),([w210,w229,w0,w1,w3,w6,w190],[3,5,13,19,21,18,7,16,39,86,6,82,100]),([w192,w0,w3,w6,w220,w190],[3,5,12,20,9,39,26,37,17,18,32,86,29,66,0,92,250]),([w192,w0,w3,w6,w205,w190],[3,5,12,20,9,11,39,17,6,18,32,86,29,67,0,92,256]),([w313,w369,w0,w2,w3,w6,w190],[3,10,12,27,9,13,1,22,11,19,16,86,82,90])]
noncomputable def stop_G7x47:=[([w8,w0,w206,w2,w196,w6,w190],[3,19,5,6,16,11,7,20,21,13,23,24,82,0,87,83,80]),([w241,w0,w206,w2,w3,w6,w190],[3,5,9,1,7,10,21,22,19,82,6,13,86,100]),([w0,w311,w2,w3,w6,w190],[1,3,5,6,12,8,9,13,16,11,19,96,86]),([w294,w241,w0,w1,w2,w3,w6],[1,3,5,9,7,21,10,22,50,19,86,13,82,0]),([w8,w210,w0,w1,w3,w6,w190],[1,5,8,16,19,6,13,20,18,86,12,82,85]),([w192,w49,w0,w2,w3,w6,w190],[3,5,20,8,19,13,1,6,11,39,9,90,12,86,0]),([w192,w279,w0,w2,w3,w6,w287],[5,12,19,8,1,11,18,25,6,26,3,100,16,33,0,86,101]),([w0,w370,w2,w3,w6,w190],[1,9,10,12,32,3,13,39,11,5,19,96,86]),([w227,w0,w2,w3,w217,w6,w190],[1,3,5,7,16,19,11,39,9,86,12,82]),([w371,w0,w2,w3,w6,w190],[3,5,6,12,13,16,19,52,18,90,86]),([w256,w269,w0,w1,w2,w3,w190],[1,3,5,10,13,8,9,39,11,63,19,96,33,34,0,86]),([w369,w0,w2,w3,w6,w190],[1,3,10,12,27,9,13,32,16,11,19,96,86])]
noncomputable def stop_G7x48:=[([w372,w0,w1,w2,w196,w6,w190],[1,3,5,12,16,9,7,4,21,22,19,86,6,82]),([w192,w241,w0,w2,w3,w196,w6,w190],[3,5,9,21,1,7,39,11,22,8,19,4,10,0,86,101,108]),([w0,w1,w2,w201,w6,w190],[1,3,7,10,12,21,19,20,6,18,11,101,120,85,0,87,86]),([w0,w314,w2,w3,w6,w190],[1,3,6,7,12,14,10,20,19,18,11,86,82,101]),([w373,w0,w1,w2,w3,w6,w190],[1,3,5,10,9,7,48,19,96,13,90,82,80]),([w0,w374,w2,w3,w6,w190],[1,6,7,8,14,12,20,10,18,11,86,85,101]),([w266,w0,w1,w2,w188,w6,w190],[1,3,15,21,32,19,22,11,10,90,0,87,86,80])]
noncomputable def stop_G7x49:=[([w227,w0,w2,w3,w196,w6,w190],[1,3,5,16,9,21,7,39,19,86,4,82,101]),([w375,w0,w206,w2,w196,w6,w190],[3,19,6,16,21,42,7,86,4,23,97,99,78]),([w0,w1,w2,w3,w376,w190],[5,6,7,13,19,8,16,18,86,85,96]),([w192,w8,w377,w0,w2,w3,w6,w190],[3,5,19,8,13,7,18,22,21,12,16,86,113]),([w210,w279,w0,w1,w3,w6,w287],[1,5,8,12,25,18,16,39,82,10,7,86,0,180]),([w192,w210,w0,w3,w6,w190],[3,5,8,12,19,1,6,11,39,18,86,16,96])]
noncomputable def stop_G7x50:=[([w192,w0,w2,w196,w6,w190,w239],[3,19,5,1,12,39,8,11,44,21,96,26,10,23,0,86,101,113]),([w0,w1,w2,w196,w198,w190],[1,3,8,33,19,14,13,7,18,6,11,21,0,86,122,80,121,87,91]),([w317,w0,w1,w3,w6,w190],[1,3,5,6,12,8,9,13,16,11,19,96,86]),([w378,w0,w1,w2,w196,w6,w190],[1,3,12,16,19,48,11,9,90,80,96,85]),([w0,w254,w2,w3,w196,w6,w190],[1,3,5,10,9,8,48,7,11,16,19,90,13,0,86]),([w192,w8,w0,w234,w2,w3,w6,w190],[3,5,19,8,13,18,22,7,11,21,12,16,86,113]),([w192,w0,w2,w3,w6,w379,w39,w190],[3,12,6,13,19,15,1,25,5,9,90,86,0]),([w380,w0,w1,w3,w6,w190],[1,3,10,12,11,22,19,4,86,90]),([w0,w1,w2,w381,w6,w190],[9,11,12,15,6,13,19,37,86,90,85]),([w192,w26,w57,w0,w2,w3,w190],[9,12,21,55,32,14,13,86,15,113,0,178,177]),([w269,w0,w1,w2,w3,w198,w190],[3,8,14,10,13,63,9,39,4,96,23,91,0]),([w0,w1,w2,w212,w6,w190],[3,8,39,11,18,7,9,14,50,17,21,96,80,0,85,97,310])]
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BL stop_G7x3) (BL stop_G7x4))) (BN (BL stop_G7x5) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BN (BN (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BN (BL stop_G7x10) (BL stop_G7x11))) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15)))) (BN (BN (BL stop_G7x16) (BL stop_G7x17)) (BN (BL stop_G7x18) (BL stop_G7x19))))) (BN (BN (BN (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BL stop_G7x22) (BL stop_G7x23))) (BN (BN (BL stop_G7x24) (BL stop_G7x25)) (BN (BL stop_G7x26) (BL stop_G7x27)))) (BN (BN (BN (BL stop_G7x28) (BL stop_G7x29)) (BN (BL stop_G7x30) (BL stop_G7x31))) (BN (BN (BL stop_G7x32) (BL stop_G7x33)) (BN (BL stop_G7x34) (BL stop_G7x35))))) (BN (BN (BN (BL stop_G7x36) (BN (BL stop_G7x37) (BL stop_G7x38))) (BN (BN (BL stop_G7x39) (BL stop_G7x40)) (BN (BL stop_G7x41) (BL stop_G7x42)))) (BN (BN (BN (BL stop_G7x43) (BL stop_G7x44)) (BN (BL stop_G7x45) (BL stop_G7x46))) (BN (BN (BL stop_G7x47) (BL stop_G7x48)) (BN (BL stop_G7x49) (BL stop_G7x50)))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x38 : K true stop_T stop_t 6 stop_D6 stop_G7x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x39 : K true stop_T stop_t 6 stop_D6 stop_G7x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x40 : K true stop_T stop_t 6 stop_D6 stop_G7x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x41 : K true stop_T stop_t 6 stop_D6 stop_G7x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x42 : K true stop_T stop_t 6 stop_D6 stop_G7x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x43 : K true stop_T stop_t 6 stop_D6 stop_G7x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x44 : K true stop_T stop_t 6 stop_D6 stop_G7x44 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x45 : K true stop_T stop_t 6 stop_D6 stop_G7x45 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x46 : K true stop_T stop_t 6 stop_D6 stop_G7x46 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x47 : K true stop_T stop_t 6 stop_D6 stop_G7x47 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x48 : K true stop_T stop_t 6 stop_D6 stop_G7x48 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x49 : K true stop_T stop_t 6 stop_D6 stop_G7x49 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x50 : K true stop_T stop_t 6 stop_D6 stop_G7x50 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9)) (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LL stop_B stop_W stop_I6 stop_C7x11))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)) (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29)) (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LL stop_B stop_W stop_I6 stop_C7x31))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x32) (LL stop_B stop_W stop_I6 stop_C7x33)) (LN (LL stop_B stop_W stop_I6 stop_C7x34) (LL stop_B stop_W stop_I6 stop_C7x35))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x36) (LN (LL stop_B stop_W stop_I6 stop_C7x37) (LL stop_B stop_W stop_I6 stop_C7x38))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x39) (LL stop_B stop_W stop_I6 stop_C7x40)) (LN (LL stop_B stop_W stop_I6 stop_C7x41) (LL stop_B stop_W stop_I6 stop_C7x42)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x43) (LL stop_B stop_W stop_I6 stop_C7x44)) (LN (LL stop_B stop_W stop_I6 stop_C7x45) (LL stop_B stop_W stop_I6 stop_C7x46))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x47) (LL stop_B stop_W stop_I6 stop_C7x48)) (LN (LL stop_B stop_W stop_I6 stop_C7x49) (LL stop_B stop_W stop_I6 stop_C7x50)))))))
noncomputable def stop_G8x0:=[([w67,w0,w1,w2,w196,w6,w190],[1,3,19,6,16,5,12,7,13,11,18,47,0,80,8,34,41,116,117,86,97,91,85]),([w294,w0,w1,w2,w3,w6,w190],[1,3,5,7,12,8,9,13,6,11,96,19,10,50,0,86,77,78,85]),([w341,w0,w1,w2,w3,w6,w39,w190],[9,11,12,13,6,8,15,32,19,90,21,91,86,101]),([w341,w0,w1,w2,w3,w6,w190],[1,3,12,15,32,9,13,21,6,11,96,19,10,29,0,86,80,85]),([w382,w0,w1,w2,w3,w6,w190],[3,11,12,39,13,19,48,37,90,8,9,86])]
noncomputable def stop_G8x1:=[([w229,w0,w1,w2,w3,w6,w132,w190],[1,3,9,5,12,7,16,22,37,15,11,19,39,86,0,13,6,240,90,82,125,85,107]),([w192,w67,w0,w2,w3,w6,w190],[3,7,19,1,39,11,26,15,13,5,52,9,86,12,10,0,255,109]),([w192,w278,w0,w2,w3,w6,w190],[3,12,15,13,19,1,11,8,39,6,9,21,96,5,26,29,68,0,86]),([w192,w289,w0,w2,w3,w6,w190],[3,12,13,19,5,1,26,11,32,86,8,9,39,10,68,260,0,101])]
noncomputable def stop_G8x2:=[([w0,w1,w2,w3,w6,w190,w363],[1,3,7,8,12,9,13,10,11,48,96,21,19,5,0,80,186,85]),([w275,w229,w1,w2,w3,w6,w190],[1,8,12,14,2,31,7,40,58,15,11,18,86,6,16,101,0]),([w383,w0,w1,w2,w3,w6,w190],[1,3,19,12,16,44,11,18,86,6,13,8,90,0,263]),([w256,w0,w1,w2,w3,w6,w190],[1,3,10,12,13,19,39,11,90,5,9,86]),([w289,w0,w1,w2,w3,w6,w190],[3,11,12,13,19,26,90,8,9,86,0,80,101,281])]
noncomputable def stop_G8x3:=[([w26,w293,w0,w1,w2,w3,w6,w190],[1,3,9,5,15,10,12,21,39,11,4,19,86,13,8,0,90,101,85]),([w67,w229,w0,w1,w2,w3,w6,w190],[1,3,19,13,5,7,16,11,39,15,9,86,12,6,147,0,241,90,82,125,85]),([w278,w229,w0,w1,w2,w3,w6,w190],[1,3,12,13,19,8,15,11,39,21,9,96,16,6,101,0,107,82,85,244]),([w192,w0,w2,w3,w6,w384,w190],[3,12,13,19,39,26,5,11,32,86,1,8,9,10,65,249,101]),([w192,w0,w2,w3,w6,w132,w190],[3,7,9,1,39,5,12,6,37,52,19,86,13,10,0,254,109])]
noncomputable def stop_G8x4:=[([w347,w0,w1,w2,w3,w6,w190],[1,3,12,21,9,13,32,16,86,6,19,0,139,101,138]),([w0,w1,w2,w3,w6,w300,w39,w190],[9,11,12,6,8,15,13,25,20,32,19,90,5,51,0,91,86]),([w0,w1,w2,w3,w6,w300,w190],[1,5,9,12,20,8,7,25,13,36,11,19,101,0,29,90,162,91,80,152,85]),([w0,w1,w2,w3,w6,w218,w190],[1,3,7,12,39,48,9,11,21,18,13,90,19,0,86,101])]
noncomputable def stop_G8x5:=[([w294,w0,w1,w2,w3,w196,w6,w190],[1,3,5,9,8,6,7,12,11,21,19,50,100,0,13,86,95,82,78,85]),([w289,w0,w1,w2,w3,w196,w6,w190],[1,3,9,5,10,7,12,48,11,16,19,90,8,13,0,86,80,78,126]),([w8,w0,w1,w2,w6,w132,w190],[1,3,19,6,16,5,13,7,12,11,18,52,80,0,8,86,135,136,91]),([w0,w1,w2,w3,w188,w6,w190],[1,3,5,10,15,9,11,20,21,22,90,0,19,85,80,86,101]),([w236,w279,w0,w2,w3,w6,w190],[5,9,12,8,1,25,7,6,13,10,11,15,19,101,38,22,0,200,86,85,198]),([w275,w192,w0,w2,w3,w6,w190],[3,12,32,9,13,1,11,14,6,96,10,22,58,86,0,198]),([w0,w1,w2,w6,w132,w190,w239],[1,3,19,15,5,13,10,12,11,39,52,86,0,264,80,77]),([w0,w1,w2,w6,w306,w190],[1,3,5,6,12,9,13,52,11,39,19,80,297,296,0,86,101])]
noncomputable def stop_G8x6:=[([w229,w48,w0,w1,w2,w3,w6,w190],[3,11,12,13,19,5,16,21,22,9,86,8,15,51,148,85,0,147,138]),([w26,w0,w1,w2,w3,w6,w190,w287],[1,9,13,5,22,37,21,20,18,19,16,86,15,8,0,85,179]),([w57,w279,w0,w1,w2,w3,w6,w190],[1,9,12,6,8,10,7,25,13,11,19,86,0,16,15,85,195,186,94,95]),([w279,w0,w1,w2,w3,w6,w190,w287],[1,5,12,19,8,25,11,18,13,100,16,0,86,85,101,199,216])]
noncomputable def stop_G8x7:=[([w8,w0,w1,w2,w3,w285,w6,w190],[1,3,5,19,13,7,16,11,18,21,22,82,12,24,0,85,86,130,90]),([w0,w1,w2,w3,w6,w385,w190],[1,3,6,12,13,19,16,11,90,8,9,86])]
noncomputable def stop_G8x8:=[([w191,w0,w1,w2,w3,w6,w190],[1,3,7,10,12,22,9,11,21,90,0,5,19,41,86,80,101]),([w299,w0,w1,w2,w3,w6,w190],[11,19,22,7,12,25,13,37,90,8,18,0,85,80,86,101]),([w0,w1,w2,w3,w6,w190,w292],[1,5,7,13,19,8,16,18,11,9,22,96,86,0,85,101]),([w26,w0,w1,w2,w3,w6,w190],[3,11,12,22,9,13,15,37,19,90,8,0,85,80,86,101]),([w26,w0,w1,w2,w301,w6,w190],[3,22,37,12,5,9,13,15,21,90,19,55,8,18,0,85,86,167]),([w0,w1,w2,w3,w6,w190,w328],[1,3,5,12,15,13,19,8,22,37,96,9,86,85,101,173]),([w26,w229,w0,w1,w2,w3,w6,w190],[1,3,12,9,5,13,16,21,15,39,37,19,11,0,55,85,86,181,182,90,82,92,125]),([w275,w0,w1,w2,w3,w6,w190],[1,9,12,32,6,11,10,19,96,7,16,40,85,86]),([w279,w0,w1,w2,w201,w6,w190],[1,8,19,25,12,7,6,10,21,11,15,101,0,38,20,33,203,85,91,95,204]),([w275,w229,w0,w1,w2,w3,w6,w190],[1,3,12,32,9,13,21,11,19,100,6,16,0,86,101,229])]
noncomputable def stop_G8x9:=[([w8,w0,w1,w2,w3,w6,w190,w292],[1,5,19,8,7,13,16,9,18,22,86,82,0,85,101]),([w289,w8,w0,w1,w2,w3,w6,w190],[3,11,19,13,7,5,16,18,48,86,8,12,0,90,80,127,126]),([w0,w1,w2,w188,w6,w190],[1,3,12,15,21,22,9,13,32,20,11,19,0,90,168,80,167,85]),([w386,w0,w1,w2,w3,w6,w190],[1,9,12,20,6,13,25,11,19,90,22,55,2,8,0,85,101,77,165]),([w141,w0,w1,w2,w3,w6,w190],[3,5,13,22,37,9,15,52,18,90,12,19,21,34,85,0,86,101,167]),([w298,w0,w1,w2,w3,w6,w190],[3,5,12,39,37,8,9,15,13,19,85,80,0,96,308,309,101]),([w387,w0,w1,w2,w3,w6,w190],[1,3,5,12,16,9,13,11,48,32,86,19,68,314,90])]
noncomputable def stop_G8x10:=[([w0,w1,w2,w3,w195,w6,w190],[1,3,5,12,20,8,26,19,11,18,50,25,101,0,10,35,95,123,86,78,90]),([w0,w1,w2,w3,w285,w6,w190],[1,3,7,12,21,13,19,20,16,11,22,18,101,125,131,0,85,82,86,127,90]),([w192,w0,w2,w3,w388,w6,w190],[3,12,20,39,5,9,13,26,1,37,19,32,86,8,11,29,66,0,250,109]),([w0,w1,w2,w3,w6,w190,w290],[1,3,5,7,13,8,9,16,11,18,48,90,6,19,0,86,85]),([w0,w1,w2,w3,w274,w6,w190],[1,3,5,7,10,19,13,11,48,90,16,9,12,68,86,0,126])]
noncomputable def stop_G8x11:=[([w26,w0,w1,w2,w3,w196,w6,w190],[1,3,6,9,5,12,10,21,37,22,19,0,90,8,86,85,80]),([w279,w0,w1,w2,w3,w196,w6,w190],[1,3,5,6,8,9,12,10,7,11,21,25,19,0,38,85,86,93,94,95,82,92,91,90]),([w275,w0,w1,w2,w3,w196,w6,w190],[1,3,21,9,32,6,12,10,11,19,100,16,40,86,85,95]),([w191,w0,w1,w2,w3,w196,w6,w190],[1,3,6,9,21,7,12,10,11,22,19,0,90,5,80,86]),([w26,w0,w1,w2,w3,w6,w216,w190],[3,12,37,9,5,13,15,22,21,19,90,0,55,32,85,86]),([w0,w389,w1,w2,w3,w6,w190],[1,3,5,12,8,9,13,10,48,86,6,19,190,0,101,186]),([w279,w0,w1,w2,w3,w6,w243,w190],[1,9,12,6,7,8,25,10,11,15,19,52,91,16,38,20,0,101,213,90,95,80]),([w229,w0,w1,w2,w3,w6,w218,w190],[1,3,12,9,13,21,7,16,11,39,15,19,147,0,40,10,237,86,101,90,82,85])]
noncomputable def stop_G8x12:=[([w0,w1,w2,w3,w195,w196,w6,w190],[1,3,5,6,7,12,8,9,20,11,21,26,25,0,19,4,95,108,123,86,82,90,101]),([w192,w48,w0,w2,w3,w6,w190],[3,12,13,19,1,6,11,5,21,22,9,86,8,15,16,51,0,150]),([w279,w0,w1,w2,w3,w6,w39,w190],[1,9,12,6,8,13,10,11,25,15,32,19,0,91,5,51,56,86,153,154,82,90,92]),([w275,w0,w1,w2,w3,w6,w39,w190],[1,9,12,6,11,8,10,20,32,19,86,5,15,16,91,0,158]),([w192,w26,w0,w2,w3,w6,w190],[3,12,9,1,22,5,13,15,44,37,21,20,0,19,86,55,184,90,101,113,161,109]),([w279,w0,w1,w2,w3,w201,w6,w190],[1,5,9,6,7,8,10,11,15,25,19,21,0,101,38,39,203,85,86,95,91,204]),([w279,w1,w2,w3,w6,w190,w287],[1,8,14,13,18,2,31,7,38,15,11,86,6,16,61,101,0]),([w192,w279,w0,w2,w3,w6,w190],[5,9,12,8,25,7,13,1,26,11,15,36,19,0,101,10,38,22,220,86,113,109])]
noncomputable def stop_G8x13:=[([w26,w0,w1,w2,w3,w6,w190,w239],[1,3,5,15,9,10,13,37,39,20,21,19,90,12,8,0,86,80,85]),([w279,w0,w1,w2,w3,w6,w190,w239],[1,5,9,7,8,13,25,11,15,10,19,44,3,100,0,6,101,86,125,85]),([w279,w0,w1,w2,w3,w6,w190,w238],[1,9,12,8,25,11,13,10,21,48,3,19,96,6,16,147,0,101,90]),([w229,w390,w0,w1,w2,w3,w6,w190],[1,3,12,13,19,15,16,21,11,39,9,86,6,238,101,82,85,90,107]),([w0,w1,w2,w3,w391,w190,w238],[1,3,12,9,27,5,67,11,52,13,32,96,10,73,0,80,101]),([w278,w289,w0,w1,w2,w3,w190],[1,3,12,13,19,5,8,68,11,27,74,32,9,96,6,10,86,0]),([w289,w0,w254,w2,w3,w6,w190],[3,12,13,19,11,5,10,16,90,9,68,6,8,86,311])]
noncomputable def stop_G8x14:=[([w0,w206,w2,w3,w196,w6,w190],[3,5,6,9,10,1,7,21,12,20,11,0,19,86,13,106,82,78,105]),([w8,w0,w1,w2,w3,w6,w271,w190],[3,6,11,19,13,7,18,90,5,12,0,91,82,80]),([w8,w0,w1,w2,w3,w6,w39,w190],[1,3,6,19,13,8,32,20,18,82,5,12,90,0,91,80]),([w0,w1,w2,w3,w6,w216,w190],[1,3,12,20,21,9,13,32,39,11,19,101,0,90,174,86,85,175]),([w0,w1,w2,w268,w6,w190],[1,3,5,6,7,12,8,9,13,16,11,19,86,0,191,80,192]),([w0,w1,w2,w3,w6,w243,w190],[1,6,7,9,12,13,16,8,11,25,90,19,0,85,86,101])]
noncomputable def stop_G8x15:=[([w241,w0,w1,w2,w3,w196,w6,w190],[1,3,5,19,21,10,7,12,20,11,44,0,82,4,23,87,86,101,95,78,90]),([w48,w0,w1,w2,w3,w39,w190],[1,3,6,12,13,16,19,11,5,8,51,32,9,86,0,141,85,90,80,91,142]),([w26,w0,w1,w2,w3,w39,w190],[1,3,9,6,12,13,8,5,15,32,20,21,90,0,85,80]),([w0,w1,w2,w3,w392,w6,w190],[1,6,9,31,32,10,12,11,19,96,39,86,0,85,80,198])]
noncomputable def stop_G8x16:=[([w0,w1,w2,w3,w6,w253,w190],[1,3,6,9,5,10,7,12,8,11,16,19,90,0,13,21,86,78,82,101]),([w0,w1,w2,w3,w6,w271,w190],[1,3,6,7,12,13,16,19,11,90,18,0,80,86,85,82,101]),([w293,w0,w1,w2,w3,w6,w39,w190],[1,3,9,8,15,12,36,11,32,4,19,90,5,13,86,0,82,85,101])]
noncomputable def stop_G8x17:=[([w275,w279,w1,w2,w3,w6,w190],[1,5,12,2,6,7,10,31,15,11,18,14,86,38,40,101,77]),([w0,w1,w2,w3,w201,w6,w190],[1,5,7,9,10,11,15,21,19,39,25,8,0,86,203,95,101,85,90,204,87]),([w229,w279,w0,w1,w2,w3,w6],[1,5,9,12,8,6,10,7,16,25,11,15,39,19,101,38,40,215,85,0,91,82]),([w0,w1,w2,w3,w217,w6,w190],[1,3,5,7,16,44,8,19,11,13,15,9,86,0,236,101,125,82,90,87,235]),([w334,w192,w0,w2,w3,w6,w190],[3,5,12,9,13,39,1,26,32,19,96,10,62,86,0,101,225]),([w0,w1,w2,w3,w393,w6,w190],[1,3,5,12,13,19,52,16,48,90,6,18,86,0,267])]
noncomputable def stop_G8x18:=[([w0,w1,w2,w3,w196,w6,w190,w287],[1,3,5,9,21,12,16,20,22,19,100,6,7,13,33,38,0,82,86,77,79,101]),([w26,w0,w1,w2,w3,w6,w190,w328],[1,9,12,5,15,13,22,19,37,21,90,8,86,0,85,101]),([w192,w293,w0,w2,w3,w6,w190],[3,5,8,19,12,1,39,18,96,13,86,101,109,112])]
noncomputable def stop_G8x19:=[([w192,w8,w0,w2,w3,w6,w190],[3,5,8,19,1,22,11,13,7,20,18,26,0,86,12,133,109,113,101,127]),([w0,w1,w2,w3,w6,w39,w190,w287],[1,3,12,11,16,18,19,20,39,86,5,6,15,56,82,0,90,80]),([w255,w0,w2,w3,w6,w190],[3,6,7,11,12,32,9,13,16,21,19,80,0,187,86,186]),([w279,w0,w1,w2,w3,w6,w132,w190],[1,9,5,12,6,7,25,10,52,37,19,86,0,16,222,91,90,95,107]),([w227,w0,w2,w3,w6,w190],[1,3,5,7,12,16,8,9,13,6,11,15,19,39,86,0,233,101,198])]
noncomputable def stop_G8x20:=[([w229,w1,w2,w3,w6,w190,w287],[1,5,12,7,16,31,18,11,39,15,14,86,38,40,101,224]),([w0,w359,w1,w2,w3,w6,w190],[1,3,5,6,12,13,16,19,11,52,15,18,90,0,86,82,91,101]),([w0,w1,w3,w6,w205,w190],[3,5,6,11,12,20,9,13,17,39,2,32,18,0,80,67,288,101,86,282]),([w0,w360,w1,w2,w3,w6,w190],[1,3,6,12,27,9,13,11,32,39,15,19,96,80,306,307,0,82,91,101]),([w0,w394,w1,w2,w3,w6,w190],[1,3,5,10,12,11,18,19,16,32,48,86,68,313,0,90]),([w0,w254,w2,w3,w6,w190],[1,3,5,7,10,12,9,13,8,6,11,16,19,90,0,86,315,101,311])]
noncomputable def stop_G8x21:=[([w0,w1,w2,w196,w6,w190,w239],[1,3,19,5,7,13,10,12,20,21,11,33,0,8,86,23,35,118,119,80,87,85,101]),([w8,w0,w1,w2,w3,w6,w190,w238],[1,3,7,13,8,16,11,19,18,48,27,9,52,96,5,12,0,80,85,82]),([w229,w0,w1,w2,w3,w6,w190,w287],[1,3,5,12,13,19,21,16,39,18,86,82,0,85,225,101,148]),([w269,w0,w1,w2,w3,w6,w190,w239],[1,3,5,8,9,10,13,15,11,39,19,63,0,96,4,6,33,86,125]),([w256,w0,w1,w2,w3,w190],[1,3,5,7,10,12,8,9,13,39,11,19,90,0,86,276,126,277]),([w332,w0,w1,w2,w3,w6,w190,w238],[1,3,12,11,16,19,13,27,48,52,9,90,5,67,6,147,0])]
noncomputable def stop_G8x22:=[([w0,w1,w2,w3,w6,w190,w337],[1,3,5,12,16,44,8,9,13,11,19,96,6,4,15,0,86,78,79,80]),([w0,w1,w2,w3,w6,w190,w395],[1,3,12,10,11,19,22,4,90,5,6,9,7,0,86,151]),([w229,w0,w1,w2,w3,w6,w190],[1,9,12,21,13,3,7,16,11,39,15,19,101,40,148,125,0,82,85,86,198,90])]
noncomputable def stop_G8x23:=[([w8,w229,w0,w1,w2,w3,w6,w190],[1,3,5,19,13,16,11,39,7,18,21,82,12,28,0,85,86,132,90]),([w0,w1,w2,w3,w6,w190,w396],[3,11,54,12,16,44,13,19,37,69,90,6,9,4,86,0,85,126]),([w0,w1,w2,w3,w198,w190,w239],[1,3,7,8,14,9,10,13,11,15,39,19,96,4,0,80,126])]
noncomputable def stop_G8x24:=[([w49,w0,w1,w2,w3,w6,w190],[1,3,5,6,15,8,19,13,20,11,4,90,9,12,0,86,82,80,91,101]),([w397,w0,w1,w2,w3,w6,w190],[1,3,12,13,19,5,10,8,22,11,9,90,6,21,101,0,86,152]),([w192,w0,w2,w3,w6,w190,w287],[3,5,12,8,1,19,11,18,39,13,96,6,16,38,0,86,101,110]),([w192,w330,w0,w2,w3,w6,w190],[5,9,12,8,39,25,7,13,26,1,15,19,101,0,11,10,64,247,86,113,109,111]),([w265,w192,w0,w2,w3,w6,w190],[3,5,7,19,8,13,15,39,1,26,9,63,96,0,12,86,112,109]),([w273,w192,w0,w2,w3,w6,w190],[3,7,12,9,8,13,39,11,26,18,19,21,96,1,5,10,66,0,86]),([w226,w0,w1,w2,w3,w6,w190,w239],[1,3,5,19,8,11,10,13,15,39,9,96,0,12,16,33,86,85,101]),([w313,w0,w1,w2,w3,w6,w190,w238],[1,3,12,9,13,27,16,11,48,19,90,67,22,32,147,86,85])]
noncomputable def stop_G8x25:=[([w0,w1,w2,w3,w196,w6,w39,w190],[1,3,6,9,10,8,12,20,32,19,90,0,5,13,82,80,86]),([w229,w0,w1,w2,w3,w196,w6,w190],[1,3,5,9,21,12,16,7,11,39,19,0,82,23,40,86,102,101,85,77,90]),([w0,w1,w2,w3,w196,w6,w253,w190],[1,3,6,16,19,8,7,11,90,0,21,87,86,80,78]),([w236,w0,w2,w3,w6,w190],[1,5,7,9,10,12,8,13,22,25,11,15,19,86,200,0,85,198,101]),([w281,w279,w0,w1,w2,w6,w190],[1,8,9,12,6,7,25,13,10,11,15,19,101,2,16,38,212,85,0,95,80,90,112,203]),([w229,w0,w1,w2,w3,w217,w6,w190],[1,3,5,19,13,7,16,11,39,15,21,9,82,40,10,0,101,86,235]),([w398,w192,w0,w2,w3,w6,w190],[3,12,15,13,19,8,39,1,26,37,9,21,96,5,11,29,65,0,86]),([w293,w0,w1,w2,w6,w190,w239],[1,3,19,5,8,12,10,13,11,39,18,96,86,77,101,269])]
noncomputable def stop_G8x26:=[([w192,w0,w2,w3,w196,w6,w190],[3,5,9,1,39,26,8,7,12,20,11,0,21,19,86,13,110,109,101,78]),([w0,w1,w2,w3,w196,w6,w190,w337],[1,3,5,9,10,21,7,44,19,86,0,6,13,82,78,79,80,100,101]),([w0,w1,w2,w3,w6,w39,w190,w239],[1,3,19,11,13,36,8,15,20,32,9,90,5,12,0,86,82,80,85])]
noncomputable def stop_G8x27:=[([w0,w1,w2,w3,w196,w6,w190,w238],[1,3,9,7,12,10,11,48,19,16,90,0,5,13,47,96,80,82,85]),([w57,w229,w0,w1,w2,w3,w6,w190],[1,3,12,13,19,16,7,11,22,9,86,0,6,55,15,82,101,148,186,125]),([w229,w227,w0,w2,w3,w6,w190],[3,5,12,9,13,1,21,7,16,11,15,39,19,101,40,6,0,82,233,86,198]),([w192,w0,w234,w2,w3,w6,w190],[3,5,12,9,13,39,8,26,7,11,15,21,63,19,101,0,1,16,62,246,86]),([w192,w0,w2,w3,w399,w6,w190],[3,5,8,19,39,12,1,18,96,13,10,86,101,109]),([w192,w0,w2,w3,w391,w6,w190],[3,12,20,5,9,13,1,39,11,6,19,32,86,0,8,26,29,67,256,109])]
noncomputable def stop_G8x28:=[([w192,w0,w2,w3,w6,w39,w190],[3,12,13,19,1,6,11,39,8,15,32,20,0,9,86,5,51,161,90,101]),([w0,w1,w200,w3,w6,w190],[6,7,8,14,9,11,12,13,16,17,18,0,86,80,185,188]),([w209,w279,w0,w1,w2,w3,w6,w190],[1,9,12,6,15,8,10,13,11,25,19,86,22,85,0,214,90,107]),([w0,w1,w2,w3,w6,w400,w190],[1,3,10,12,7,9,11,39,18,19,90,5,86,0,85])]
noncomputable def stop_G8x29:=[([w8,w0,w1,w2,w3,w6,w190,w287],[1,5,19,8,13,16,18,20,39,86,12,82,0,85,125,128]),([w210,w0,w1,w3,w6,w190,w287],[1,5,8,12,11,9,16,18,31,39,86,6,7,38,0,224,82]),([w229,w0,w1,w2,w3,w6,w190,w239],[1,3,5,19,13,7,21,11,15,39,9,8,100,0,101,86,125,95,85,242]),([w229,w0,w1,w2,w3,w6,w190,w238],[1,3,12,9,8,13,11,16,21,19,96,39,10,147,0,101,90]),([w226,w0,w1,w2,w3,w6,w190],[1,3,5,10,12,8,9,13,39,11,15,19,86,0,272,125,273,82,90,85]),([w0,w1,w2,w3,w6,w316,w190],[1,3,5,6,12,8,9,13,11,39,19,80,283,284,0,86,101]),([w313,w0,w1,w2,w3,w6,w190],[1,3,10,12,27,9,13,22,7,32,11,19,90,0,86,302,82,303,147,101])]
noncomputable def stop_G8x30:=[([w0,w1,w2,w3,w6,w190,w282],[1,3,5,7,12,8,9,16,11,18,13,96,19,80,0,85,101]),([w192,w57,w0,w2,w3,w6,w190],[3,12,1,26,8,9,13,22,11,86,0,5,10,19,55,189,152,109]),([w279,w0,w1,w2,w3,w6,w287],[1,5,9,12,8,11,18,16,6,10,38,25,39,56,19,13,85,86,0,218,101]),([w275,w0,w1,w2,w3,w6,w287],[1,5,9,12,11,8,16,6,10,39,19,96,38,40,85,86,80]),([w192,w229,w0,w2,w3,w6,w190],[3,5,12,9,13,8,7,1,39,11,15,21,19,22,0,101,16,58,239,86,198]),([w256,w0,w1,w2,w3,w190,w239],[1,3,7,19,5,8,11,10,13,15,39,9,96,12,33,0,86,80]),([w289,w0,w1,w2,w3,w190,w238],[1,3,9,12,5,10,27,11,52,18,48,16,32,86,90,80])]
noncomputable def stop_G8x31:=[([w0,w206,w2,w3,w6,w190],[1,3,5,6,7,12,8,9,13,16,20,11,19,0,86,106,105,78]),([w401,w0,w2,w3,w6,w190],[1,3,5,6,12,8,9,13,11,39,19,80,287,86,101,281])]
noncomputable def stop_G8x32:=[([w8,w0,w1,w2,w196,w6,w190],[3,19,5,6,16,11,8,13,7,12,20,18,21,0,85,83,84,80,82]),([w241,w0,w1,w2,w3,w6,w190],[1,3,21,19,12,7,10,20,18,11,44,101,6,13,82,0,125,124,86,78,90]),([w402,w0,w1,w2,w3,w6,w190],[1,8,19,6,7,12,25,20,10,18,11,101,16,2,129,0,85,95,80,127,90]),([w229,w0,w1,w2,w3,w6,w39,w190],[1,3,12,13,19,8,16,11,15,39,32,9,82,51,0,86,90,85,101,80,160]),([w0,w1,w2,w201,w6,w190],[1,6,7,8,12,19,10,20,13,25,11,21,0,15,33,203,101,85,204,95]),([w67,w279,w0,w1,w2,w3,w6,w190],[1,9,5,7,10,11,15,25,26,19,86,12,16,91,0,223,90,95]),([w278,w279,w0,w1,w2,w3,w6,w190],[9,11,12,7,8,13,25,15,6,19,96,10,22,29,91,0,101,100]),([w329,w192,w0,w2,w3,w6,w190],[3,5,12,8,19,13,39,11,26,18,96,16,64,0,86,101,227,245]),([w192,w0,w2,w3,w6,w190,w239],[3,5,7,19,1,8,11,13,15,39,44,9,96,0,12,10,86,109]),([w192,w0,w2,w3,w6,w190,w238],[3,7,12,9,1,8,11,13,26,18,19,21,96,5,39,10,67,0,86]),([w0,w1,w2,w3,w198,w190],[1,3,7,8,14,10,18,9,39,11,80,0,274,86,275]),([w0,w403,w1,w2,w3,w6,w190],[1,3,5,10,12,8,11,19,39,18,96,16,86,0,101,279]),([w404,w0,w1,w2,w3,w6,w190],[1,3,5,10,12,13,19,39,11,32,96,18,86,101]),([w293,w0,w228,w2,w3,w6,w190],[3,5,8,19,1,12,10,18,96,13,6,70,86,101,278]),([w0,w228,w2,w3,w6,w190],[1,3,5,10,12,15,8,19,13,39,11,18,86,280,0,109,101,278]),([w378,w0,w1,w2,w3,w6,w190],[1,3,5,7,10,9,11,18,48,27,90,16,12,19,0,86,85])]
noncomputable def stop_G8x33:=[([w26,w0,w1,w2,w188,w6,w190],[3,22,37,9,12,5,13,15,20,21,19,90,55,32,0,85,80]),([w26,w57,w0,w1,w2,w3,w190],[1,3,12,22,9,21,14,55,32,59,8,13,80,15,85,0,176,177]),([w275,w229,w0,w1,w2,w3,w6],[1,3,12,32,9,13,21,11,6,10,40,16,39,19,86,0,7,230,85,82,229])]
noncomputable def stop_G8x34:=[([w405,w0,w1,w2,w3,w6,w190],[5,11,19,6,7,13,8,10,18,86,12,16,15,85,0,96,80]),([w406,w0,w1,w2,w3,w6,w190],[9,11,12,15,6,13,19,37,90,22,7,32,86,0,85,77]),([w210,w0,w1,w3,w6,w190],[1,5,8,6,7,9,12,11,16,13,19,31,0,39,18,86,100,224,226]),([w372,w0,w1,w2,w3,w6,w190],[1,3,5,7,16,44,8,9,11,18,96,19,12,0,86,80,101]),([w269,w0,w1,w2,w3,w6,w190],[3,5,10,11,18,8,9,15,39,63,19,86,23,85,270,0,95,271,90,101,203]),([w331,w0,w1,w2,w3,w6,w190],[1,3,6,12,32,9,13,21,11,39,19,80,285,286,0,86,101]),([w332,w0,w1,w2,w3,w6,w190],[1,3,5,10,12,13,19,52,7,11,16,6,9,27,90,85,0,86,301,101,300])]
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL stop_G8x3) (BL stop_G8x4))) (BN (BL stop_G8x5) (BL stop_G8x6))) (BN (BN (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BN (BL stop_G8x9) (BL stop_G8x10))) (BN (BL stop_G8x11) (BL stop_G8x12))) (BL stop_G8x13))) (BN (BN (BN (BN (BN (BL stop_G8x14) (BL stop_G8x15)) (BN (BL stop_G8x16) (BL stop_G8x17))) (BN (BL stop_G8x18) (BN (BL stop_G8x19) (BL stop_G8x20)))) (BN (BN (BN (BL stop_G8x21) (BL stop_G8x22)) (BL stop_G8x23)) (BL stop_G8x24))) (BN (BN (BL stop_G8x25) (BN (BL stop_G8x26) (BL stop_G8x27))) (BN (BN (BL stop_G8x28) (BN (BL stop_G8x29) (BL stop_G8x30))) (BN (BN (BL stop_G8x31) (BL stop_G8x32)) (BN (BL stop_G8x33) (BL stop_G8x34)))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x29 : K true stop_T stop_t 7 stop_D7 stop_G8x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x30 : K true stop_T stop_t 7 stop_D7 stop_G8x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x31 : K true stop_T stop_t 7 stop_D7 stop_G8x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x32 : K true stop_T stop_t 7 stop_D7 stop_G8x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x33 : K true stop_T stop_t 7 stop_D7 stop_G8x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x34 : K true stop_T stop_t 7 stop_D7 stop_G8x34 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4))) (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LL stop_B stop_W stop_I7 stop_C8x6))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8)) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10))) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LL stop_B stop_W stop_I7 stop_C8x12))) (LL stop_B stop_W stop_I7 stop_C8x13))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)) (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LL stop_B stop_W stop_I7 stop_C8x17))) (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LL stop_B stop_W stop_I7 stop_C8x20)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x21) (LL stop_B stop_W stop_I7 stop_C8x22)) (LL stop_B stop_W stop_I7 stop_C8x23)) (LL stop_B stop_W stop_I7 stop_C8x24))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x25) (LN (LL stop_B stop_W stop_I7 stop_C8x26) (LL stop_B stop_W stop_I7 stop_C8x27))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x28) (LN (LL stop_B stop_W stop_I7 stop_C8x29) (LL stop_B stop_W stop_I7 stop_C8x30))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x31) (LL stop_B stop_W stop_I7 stop_C8x32)) (LN (LL stop_B stop_W stop_I7 stop_C8x33) (LL stop_B stop_W stop_I7 stop_C8x34)))))))
noncomputable def stop_G9x0:=[([w48,w0,w1,w2,w3,w6,w190],[1,3,6,12,13,16,19,11,5,7,21,9,80,0,8,15,51,137,138,86,85]),([w26,w0,w1,w2,w3,w6,w190],[1,3,10,12,22,9,5,13,15,37,21,20,0,19,11,90,55,166,80,165,85,151,77]),([w279,w0,w1,w2,w3,w6,w190],[1,5,9,12,8,25,7,6,13,10,0,11,15,19,2,16,38,199,198,85,95,101,80,77]),([w275,w0,w1,w2,w3,w6,w190],[1,3,8,12,9,13,11,6,2,32,10,31,0,19,86,40,228,85,227,80,198,224]),([w0,w1,w2,w3,w6,w132,w190],[1,3,6,7,10,9,5,12,11,52,16,19,0,80,13,262,263,86,77]),([w67,w0,w1,w2,w3,w6,w190],[1,3,6,7,16,19,11,15,13,5,18,52,0,80,12,267,266,86,77]),([w278,w0,w1,w2,w3,w6,w190],[1,3,12,15,13,19,11,6,8,39,27,9,80,0,5,68,96,304,305,298]),([w289,w0,w1,w2,w3,w6,w190],[1,2,3,12,13,19,7,5,10,11,48,0,9,32,16,90,68,86,312,311,80,101,126,298])]
noncomputable def stop_G9x1:=[([w0,w1,w2,w3,w196,w6,w190],[1,3,5,6,9,10,7,21,12,20,11,0,19,8,16,13,78,79,77,80]),([w0,w1,w2,w3,w6,w39,w190],[1,3,6,12,13,16,19,11,8,15,20,32,0,9,10,90,5,51,151,80,152]),([w57,w0,w1,w2,w3,w6,w190],[1,3,6,12,10,7,8,9,13,11,32,16,19,0,80,5,55,185,186,86,151,77]),([w229,w0,w1,w2,w3,w6,w190],[1,3,5,12,9,13,8,7,16,0,11,39,15,21,19,40,232,231,101,125,80,198,224]),([w192,w0,w2,w3,w6,w190],[2,3,5,12,7,8,9,13,1,39,0,11,26,19,15,245,109,75]),([w0,w1,w2,w3,w6,w190,w239],[1,3,5,7,19,8,11,10,13,15,39,0,9,86,12,268,77,269,80]),([w0,w1,w2,w3,w391,w6,w190],[1,3,12,20,5,6,9,13,11,39,19,32,80,0,8,10,67,281,282,101,86,77]),([w0,w1,w2,w3,w6,w190,w238],[1,2,3,12,7,9,27,10,11,18,48,52,0,13,19,16,90,5,67,86,298,80,299])]
noncomputable def stop_G9x2:=[([w8,w0,w1,w2,w3,w6,w190],[1,3,5,6,8,19,16,11,13,7,20,18,0,12,77,128,127,85,80]),([w0,w1,w2,w3,w6,w190,w287],[1,3,5,12,8,9,11,13,16,31,39,18,0,19,86,6,7,38,224,225,80]),([w293,w0,w1,w2,w3,w6,w190],[1,2,3,5,8,19,12,15,10,18,11,39,0,86,13,279,77,278,101,80])]
noncomputable def stop_D9 : BTree StP := (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w0,w1,w2,w3,w6,w190],[1,2,3,5,6,12,7,8,9,10,13,11,0,19,15,16,76,75,77])]
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)


def target (x : Fin 6 → Bool) : Bool := (6148925706396519432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 113427658834150313197861844142147521544
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem hle01 : wiresLe ⟨10, by omega⟩ ⟨26, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨26, by omega⟩ ⟨58, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨58, by omega⟩ ⟨59, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨10, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨26, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨58, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨59, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [17, 16]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_129479__k13

theorem PEqualNP.Outside.V_meta_129479__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925706396519432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148925706396519432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129479__k13.Main.upper, PEqualNP.Outside.V_meta_129479__k13.LB.lower⟩
