import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127287__k13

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
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xff000000ff000000ff000000ff000000
def w7:=0xff00ff0000000000ff00ff0000000000
def w8:=0xff000000ff000000ff000000ff00
def w9:=0xffffff00ffff0000ffffff00ffff0000
def w10:=0xcccc0000cccc0000cccc0000cccc0000
def w11:=0xffff000000000000ffff00000000
def w12:=0xf000f000f000f000f000f000f000f00
def w13:=0xcccc0000cccc0000cccc0000cccc
def w14:=0x22222222222222222222222222222222
def w15:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w16:=0xffff000000000000ffff000000000000
def w17:=0xf000f000f000f000f000f000f000f000
def w18:=0xffffccccffffccccffffccccffffcccc
def w19:=0x33330000333300003333000033330000
def w20:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w21:=0xf000f000f000f000f000f000f000f0
def w22:=0xffff8888ffff8888ffff8888ffff8888
def w23:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w24:=0x88888888888888888888888888888888
def w25:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w26:=0xff0000ffff000000ff0000ffff0000
def w27:=0xff000000ff000000ff000000ff0000
def w28:=0x30303030303030303030303030303030
def w29:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w30:=0xcccc00cccccc00cccccc00cccccc00cc
def w31:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w32:=0x3333cccc3333cccc3333cccc3333cccc
def w33:=0xaaaa0000aaaa0000aaaa0000aaaa
def w34:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w35:=0x77770000777700007777000077770000
def w36:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w37:=0xff00ff00ff000000ff00ff00ff00
def w38:=0xcccccc00cccccc00cccccc00cccccc
def w39:=0xffffff0000000000ffffff00000000
def w40:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w41:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w42:=0xff000000ff00ff00ff000000ff00ff00
def w43:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w44:=0xff00000000000000ff0000000000
def w45:=0xcc00cccccccccc00cc00cccccccccc
def w46:=0x33ff000033ff000033ff000033ff0000
def w47:=0xaa00aaaa0000aaaaaa00aaaa0000aaaa
def w48:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w49:=0xfafafafafafafafafafafafafafafafa
def w50:=0xffccffccccccccccffccffcccccccccc
def w51:=0xffff00ff00000000ffff00ff00000000
def w52:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w53:=0xffff0000ffff0000ffff0000ffff00
def w54:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w55:=0xeecceecceecceecceecceecceecceecc
def w56:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w57:=0x55005500550055005500550055005500
def w58:=0xaa88aa8888888888aa88aa8888888888
def w59:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w60:=0xcccccccc00000000cccccccc00000000
def w61:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w62:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w63:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w64:=0x33003300330033003300330033003300
def w65:=0x44444444444444444444444444444444
def w66:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w67:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w68:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w69:=0xcc00cccccc00cccccc00cccccc00cccc
def w70:=0xcccc0000cccccccccccc0000cccccccc
def w71:=0xcccccc00cccc0000cccccc00cccc0000
def w72:=0xdddd0000dddd0000dddd0000dddd0000
def w73:=0xff003300ff003300ff003300ff003300
def w74:=0xff005500ff005500ff005500ff005500
def w75:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w76:=0xffccccccffccccccffccccccffcccccc
def w77:=0xffff2222ffff2222ffff2222ffff2222
def w78:=0xcc0000cccc000000cc0000cccc
def w79:=0x7700000077000000770000007700
def w80:=0xcc000000cc000000cc000000cc00
def w81:=0xcccccccccccc0000cccccccccccc
def w82:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w83:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w84:=0x33333300333300003333330033330000
def w85:=0x33333333000000003333333300000000
def w86:=0x50f050f050f050f050f050f050f050f0
def w87:=0x8888ff888888ff888888ff888888ff88
def w88:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w89:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w90:=0xaa888888aa888888aa888888aa888888
def w91:=0xaaaaaa88aaaa8888aaaaaa88aaaa8888
def w92:=0xaaaaaaaa00000000aaaaaaaa00000000
def w93:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w94:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w95:=0xcc000000cc000000cc000000cc000000
def w96:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w97:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w98:=0xccccffccccccffccccccffccccccffcc
def w99:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w100:=0xecececececececececececececececec
def w101:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w102:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w103:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w104:=0xff008800ff008800ff008800ff008800
def w105:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w106:=0xffccff00cccc0000ffccff00cccc0000
def w107:=0xffffaaaaffff0000ffffaaaaffff0000
def w108:=0xffffccccffff0000ffffccccffff0000
def w109:=0xffffffccffffccccffffffccffffcccc
def w110:=0xaa0000aaaa000000aa0000aaaa
def w111:=0x3300000033000000330000003300
def w112:=0xf0f00000f0f00000f0f00000f0f0
def w113:=0xffcc0000cccc0000ffcc0000cccc
def w114:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w115:=0xff00ccffffcccc00ff00ccffffcccc
def w116:=0x222222aa2222aaaa222222aa2222aaaa
def w117:=0x22ff000022ff000022ff000022ff0000
def w118:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w119:=0x33000000330000003300000033000000
def w120:=0x3300ff003300ff003300ff003300ff00
def w121:=0x33330000ffff000033330000ffff0000
def w122:=0x33ffffff0000000033ffffff00000000
def w123:=0x50505050505050505050505050505050
def w124:=0x5500ff005500ff005500ff005500ff00
def w125:=0x55505550555055505550555055505550
def w126:=0x55550000ffff000055550000ffff0000
def w127:=0x77007700770077007700770077007700
def w128:=0x77777700777700007777770077770000
def w129:=0x8800ff008800ff008800ff008800ff00
def w130:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w131:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w132:=0xaaaa88aaaaaa88aaaaaa88aaaaaa88aa
def w133:=0xaaaaaa00aaaa0000aaaaaa00aaaa0000
def w134:=0xcccc0000ffff0000cccc0000ffff0000
def w135:=0xcccc00cccccccccccccc00cccccccccc
def w136:=0xccccffffccccccccccccffffcccccccc
def w137:=0xccff0000ccff0000ccff0000ccff0000
def w138:=0xcececececececececececececececece
def w139:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w140:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w141:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w142:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w143:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w144:=0xff00000000000000ff00000000000000
def w145:=0xff00ffcc0000ccccff00ffcc0000cccc
def w146:=0xff33ff0033330000ff33ff0033330000
def w147:=0xff77ff0077770000ff77ff0077770000
def w148:=0xff888888ff888888ff888888ff888888
def w149:=0xff88ff8888888888ff88ff8888888888
def w150:=0xffaaff00aaaa0000ffaaff00aaaa0000
def w151:=0xffcc0000cccc0000ffcc0000cccc0000
def w152:=0xffff3300ffff3300ffff3300ffff3300
def w153:=0xffff3333ffff0000ffff3333ffff0000
def w154:=0xffffff00ffffff00ffffff00ffffff00
def w155:=0xffffff88ffff8888ffffff88ffff8888
def w156:=0x33ff00000000000033ff00000000
def w157:=0x7777000000000000777700000000
def w158:=0xaa000000aa000000aa000000aa00
def w159:=0xcccc000000000000cccc00000000
def w160:=0xff88000088880000ff8800008888
def w161:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w162:=0xccffcc00cccccc00ccffcc00cccccc
def w163:=0xff0088ffff888800ff0088ffff8888
def w164:=0xff00f000ff00f000ff00f000ff00f0
def w165:=0xffffcc00ffcccc00ffffcc00ffcccc
def w166:=0x2020202020202020202020202020202
def w167:=0x5000500050005000500050005000500
def w168:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w169:=0xf00ff000f00ff000f00ff000f00ff00
def w170:=0xf040f040f040f040f040f040f040f04
def w171:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w172:=0xf0f00000f0f00000f0f00000f0f0000
def w173:=0x11114444111144441111444411114444
def w174:=0x20202020202020202020202020202020
def w175:=0x2200ff002200ff002200ff002200ff00
def w176:=0x2222ff222222ff222222ff222222ff22
def w177:=0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w178:=0x32323232323232323232323232323232
def w179:=0x33003300ff00ff0033003300ff00ff00
def w180:=0x3300cc003300cc003300cc003300cc00
def w181:=0x3300ff000000ff003300ff000000ff00
def w182:=0x33303330333033303330333033303330
def w183:=0x333333cc3333cccc333333cc3333cccc
def w184:=0x3333cccc000000003333cccc00000000
def w185:=0x3333ffff000000003333ffff00000000
def w186:=0x33cccccc33cccccc33cccccc33cccccc
def w187:=0x33ff0000ffff000033ff0000ffff0000
def w188:=0x33ff330033ff000033ff330033ff0000
def w189:=0x33ff33ff0000000033ff33ff00000000
def w190:=0x3f003f003f003f003f003f003f003f00
def w191:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w192:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w193:=0x55005500ff00ff0055005500ff00ff00
def w194:=0x5555ffff000000005555ffff00000000
def w195:=0x77000000770000007700000077000000
def w196:=0x77777777000000007777777700000000
def w197:=0x8888ffff000000008888ffff00000000
def w198:=0x8888ffff888888888888ffff88888888
def w199:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w200:=0x88ff8888ffff888888ff8888ffff8888
def w201:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w202:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w203:=0xaa000000aa000000aa000000aa000000
def w204:=0xaa00ff000000ff00aa00ff000000ff00
def w205:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w206:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w207:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w208:=0xaaaa00aaaaaaaaaaaaaa00aaaaaaaaaa
def w209:=0xaaaa888888888888aaaa888888888888
def w210:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w211:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w212:=0xaaffaaaaffffaaaaaaffaaaaffffaaaa
def w213:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w214:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w215:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w216:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w217:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w218:=0xcc0000cccc0000cccc0000cccc0000cc
def w219:=0xcc00cc0000000000cc00cc0000000000
def w220:=0xcc00cc00ff00ff00cc00cc00ff00ff00
def w221:=0xcc00ccc0cc00ccc0cc00ccc0cc00ccc0
def w222:=0xcc00ff000000ff00cc00ff000000ff00
def w223:=0xcc00ffff00000000cc00ffff00000000
def w224:=0xcc00ffffcc00cc00cc00ffffcc00cc00
def w225:=0xcccc000000000000cccc000000000000
def w226:=0xcccc33cccccc33cccccc33cccccc33cc
def w227:=0xccccff00cccc0000ccccff00cccc0000
def w228:=0xccccffccccccccccccccffcccccccccc
def w229:=0xccccffff00000000ccccffff00000000
def w230:=0xccffccff00000000ccffccff00000000
def w231:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w232:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w233:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w234:=0xddccddccddccddccddccddccddccddcc
def w235:=0xdddddddd00000000dddddddd00000000
def w236:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w237:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w238:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w239:=0xeeee8888eeee8888eeee8888eeee8888
def w240:=0xf0f00000f0f00000f0f00000f0f00000
def w241:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w242:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w243:=0xf300f300f300f300f300f300f300f300
def w244:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w245:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w246:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w247:=0xfbaafbaafbaafbaafbaafbaafbaafbaa
def w248:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w249:=0xff0000ccff00ccccff0000ccff00cccc
def w250:=0xff000f00ff000f00ff000f00ff000f00
def w251:=0xff002200ff002200ff002200ff002200
def w252:=0xff003300ff000000ff003300ff000000
def w253:=0xff00aa00ff000000ff00aa00ff000000
def w254:=0xff00cc00ff000000ff00cc00ff000000
def w255:=0xff00f000ff00f000ff00f000ff00f000
def w256:=0xff00ffaa0000aaaaff00ffaa0000aaaa
def w257:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w258:=0xff33000033330000ff33000033330000
def w259:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w260:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w261:=0xffddff00dddd0000ffddff00dddd0000
def w262:=0xfff00000fff00000fff00000fff00000
def w263:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w264:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w265:=0xfffafffafffafffafffafffafffafffa
def w266:=0xffff00ccffffccccffff00ccffffcccc
def w267:=0xffff333300000000ffff333300000000
def w268:=0xffff555500000000ffff555500000000
def w269:=0xffff888800000000ffff888800000000
def w270:=0xffff888888888888ffff888888888888
def w271:=0xffffcc0000000000ffffcc0000000000
def w272:=0xffffcc00cc00cc00ffffcc00cc00cc00
def w273:=0xffffcc00ffff0000ffffcc00ffff0000
def w274:=0xffffcccc00000000ffffcccc00000000
def w275:=0xffffccccccccccccffffcccccccccccc
def w276:=0xffffdd00ffffdd00ffffdd00ffffdd00
def w277:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def s1_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w233,w0],[1,2]),([w2,w236],[1,6])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w31,w2,w0],[1,4,3]),([w123,w2,w0],[1,4,2,7,0]),([w2,w48,w0],[3,5,1,6,2,0]),([w14,w2,w0],[7,3,1])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w1,w2,w0],[2,5,4,8,3,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w1,w217],[1,2]),([w202,w2],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w56,w1,w2],[1,2,5,3,0]),([w1,w40,w2],[1,2,4]),([w31,w1,w2],[3,4,2]),([w34,w1,w2],[3,4,1,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w1,w2,w0],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,9,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w48,w0],[1,3])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w48,w0],[1,3,2,5]),([w2,w48,w0],[2,6,4]),([w1,w48,w0],[2,5,1]),([w14,w2,w0],[6,2,1,3,0]),([w65,w1,w0],[4,7,1,3,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w1,w2,w0],[1,4,2,3,7,8,9,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w1,w2,w0],[1,2,4,3])]
noncomputable def s4_D2:=(BL s4_G2x0)
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x7ea07ea07ea07ea07ea07ea07ea07ea
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,3,[0,3,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=2) s5_B s3_B s3_L rfl,mkSlice (w:=0) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,1,2)]))) (RL (2,[(1,0,1)]))) (RN (RL (2,[])) (RL (1,[(0,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(0,0,2)]))) (RN (RL (1,[])) (RL (0,[(2,0,1)])))))
def s5_t : Tabs := (9,21,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (6,4)) (RL (10,14))) (RL (8,0))) (RN (RN (RL (8,12)) (RL (8,4))) (RL (10,2)))) (RN (RN (RN (RL (5,4)) (RL (1,4))) (RL (9,13))) (RN (RL (6,2)) (RL (9,0))))) (RN (RN (RN (RN (RL (9,11)) (RL (7,14))) (RL (10,11))) (RN (RL (1,0)) (RL (6,14)))) (RN (RN (RN (RL (5,13)) (RL (3,15))) (RL (3,2))) (RN (RL (3,11)) (RL (1,2)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w12,w1,w59,w3],[6,10,1,25,9]),([w82,w12,w1,w2],[2,1,10,3,8]),([w88,w0,w3,w43],[2,1,7,5,9]),([w170,w1,w2,w3],[6,2,1,4,13,12,23]),([w2,w0,w247,w3],[2,1,5,7,22,23]),([w2,w0,w103,w43],[2,1,7,5,3,6,15,23]),([w68,w0,w3,w43],[2,1,5,8,4,6,3,9]),([w12,w1,w68,w3],[6,2,1,11,5,8,4,14])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w1,w2,w0,w141,w3],[6,1,2,8,3,4,15,7]),([w171,w1,w2,w0,w3],[10,3,1,2,4,8,5]),([w1,w2,w0,w245,w3],[6,2,1,8,3,4,9,5]),([w1,w2,w0,w248,w3],[1,6,4,9,3,22,16,17,14,24]),([w1,w2,w0,w241,w3],[12,4,1,2,9,3,6,22]),([w56,w12,w1,w2,w3],[6,10,7,4,14,22,24,20,25]),([w1,w59,w0,w3,w15],[6,10,2,1,3,4,21,5,9,24,0]),([w12,w1,w2,w49,w3],[2,1,7,3,11,4,14,23,25,0])]
noncomputable def s5_G4x1:=[([w182,w1,w0,w3,w15],[6,3,2,1,4,10,21,5,7,8,22]),([w1,w215,w2,w0,w3],[1,6,5,7,13,22,16,3,18,24,23]),([w1,w2,w0,w3,w265],[1,2,5,3,10,6,8,4,7,9,22,24]),([w57,w88,w1,w0,w3],[7,5,6,2,8,9,3,15,23,24,0]),([w178,w1,w0,w49,w3],[8,1,2,9,11,19,3,12,7,4,22]),([w57,w1,w234,w0,w3],[7,2,1,5,6,10,13,3,8,15,22]),([w88,w1,w0,w3],[2,1,6,5,9,4,7,3,11,8,22,29,0]),([w1,w2,w238,w0,w3],[2,1,5,9,11,8,7,22]),([w1,w211,w2,w0,w3],[11,8,9,7,16,5,22,12,23]),([w167,w1,w2,w0,w3],[1,2,6,8,3,4,10,5,9,15,22,24]),([w1,w2,w0,w3,w257],[12,1,2,5,3,8,13,20,22,25,24]),([w1,w67,w2,w0,w3],[1,2,7,11,14,8,6])]
noncomputable def s5_G4x2:=[([w1,w68,w0,w49,w3],[8,9,11,3,19,6,5,4,23,25,24]),([w82,w1,w2,w0,w3],[1,2,5,3,10,8,9,23,25,0]),([w125,w1,w2,w0,w3],[5,1,2,8,11,3,6,15,4,23,25]),([w1,w68,w0,w3],[6,5,9,2,1,4,3,22,11,27,28,0])]
noncomputable def s5_G4x3:=[([w1,w2,w0,w3,w259],[2,6,7,10,5,22,3,13,24,25,0]),([w1,w2,w0,w243,w3],[1,6,7,5,8,22,16,3,13,23,24,0]),([w2,w0,w49,w3,w43],[2,1,10,8,3,4,25,23,0]),([w57,w2,w0,w3,w43],[1,5,7,2,10,23,0]),([w1,w213,w2,w0,w3],[1,2,11,8,5,9,4,22]),([w65,w2,w0,w3,w43],[5,7,8,10,4,18,22,24,23]),([w12,w1,w2,w3,w15],[6,10,1,2,25,7,0]),([w1,w2,w0,w103,w3],[6,1,2,11,7,9,8,25,23,0]),([w1,w59,w0,w3],[2,1,6,5,9,4,10,3,11,22,30,0])]
noncomputable def s5_D4:=(BN (BL s5_G4x0) (BN (BL s5_G4x1) (BN (BL s5_G4x2) (BL s5_G4x3))))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LN (LL s5_B s5_W s5_I3 s5_C4x1) (LN (LL s5_B s5_W s5_I3 s5_C4x2) (LL s5_B s5_W s5_I3 s5_C4x3))))
noncomputable def s5_G5x0:=[([w65,w1,w2,w0,w3],[5,13,4,7,3,24,22,6,23,25,0]),([w1,w2,w0,w3,w15],[6,1,2,10,11,14,17,4,25,24,7,23,22,0]),([w56,w1,w2,w0,w3],[12,8,3,4,11,22,24,9,5,10,25,23,0]),([w1,w29,w2,w0,w3],[10,3,5,17,9,4,22,24,11,7,2,23,25,0]),([w114,w1,w2,w0,w3],[12,7,11,3,9,4,22,24,10,1,23,25,0]),([w1,w2,w0,w3,w43],[2,1,11,7,10,8,4,23,6,22,24,25,0]),([w57,w1,w2,w0,w3],[1,7,5,2,12,8,3,4,23,10,24,22,25,0]),([w1,w2,w0,w49,w3],[2,8,1,9,11,3,25,23,26,4,22,24,0]),([w12,w1,w2,w0,w3],[6,1,2,10,7,14,25,4,5,3,23,22,24,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
noncomputable def s5_G6x0:=[([w1,w2,w0,w3],[6,1,2,11,7,8,10,9,23,3,4,24,25,0])]
noncomputable def s5_D6:=(BL s5_G6x0)
theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := rfl
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w138,w0],[1,3]),([w2,w140],[1,3,2])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w34,w2,w0],[2,3,1,5,0]),([w2,w0,w49],[2,3,4]),([w2,w48,w0],[4,5,2]),([w14,w2,w0],[4,5,3,1,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w1,w2,w0],[1,2,6,4,7,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x1ff81ff81ff81ff81ff81ff81ff81ff8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,3,1]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,3,0]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=1) s7_B s6_B s6_L rfl,mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSlice (w:=2) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[]))) (RN (RL (3,[])) (RL (2,[]))))
def s7_t : Tabs := (4,15,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (12,13)) (RL (12,0))) (RN (RL (9,13)) (RL (10,2)))) (RN (RN (RL (3,2)) (RL (5,1))) (RN (RL (5,13)) (RL (9,1))))) (RN (RN (RN (RL (12,14)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (3,1)) (RL (10,14))) (RL (8,0))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w54,w1,w2,w0],[8,1,3,4,2,5,6,16,17]),([w89,w97,w0,w3],[3,1,4,2,6,5]),([w93,w99,w0,w3],[1,3,4,2,8,5,9]),([w54,w1,w2,w15],[1,4,3,5,12,2,6])]
noncomputable def s7_G3x1:=[([w54,w1,w2,w3],[6,1,3,5,4,2,17]),([w1,w2,w17,w15],[1,3,4,2,9]),([w66,w94,w0,w3],[3,1,4,2,6,7,8]),([w93,w97,w0,w3],[2,4,3,1,8,5,11]),([w67,w94,w0,w3],[2,4,3,1,6,5]),([w89,w99,w0,w3],[1,3,4,2,10,5]),([w67,w61,w0,w3],[1,3,4,2,6,7,9]),([w66,w61,w0,w3],[1,3,4,2,6,7,13]),([w54,w1,w2,w17],[1,4,3,11,10,2,5])]
noncomputable def s7_D3:=(BN (BL s7_G3x0) (BL s7_G3x1))
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C3x1 : K true s7_T s7_t 2 s7_D2 s7_G3x1 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LN (LL s7_B s7_W s7_I2 s7_C3x0) (LL s7_B s7_W s7_I2 s7_C3x1))
noncomputable def s7_G4x0:=[([w1,w2,w0,w3,w15],[1,3,4,2,5,7,6,8,0]),([w21,w1,w97,w0,w3],[1,3,4,2,6,7,8,5,9,17,0]),([w21,w93,w2,w0,w3],[2,4,3,1,11,7,8,5,9,18,0]),([w21,w1,w2,w0,w3],[1,4,3,2,6,7,8,5,9,18,16,19,17]),([w21,w12,w1,w2,w0],[1,4,3,7,14,15,13,2,6,5,0]),([w1,w2,w17,w0,w15],[1,3,4,2,5,6,0])]
noncomputable def s7_G4x1:=[([w1,w2,w17,w0,w3],[1,3,4,2,5,7,8,6,0]),([w12,w67,w2,w0,w3],[2,4,3,1,5,15,6,7,9,18,0]),([w21,w1,w2,w0,w15],[1,4,3,2,7,14,9,16,0]),([w12,w1,w94,w0,w3],[1,3,4,2,5,8,6,7,9,17,0]),([w12,w1,w61,w0,w3],[1,3,4,2,12,13,6,7,9,19,0]),([w12,w66,w2,w0,w3],[2,4,3,1,12,8,6,7,9,16,0]),([w12,w1,w2,w0,w3],[1,4,3,2,5,8,6,7,9,18,16,19,17]),([w21,w89,w2,w0,w3],[2,4,3,1,6,14,8,5,9,16,0])]
noncomputable def s7_G4x2:=[([w12,w1,w2,w17,w0],[1,4,3,2,15,13,9,16,0]),([w1,w2,w17,w15],[1,3,2,4,12,5,6,11,10,9,0]),([w21,w1,w2,w17,w3],[1,4,3,2,11,10,9,16,0]),([w21,w1,w99,w0,w3],[1,3,4,2,10,14,8,5,9,19,0]),([w1,w2,w17,w3,w15],[1,3,4,2,7,8,0]),([w12,w1,w2,w3,w15],[1,4,3,2,5,12,9,16,0]),([w21,w12,w1,w2,w3],[1,4,3,11,10,5,12,2,7,8,0])]
noncomputable def s7_D4:=(BN (BL s7_G4x0) (BN (BL s7_G4x1) (BL s7_G4x2)))
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C4x1 : K true s7_T s7_t 3 s7_D3 s7_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s7_C4x2 : K true s7_T s7_t 3 s7_D3 s7_G4x2 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LN (LL s7_B s7_W s7_I3 s7_C4x0) (LN (LL s7_B s7_W s7_I3 s7_C4x1) (LL s7_B s7_W s7_I3 s7_C4x2)))
noncomputable def s7_G5x0:=[([w1,w2,w17,w0,w3],[1,3,2,4,6,8,11,15,10,13,5,7,18,16,19,17,0]),([w1,w2,w0,w3,w15],[1,3,2,4,12,14,5,7,6,8,18,16,19,17,0]),([w21,w1,w2,w0,w3],[1,2,3,4,12,8,5,15,13,18,16,19,17,6,7,9,0]),([w12,w1,w2,w0,w3],[1,2,3,4,6,14,7,11,10,18,16,19,17,5,8,9,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
noncomputable def s7_G6x0:=[([w1,w2,w0,w3],[1,3,2,4,6,8,5,7,17,19,18,16,0])]
noncomputable def s7_D6:=(BL s7_G6x0)
theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 5 (rfl)
def s8_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w1,w40],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w1,w40,w0],[1,6,3,2,5]),([w56,w1,w2],[1,4,0]),([w28,w1,w0],[1,6,0]),([w1,w40],[1,8,2,3]),([w1,w40,w2],[1,4,7,5,2])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w1,w2,w0],[1,2,5,4,6,3,7,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x1efa1efa1efa1efa1efa1efa1efa1efa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s8_B s8_L rfl,mkSlice (w:=2) s9_B s6_B s6_L rfl,mkSlice (w:=8) s9_B s3_B s3_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s9_t : Tabs := (3,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (12,14))) (RN (RL (12,13)) (RL (5,13)))) (RN (RN (RL (10,8)) (RL (10,2))) (RL (4,0)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w1,w2,w0,w3],[1,9,4,7,3,6,8,10,2,5])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x2cec2cec2cec2cec2cec2cec2cec2cec
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s10_B s2_B s2_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x6aea6aea6aea6aea6aea6aea6aea6aea
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x7eaffc007eaffc007eaffc007eaffc0
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xcccccccccccccccccccccccccccccccc,6,[2,0,3,4]),(0x55555555555555555555555555555555,5,[1,3,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,0,4,1]),(0x33333333333333333333333333333333,5,[0,3,4,2]),(0x30303030303030303030303030303030,4,[0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[3,0,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s12_B s5_B s5_L rfl,mkSlice (w:=1) s12_B s7_B s7_L rfl,mkSlice (w:=2) s12_B s9_B s9_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=4) s12_B s1_B s1_L rfl,mkSlice (w:=2) s12_B s8_B s8_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,1,2),(1,4,3)]))) (RL (1,[(1,1,2),(0,4,0)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(0,2,3),(3,4,0)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(3,0,1)]))) (RL (0,[(2,2,3),(3,2,3)]))) (RN (RL (0,[(0,2,3),(1,2,3),(0,5,1)])) (RL (0,[(2,1,2)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,1,2)]))) (RL (0,[(2,2,3)]))) (RN (RL (0,[(0,2,3),(3,4,1)])) (RL (0,[(2,1,3)])))) (RN (RN (RN (RL (5,[])) (RL (0,[]))) (RL (1,[(3,1,2)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(0,1,2),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,0,1),(1,4,2)]))) (RL (0,[(1,2,3),(0,4,1)]))) (RN (RL (1,[(0,1,2),(3,4,0)])) (RL (1,[(2,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,1)]))) (RL (0,[(3,2,3)]))) (RN (RL (0,[(0,2,3),(1,2,3),(3,4,5)])) (RL (1,[(2,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,1,2),(3,4,0)]))) (RL (1,[(2,1,2)]))) (RN (RL (0,[(0,2,3),(1,2,3)])) (RL (1,[(0,0,2)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (1,[(0,1,2)]))) (RN (RL (0,[(1,2,3)])) (RL (2,[(1,0,2)])))))))
def s12_t : Tabs := (39,28,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (26,27)) (RL (19,18))) (RN (RL (13,28)) (RL (14,30)))) (RN (RN (RL (17,16)) (RL (21,5))) (RL (22,30)))) (RN (RN (RN (RL (6,4)) (RL (7,3))) (RN (RL (25,29)) (RL (22,18)))) (RN (RN (RL (6,2)) (RL (19,3))) (RL (8,4))))) (RN (RN (RN (RN (RL (17,1)) (RL (9,5))) (RN (RL (24,28)) (RL (23,31)))) (RN (RN (RL (25,27)) (RL (26,30))) (RL (21,20)))) (RN (RN (RN (RL (11,27)) (RL (26,28))) (RN (RL (12,28)) (RL (13,1)))) (RN (RN (RL (8,0)) (RL (10,2))) (RL (12,0)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D4 : BTree StP := BL []
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := levelEmpty
noncomputable def s12_G5x0:=[([w1,w59,w17,w3,w4],[6,5,12,2,3,11,8,1,29,10,18,41,31,20]),([w54,w1,w2,w3,w4],[5,7,2,15,4,1,29,31,12,18,42,33])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
noncomputable def s12_G6x0:=[([w1,w59,w0,w3,w4],[29,1,4,8,45,3,46,10,5,9,30,2,0]),([w21,w12,w1,w2,w3,w4],[29,1,4,14,21,31,19,11,16,12,27,28,49,10,0]),([w118,w2,w0,w3,w4],[65,8,2,64,11,5,34,7,30,1,3,6,4]),([w190,w1,w2,w0,w3,w4],[29,1,4,5,6,3,2,59,30,13,26,12,34,33]),([w1,w2,w0,w3,w260,w4],[29,17,4,1,22,2,6,13,62,61,60,9,10,30]),([w83,w2,w0,w3,w4],[31,9,8,34,2,6,3,53,10,7,33,29]),([w168,w1,w0,w3,w4],[31,5,8,39,38,29,1,9,2,4,35,32,30]),([w1,w2,w17,w3,w15,w4],[29,5,2,12,3,31,15,11,1,40,10,18,7,19,20,0])]
noncomputable def s12_D6:=(BL s12_G6x0)
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_C6x0)
noncomputable def s12_G7x0:=[([w12,w1,w2,w0,w3,w4],[29,1,4,3,6,50,51,7,5,2,10,9,16,30,0]),([w1,w29,w2,w0,w3,w4],[29,1,4,7,56,37,11,32,5,22,2,9,6]),([w114,w1,w2,w0,w3,w4],[29,17,23,7,11,55,54,32,8,3,1,9,4]),([w56,w1,w2,w0,w3,w4],[31,29,17,24,58,57,32,1,9,2,4,35,30]),([w21,w1,w2,w0,w3,w4],[31,14,21,3,6,47,48,11,8,7,1,9,16,4,29,0]),([w1,w2,w0,w3,w15,w4],[29,5,2,6,3,43,44,10,1,4,9,15,7,30,32,0]),([w1,w2,w17,w0,w3,w4],[31,12,14,52,3,36,6,19,8,1,10,15,2,29,32,0]),([w1,w40,w2,w0,w3,w4],[29,1,13,25,2,66,63,8,32,5,3,30,35,0])]
noncomputable def s12_D7:=(BL s12_G7x0)
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LL s12_B s12_W s12_I6 s12_C7x0)
noncomputable def s12_G8x0:=[([w1,w2,w0,w3,w4],[5,3,6,7,8,67,33,10,13,12,1,2,32,14,0])]
noncomputable def s12_D8:=(BL s12_G8x0)
theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LL s12_B s12_W s12_I7 s12_C8x0)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearchT s12_B s12_I8 48 (rfl)
def s13_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,8,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0:=[([w237,w0],[1,2]),([w1,w214],[1,3,2])]
noncomputable def s13_D1:=(BL s13_G1x0)
theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := rfl
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0:=[([w1,w40,w0],[1,2,3,4,6,0]),([w28,w1,w0],[1,5,3]),([w1,w48,w0],[3,4,1]),([w65,w1,w0],[3,4,7,2,0])]
noncomputable def s13_D2:=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w1,w2,w0],[1,2,4,6,8,5,0])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0xacacacacacacacacacacacacacacacac
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,6,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0:=[([w1,w2,w0],[2,4,5,1,3,6])]
noncomputable def s14_D2:=(BL s14_G2x0)
theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 63 (rfl)
def s15_T : Nat := 0x1ab81ab81ab81ab81ab81ab81ab81ab8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s8_B s8_L rfl,mkSlice (w:=8) s15_B s13_B s13_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2)]))) (RL (1,[(0,1,2)]))) (RN (RN (RL (0,[])) (RL (1,[(2,1,2)]))) (RL (0,[(1,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,0,1)]))) (RL (0,[(1,0,1)]))) (RN (RL (2,[])) (RL (2,[(3,1,2)])))))
def s15_t : Tabs := (11,21,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (5,6))) (RL (5,13))) (RN (RN (RL (9,1)) (RL (5,0))) (RL (5,1)))) (RN (RN (RN (RL (9,8)) (RL (7,1))) (RL (12,6))) (RN (RL (4,0)) (RL (12,8))))) (RN (RN (RN (RN (RL (3,2)) (RL (4,1))) (RL (7,15))) (RN (RL (11,15)) (RL (11,10)))) (RN (RN (RN (RL (3,1)) (RL (4,2))) (RL (7,6))) (RN (RL (12,13)) (RL (12,14)))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w131,w25,w2,w0],[1,6,7,10,3,17,24]),([w130,w25,w2,w0],[2,17,10,7,8,4,5,24]),([w86,w1,w55,w0],[2,1,4,12,22]),([w25,w205,w55,w0],[7,6,14,26])]
noncomputable def s15_D3:=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w86,w25,w1,w2,w0],[4,1,2,12,5,9,3,6,22,0]),([w1,w100,w0,w3],[3,17,1,7,6,5,9,27,25]),([w1,w2,w100,w0,w3],[2,7,6,3,5,10,1]),([w1,w2,w138,w0,w3],[8,2,6,7,10,5,1,22,25]),([w1,w216,w2,w0,w3],[3,12,4,10,5,1,22]),([w174,w1,w2,w0,w3],[5,3,9,1,4,8,13,2,18,7,11,27]),([w166,w1,w2,w0,w3],[5,1,8,2,7,6,3,4,13,11,22,25]),([w131,w1,w2,w0,w3],[1,7,6,5,3,2,27,11,22,25,0]),([w130,w1,w2,w0,w3],[4,7,6,5,1,3,8,11,22,25,0]),([w63,w28,w1,w2,w0],[9,3,5,8,4,2,10,1,7,14,6,19]),([w25,w1,w2,w0,w41],[10,5,2,1,12,3,20,6,4,7,27,0]),([w63,w1,w2,w0,w41],[10,5,3,14,8,2,20,1,6,4,7])]
noncomputable def s15_G4x1:=[([w25,w1,w2,w0,w142],[1,4,2,12,10,8,9,6,5,22]),([w1,w2,w0,w142,w3],[1,2,8,9,4,11,22,6,25]),([w28,w31,w1,w2,w3],[9,7,6,3,2,10,1,5,8,23,24]),([w14,w28,w1,w0,w3],[5,1,6,4,2,10,19,9,12,14,24,23]),([w192,w31,w1,w0,w3],[5,1,9,3,7,2,11,8,13,18,27]),([w28,w25,w1,w2,w0],[9,2,5,10,6,26,1,3,12,24,0]),([w31,w1,w2,w41,w3],[5,3,2,9,1,8,6,13,4,11,23]),([w34,w1,w2,w41,w3],[9,6,8,5,1,7,12,3,4,11,23,24]),([w86,w1,w2,w0,w3],[1,3,12,5,4,22,6,11,25]),([w1,w2,w0,w244,w3],[1,3,9,4,2,8,11,22,15,25]),([w34,w28,w1,w2,w3],[9,4,5,8,12,13,3,6,1,10,23])]
noncomputable def s15_G4x2:=[([w1,w2,w0,w140,w3],[1,8,2,5,13,19,11,7,9,23,24,22,25]),([w83,w1,w2,w0,w3],[4,7,5,1,13,22,8,11,15,25]),([w31,w1,w100,w0,w3],[5,9,3,1,7,2,17,6,18,23,24]),([w28,w1,w2,w17,w3],[3,6,2,8,4,29,1,22,9,23]),([w1,w55,w0,w3],[2,7,6,4,31,28,1,12,22]),([w1,w2,w55,w0,w3],[2,7,6,26,14,22,28]),([w199,w1,w2,w0,w3],[7,6,4,16,3,22,24]),([w66,w1,w2,w0,w3],[4,13,9,1,15,22,3,11,24]),([w1,w61,w0,w3],[8,1,7,9,3,29,13,22,24,23]),([w1,w2,w61,w0,w3],[3,7,6,10,9,2,8,22]),([w28,w1,w0,w41,w3],[3,9,8,5,23,2])]
noncomputable def s15_G4x3:=[([w1,w2,w0,w143,w3],[3,7,6,2,5,22,11,23]),([w12,w28,w1,w2,w3],[2,3,4,10,9,8,15,6,5,1,23]),([w25,w1,w2,w55,w0],[6,7,2,26,14,22]),([w1,w2,w232,w0,w3],[3,1,5,4,13,2,21,11,7,9,24,23,25,22]),([w12,w1,w2,w41,w3],[2,3,6,9,1,23,5,4,11,22,25]),([w191,w25,w1,w0],[7,1,4,2,9,5,12,26,22,10,3,30]),([w1,w2,w17,w41,w3],[3,2,1,16,8,4,15,9,22,25]),([w34,w31,w2,w0,w3],[1,5,9,4,24,17,8,11]),([w25,w1,w55,w0],[6,7,2,4,1,10,12,26,14,22,28,0])]
noncomputable def s15_D4:=(BN (BN (BL s15_G4x0) (BL s15_G4x1)) (BN (BL s15_G4x2) (BL s15_G4x3)))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x2 : K true s15_T s15_t 3 s15_D3 s15_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x3 : K true s15_T s15_t 3 s15_D3 s15_G4x3 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LL s15_B s15_W s15_I3 s15_C4x1)) (LN (LL s15_B s15_W s15_I3 s15_C4x2) (LL s15_B s15_W s15_I3 s15_C4x3)))
noncomputable def s15_G5x0:=[([w14,w1,w2,w0,w3],[7,10,5,6,2,1,24,13,14,16,23,12,22,25,0]),([w1,w2,w17,w0,w3],[3,1,22,4,8,7,25,2,13,16,9,24,23,0]),([w25,w1,w2,w0],[7,6,1,24,10,5,2,4,26,22,12,25,0]),([w63,w1,w2,w0],[4,1,13,7,24,25,10,5,3,6,2,14,8,32,0]),([w1,w2,w0,w41,w3],[3,5,2,6,1,9,23,8,16,27,4,22,25,0]),([w25,w1,w2,w0,w3],[6,7,1,2,25,4,22,12,26,23,24,0]),([w64,w1,w2,w0,w3],[3,15,13,22,4,1,25,8,23,24,0]),([w31,w1,w2,w0,w3],[1,5,10,3,7,2,4,24,16,15,8,23,22,25,0]),([w34,w1,w2,w0,w3],[1,9,4,5,8,7,12,24,16,10,15,3,23,22,25,0]),([w28,w1,w2,w0,w3],[3,5,8,9,4,2,6,23,1,10,29,24,22,0]),([w12,w1,w2,w0,w3],[3,1,2,7,22,4,25,8,13,5,23,24,0])]
noncomputable def s15_D5:=(BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
noncomputable def s15_G6x0:=[([w1,w2,w0,w3],[3,1,7,6,10,2,5,4,25,8,23,24,0])]
noncomputable def s15_D6:=(BL s15_G6x0)
theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 5 (rfl)
def s16_T : Nat := 0x28282828282828282828282828282828
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,8,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D0 : BTree StP := BL []
theorem s16_I0 : LevelNT true s16_T 0 s16_D0 := levelEmpty
noncomputable def s16_G1x0:=[([w24,w31],[1,4,2]),([w34,w14],[1,3])]
noncomputable def s16_D1:=(BL s16_G1x0)
theorem s16_C1x0 : K true s16_T s16_t 0 s16_D0 s16_G1x0 = true := rfl
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := (LL s16_B s16_W s16_I0 s16_C1x0)
noncomputable def s16_G2x0:=[([w31,w1,w2],[3,4,1,2,0]),([w34,w1,w2],[4,3,2,1,0]),([w24,w1,w0],[3,4,1,2,5,0]),([w14,w1,w0],[3,4,2,1,6,0])]
noncomputable def s16_D2:=(BL s16_G2x0)
set_option maxHeartbeats 0 in theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w1,w2,w0],[1,2,3,7,4,8,0])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x28ec28ec28ec28ec28ec28ec28ec28ec
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s2_B s2_L rfl,mkSlice (w:=4) s17_B s4_B s4_L rfl,mkSlice (w:=8) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(0,0,2)]))))
def s17_t : Tabs := (4,12,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (5,4)) (RL (11,15))) (RL (2,10))) (RN (RN (RL (11,10)) (RL (6,14))) (RL (11,9)))) (RN (RN (RN (RL (2,0)) (RL (5,9))) (RL (2,4))) (RN (RN (RL (5,1)) (RL (3,1))) (RL (6,4))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w1,w2,w231,w0],[2,1,3,4,5,6,13]),([w118,w2,w0,w3],[1,3,2,4,7,6,10,5])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0:=[([w1,w40,w2,w0,w3],[1,5,3,11,2,8,9,6,4,7,15,0]),([w1,w29,w2,w0],[1,3,4,9,5,2,12,8,16,13,14]),([w28,w1,w2,w0,w3],[3,1,5,2,14,4,7,13,0])]
noncomputable def s17_D4:=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0:=[([w1,w2,w0,w3],[1,3,2,13,4,15,8,9,5,14,0])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 5 (rfl)
def s18_T : Nat := 0x7aa07aa07aa07aa07aa07aa07aa07aa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s18_B s13_B s13_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s6_B s6_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0xa8cca8cca8cca8cca8cca8cca8cca8cc
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  intro s hs; cases hs
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,6,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (2,0)) (RL (6,4))) (RL (13,12))) (RN (RN (RL (11,10)) (RL (2,10))) (RL (13,5)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0:=[([w1,w2,w0,w3],[1,2,4,6,3,5])]
noncomputable def s20_D3:=(BL s20_G3x0)
theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearchT s20_B s20_I3 5 (rfl)
def s21_T : Nat := 0x7aaaf8007aaaf8007aaaf8007aaaf80
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xcccccccccccccccccccccccccccccccc,7,[0,2,3,4]),(0x33333333333333333333333333333333,6,[0,3,4,2]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[3,0,4,1]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[0,1,3,4]),(0x30303030303030303030303030303030,4,[0,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[0,3,1,2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s21_B s7_B s7_L rfl,mkSlice (w:=2) s21_B s15_B s15_L rfl,mkSlice (w:=0) s21_B s17_B s17_L rfl,mkSlice (w:=16) s21_B s2_B s2_L rfl,mkSlice (w:=0) s21_B s11_B s11_L rfl,mkSlice (w:=16) s21_B s18_B s18_L rfl,mkSlice (w:=4) s21_B s19_B s19_L rfl,mkSlice (w:=4) s21_B s16_B s16_L rfl,mkSlice (w:=0) s21_B s20_B s20_L rfl,mkSlice (w:=5) s21_B s6_B s6_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,1,2),(1,1,2),(3,4,5)]))) (RL (1,[(2,2,3)]))) (RN (RL (0,[])) (RL (1,[(2,1,2)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(3,2,3),(1,4,1)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(0,1,3),(1,4,2)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(3,2,3)]))) (RN (RL (1,[(1,1,2)])) (RL (0,[(3,1,2),(3,4,3)])))) (RN (RN (RL (1,[(0,2,3),(1,2,3),(3,4,5)])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(0,1,2),(1,1,2)])) (RL (1,[(1,1,3),(0,4,0)])))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(2,2,3),(3,2,3)]))) (RN (RL (1,[(3,2,3),(3,4,1)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,2,3),(1,2,3)])) (RL (1,[(1,1,3)]))))) (RN (RN (RN (RL (4,[])) (RL (0,[(3,2,3),(3,4,1),(2,0,4)]))) (RN (RL (0,[(3,2,3),(2,2,3)])) (RL (0,[(2,1,3),(3,4,2)])))) (RN (RN (RL (1,[(2,1,3),(1,4,2)])) (RL (0,[(1,1,2),(0,4,3)]))) (RN (RL (1,[(1,2,3)])) (RL (0,[(2,1,3)]))))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,1,3)]))) (RN (RL (2,[(3,1,2)])) (RL (0,[(3,1,2),(2,1,2)])))) (RN (RN (RL (9,[])) (RL (1,[(0,1,2)]))) (RN (RL (0,[(0,2,3),(3,2,3)])) (RL (0,[(0,1,3),(3,4,2)]))))) (RN (RN (RN (RL (6,[])) (RL (0,[(3,2,3),(3,4,0)]))) (RN (RL (1,[(3,1,2)])) (RL (0,[(3,1,2),(2,1,3)])))) (RN (RN (RL (1,[(3,2,3),(1,4,1)])) (RL (1,[(1,1,2),(0,4,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(0,1,2),(1,1,2),(3,4,5)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,2,3),(3,2,3),(1,5,1)]))) (RN (RL (2,[(0,1,2)])) (RL (1,[(3,1,2),(3,4,3)])))) (RN (RN (RL (2,[(3,1,2),(3,4,3)])) (RL (0,[(0,1,3)]))) (RN (RL (0,[(0,2,3),(1,2,3),(3,4,5)])) (RL (0,[(1,1,3)]))))) (RN (RN (RN (RL (1,[])) (RL (3,[(0,1,2)]))) (RN (RL (1,[(2,1,3),(3,4,2)])) (RL (1,[(0,1,3)])))) (RN (RN (RL (0,[(3,2,3),(3,4,1)])) (RL (0,[(2,1,2)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(2,1,3),(1,4,2)]))))))))
def s21_t : Tabs := (65,31,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (21,29))) (RN (RL (17,16)) (RL (17,5)))) (RN (RN (RL (7,6)) (RL (8,16))) (RN (RL (26,27)) (RL (10,6))))) (RN (RN (RN (RL (7,5)) (RL (21,1))) (RN (RL (13,5)) (RL (10,18)))) (RN (RN (RL (7,3)) (RL (13,1))) (RN (RL (25,29)) (RL (9,12)))))) (RN (RN (RN (RN (RL (25,27)) (RL (24,0))) (RN (RL (21,5)) (RL (10,12)))) (RN (RN (RL (13,29)) (RL (10,2))) (RN (RL (8,0)) (RL (9,5))))) (RN (RN (RN (RL (8,12)) (RL (10,14))) (RN (RL (11,27)) (RL (21,20)))) (RN (RN (RL (19,3)) (RL (23,31))) (RL (8,4)))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w53,w1,w218,w0,w3],[5,7,26,1,10,6,34,35,39]),([w53,w1,w69,w0,w3],[5,7,4,1,3,34,35,36,39]),([w53,w1,w2,w62,w3],[5,12,7,4,1,3,2,34,33])]
noncomputable def s21_D4:=(BL s21_G4x0)
set_option maxHeartbeats 0 in theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
noncomputable def s21_G5x0:=[([w53,w1,w2,w0,w6,w3],[5,2,4,7,1,3,8,13,15,35,10]),([w8,w27,w1,w69,w0,w3],[5,4,7,1,3,9,12,6,8,10,19,17,35,34,0]),([w1,w221,w0,w3,w105,w4],[1,4,6,9,3,8,11,5,16,14,38,39,35,43,33]),([w1,w69,w102,w3,w4],[1,2,14,4,6,9,3,19,11,43,70,33,5,34]),([w12,w1,w2,w3,w105,w4],[1,2,9,3,15,4,7,32,11,5,33]),([w54,w1,w2,w3,w4],[1,4,2,6,16,5,32,96,10,30,93,33]),([w27,w53,w1,w2,w0,w3],[9,2,4,5,7,32,1,3,12,6,44,0]),([w53,w1,w2,w0,w3],[5,2,4,7,1,32,44,59,3,36,0]),([w8,w27,w1,w2,w62,w3],[1,3,9,7,4,2,12,6,10,32,67,34,0])]
noncomputable def s21_D5:=(BL s21_G5x0)
set_option maxHeartbeats 0 in theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
noncomputable def s21_G6x0:=[([w27,w1,w2,w0,w3,w15,w4],[1,3,9,32,4,11,6,8,5,2,7,15,33,52,49,42,34]),([w169,w1,w2,w0,w3,w4],[32,5,3,1,2,4,8,7,12,17,89,24,10,36,39]),([w1,w2,w62,w3,w4],[33,41,14,2,5,3,4,10,6,32,1,9,34,48,38])]
noncomputable def s21_G6x1:=[([w21,w12,w1,w2,w3,w4],[33,32,5,3,10,81,2,6,4,1,0]),([w27,w1,w2,w0,w6,w3],[9,4,3,13,2,7,8,12,10,14,6,34,11,57,22,35,5]),([w27,w1,w2,w0,w62,w3,w4],[9,3,1,2,11,6,12,32,13,10,34,45,33]),([w12,w1,w2,w0,w6,w3,w4],[1,3,2,13,7,32,11,10,4,5,8,6,37,34]),([w1,w2,w0,w3,w105,w4],[1,20,3,8,9,6,11,2,38,46,95,35,36,37,0]),([w1,w2,w0,w255,w3,w4],[33,8,5,32,1,3,2,6,41]),([w1,w2,w0,w250,w3,w4],[1,3,7,8,15,13,2,11,12,86,38,55,5,35]),([w1,w2,w0,w6,w3,w154],[32,5,3,13,7,2,15,58,1,6,12,21,27,10,8,34,0]),([w27,w1,w2,w102,w3,w4],[9,3,32,1,50,4,47,2,7,34,8,35,37,0]),([w1,w2,w17,w3,w15,w4],[32,1,3,9,6,8,16,7,60,2,5,20,4,29,37,65,0]),([w8,w27,w1,w2,w0,w3],[32,1,3,9,4,66,7,10,54,2,6,34,0])]
noncomputable def s21_G6x2:=[([w27,w1,w2,w62,w3,w4],[9,2,13,4,3,6,14,34,7,11,12,45,72,32,10,18,33,0]),([w1,w2,w102,w3,w4],[32,1,3,14,50,4,47,8,5,2,37]),([w210,w2,w0,w3,w4],[33,32,5,41,14,2,92,1,31,10,6,35]),([w27,w12,w1,w2,w0,w3,w4],[1,3,9,2,7,6,13,12,32,11,8,4,33,53]),([w1,w2,w0,w6,w3,w15,w4],[1,2,9,3,4,10,13,8,32,11,7,6,33,51,40]),([w1,w2,w0,w6,w3,w263,w4],[1,3,9,2,11,10,8,32,13,6,34,51,40]),([w164,w1,w2,w0,w3,w4],[41,32,3,1,2,5,6,10,33,4,35]),([w112,w12,w1,w2,w3,w4],[32,1,3,11,33,2,5,85,12,4,7,13,8,0]),([w1,w2,w0,w3,w262,w4],[32,5,33,13,8,2,78,77,14,34,37]),([w1,w2,w0,w3,w264,w4],[32,1,3,5,7,2,6,4,8,17,88,24,36,39]),([w27,w1,w69,w0,w3,w4],[9,7,5,3,11,6,15,34,69,12,71,1,49,10,18,33,32,39,0]),([w1,w2,w0,w242,w3,w4],[32,5,33,12,2,84,9,1,83,34,37])]
noncomputable def s21_D6:=(BN (BN (BL s21_G6x0) (BL s21_G6x1)) (BL s21_G6x2))
set_option maxHeartbeats 0 in theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s21_C6x1 : K true s21_T s21_t 5 s21_D5 s21_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s21_C6x2 : K true s21_T s21_t 5 s21_D5 s21_G6x2 = true := rfl
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LN (LN (LL s21_B s21_W s21_I5 s21_C6x0) (LL s21_B s21_W s21_I5 s21_C6x1)) (LL s21_B s21_W s21_I5 s21_C6x2))
noncomputable def s21_G7x0:=[([w27,w1,w2,w0,w3,w4],[1,42,4,9,68,32,3,11,6,7,12,34,8,2,18,37,35,36,40,0]),([w12,w1,w2,w0,w3,w4],[33,13,12,2,82,3,5,8,7,32,11,4,23,0]),([w112,w1,w2,w0,w3,w4],[35,1,11,3,38,94,5,2,46,15,33,4,19,8,12,0]),([w172,w1,w2,w0,w3,w4],[32,33,3,5,14,41,2,1,4,19,10,6,35,38]),([w1,w2,w0,w3,w4,w277],[32,33,5,14,91,90,1,25,4,10,6,37,36,35,38,0]),([w1,w2,w0,w6,w3,w4],[1,40,4,56,32,15,3,11,10,13,7,2,5,8,34,6,21,37,42,0]),([w21,w1,w2,w0,w3,w4],[32,5,3,10,79,80,6,1,20,2,7,23,37,38,0]),([w1,w2,w0,w3,w15,w4],[33,8,9,2,76,4,1,6,32,52,11,15,16,7,36,0]),([w1,w2,w240,w0,w3,w4],[32,1,3,17,22,87,75,28,7,8,4,2,25,12,36,33,35,0]),([w1,w2,w0,w3,w4,w154],[32,5,3,7,61,62,4,1,6,2,21,14,8,35,42,0]),([w1,w2,w17,w0,w3,w4],[32,1,3,73,6,8,74,5,2,7,4,11,16,36,53,0]),([w8,w1,w2,w0,w3,w4],[32,1,3,64,4,63,7,8,5,2,14,6,18,35,36,40,0])]
noncomputable def s21_D7:=(BL s21_G7x0)
set_option maxHeartbeats 0 in theorem s21_C7x0 : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := rfl
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LL s21_B s21_W s21_I6 s21_C7x0)
noncomputable def s21_G8x0:=[([w1,w2,w0,w3,w4],[1,39,4,14,6,9,17,48,8,2,3,7,15,0])]
noncomputable def s21_D8:=(BL s21_G8x0)
theorem s21_C8x0 : K true s21_T s21_t 7 s21_D7 s21_G8x0 = true := rfl
theorem s21_I8 : LevelNT true s21_T 8 s21_D8 := (LL s21_B s21_W s21_I7 s21_C8x0)
theorem s21_L : LowN true s21_R s21_T 9 := lowSearchT s21_B s21_I8 48 (rfl)
def s22_T : Nat := 0x3feccc003feccc003feccc003feccc
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s22_B s5_B s5_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D6 : BTree StP := BL []
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := levelEmpty
noncomputable def s22_G7x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s22_D7:=(BL s22_G7x0)
theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
theorem s22_L : LowN true s22_R s22_T 8 := lowSearchT s22_B s22_I7 48 (rfl)
def s23_T : Nat := 0x3ecefe003ecefe003ecefe003ecefe0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s15_B s15_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D6 : BTree StP := BL []
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := levelEmpty
noncomputable def s23_G7x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s23_D7:=(BL s23_G7x0)
theorem s23_C7x0 : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := rfl
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_C7x0)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 48 (rfl)
def s24_T : Nat := 0xae00ae00ae00ae00ae00ae00ae00ae0
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s24_B s1_B s1_L rfl,mkSlice (w:=0) s24_B s16_B s16_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,2)]))) (RL (0,[(1,0,1),(0,3,2)]))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(3,0,2),(1,3,1)]))) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(2,0,2)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(3,0,2)]))) (RL (0,[(0,0,2)])))))
def s24_t : Tabs := (12,18,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (9,0))) (RL (9,10))) (RN (RL (6,4)) (RL (7,3)))) (RN (RN (RL (9,1)) (RL (9,3))) (RN (RL (6,14)) (RL (5,0))))) (RN (RN (RN (RN (RL (9,8)) (RL (11,15))) (RL (9,13))) (RN (RL (5,1)) (RL (6,10)))) (RN (RN (RL (6,2)) (RL (6,3))) (RN (RL (5,13)) (RL (5,12)))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w83,w2,w0,w3],[1,6,5,2,7,3,4,19]),([w206,w2,w0,w3],[12,10,1,5,2,7,8,19]),([w2,w0,w246,w3],[6,5,3,4,1,11,8,2,19]),([w201,w1,w2,w3],[2,4,8,5,1,3,9,11,20]),([w82,w1,w2,w0],[2,3,6,5,1,4,9,13,19]),([w1,w2,w0,w103],[1,6,3,23,12,2,8]),([w21,w12,w1,w2],[2,5,1,14,6,4,11,3,9]),([w1,w2,w141,w3],[1,6,3,7,29,12]),([w125,w2,w0,w3],[2,6,5,1,7,3,13,19])]
noncomputable def s24_D3:=(BL s24_G3x0)
set_option maxHeartbeats 0 in theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
noncomputable def s24_G4x0:=[([w1,w2,w17,w0,w3],[1,5,2,6,3,9,4,11,10,8,14,19,20,0]),([w1,w2,w0,w3,w15],[1,5,2,10,7,9,18,8,14,4,3,20,19,0]),([w123,w1,w2,w0,w3],[3,7,5,2,6,1,4,9,15,13,20,19]),([w25,w1,w2,w0,w3],[4,10,5,1,7,2,3,16,26,27]),([w63,w1,w2,w0,w3],[4,5,6,7,2,1,3,9,17,10,28,19]),([w31,w1,w2,w0,w3],[3,5,7,8,2,4,1,6,9,12,21,19]),([w34,w1,w2,w0,w3],[8,3,1,4,7,24,25,2,6,15]),([w1,w2,w0,w3,w43],[5,6,4,3,2,9,16,1,11,8,7,19,20]),([w57,w1,w2,w0,w3],[4,1,3,6,30,2,7,17,8,20,0]),([w21,w1,w2,w0,w3],[2,5,1,10,3,4,8,9,18,11,20,19,0]),([w1,w2,w0,w49,w3],[3,7,1,6,22,12,2,4,20,0]),([w12,w1,w2,w0,w3],[1,5,2,6,7,10,3,9,4,8,20,19,0])]
noncomputable def s24_D4:=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0:=[([w1,w2,w0,w3],[1,19,6,3,2,7,5,4,10,20,0])]
noncomputable def s24_D5:=(BL s24_G5x0)
theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 5 (rfl)
def s25_T : Nat := 0xae0faf00ae0faf00ae0faf00ae0faf0
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,0,4),(3,1,9),(4,4,20)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s25_B s24_B s24_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D5 : BTree StP := BL []
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := levelEmpty
noncomputable def s25_G6x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s25_D6:=(BL s25_G6x0)
theorem s25_C6x0 : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_C6x0)
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchT s25_B s25_I6 48 (rfl)
def s26_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  intro s hs; cases hs
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s26_t : Tabs := (0,9,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w1,w2,w0,w3],[1,2,4,5,8,3,6,7,9])]
noncomputable def s26_D3:=(BL s26_G3x0)
theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearchT s26_B s26_I3 5 (rfl)
def s27_T : Nat := 0x3ec03ec03ec03ec03ec03ec03ec03ec
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s13_B s13_L rfl,mkSlice (w:=1) s27_B s3_B s3_L rfl,mkSlice (w:=0) s27_B s1_B s1_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2),(1,3,0)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RL (0,[(0,1,2)]))))
def s27_t : Tabs := (6,15,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,4))) (RN (RL (8,12)) (RL (9,13)))) (RN (RN (RL (8,0)) (RL (8,4))) (RN (RL (2,1)) (RL (6,14))))) (RN (RN (RN (RL (5,1)) (RL (8,1))) (RN (RL (5,13)) (RL (2,14)))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (8,10))))),RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D2 : BTree StP := BL []
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := levelEmpty
noncomputable def s27_G3x0:=[([w1,w0,w143,w3],[1,2,4,3,10,11,18,20,16])]
noncomputable def s27_D3:=(BL s27_G3x0)
theorem s27_C3x0 : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := rfl
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LL s27_B s27_W s27_I2 s27_C3x0)
noncomputable def s27_G4x0:=[([w1,w2,w17,w0,w3],[4,1,2,3,7,10,12,8,5,6,11,19,16,18,0]),([w1,w2,w0,w3,w15],[4,1,9,6,5,15,7,13,11,2,3,17,16]),([w21,w1,w2,w0,w3],[9,1,8,5,3,2,6,7,13,10,14,17,16]),([w12,w1,w2,w0,w3],[8,1,4,2,6,5,3,7,21,12,14,16])]
noncomputable def s27_D4:=(BL s27_G4x0)
set_option maxHeartbeats 0 in theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
noncomputable def s27_G5x0:=[([w1,w2,w0,w3],[1,4,2,3,16,18,5,9,8,6,17,0])]
noncomputable def s27_D5:=(BL s27_G5x0)
theorem s27_C5x0 : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LL s27_B s27_W s27_I4 s27_C5x0)
theorem s27_L : LowN true s27_R s27_T 6 := lowSearchT s27_B s27_I5 5 (rfl)
def s28_T : Nat := 0x8a808a808a808a808a808a808a808a8
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := []
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  intro s hs; cases hs
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s28_t : Tabs := (0,6,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RL (5,4)) (RL (11,9))) (RL (3,1))) (RN (RN (RL (11,10)) (RL (11,15))) (RL (5,1)))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D2 : BTree StP := BL []
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := levelEmpty
noncomputable def s28_G3x0:=[([w1,w2,w0,w3],[1,2,3,4,6,5])]
noncomputable def s28_D3:=(BL s28_G3x0)
theorem s28_C3x0 : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := rfl
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_C3x0)
theorem s28_L : LowN true s28_R s28_T 4 := lowSearchT s28_B s28_I3 5 (rfl)
def s29_T : Nat := 0xeee2eee2eee2eee2eee2eee2eee2eee2
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s14_B s14_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D2 : BTree StP := BL []
theorem s29_I2 : LevelNT true s29_T 2 s29_D2 := levelEmpty
noncomputable def s29_G3x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s29_D3:=(BL s29_G3x0)
theorem s29_C3x0 : K true s29_T s29_t 2 s29_D2 s29_G3x0 = true := rfl
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := (LL s29_B s29_W s29_I2 s29_C3x0)
theorem s29_L : LowN true s29_R s29_T 4 := lowSearchT s29_B s29_I3 5 (rfl)
def s30_T : Nat := 0x2acc2acc2acc2acc2acc2acc2acc2acc
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s30_B s2_B s2_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s30_t : Tabs := (1,0,s30_C.map (mkCut true s30_Z),RE,RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D3 : BTree StP := BL []
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := levelEmpty
noncomputable def s30_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s30_D4:=(BL s30_G4x0)
theorem s30_C4x0 : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_C4x0)
theorem s30_L : LowN true s30_R s30_T 5 := lowSearchT s30_B s30_I4 5 (rfl)
def s31_T : Nat := 0x8f008f008f008f008f008f008f008f0
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s31_B s1_B s1_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D3 : BTree StP := BL []
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := levelEmpty
noncomputable def s31_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s31_D4:=(BL s31_G4x0)
theorem s31_C4x0 : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_C4x0)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 5 (rfl)
def s32_T : Nat := 0xeaeaea0aeaeaea0aeaeaea0aeaeaea0a
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,5,13),(4,5,21)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s32_B s29_B s29_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D3 : BTree StP := BL []
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := levelEmpty
noncomputable def s32_G4x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s32_D4:=(BL s32_G4x0)
theorem s32_C4x0 : K true s32_T s32_t 3 s32_D3 s32_G4x0 = true := rfl
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := (LL s32_B s32_W s32_I3 s32_C4x0)
theorem s32_L : LowN true s32_R s32_T 5 := lowSearchT s32_B s32_I4 48 (rfl)
def s33_T : Nat := 0x8a8f0f008a8f0f008a8f0f008a8f0f0
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s33_B s30_B s30_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D4 : BTree StP := BL []
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := levelEmpty
noncomputable def s33_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s33_D5:=(BL s33_G5x0)
theorem s33_C5x0 : K true s33_T s33_t 4 s33_D4 s33_G5x0 = true := rfl
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := (LL s33_B s33_W s33_I4 s33_C5x0)
theorem s33_L : LowN true s33_R s33_T 6 := lowSearchT s33_B s33_I5 48 (rfl)
def s34_T : Nat := 0xeaaac080eaaac080eaaac080eaaac080
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4])]
theorem s34_Y : ∀ s ∈ s34_Z, SliceN true s34_R s34_T s := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s34_B s26_B s26_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s34_t : Tabs := (1,0,s34_C.map (mkCut true s34_Z),RE,RE)
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s34_D3 : BTree StP := BL []
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := levelEmpty
noncomputable def s34_G4x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s34_D4:=(BL s34_G4x0)
theorem s34_C4x0 : K true s34_T s34_t 3 s34_D3 s34_G4x0 = true := rfl
theorem s34_I4 : LevelNT true s34_T 4 s34_D4 := (LL s34_B s34_W s34_I3 s34_C4x0)
theorem s34_L : LowN true s34_R s34_T 5 := lowSearchT s34_B s34_I4 48 (rfl)
def stop_T : Nat := 0x11ffff8833f3808011ffff8833f38080
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,22,30),(4,0,16),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[5,0,1,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,9,[5,0,1,4,3]),(0xf0f0f0f000000000f0f0f0f00000000,7,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[2,5,0,1,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[2,5,1,4,3]),(0x55555555555555555555555555555555,7,[5,2,4,3,1]),(0x44444444444444444444444444444444,6,[5,2,4,3]),(0x3030303000000000303030300000000,4,[3,4,0]),(0x2020202020202020202020202020202,4,[4,3,5]),(0x30003000300030003000300030003000,4,[4,5,0]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[1,5,3,2]),(0xa0a0a0a000000000a0a0a0a000000000,4,[1,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,6,[2,5,1,4]),(0xcccccccc00000000cccccccc,4,[2,0,4,3]),(0xc0c0c0c000000000c0c0c0c00000000,4,[0,3,4]),(0xcccc0000cccc0000cccc0000cccc,4,[0,5,3,2]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[4,1,2,5]),(0xaa00aa0000000000aa00aa00,4,[2,4,1]),(0xaaaaaaaa00000000aaaaaaaa,5,[2,4,3,1]),(0xff00ff0000000000ff00ff00,5,[0,2,4,1]),(0xff00ff0000000000ff00ff,4,[2,4,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[4,0,1,2,5]),(0xffffffff00000000ffffffff,6,[2,0,4,3,1]),(0xffff0000ffff0000ffff0000ffff,5,[5,0,1,2,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=32) stop_B s7_B s7_L rfl,mkSlice (w:=8) stop_B s22_B s22_L rfl,mkSlice (w:=1) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=2) stop_B s24_B s24_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=1) stop_B s8_B s8_L rfl,mkSlice (w:=12) stop_B s2_B s2_L rfl,mkSlice (w:=1) stop_B s26_B s26_L rfl,mkSlice (w:=37) stop_B s6_B s6_L rfl,mkSlice (w:=9) stop_B s27_B s27_L rfl,mkSlice (w:=2) stop_B s28_B s28_L rfl,mkSlice (w:=34) stop_B s6_B s6_L rfl,mkSlice (w:=2) stop_B s26_B s26_L rfl,mkSlice (w:=1) stop_B s29_B s29_L rfl,mkSlice (w:=9) stop_B s1_B s1_L rfl,mkSlice (w:=1) stop_B s30_B s30_L rfl,mkSlice (w:=8) stop_B s31_B s31_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s32_B s32_L rfl,mkSlice (w:=0) stop_B s33_B s33_L rfl,mkSlice (w:=0) stop_B s34_B s34_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,1,2),(1,5,3),(2,0,6)]))) (RL (1,[(2,2,3),(3,3,4)]))) (RN (RN (RL (0,[(2,1,2),(3,5,4)])) (RL (1,[(0,2,4)]))) (RL (0,[(0,3,4),(0,0,4),(1,2,6),(0,1,7)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,2,3),(0,0,4),(1,6,2),(0,1,7)]))) (RL (0,[(0,0,4),(1,5,2)]))) (RN (RL (0,[(0,0,4),(3,5,3)])) (RL (1,[(2,1,2),(0,3,4)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,2,3),(3,5,1)]))) (RL (0,[(3,3,4),(2,1,5)]))) (RN (RL (0,[(2,1,2),(3,5,3)])) (RL (0,[(2,1,2),(3,5,4),(1,3,6)])))) (RN (RN (RN (RL (1,[(0,1,2),(1,5,3)])) (RL (0,[(2,1,3)]))) (RL (2,[(0,2,3),(3,4,0)]))) (RN (RL (1,[(3,2,3),(3,3,4)])) (RL (0,[(0,1,2),(1,5,3)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (0,[(0,2,4),(0,0,4),(1,3,6),(3,5,7)]))) (RL (1,[(3,2,3)]))) (RN (RL (0,[(0,2,3),(1,2,3),(0,6,1)])) (RL (0,[(0,3,4),(2,0,3)])))) (RN (RN (RN (RL (0,[(0,3,4)])) (RL (1,[(0,1,3),(0,3,4)]))) (RL (2,[(3,2,3),(3,4,0)]))) (RN (RL (1,[(1,2,3),(0,3,4)])) (RL (1,[(0,0,4),(1,2,3),(0,6,1)]))))) (RN (RN (RN (RN (RL (2,[(2,2,3)])) (RL (7,[(0,1,2)]))) (RL (0,[(3,3,4),(0,0,5)]))) (RN (RL (0,[(0,3,4),(0,5,0)])) (RL (3,[(2,2,3),(3,5,4)])))) (RN (RN (RN (RL (1,[(0,1,3),(3,5,4)])) (RL (4,[(3,1,3)]))) (RL (0,[(0,3,4),(2,5,2)]))) (RN (RL (0,[(2,2,3)])) (RL (1,[(0,0,3),(1,2,3),(0,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (1,[(0,1,2),(3,5,3),(3,3,4)]))) (RL (0,[(3,2,3),(3,5,4)]))) (RN (RL (2,[(0,2,3),(2,2,3)])) (RL (0,[(0,3,4),(0,0,4),(1,6,2),(1,3,6)])))) (RN (RN (RN (RL (5,[(2,0,2)])) (RL (1,[(2,1,3),(0,3,4)]))) (RL (0,[(0,0,4),(1,5,2),(3,3,6)]))) (RN (RL (0,[(0,3,4),(0,0,4),(2,3,6)])) (RL (1,[(2,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,2,3),(3,5,1),(2,0,3)]))) (RL (1,[(3,3,4),(3,5,2),(2,0,5)]))) (RN (RL (0,[(0,0,4),(1,5,3)])) (RL (2,[(2,0,1),(3,4,2)])))) (RN (RN (RN (RL (5,[(1,0,2),(0,5,3)])) (RL (0,[(2,1,3),(0,3,4),(0,0,4)]))) (RL (0,[(0,3,4),(1,2,5),(0,1,6),(0,0,4)]))) (RN (RL (0,[(1,2,3)])) (RL (1,[(0,1,2),(1,5,3),(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,2,4)]))) (RL (0,[(1,2,3),(0,3,4),(0,0,4)]))) (RN (RL (1,[(0,2,3)])) (RL (4,[(0,3,4)])))) (RN (RN (RN (RL (0,[(0,3,4),(0,0,4)])) (RL (0,[(0,1,3),(0,0,4)]))) (RL (1,[(2,1,2)]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(0,1,2),(3,5,4),(0,3,6)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3)])) (RL (1,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (0,[(0,0,4)]))) (RN (RL (1,[(0,1,2),(1,5,3),(3,3,4)])) (RL (0,[(2,1,2),(0,2,3)])))) (RN (RN (RN (RL (1,[(0,2,4),(3,5,3)])) (RL (6,[(2,2,3)]))) (RL (1,[(0,3,4),(0,5,1)]))) (RN (RL (0,[(1,2,3),(0,5,1),(3,3,4)])) (RL (1,[(2,0,3),(1,1,3),(0,6,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(0,1,2),(3,5,3)]))) (RL (0,[(2,2,3),(2,0,3)]))) (RN (RL (1,[(0,0,4),(2,3,5),(2,1,6)])) (RL (0,[(0,3,4),(0,0,4),(1,2,6)])))) (RN (RN (RN (RL (0,[(0,0,3)])) (RL (0,[(1,2,3),(0,5,1)]))) (RL (0,[(0,0,4),(1,5,2),(1,3,5),(0,3,6)]))) (RN (RL (1,[(0,1,2),(0,3,4),(1,5,6)])) (RL (0,[(2,1,2),(0,3,4),(0,0,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(0,2,3),(3,5,1),(0,3,4)]))) (RL (0,[(3,3,4),(1,2,5)]))) (RN (RL (0,[(0,3,4),(0,0,4),(2,3,6),(2,1,7)])) (RL (0,[(2,1,2),(3,5,4),(2,3,6),(0,0,4)])))) (RN (RN (RN (RL (5,[(0,2,3)])) (RL (0,[(2,1,3),(0,3,4)]))) (RL (0,[(0,3,4),(1,5,2),(0,1,6)]))) (RN (RL (3,[(3,3,4),(1,5,1)])) (RL (4,[(1,2,3),(0,2,3)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (1,[(3,2,4),(1,5,3)]))) (RL (0,[(1,2,3),(3,3,4)]))) (RN (RL (0,[(0,0,3),(3,5,4)])) (RL (0,[(2,1,2),(3,5,3),(0,0,4),(1,6,7)])))) (RN (RN (RN (RL (2,[(0,2,3),(1,2,3)])) (RL (0,[(0,1,3),(3,3,4)]))) (RL (0,[(0,0,3),(1,5,2)]))) (RN (RL (0,[(1,2,3),(0,3,4)])) (RL (1,[(0,1,2),(3,5,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,2,3),(1,2,3),(3,5,6),(3,1,7)]))) (RL (0,[(3,3,4),(0,0,3)]))) (RN (RL (3,[(0,3,4),(1,3,4),(0,6,2)])) (RL (0,[(2,1,2),(3,5,3),(0,0,4)])))) (RN (RN (RN (RL (1,[(2,1,3),(3,5,4)])) (RL (1,[(0,2,4),(1,5,3)]))) (RL (1,[(0,3,4),(3,3,4)]))) (RN (RL (0,[(1,2,3),(0,5,4),(0,0,4)])) (RL (5,[(3,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(0,2,3),(3,5,4)]))) (RL (0,[(3,2,3),(3,5,4),(0,0,4)]))) (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (0,[(0,3,4),(0,0,4),(1,6,3),(2,3,6)])))) (RN (RN (RN (RL (5,[(0,0,3)])) (RL (1,[(0,1,3)]))) (RL (0,[(0,0,4),(1,5,3),(2,3,5)]))) (RN (RL (2,[(2,2,3),(3,4,0)])) (RL (1,[(0,1,4)]))))) (RN (RN (RN (RN (RL (6,[(3,2,3)])) (RL (0,[(0,2,3),(3,5,0)]))) (RL (0,[(2,0,3),(0,5,4)]))) (RN (RL (0,[(3,3,4),(3,5,0)])) (RL (0,[(2,1,2),(1,5,3),(0,0,4)])))) (RN (RN (RN (RL (6,[(2,0,2)])) (RL (1,[(2,1,3),(3,3,4)]))) (RL (0,[(0,3,4),(1,2,5),(0,0,4)]))) (RN (RL (0,[(1,2,3),(0,5,4)])) (RL (1,[(0,1,2),(1,5,3),(0,4,6)])))))) (RN (RN (RN (RN (RN (RL (23,[])) (RL (2,[(0,1,3),(1,4,0),(1,1,3),(0,5,6)]))) (RL (1,[(3,2,3),(0,3,4)]))) (RN (RL (1,[(2,2,3)])) (RL (1,[(0,1,2),(3,3,4),(1,5,6)])))) (RN (RN (RN (RL (2,[(0,0,3),(3,4,2)])) (RL (0,[(2,1,3),(3,5,4),(0,0,4)]))) (RL (0,[(0,3,4),(3,5,1)]))) (RN (RL (0,[(0,0,2)])) (RL (1,[(0,1,2),(3,5,4),(0,3,4)]))))) (RN (RN (RN (RN (RL (6,[(0,2,3)])) (RL (1,[(0,2,3),(0,3,4)]))) (RL (1,[(3,3,4),(3,5,1)]))) (RN (RL (0,[(2,1,2),(1,5,3)])) (RL (0,[(2,1,2)])))) (RN (RN (RN (RL (6,[(0,0,2)])) (RL (0,[(0,2,4),(3,5,3),(0,0,4),(1,2,7)]))) (RL (0,[(0,3,4),(3,3,4)]))) (RN (RL (1,[(1,2,3),(0,5,4)])) (RL (0,[(0,1,2),(1,5,3),(0,0,6)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (2,[(0,0,1),(3,4,3)]))) (RL (0,[(2,2,3),(2,0,3),(1,6,2)]))) (RN (RN (RL (3,[(2,2,3)])) (RL (0,[(0,2,4)]))) (RL (0,[(0,3,4),(0,0,4),(1,6,2),(0,1,7),(1,3,6)])))) (RN (RN (RN (RL (2,[(3,2,3)])) (RL (0,[(0,2,3),(2,0,3)]))) (RL (0,[(0,0,4),(1,5,2),(1,3,5)]))) (RN (RL (2,[(2,0,3)])) (RL (8,[(0,1,2)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (1,[(0,2,3),(3,5,1)]))) (RL (1,[(3,3,4),(1,2,5)]))) (RN (RL (4,[(3,3,4)])) (RL (0,[(2,1,2),(3,5,4),(2,3,6)])))) (RN (RN (RN (RL (0,[(3,3,4)])) (RL (1,[(2,1,3)]))) (RL (1,[(0,3,4)]))) (RN (RL (1,[(1,2,3),(0,5,1),(3,3,4)])) (RL (5,[(0,2,4)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,2,4),(0,0,4),(1,3,6)]))) (RL (1,[(1,2,3),(3,3,4)]))) (RN (RL (0,[(2,0,3),(3,5,4)])) (RL (1,[(3,3,4),(0,5,1)])))) (RN (RN (RN (RL (4,[(1,2,3)])) (RL (0,[(0,1,3),(0,3,4),(0,0,4)]))) (RL (0,[(0,0,3),(1,5,2),(0,1,6)]))) (RN (RL (1,[(1,2,3),(0,5,1),(0,3,4)])) (RL (1,[(0,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4),(0,0,4),(1,6,3)])) (RL (1,[(0,2,3),(1,2,3),(0,6,1)]))) (RL (1,[(3,3,4)]))) (RN (RL (4,[(1,2,3),(3,3,4)])) (RL (4,[(0,2,3)])))) (RN (RN (RN (RL (3,[(1,3,4),(0,5,2)])) (RL (1,[(0,0,1),(1,5,3)]))) (RL (1,[(0,3,4),(3,3,4),(2,2,6)]))) (RN (RL (0,[(1,2,3),(0,0,4)])) (RL (1,[(0,0,3),(1,1,3),(0,6,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,1,2),(3,5,0)]))) (RL (1,[(3,2,3),(3,5,4)]))) (RN (RL (0,[(0,1,3),(3,5,4)])) (RL (0,[(0,3,4),(0,0,4),(1,6,3),(2,3,6),(2,1,8)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,5,2)])) (RL (0,[(0,1,3)]))) (RL (0,[(0,0,4),(1,5,3),(2,3,5),(2,1,7)]))) (RN (RL (3,[(3,3,4),(0,5,2)])) (RL (0,[(2,1,2),(0,0,4)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,2,4),(0,0,4),(1,2,6)]))) (RL (2,[(2,2,3),(2,1,4)]))) (RN (RL (1,[(0,1,2),(3,5,4),(3,3,6)])) (RL (3,[(2,2,3),(1,5,4)])))) (RN (RN (RN (RL (1,[(3,3,4),(2,2,5)])) (RL (0,[(2,1,3),(3,3,4)]))) (RL (0,[(0,3,4),(1,5,2)]))) (RN (RL (0,[(1,2,3),(0,5,1),(0,0,4)])) (RL (1,[(0,1,2),(1,5,3),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(3,2,4)]))) (RL (0,[(2,0,3),(1,5,2)]))) (RN (RL (0,[(0,2,3),(1,2,3)])) (RL (1,[(0,1,2),(0,3,4)])))) (RN (RN (RN (RL (9,[(0,0,2)])) (RL (4,[(1,1,3)]))) (RL (0,[(0,3,4),(2,0,3),(0,6,4)]))) (RN (RL (6,[(1,0,2)])) (RL (3,[(0,2,3),(3,5,4)]))))) (RN (RN (RN (RN (RL (1,[(0,3,4),(0,0,4),(1,6,3)])) (RL (1,[(0,2,3),(1,2,3)]))) (RL (0,[(0,0,4),(1,5,2),(0,1,6)]))) (RN (RL (3,[(1,1,4)])) (RL (3,[(2,2,3),(3,3,4)])))) (RN (RN (RN (RL (0,[(0,0,4),(3,5,3),(2,1,6)])) (RL (0,[(0,2,4),(3,5,3)]))) (RL (0,[(0,3,4),(3,3,4),(3,6,0)]))) (RN (RL (1,[(2,2,3),(0,3,4)])) (RL (4,[(1,2,3),(0,5,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,1,2),(3,5,3),(0,3,4)]))) (RL (0,[(3,2,3),(0,3,4),(0,0,4)]))) (RN (RL (0,[(2,1,3),(3,5,4)])) (RL (0,[(0,3,4),(0,0,4),(1,2,6),(3,5,7)])))) (RN (RN (RN (RL (0,[(2,0,3)])) (RL (1,[(1,2,3),(0,5,1)]))) (RL (0,[(0,0,4),(1,5,2),(0,3,6)]))) (RN (RL (4,[(0,3,4),(1,5,2)])) (RL (0,[(2,1,2),(3,3,4)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (1,[(0,2,3),(3,5,1),(3,3,4)]))) (RL (1,[(3,3,4),(3,5,2),(0,0,5)]))) (RN (RL (0,[(0,2,4),(0,0,4),(2,3,6)])) (RL (0,[(2,1,2),(3,5,4),(0,0,4)])))) (RN (RN (RN (RL (5,[(1,0,2)])) (RL (0,[(1,2,3),(0,5,1),(0,3,4)]))) (RL (1,[(0,3,4),(1,2,5),(0,1,6)]))) (RN (RL (0,[(3,2,3),(0,0,4)])) (RL (5,[(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (1,[(3,2,4),(3,5,3)]))) (RL (0,[(3,2,3),(0,3,4)]))) (RN (RL (5,[(0,0,2)])) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (2,[(2,0,3),(3,4,2)])) (RL (1,[(0,1,3),(3,3,4)]))) (RL (0,[(0,0,3),(2,0,3)]))) (RN (RL (0,[(0,3,4),(0,5,1)])) (RL (0,[(0,1,2),(3,5,4),(0,3,6)]))))) (RN (RN (RN (RN (RL (6,[(0,0,3)])) (RL (0,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (0,[(3,3,4),(2,0,3)]))) (RN (RL (2,[(0,0,3)])) (RL (2,[(2,0,1),(3,4,3)])))) (RN (RN (RN (RL (6,[(1,2,3)])) (RL (0,[(0,2,4),(1,5,3)]))) (RL (1,[(0,3,4),(3,3,4),(0,6,0)]))) (RN (RL (1,[(2,2,3),(3,2,3)])) (RL (1,[(2,0,3),(1,2,3),(0,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(0,2,4),(0,0,4)]))) (RL (0,[(3,2,3)]))) (RN (RL (2,[(0,0,1),(1,4,3)])) (RL (2,[(0,2,3),(3,2,3)])))) (RN (RN (RN (RL (3,[(3,3,4)])) (RL (0,[(0,1,3),(0,3,4)]))) (RL (3,[(3,1,4),(3,5,2)]))) (RN (RL (0,[(3,2,3),(3,3,4)])) (RL (0,[(0,1,4)]))))) (RN (RN (RN (RN (RL (2,[(0,2,3)])) (RL (0,[(0,2,3)]))) (RL (0,[(3,3,4),(2,0,3),(3,6,4)]))) (RN (RL (3,[(3,1,4)])) (RL (2,[(2,0,1),(1,4,3)])))) (RN (RN (RN (RL (1,[(0,1,2),(3,5,3)])) (RL (0,[(2,1,3),(0,0,4)]))) (RL (1,[(0,3,4),(2,2,5)]))) (RN (RL (1,[(2,2,3),(3,5,4)])) (RL (2,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,2,3),(1,1,5),(1,2,3),(0,6,7)]))) (RL (7,[(0,0,2)]))) (RN (RL (4,[(1,2,3),(0,3,4)])) (RL (1,[(0,1,2),(3,3,4)])))) (RN (RN (RN (RL (5,[(3,2,3)])) (RL (1,[(2,1,3),(3,5,0)]))) (RL (1,[(0,3,4),(3,5,1)]))) (RN (RL (1,[(1,2,3)])) (RL (2,[(0,0,1),(3,4,2)]))))) (RN (RN (RN (RN (RL (3,[(1,3,4)])) (RL (1,[(0,2,3),(3,3,4)]))) (RL (0,[(0,0,4),(1,5,2),(0,1,6),(1,3,5)]))) (RN (RL (2,[(2,2,3),(1,1,4)])) (RL (0,[(2,1,2),(0,3,4)])))) (RN (RN (RN (RL (0,[(2,2,3),(3,2,3)])) (RL (0,[(0,2,4),(3,5,3),(0,0,4)]))) (RL (0,[(0,3,4),(2,0,5),(0,0,4)]))) (RN (RL (0,[(1,2,3),(0,5,1),(0,3,4),(0,0,4)])) (RL (4,[(1,2,3),(3,5,1)]))))))))))
def stop_t : Tabs := (322,83,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (56,57)) (RL (53,61))) (RL (41,57))) (RN (RN (RL (28,30)) (RL (40,38))) (RL (15,30)))) (RN (RN (RN (RL (7,5)) (RL (16,8))) (RL (43,57))) (RN (RL (24,8)) (RL (53,57))))) (RN (RN (RN (RN (RL (23,31)) (RL (41,9))) (RL (17,19))) (RN (RL (51,59)) (RL (35,19)))) (RN (RN (RN (RL (15,11)) (RL (35,1))) (RL (48,18))) (RN (RL (17,18)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (16,18)) (RL (48,0))) (RL (15,14))) (RN (RN (RL (56,58)) (RL (41,13))) (RL (50,34)))) (RN (RN (RN (RL (40,32)) (RL (45,61))) (RL (40,36))) (RN (RL (15,31)) (RL (49,33))))) (RN (RN (RN (RN (RL (35,3)) (RL (44,36))) (RL (42,34))) (RN (RL (48,32)) (RL (35,11)))) (RN (RN (RN (RL (35,33)) (RL (51,19))) (RL (60,62))) (RN (RL (17,1)) (RL (51,57))))))) (RN (RN (RN (RN (RN (RN (RL (7,6)) (RL (39,37))) (RL (40,12))) (RN (RN (RL (24,26)) (RL (45,37))) (RL (24,0)))) (RN (RN (RN (RL (16,0)) (RL (51,3))) (RL (42,58))) (RN (RL (15,13)) (RL (25,27))))) (RN (RN (RN (RN (RL (22,18)) (RL (42,11))) (RL (41,33))) (RN (RL (43,59)) (RL (40,34)))) (RN (RN (RN (RL (22,6)) (RL (45,13))) (RL (23,19))) (RN (RL (17,3)) (RL (29,61)))))) (RN (RN (RN (RN (RN (RL (25,57)) (RL (16,32))) (RL (23,5))) (RN (RL (22,30)) (RL (42,14)))) (RN (RN (RN (RL (40,8)) (RL (50,27))) (RL (42,10))) (RN (RL (49,57)) (RL (40,58))))) (RN (RN (RN (RN (RL (7,3)) (RL (7,4))) (RL (50,19))) (RN (RL (50,18)) (RL (40,33)))) (RN (RN (RN (RL (29,57)) (RL (42,38))) (RL (44,12))) (RN (RL (35,34)) (RL (7,31)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w20,w2,w0,w6,w9,w5],[3,1,2,8,7,4,17,10,14,5,21,16,25]),([w58,w2,w0,w6,w9,w5],[1,2,29,8,7,17,10,5,21,14,19,86,277,92]),([w91,w2,w0,w6,w9,w5],[3,1,2,8,7,4,17,10,14,5,21,16,25]),([w183,w1,w0,w3,w4,w5],[1,8,5,4,30,2,22,6,13,16,7,102,100,91,104,90,96]),([w165,w1,w2,w0,w9,w5],[1,2,21,8,3,25,7,4,14,17,5,16]),([w91,w71,w0,w3,w4,w5],[2,6,5,11,4,8,1,90,29,16,12,102,89])]
noncomputable def stop_G5x1:=[([w128,w1,w2,w0,w6,w5],[2,1,3,8,10,5,4,9,21,18,15,16,84,88,98]),([w90,w2,w0,w6,w9,w5],[1,2,29,8,7,4,17,10,14,5,21,16,25]),([w1,w2,w0,w6,w155,w5],[3,1,8,4,20,10,21,17,29,6,2,40,9,7,16,25,11,84]),([w1,w2,w0,w6,w147,w5],[3,1,2,5,8,22,15,10,4,9,18,16,84,98]),([w47,w2,w0,w6,w9,w5],[29,2,1,8,7,9,5,22,14,18,15,10,281,92,98]),([w23,w2,w0,w6,w9,w5],[1,2,3,8,4,9,5,21,10,18,15,16,25,84,98]),([w116,w2,w0,w6,w9,w5],[1,2,3,8,4,9,5,21,10,18,15,16,25,11,84]),([w1,w2,w0,w249,w9,w5],[3,1,20,2,8,27,7,21,17,4,6,16,84])]
noncomputable def stop_D5:=(BN (BL stop_G5x0) (BL stop_G5x1))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1))
noncomputable def stop_G6x0:=[([w1,w2,w0,w6,w18,w9,w5],[1,8,7,2,3,4,11,17,92,9,5,21,16,33,27,86,126,84,109,0]),([w1,w2,w0,w6,w50,w9,w5],[1,8,7,2,19,5,10,21,103,86,280,88,28,4,113,0]),([w32,w101,w0,w3,w4,w5],[85,2,5,86,84,4,29,87,99]),([w20,w2,w0,w42,w3,w4,w5],[1,2,3,10,7,13,4,17,8,25,14,16,90]),([w37,w23,w2,w0,w3,w4,w5],[12,1,3,8,14,2,25,7,18,13,9,34,23,88,98]),([w20,w30,w0,w3,w4,w5],[129,37,12,20,4,8,11,6,5,10,23,93,87,13,85,95,89]),([w8,w20,w30,w0,w3,w4,w5],[26,13,4,3,1,8,7,10,5,12,14,25,29,18,16,50,86,91]),([w184,w32,w1,w0,w3,w4,w5],[5,2,6,30,28,1,3,85,9,86,34,12,84]),([w1,w2,w0,w6,w9,w109,w5],[1,8,7,2,4,3,17,14,30,9,5,21,6,16,27,126,103,109,84,88,0]),([w162,w1,w2,w0,w7,w4,w5],[1,2,18,8,10,28,7,14,19,85,279,90,4,23,86]),([w35,w1,w2,w0,w6,w7,w5],[2,1,3,8,10,5,19,22,9,23,11,84,7,0]),([w128,w1,w2,w0,w3,w4,w5],[3,1,2,5,8,4,27,7,9,6,18,13,16,91,102,104,0])]
noncomputable def stop_G6x1:=[([w1,w71,w0,w3,w4,w109,w5],[1,6,5,4,13,30,22,2,29,84,16,85,7,10,89,87,93,86,90,0]),([w36,w1,w2,w0,w6,w9,w5],[3,8,4,7,2,20,46,9,21,37,32,1,92,10,18,16]),([w33,w1,w2,w0,w6,w9,w5],[3,6,7,9,4,8,1,20,10,92,2,40,18,21,16]),([w8,w32,w1,w0,w3,w4,w5],[4,3,1,8,12,2,84,13,7,99,6,87]),([w90,w2,w0,w6,w7,w4,w5],[1,29,8,11,7,10,5,19,14,264,91,89,25,4,23,97,88,0]),([w133,w1,w2,w0,w6,w9,w5],[3,8,4,7,2,20,46,9,21,37,32,1,10,18,16,92]),([w110,w1,w2,w0,w6,w9,w5],[3,6,7,9,4,8,20,1,21,92,2,10,40,18,16])]
noncomputable def stop_G6x2:=[([w1,w2,w0,w3,w147,w4,w5],[3,1,2,5,8,4,27,7,9,6,18,13,16,104,96,101,102,0]),([w1,w2,w0,w3,w261,w4,w5],[1,2,3,5,8,7,31,22,9,6,21,18,15,96,104,286]),([w1,w2,w0,w6,w150,w4,w5],[1,2,3,8,11,4,7,9,5,14,92,18,21,10,16,86,84]),([w1,w2,w0,w74,w4,w9,w5],[3,1,2,5,8,4,7,9,6,92,18,21,16]),([w1,w2,w0,w6,w106,w4,w5],[2,1,15,8,11,7,5,10,84,9,30,88,23,85]),([w1,w2,w0,w75,w4,w9,w5],[1,2,3,5,13,4,7,9,6,88,16,90]),([w1,w2,w0,w73,w4,w9,w5],[3,1,2,5,8,4,7,9,6,88,18,21,16,91]),([w1,w2,w0,w6,w146,w4,w5],[1,2,15,8,11,4,7,19,5,14,9,6,16,27,89,84,91]),([w47,w2,w0,w6,w7,w4,w5],[2,1,29,8,5,14,11,7,23,9,18,15,43,76,12,86,150,166,136,92,0]),([w1,w2,w0,w3,w151,w9,w5],[1,2,15,8,5,7,10,22,26,6,21,90,3,98,246,91]),([w47,w2,w0,w3,w4,w9,w5],[29,1,2,8,7,5,9,6,92,15,55,22,136,249,0])]
noncomputable def stop_G6x3:=[([w180,w32,w1,w0,w3,w4,w5],[12,1,8,2,4,84,3,5,11,29,6,85,86]),([w20,w70,w0,w3,w4,w5],[89,20,93,8,90,6,5,10,25,17,13,16,84,95,86]),([w8,w20,w10,w0,w3,w4,w5],[26,13,4,6,12,5,1,3,86,29,2,14,45,16,7,143])]
noncomputable def stop_G6x4:=[([w1,w2,w0,w6,w149,w4,w5],[3,1,11,7,8,20,10,84,29,31,70,17,14,85,23,91,94,0]),([w23,w2,w0,w6,w7,w4,w5],[1,2,3,8,5,10,11,7,84,9,85,23,86,0]),([w23,w2,w0,w3,w4,w51,w5],[1,2,3,5,8,14,23,21,15,9,18,34,12,25,4,85,84]),([w23,w2,w0,w3,w4,w9,w5],[1,2,3,5,8,4,7,9,6,18,13,16,33,10,85,98,0]),([w116,w2,w0,w3,w4,w9,w5],[1,2,3,5,8,4,7,9,6,18,13,16,22,10,85,84,0])]
noncomputable def stop_G6x5:=[([w19,w1,w2,w0,w6,w9,w5],[2,1,8,4,7,15,28,5,11,3,10,9,16,27,109,113,86,84]),([w84,w1,w2,w0,w6,w9,w5],[2,1,8,4,7,33,5,15,14,3,9,36,6,16,27,109,113,84]),([w46,w1,w0,w7,w50,w4,w5],[2,6,1,9,5,22,7,3,85,21,81,8,95,86,402,84]),([w10,w239,w0,w3,w4,w5],[93,5,40,11,12,6,2,25,58,355,10,354,87,29,84]),([w173,w32,w0,w3,w4,w5],[93,86,5,6,2,4,29,7,41,30,11,85,13,16,84,110,102,97,366]),([w78,w84,w1,w0,w3,w4,w5],[2,1,8,5,4,7,3,6,36,9,84,13,16,22,86,90,0]),([w1,w2,w0,w6,w7,w22,w5],[3,1,8,20,10,22,19,11,7,84,29,38,2,40,17,9,23,0]),([w1,w2,w0,w3,w4,w155,w5],[3,1,8,20,4,27,7,6,17,29,5,49,40,30,13,16,96,10,100,87,104,105,0])]
noncomputable def stop_G6x6:=[([w13,w1,w2,w0,w6,w9,w5],[1,2,6,7,4,3,8,17,9,22,86,84,5,21,16,25]),([w45,w1,w2,w0,w6,w9,w5],[1,2,8,7,4,22,14,10,5,19,47,16,103,113,109,88]),([w78,w1,w2,w0,w6,w9,w5],[1,2,6,7,4,8,3,17,9,36,5,21,16,25,86,84,0]),([w113,w1,w2,w0,w3,w9,w5],[1,2,3,6,7,4,10,5,13,17,90,9,16,91,88,86]),([w1,w2,w0,w6,w76,w9,w5],[1,8,7,2,4,10,18,5,103,17,86,21,16,33,27,126,84,109,88,0]),([w11,w20,w10,w0,w3,w4,w5],[15,5,11,6,2,3,89,86,29,16,4,85,129]),([w1,w2,w227,w0,w3,w4,w5],[1,15,5,10,8,4,2,26,6,7,85,101,30,13,16,25,100,102,91]),([w38,w39,w1,w2,w0,w7,w4],[7,1,2,8,4,10,14,5,18,86,32,85,17,43,91,107,84]),([w23,w2,w0,w42,w3,w4,w5],[1,2,3,8,14,4,25,7,18,13,9,16,5]),([w1,w10,w2,w0,w6,w9,w5],[1,8,24,2,4,15,6,5,33,3,14,9,16,25,86,84,92,0]),([w1,w71,w2,w0,w6,w9,w5],[1,8,24,2,4,33,5,6,15,11,3,9,30,16,25,103,86,84,0]),([w11,w32,w1,w0,w3,w4,w5],[5,3,11,2,6,1,85,99,16,4,86,87,84])]
noncomputable def stop_G6x7:=[([w117,w1,w2,w0,w7,w4,w5],[2,3,6,11,7,9,8,27,19,22,1,21,25,32,43,4,101,104,96,91,93,294]),([w8,w1,w2,w0,w6,w22,w5],[1,3,4,8,12,11,10,84,21,56,54,29,20,17,7,98]),([w79,w1,w2,w0,w6,w22,w5],[1,3,4,8,12,84,21,11,10,56,54,29,20,2,17,9,7]),([w8,w1,w2,w0,w104,w22,w5],[1,27,11,3,12,8,4,20,10,17,84,29,5,2,9,7,13]),([w39,w23,w2,w0,w3,w4,w5],[5,1,11,2,3,14,8,4,9,86,85,10,16,102,99,84]),([w44,w23,w2,w0,w3,w4,w5],[1,3,8,2,5,14,4,25,7,11,33,12,9,18,13,16,85,87,99,84]),([w37,w20,w2,w0,w3,w4,w5],[13,25,1,3,12,2,14,17,7,8,34,23,102,97,86])]
noncomputable def stop_G6x8:=[([w163,w1,w2,w0,w3,w4,w5],[3,1,8,20,27,12,11,7,22,29,6,5,49,17,30,34,84,87,100,116]),([w160,w1,w2,w0,w3,w4,w5],[3,1,8,20,4,7,6,10,17,91,27,29,5,31,40,14,13,16,25,102,85]),([w188,w1,w2,w0,w7,w4,w5],[2,1,3,8,22,28,15,7,6,95,9,80,4,86,89,348]),([w20,w2,w0,w6,w7,w4,w5],[3,1,8,11,7,10,5,19,14,211,29,89,25,4,23,97,88,0]),([w20,w2,w0,w3,w4,w9,w5],[1,2,3,7,8,4,5,6,17,22,41,13,16,90,93,89,86,0]),([w58,w2,w0,w6,w7,w4,w5],[1,2,29,8,11,7,10,19,5,14,17,89,43,12,23,276,92,0]),([w58,w2,w0,w3,w4,w9,w5],[1,2,29,7,8,5,6,22,17,21,90,41,227,19,92,243,0]),([w91,w2,w0,w3,w4,w9,w5],[1,2,3,7,8,4,5,6,17,22,41,13,16,90,89,86,0])]
noncomputable def stop_G6x9:=[([w186,w1,w0,w3,w4,w5],[84,86,103,95,1,13,4,10,96,102]),([w32,w1,w0,w7,w3,w4,w5],[3,2,1,8,41,19,30,84,7,85,5,97])]
noncomputable def stop_G6x10:=[([w38,w1,w2,w0,w6,w9,w5],[1,2,8,7,4,10,18,33,86,17,57,16,25,103,113,109,90,84]),([w115,w1,w10,w0,w3,w4,w5],[1,6,5,11,12,2,3,30,19,8,89,84,29,34,99]),([w87,w1,w2,w0,w6,w4,w5],[1,11,3,12,8,4,26,20,84,10,21,31,7,91]),([w24,w1,w2,w0,w6,w9,w5],[6,7,5,10,4,8,20,3,1,17,2,9,29,31,24,14,21,16,25,0]),([w200,w1,w2,w0,w3,w4,w5],[3,1,8,20,27,12,11,7,6,87,29,5,49,17,30,34,22,100,116,105,91]),([w14,w1,w2,w0,w6,w9,w5],[8,4,33,31,20,7,2,3,10,6,1,92,32,17,16,109,113,86]),([w20,w10,w0,w7,w3,w4,w5],[1,6,2,3,41,19,10,8,89,5,29,129,7]),([w58,w10,w0,w7,w3,w4,w5],[2,6,1,29,41,19,10,8,89,5,7,12,372,94]),([w26,w1,w2,w0,w6,w9,w5],[1,9,8,7,18,2,6,5,22,88,4,15,103,282,98,0]),([w26,w47,w2,w0,w6,w7,w5],[9,8,5,22,1,2,14,23,15,11,18,43,7,12,97,86,166,0]),([w1,w226,w0,w3,w4,w5],[84,103,12,4,2,13,1,6,95]),([w132,w30,w0,w3,w4,w5],[103,48,13,10,3,11,5,6,7,9,2,14,4,95,85,84])]
noncomputable def stop_D6:=(BN (BN (BL stop_G6x0) (BN (BN (BN (BL stop_G6x1) (BL stop_G6x2)) (BL stop_G6x3)) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BN (BL stop_G6x6) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BN (BL stop_G6x9) (BL stop_G6x10)))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x1) (LL stop_B stop_W stop_I5 stop_C6x2)) (LL stop_B stop_W stop_I5 stop_C6x3)) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)))) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)))))
noncomputable def stop_G7x0:=[([w117,w1,w2,w0,w3,w4,w5],[93,98,3,6,4,2,185,32,15,11,25,9,16,50,7,22,102,96,101,293,0]),([w1,w2,w0,w6,w3,w4,w22,w5],[3,1,8,4,11,12,84,17,114,163,13,6,5,7,132,121,91,0]),([w1,w2,w0,w104,w3,w4,w22,w5],[3,1,4,8,27,11,12,84,17,7,13,29,38,49,2,9,6,5,134,125,330,91,0]),([w1,w2,w0,w3,w16,w4,w22,w5],[3,1,8,20,11,12,27,7,21,6,29,49,17,30,34,22,4,10,53,332,98,87,84,125,333,132,118,334]),([w37,w1,w2,w0,w6,w4,w5],[86,88,1,103,18,12,9,65,23,2,21,14,48]),([w47,w2,w0,w7,w3,w4,w5],[92,111,145,19,9,22,7,8,5,6,1,11,12,10,55,40,91,150,0]),([w26,w47,w2,w0,w7,w3,w4,w5],[9,8,19,1,7,5,6,92,29,252,22,12,145,91,0])]
noncomputable def stop_G7x1:=[([w1,w2,w0,w3,w145,w4,w5],[85,86,20,84,22,10,24,2,3,5,7,17,102,100,101]),([w8,w121,w1,w2,w0,w3,w4,w5],[35,3,6,4,1,5,7,9,86,88,85,84,95]),([w8,w126,w1,w2,w0,w3,w4,w5],[26,13,12,3,6,24,5,92,131,7,98,34]),([w20,w2,w0,w6,w3,w4,w5],[86,1,4,6,11,3,391,10,141,134,19,14,5,7,23,89,91,88,189,90,0]),([w20,w2,w0,w3,w16,w4,w5],[89,86,20,3,2,6,10,21,19,27,12,13,85,17,34,4,88,90,99,125,102,156,174,0]),([w13,w32,w1,w0,w3,w4,w5],[85,86,5,6,4,87,84,3,93]),([w1,w10,w0,w3,w4,w22,w5],[84,1,12,20,4,11,6,326,8,18,15,30,19,41,9,325,327,328]),([w1,w10,w2,w0,w6,w7,w4,w5],[2,8,1,24,11,5,15,84,6,10,3,14,9,89,30,7,97,91,86,0]),([w1,w10,w2,w0,w3,w4,w51,w5],[1,8,5,2,12,15,10,26,21,6,23,94,3,14,108,30,34,25,4,95,88,84,85,0]),([w1,w10,w2,w0,w3,w4,w9,w5],[1,8,28,24,2,6,5,7,15,9,33,3,22,41,16,90,85,94,87,98,0]),([w1,w71,w2,w0,w3,w4,w9,w5],[1,8,28,24,2,33,5,6,7,15,22,9,3,16,90,85,94,84,0])]
noncomputable def stop_G7x2:=[([w198,w1,w2,w0,w3,w4,w5],[85,92,20,6,32,1,15,8,11,17,4,70,16]),([w11,w14,w1,w10,w0,w3,w4,w5],[5,6,11,2,9,4,89,31,3,86,37,26,10,16,93,85,87,84,94]),([w23,w2,w0,w7,w3,w4,w5],[85,10,84,9,19,33,1,5,7,122,91,40,98,89,0]),([w8,w1,w2,w0,w3,w4,w108,w5],[35,3,8,4,1,5,12,84,9,6,21,95,45,89,86,88])]
noncomputable def stop_G7x3:=[([w1,w30,w0,w3,w4,w18,w5],[85,106,84,2,12,8,13,11,1,4,9,3,5,93,89,0]),([w8,w1,w30,w0,w3,w4,w18,w5],[1,4,8,2,26,3,12,13,84,7,35,18,14,9,6,86,91,137,0]),([w13,w1,w2,w0,w6,w7,w4,w5],[2,1,6,7,11,3,8,84,17,10,9,86,36,85,23,115,90,0]),([w13,w1,w2,w0,w3,w4,w51,w5],[1,2,6,5,44,3,10,13,12,21,23,17,90,9,85,34,25,4,86,95,88,84]),([w13,w1,w2,w0,w3,w4,w9,w5],[1,2,6,5,7,4,13,3,17,33,90,9,85,60,16,88,87,98,0]),([w45,w1,w2,w0,w6,w7,w4,w5],[2,1,8,14,7,84,11,19,23,90,47,85,91,107,128,86,0]),([w1,w2,w0,w3,w4,w266,w5],[85,2,5,84,7,3,93,11,90,1,17,87,101]),([w45,w1,w2,w0,w3,w4,w9,w5],[1,2,7,28,8,4,22,19,90,6,85,88,47,41,16,113,109,0]),([w78,w1,w2,w0,w3,w4,w9,w5],[1,2,6,5,7,4,13,3,17,22,9,90,41,16,85,88,112,84,0])]
noncomputable def stop_G7x4:=[([w38,w19,w1,w0,w3,w4,w5],[93,86,1,84,28,4,2,9,85,3,13,8,7,89]),([w81,w19,w1,w0,w3,w4,w5],[89,84,2,5,99,9,1,28,3,93,85,94,90]),([w26,w1,w29,w2,w0,w7,w4,w5],[1,6,5,3,2,7,22,9,11,8,92,117,28,20,15,43,12,111,85,91,86,167]),([w10,w101,w0,w3,w4,w18,w5],[85,5,2,99,6,40,84,87,9,0]),([w37,w1,w10,w2,w0,w3,w4,w5],[12,1,6,24,13,2,15,26,10,25,99,3,30,34,88,91,87,94,90,0]),([w1,w96,w2,w0,w7,w4,w5],[89,91,3,2,1,20,8,10,22,15,6,28,7,97,9,57,90,99,87,85,218,84])]
noncomputable def stop_G7x5:=[([w1,w2,w0,w7,w3,w4,w77,w5],[3,1,2,8,31,7,5,19,33,6,94,17,36,13,11,4,55,10,93,85,298,86,91,104]),([w11,w1,w2,w0,w3,w4,w77,w5],[5,11,1,3,6,2,4,86,93,33,17,31,36,16,10,102,178,98,94]),([w11,w23,w2,w0,w3,w4,w5],[85,5,15,18,11,10,360,40,31,4,99,95,89,25,88,102,84,94,0]),([w8,w20,w2,w0,w3,w4,w5],[106,4,8,3,21,10,1,13,12,208,19,5,86,7,23,129,97,29,6,50,89,90,91,88,197,0]),([w1,w2,w0,w3,w16,w4,w52,w5],[2,1,3,5,6,12,9,85,86,21,19,34,4,95,84,110]),([w8,w35,w1,w2,w0,w3,w4,w5],[35,8,4,3,1,5,12,9,6,13,84,7,2,18,98,87,91]),([w1,w2,w139,w0,w7,w4,w5],[92,22,6,2,10,7,28,295,111,3,15,5,91,8,38,24,85,84,0]),([w11,w1,w2,w72,w0,w3,w4,w5],[5,11,3,6,2,9,4,8,32,31,86,61,10,16,93,135,94,85,164])]
noncomputable def stop_G7x6:=[([w1,w2,w0,w3,w4,w269,w22,w5],[3,1,8,20,27,11,69,19,21,155,159,337,338,30,9,4,101]),([w8,w1,w10,w0,w3,w4,w18,w5],[4,1,6,13,12,5,15,3,2,84,99,29,14,45,7,143,0]),([w13,w37,w1,w2,w0,w3,w4,w5],[1,6,12,2,13,7,3,10,17,25,86,93,36,34,23,91,88,98,90,87]),([w204,w1,w2,w0,w3,w4,w5],[92,106,110,3,8,7,10,91,9,6,34,5,85]),([w32,w1,w0,w3,w4,w5],[87,5,13,7,367,30,3,11,12,2,85,84,6,4,86,1,100,104,368,0]),([w1,w70,w0,w3,w4,w18,w5],[89,84,2,5,93,17,11,1,90,9,85,101,0]),([w113,w1,w2,w0,w7,w3,w4,w5],[1,2,3,10,7,5,89,248,19,85,101,4,25,91,86,0])]
noncomputable def stop_G7x7:=[([w13,w8,w19,w1,w0,w3,w4,w5],[4,1,8,2,7,5,15,84,12,3,13,6,86,14,87,99,0]),([w38,w1,w2,w0,w6,w7,w4,w5],[2,1,8,14,7,11,23,18,84,91,17,85,28,86,107,128,90,0])]
noncomputable def stop_G7x8:=[([w24,w1,w2,w0,w6,w7,w4,w5],[6,5,10,7,11,3,1,8,24,20,19,84,2,9,85,29,38,31,17,14,91,0]),([w24,w1,w2,w0,w3,w4,w9,w5],[6,20,7,33,4,13,3,5,22,94,42,24,17,87,2,16,85,84,0]),([w1,w2,w0,w3,w4,w276,w5],[93,5,12,3,38,1,2,13,7,22,9,6,25,8,4,91,18,15,16,104,101,96,292]),([w14,w1,w10,w0,w7,w3,w4,w5],[6,31,2,9,3,19,33,85,5,84,10,37,8,7,87,93,89,94]),([w14,w1,w2,w0,w6,w7,w4,w5],[8,38,7,10,20,3,2,31,11,19,6,92,310,309,32,14,23,84,107,89,0]),([w14,w1,w2,w0,w3,w4,w9,w5],[8,5,4,22,7,2,3,28,6,33,94,87,1,93,20,42,32,17,16,109,113,85,86,0]),([w1,w2,w0,w3,w150,w4,w5],[92,111,8,3,4,21,46,9,10,37,14,62,7,5,85,105,0]),([w1,w2,w0,w74,w7,w4,w5],[95,111,42,1,19,386,2,38,7,9,5,8,6,24,97,85,0]),([w1,w2,w0,w3,w4,w273,w5],[85,2,5,84,94,15,3,1,11,9,93]),([w1,w2,w0,w3,w106,w4,w5],[85,2,84,10,9,19,1,22,20,24,7,87,5,100,101,0]),([w1,w2,w0,w75,w7,w4,w5],[89,2,10,1,8,22,3,20,38,7,91,9,6,97,15,43,90,87,206,84,0]),([w1,w2,w0,w73,w7,w4,w5],[85,95,1,2,15,33,84,3,39,9,10,7,93,104,110,0]),([w1,w2,w0,w3,w146,w4,w5],[89,2,14,1,19,9,20,8,4,27,90,6,5,13,16,101,85,100,102,105,198,0]),([w1,w2,w0,w6,w4,w51,w5],[92,152,2,9,18,1,8,14,273,28,10,11,15,44,90,86,91]),([w1,w2,w0,w6,w4,w9,w5],[126,2,9,1,18,6,24,20,7,11,28,88,109,4,103,86,0]),([w1,w2,w0,w6,w7,w9,w5],[103,126,2,18,14,1,9,8,7,19,88,109,33,4,84,90,98,0]),([w26,w1,w2,w0,w6,w7,w4,w5],[1,9,8,2,24,18,11,6,7,5,117,15,43,12,91,97,109,86,184,0]),([w1,w30,w2,w0,w3,w4,w51,w5],[1,2,13,14,5,23,26,44,21,8,95,108,12,34,25,232,84,91,88,106]),([w1,w2,w0,w3,w258,w4,w5],[85,99,2,5,84,1,15,9,90,21,93,87,101]),([w26,w1,w2,w0,w3,w4,w9,w5],[1,9,8,5,7,3,6,2,88,21,4,15,55,22,117,94,250,0])]
noncomputable def stop_G7x9:=[([w1,w2,w0,w6,w7,w76,w4,w5],[1,8,2,11,7,10,18,14,5,19,103,266,89,84,23,107,86,88,0]),([w1,w2,w72,w0,w7,w3,w4,w5],[3,2,6,31,5,7,9,13,33,93,94,20,61,32,18,15,10,11,4,55,85,87,302,91,104,0]),([w1,w224,w2,w0,w3,w4,w5],[85,92,2,15,14,6,1,95,4,3,87,9,8,16,24,105]),([w1,w2,w0,w6,w3,w4,w108,w5],[1,2,3,6,4,9,24,88,8,84,95,5,86,89]),([w8,w1,w134,w2,w0,w3,w4,w5],[13,1,3,12,6,2,9,5,7,88,23,86,4,34,87,94,85,97,131]),([w1,w2,w0,w3,w4,w271,w52,w5],[3,2,1,5,6,11,85,9,19,8,12,21,34,4,95,84]),([w20,w10,w0,w3,w4,w5],[87,5,4,8,11,156,2,3,10,24,129,89,12,6,17,29,84,86,365,364,0]),([w1,w2,w0,w42,w3,w4,w18,w5],[1,7,8,2,4,3,14,17,13,27,90,30,9,6,107,16,88,10,94,157,91,0])]
noncomputable def stop_G7x10:=[([w187,w1,w2,w0,w3,w4,w5],[85,86,5,84,94,2,3,9,1,93]),([w181,w1,w2,w0,w3,w4,w5],[92,85,2,15,1,6,14,12,91,3,9,34,87,105,98]),([w1,w2,w0,w3,w149,w4,w5],[85,14,94,20,27,8,111,84,3,7,17,98,0]),([w19,w1,w2,w0,w42,w3,w4,w5],[1,2,13,4,7,11,15,14,6,27,90,3,10,9,85,36,16,157,107,88,91]),([w35,w129,w1,w2,w0,w3,w4,w5],[1,3,6,4,35,13,7,9,20,84,12,98,2,18,87]),([w45,w19,w1,w0,w3,w4,w5],[89,84,2,93,9,5,1,90,11,3,28,85,94]),([w8,w1,w2,w0,w3,w4,w22,w5],[8,4,3,1,12,20,84,106,13,17,173,11,6,7,176,91,0]),([w79,w1,w2,w0,w3,w4,w22,w5],[8,4,3,1,12,20,84,27,17,7,11,29,5,49,2,9,13,6,87,125,132,131,169,91,0]),([w32,w1,w10,w0,w3,w4,w5],[85,5,86,6,24,87,84,9,93,0])]
noncomputable def stop_G7x11:=[([w8,w35,w1,w2,w0,w3,w5],[84,7,2,8,26,10,3,1,22,12,20,21,35,4,27,31,6,23,13,15,102,98,344]),([w8,w1,w2,w0,w3,w4,w107,w5],[26,13,1,4,3,6,2,12,5,88,15,16,21,95,102,94,99]),([w8,w1,w2,w72,w0,w3,w4,w5],[13,4,3,2,6,9,5,12,24,86,33,20,31,61,18,16,93,185,102,92,84]),([w90,w2,w0,w6,w3,w4,w5],[86,1,4,6,11,29,262,10,134,141,19,14,5,7,23,89,91,88,263,90,0]),([w209,w2,w0,w3,w16,w4,w5],[92,89,20,2,19,10,8,6,21,159,85,29,17,12,24,86,253])]
noncomputable def stop_G7x12:=[([w11,w35,w1,w2,w0,w3,w4,w5],[32,8,5,3,11,15,1,6,4,20,98,10,2,9,16,135,84,139]),([w1,w2,w0,w104,w3,w4,w5],[84,95,1,18,13,4,9,12,2,6,10,31,15,5,91,102,100]),([w1,w2,w0,w3,w148,w4,w5],[84,114,4,5,12,8,1,11,6,58,17,14,23,183,101,96,182]),([w1,w2,w0,w251,w3,w4,w5],[93,95,1,86,4,14,33,2,3,9,13,16,91,87,105]),([w1,w2,w0,w253,w3,w4,w5],[92,114,110,3,8,4,10,91,9,6,16,85]),([w1,w2,w0,w254,w3,w4,w5],[84,89,2,92,1,15,91,9,4]),([w1,w2,w0,w252,w3,w4,w5],[92,85,2,3,1,14,86,4,9,16,91,87,105]),([w177,w2,w0,w6,w3,w4,w5],[84,103,18,10,4,1,13,95,9,86,20,85]),([w1,w95,w0,w3,w76,w4,w5],[84,86,103,95,58,1,17,13,4,29,5,27,10,85,89,0])]
noncomputable def stop_G7x13:=[([w115,w1,w2,w0,w3,w4,w5],[89,2,14,1,3,8,20,7,27,12,90,17,6,5,11,101,37,30,13,34,85,102,100,105,0]),([w1,w2,w0,w6,w7,w4,w9,w5],[3,1,2,24,9,5,19,7,113,109,88,112,4,98,0])]
noncomputable def stop_G7x14:=[([w35,w197,w1,w2,w0,w3,w4,w5],[1,3,6,20,11,2,15,22,27,4,32,98,10,9,16,96,84,139]),([w8,w14,w1,w10,w0,w3,w4,w5],[4,6,2,13,15,12,5,31,3,84,10,305,37,45,7,87,93,86,92]),([w36,w1,w2,w0,w6,w7,w4,w5],[3,8,79,11,20,2,10,37,46,7,97,32,9,1,18,15,130,43,91,86,381,0]),([w36,w1,w2,w0,w3,w4,w9,w5],[3,8,20,4,7,2,46,9,92,37,5,32,1,42,16,102,130,0]),([w33,w1,w2,w0,w6,w7,w4,w5],[3,6,11,7,9,8,24,20,97,10,2,18,15,127,43,99,86,392,0]),([w33,w1,w2,w0,w3,w4,w9,w5],[3,6,5,7,9,8,4,1,92,2,20,42,40,16,102,127,0]),([w20,w2,w0,w7,w3,w4,w5],[89,10,1,8,22,3,5,90,19,6,122,201,7,4,141,97,86,0]),([w58,w2,w0,w7,w3,w4,w5],[92,89,2,19,1,8,10,22,6,5,122,29,17,7,12,241,86,0]),([w133,w1,w2,w0,w3,w4,w9,w5],[3,8,20,4,7,2,46,9,92,37,5,32,1,42,16,136,0]),([w110,w1,w2,w0,w3,w4,w9,w5],[3,6,5,4,9,8,7,1,92,2,20,42,40,16,136,112,0]),([w35,w1,w2,w0,w7,w3,w4,w5],[2,1,3,8,22,5,7,84,27,9,101,18,13,6,11,96,98,91,87,139,0]),([w1,w29,w0,w7,w50,w4,w5],[89,92,2,20,27,3,1,9,85,22,361,7,63,86,84,0])]
noncomputable def stop_G7x15:=[([w8,w1,w2,w0,w3,w4,w77,w5],[13,4,1,3,2,6,7,5,86,12,17,93,33,31,36,16,10,102,98,92]),([w11,w46,w1,w2,w0,w3,w4,w5],[32,28,3,13,1,4,11,6,9,24,85,86,16,84]),([w11,w1,w2,w137,w0,w3,w4,w5],[5,11,2,3,6,1,9,4,89,99,16,84,94,87,120,86]),([w19,w1,w2,w0,w6,w7,w4,w5],[2,1,8,11,7,5,15,14,9,85,3,84,36,43,6,53,107,88,215,86,0]),([w19,w1,w2,w0,w3,w4,w9,w5],[1,2,28,4,8,7,15,5,6,22,3,33,9,60,16,90,85,109,113,98,0]),([w84,w1,w2,w0,w3,w4,w9,w5],[1,2,28,4,6,7,33,5,15,8,90,3,9,16,109,113,85,89,86,0]),([w1,w2,w0,w6,w3,w22,w5],[84,7,114,8,22,23,1,11,27,12,30,17,4,163,329,13,5,95,0]),([w1,w2,w0,w3,w4,w272,w5],[85,92,2,15,1,6,14,12,95,3,9,34,7,86,105,87]),([w8,w1,w2,w0,w3,w4,w153,w5],[13,1,3,4,2,6,7,9,92,86,16,5,85,87])]
noncomputable def stop_G7x16:=[([w46,w1,w223,w2,w0,w3,w4,w5],[1,3,6,28,32,99,24,85,11,4,9,13,16,86,84]),([w35,w1,w2,w0,w6,w3,w5],[84,7,2,1,3,31,6,4,22,11,23,9,13,98,12,27,38,18,15,5,102,343,0]),([w13,w39,w1,w2,w0,w3,w4,w5],[1,6,11,2,5,4,86,3,85,17,10,16,90,98,93,87,84]),([w13,w8,w1,w98,w0,w3,w4,w5],[6,35,4,1,5,13,7,84,86,12,3,9,14,2]),([w13,w44,w1,w2,w0,w3,w4,w5],[1,6,2,7,4,5,3,13,17,10,93,87,9,11,33,12,16,25,90,91,88,84]),([w45,w26,w1,w2,w0,w3,w4,w5],[1,11,5,8,12,2,22,19,6,90,85,94,47,41,34,117,167,111])]
noncomputable def stop_G7x17:=[([w23,w2,w0,w6,w3,w4,w5],[84,99,18,1,4,11,10,9,8,7,86,13,5,23,88,85,358,0]),([w23,w2,w0,w3,w16,w4,w5],[85,99,5,2,3,12,14,13,21,7,9,8,34,25,4,110,87,84,86,88,0]),([w39,w1,w10,w2,w0,w3,w4,w5],[5,11,1,6,4,86,15,2,9,10,89,3,14,30,16,94,87,99,84,107,0]),([w44,w1,w10,w2,w0,w3,w4,w5],[1,8,24,5,2,15,6,4,10,26,11,33,12,3,14,30,13,16,25,7,87,85,99,84,94,91,88,0]),([w1,w222,w2,w0,w3,w4,w5],[84,89,2,92,15,91,1,9,4,102]),([w1,w60,w2,w0,w6,w7,w4],[84,92,32,1,7,3,4,8,9,24,86,6,15,89,95,128]),([w37,w1,w2,w0,w3,w4,w18,w5],[1,12,8,21,2,3,14,17,13,86,30,6,34,10,53,84,91,88,90,87,93,98,94,108,158,0]),([w13,w11,w19,w1,w0,w3,w4,w5],[11,1,6,2,5,9,4,86,85,17,3,16,90,87,99,84,0]),([w1,w2,w0,w7,w3,w145,w4,w5],[1,3,22,2,10,84,17,7,85,5,90,122,97,86])]
noncomputable def stop_G7x18:=[([w1,w10,w0,w7,w3,w4,w18,w5],[2,6,1,3,9,41,19,30,85,5,8,84,29,7,89,0]),([w1,w2,w0,w6,w7,w4,w18,w5],[1,8,2,11,7,3,14,19,5,224,84,30,9,85,6,53,86,107,97,88,0]),([w13,w11,w1,w136,w0,w3,w4,w5],[6,32,11,1,4,5,86,3,85,213,9,18,90]),([w1,w2,w0,w3,w4,w9,w109,w5],[1,7,8,5,2,4,3,6,17,22,41,9,13,16,112,90,94,109,89,86,88,85,0]),([w8,w1,w2,w0,w3,w22,w5],[84,7,106,8,12,1,13,10,27,3,173,22,17,23,11,5,21,176,0]),([w1,w2,w0,w7,w3,w4,w22,w5],[3,1,8,27,20,7,84,22,17,29,5,49,2,40,9,13,11,101,316,87,125,132,91,96,0]),([w11,w1,w2,w0,w3,w4,w22,w5],[8,5,11,3,1,4,27,6,84,22,96,12,29,49,40,17,30,45,16,10,74,87,101,98,125,132,335,336,119]),([w1,w2,w0,w6,w3,w4,w107,w5],[3,1,2,6,4,9,24,88,8,18,95,16,5,99,110,397]),([w1,w29,w2,w0,w7,w4,w9,w5],[1,13,2,20,3,7,22,9,28,6,92,63,15,57,4,91,112,349,86,85,0]),([w13,w19,w1,w0,w7,w3,w4,w5],[2,1,5,7,9,19,60,36,3,84,89,26,86,0])]
noncomputable def stop_G7x19:=[([w1,w10,w0,w7,w3,w50,w4,w5],[1,6,41,10,19,2,9,85,5,8,7,94,84,3,89,0]),([w1,w2,w0,w3,w4,w18,w9,w5],[1,7,8,5,2,4,3,6,17,22,90,85,41,9,13,16,33,94,112,109,88,98,0]),([w37,w19,w1,w2,w0,w3,w4,w5],[1,8,12,2,21,15,14,26,13,99,84,3,10,36,6,34,53,88,90,108,91,87,158]),([w1,w2,w0,w6,w7,w50,w4,w5],[1,8,2,10,5,7,19,14,39,103,278,84,85,23,88,107,0]),([w8,w23,w2,w0,w3,w4,w5],[84,7,35,1,26,3,8,10,12,13,4,5,6,99,31,23,15,21,102,85,91,359,0]),([w11,w20,w2,w0,w3,w4,w5],[89,2,5,11,3,13,10,120,90,6,17,4,25,85,45,16,110,156,174,86,88,0])]
noncomputable def stop_G7x20:=[([w122,w1,w2,w0,w6,w3,w4],[84,103,18,4,1,10,86,88,9,5,91,85]),([w46,w1,w2,w0,w7,w4,w5],[85,2,20,27,1,3,6,28,11,7,9,42,8,24,15,43,97,403,84,112,117,86,0]),([w122,w1,w2,w0,w3,w4],[84,94,3,10,85,2,9,5,1,96,98]),([w1,w10,w2,w0,w42,w3,w4,w5],[1,8,24,2,4,10,15,26,13,25,6,88,91,3,30,16,7,90,94,0])]
noncomputable def stop_G7x21:=[([w1,w2,w0,w6,w3,w148,w4,w5],[3,1,8,7,84,17,14,4,12,13,183,134,182,5,91]),([w1,w2,w0,w3,w4,w270,w5],[85,20,94,14,6,146,13,5,11,3,7,25,17,12,34,91,104]),([w120,w1,w2,w0,w6,w4,w5],[84,99,95,1,13,4,3,11,5,10,86,9,91,85]),([w124,w1,w2,w0,w6,w4,w5],[86,95,4,18,97,48,6,9,11,10,5,21,13,32,2,14,84,102]),([w38,w119,w1,w0,w3,w4,w5],[84,86,1,4,95,103,9,13,89,28,18,10,0]),([w195,w1,w2,w0,w3,w4,w5],[98,1,18,4,5,2,11,8,9,31,7,319,12,14,15,320,20,25,23,100,321,102,121,96,101]),([w127,w1,w2,w0,w6,w4,w5],[84,2,1,12,18,11,4,9,6,10,21,91,8,31,15,23,43,5,102,322]),([w46,w1,w2,w0,w3,w4,w52,w5],[1,2,3,28,4,13,7,9,84,8,86,93]),([w1,w2,w0,w3,w50,w4,w9,w5],[1,8,7,5,2,19,22,88,6,85,90,47,63,41,112,21,245,94,0])]
noncomputable def stop_G7x22:=[([w1,w2,w0,w3,w256,w4,w5],[92,111,99,3,78,23,38,9,5,14,7,116,105]),([w1,w96,w2,w0,w6,w4,w5],[86,95,1,4,11,99,3,28,84,9,10,2,13,12,57,14,16,87]),([w38,w39,w1,w2,w0,w3,w4,w5],[1,11,10,13,2,18,4,86,14,32,85,28,17,16,25,95,107,154,84,0])]
noncomputable def stop_G7x23:=[([w79,w1,w2,w0,w3,w4,w5],[84,2,12,9,4,6,10,1,5,18,91,13,31,15,23,26,11,102,100,96,101,169]),([w129,w1,w2,w0,w3,w4,w5],[84,95,13,1,18,4,9,12,2,6,10,31,87,15,20,100,91,98]),([w8,w24,w1,w2,w0,w6,w4,w5],[4,6,1,3,12,84,21,8,7,11,14,56,54,2,9,29,20,31,17,91,98,0]),([w87,w1,w2,w0,w3,w4,w5],[84,7,1,35,20,26,3,4,6,10,21,8,12,31,23,19,102,100,101,96,290,0]),([w8,w87,w1,w2,w0,w3,w4,w5],[1,26,8,4,3,35,7,20,84,13,12,6,5,10,0]),([w26,w24,w1,w2,w0,w3,w4,w5],[6,20,7,22,8,12,3,11,5,42,94,87,2,33,17,34,85,98,0]),([w8,w176,w1,w2,w0,w3,w4,w5],[2,26,13,4,3,6,7,35,10,12,31,5,86,33,16,50,104]),([w8,w14,w1,w30,w0,w3,w4,w5],[4,8,2,26,31,35,13,7,14,12,3,84,91,86,9,6,137,92]),([w8,w1,w2,w0,w74,w4,w5],[95,106,4,13,26,18,5,48,97,6,21,10,14,38,82]),([w11,w1,w2,w0,w3,w4,w52,w5],[32,15,5,11,6,3,1,8,4,85,95,9,16,84,86]),([w156,w1,w2,w0,w3,w4,w52,w5],[32,15,11,5,6,3,1,8,4,85,95,12,9,16,84]),([w11,w1,w2,w0,w3,w4,w152,w5],[32,5,3,39,6,1,4,9,86,2,89,18,16,84]),([w1,w2,w0,w7,w3,w106,w4,w5],[2,1,15,8,10,22,19,84,7,85,9,5]),([w8,w1,w2,w0,w75,w4,w5],[95,106,13,4,31,12,3,9,38,21,84,6,1,2,16,97]),([w8,w1,w2,w0,w73,w4,w5],[84,95,86,1,39,4,18,12,6,9,35,8,31,10,5,21,93]),([w8,w1,w30,w2,w0,w6,w4,w5],[12,2,13,1,26,4,84,8,7,5,14,56,11,269,91,86]),([w44,w1,w2,w0,w6,w4,w5],[103,18,10,4,1,8,2,9,7,11,14,88,257,28,12,86,109,271,97,96,90]),([w39,w1,w2,w0,w6,w7,w4],[103,107,18,2,15,1,8,4,14,7,275,32,23,86,88,84,90,0]),([w1,w2,w0,w6,w9,w5],[126,2,9,1,18,6,20,10,103,24,33,4,109,88,7,86,0]),([w26,w1,w2,w0,w6,w7,w5],[103,283,14,2,18,1,9,8,24,10,11,184,88,33,12,86,109,90,0]),([w80,w1,w98,w0,w3,w4,w5],[84,106,4,13,95,3,103,26,6,12,27,89,86,143,0]),([w8,w132,w2,w0,w3,w4,w5],[103,12,13,18,106,10,5,95,9,14,6,4,129,21,16,50,86,100,89,0]),([w111,w1,w30,w0,w3,w4,w5],[84,103,12,2,13,9,10,1,3,4,95,11,89,6,93,0]),([w44,w1,w30,w2,w0,w3,w4,w5],[1,13,2,7,4,26,14,25,8,5,91,93,11,33,12,16,106,89,84,88,231]),([w1,w135,w0,w3,w4,w5],[85,94,84,2,5,3,1,11,87,8,105,93]),([w8,w208,w2,w0,w3,w4,w5],[103,186,26,14,106,13,3,88,4,11,6,16,91,100]),([w8,w1,w228,w0,w3,w4,w5],[103,179,106,13,3,88,9,6,4,16,91,94,85,86]),([w8,w1,w135,w0,w3,w4,w5],[84,103,12,3,10,1,88,9,35,4,11,15,8,6,91,87,85]),([w8,w1,w2,w0,w42,w4,w5],[103,152,26,2,14,13,1,4,88,3,11,10,235,94,90]),([w1,w2,w0,w7,w3,w151,w4,w5],[1,2,15,10,19,7,5,89,247,90,9,85,12,25,98,91,0]),([w26,w212,w2,w0,w3,w4,w5],[92,86,1,29,5,9,2,6,12,11,75,48,22,110,102,93]),([w26,w47,w2,w0,w3,w4,w5],[99,29,6,5,40,11,1,12,22,145,92,86,251,15,150,135])]
noncomputable def stop_G7x24:=[([w11,w1,w10,w0,w3,w4,w18,w5],[5,11,2,6,4,9,1,89,3,99,85,29,16,87,84,0]),([w157,w1,w2,w0,w3,w4,w22,w5],[8,5,11,3,1,4,27,155,120,339,340,12,30,9,87,135,101]),([w175,w1,w2,w0,w3,w4,w5],[93,95,20,15,6,33,3,8,4,131,91,9,16,98,87,105,104]),([w13,w1,w2,w0,w42,w3,w4,w5],[1,2,6,7,4,13,3,17,10,25,88,91,9,36,16,90])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4)) (BL stop_G7x5))) (BN (BN (BN (BL stop_G7x6) (BN (BL stop_G7x7) (BL stop_G7x8))) (BL stop_G7x9)) (BL stop_G7x10))) (BN (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))) (BN (BL stop_G7x15) (BN (BL stop_G7x16) (BL stop_G7x17)))) (BN (BN (BN (BL stop_G7x18) (BL stop_G7x19)) (BL stop_G7x20)) (BN (BL stop_G7x21) (BN (BN (BL stop_G7x22) (BL stop_G7x23)) (BL stop_G7x24))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4)) (LL stop_B stop_W stop_I6 stop_C7x5))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8))) (LL stop_B stop_W stop_I6 stop_C7x9)) (LL stop_B stop_W stop_I6 stop_C7x10))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14))) (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LL stop_B stop_W stop_I6 stop_C7x17)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19)) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)) (LL stop_B stop_W stop_I6 stop_C7x24))))))
noncomputable def stop_G8x0:=[([w24,w1,w2,w0,w7,w3,w4,w5],[85,94,5,27,111,84,7,8,3,22,2,10,17,100,0]),([w14,w1,w2,w0,w7,w3,w4,w5],[92,89,2,19,8,31,20,7,14,22,313,3,96,93,122,84,94,86,0]),([w1,w2,w0,w144,w3,w4,w5],[88,107,2,9,1,19,5,94,172,10,86,11,12,21,22,4,90,87,85,117]),([w8,w11,w1,w2,w0,w3,w4,w5],[92,108,35,15,14,26,32,5,13,3,95,1,10,239,11,12,4,104,90,85,106,84,0]),([w26,w1,w2,w0,w7,w3,w4,w5],[88,117,9,2,3,1,8,94,6,33,5,19,90,180,7,12,85,112,86,0]),([w37,w1,w2,w0,w3,w4,w5],[92,108,2,9,14,1,8,3,12,10,7,158,28,21,88,85,87,101,0])]
noncomputable def stop_G8x1:=[([w46,w1,w2,w0,w3,w4,w5],[123,6,2,7,1,3,93,4,401,400,15,28,42,99,27,85,11,144,101,0]),([w185,w1,w2,w0,w3,w4,w5],[85,94,15,2,14,5,88,9,362,3,1,24,11,96,84]),([w121,w1,w2,w0,w3,w4,w5],[89,5,3,2,1,6,12,11,92,9,4,8,51,7,99,16,102,0]),([w194,w1,w2,w0,w3,w4,w5],[88,87,175,5,15,11,3,8,6,94,4,9,16,105]),([w126,w1,w2,w0,w3,w4,w5],[110,87,8,3,7,5,11,6,24,59,88,2,9,34,12,100,98,0]),([w1,w2,w137,w0,w3,w4,w5],[84,87,11,5,24,2,8,1,25,6,12,3,9,89,100,101,351,98,0]),([w1,w2,w229,w0,w3,w4,w5],[89,94,88,3,14,9,6,87,4,8,16,11,5,96,105]),([w33,w8,w1,w2,w0,w3,w4,w5],[106,8,7,97,3,26,10,393,12,5,4,13,23,2,99,15,21,6,94,127,108,88,394,0])]
noncomputable def stop_G8x2:=[([w1,w2,w0,w3,w4,w267,w5],[85,94,19,2,14,5,88,9,1,8,6,52,7,96,105,86,84]),([w1,w2,w0,w3,w4,w108,w5],[89,2,3,20,6,1,4,11,92,9,12,8,51,24,193,16,94,0]),([w1,w220,w2,w0,w3,w4,w5],[92,85,15,2,8,14,44,7,11,28,87,9,6,52,100]),([w1,w2,w0,w144,w6,w3,w4,w5],[86,107,103,1,19,12,2,9,172,88,4,5,171,0]),([w11,w1,w2,w0,w6,w3,w4,w5],[92,15,107,2,18,1,284,10,95,32,14,4,11,5,24,86,97,84,117,90,85,0]),([w11,w1,w70,w2,w0,w3,w4,w5],[85,94,14,2,5,15,11,8,88,32,4,90,12,1,66,6,16,96,87,84,119]),([w20,w2,w0,w3,w4,w5],[87,4,374,10,11,1,2,5,7,3,8,141,89,19,6,375,0]),([w8,w1,w2,w0,w3,w4,w18,w5],[106,4,8,1,3,12,222,21,35,51,84,13,19,5,14,7,86,97,2,30,9,6,64,89,90,108,221,91,88,0]),([w1,w29,w2,w0,w7,w4,w5],[85,27,2,6,20,3,1,7,11,28,92,10,9,22,24,96,347,15,97,111,94,87,0]),([w11,w1,w10,w2,w0,w3,w4,w5],[85,5,2,11,15,24,373,1,10,4,32,26,31,25,99,89,3,30,87,84,94,96,120,88,95,0]),([w35,w1,w2,w0,w3,w4,w5],[87,4,342,11,20,7,1,2,3,6,13,9,27,341,84,98,18,101,139,0]),([w196,w1,w2,w0,w3,w4,w5],[85,88,2,19,5,14,87,1,345,11,7,96])]
noncomputable def stop_G8x3:=[([w11,w1,w29,w2,w0,w3,w4,w5],[85,92,35,15,6,28,11,13,27,4,1,12,3,9,16,24,87,97,84,89,96,0]),([w1,w10,w0,w3,w4,w18,w5],[87,5,11,4,161,1,30,3,85,24,12,6,2,9,13,84,17,29,15,98,89,369,0]),([w13,w11,w1,w2,w0,w3,w4,w5],[85,2,5,39,8,3,1,24,6,10,32,4,31,25,87,214,94,9,86,37,18,36,96,90,93,84,120,88,95,0]),([w11,w24,w1,w2,w0,w3,w4,w5],[85,92,5,6,11,27,4,138,8,3,12,2,17,16,100,84,96,0]),([w11,w14,w1,w2,w0,w3,w4,w5],[92,89,2,5,11,8,31,3,4,14,93,38,120,17,45,6,16,148,85,86,96,119,0]),([w8,w36,w1,w2,w0,w3,w4,w5],[106,4,46,97,3,13,12,26,5,10,382,37,21,23,98,1,15,94,130,108,88,383]),([w8,w92,w1,w2,w0,w3,w4,w5],[95,106,108,26,5,59,97,3,15,14,12,110,11,21,6,8,34,101,133,0]),([w13,w1,w2,w0,w7,w3,w4,w5],[85,2,84,10,37,1,7,33,20,8,19,6,24,9,90,5,17,36,97,87,93,86,122,101,0]),([w45,w1,w2,w0,w7,w3,w4,w5],[85,88,2,19,8,1,5,22,94,84,7,90,47,10,96,128,87,0])]
noncomputable def stop_G8x4:=[([w1,w29,w2,w0,w3,w4,w52,w5],[84,44,35,85,3,9,93,11,28,8,13,7,2,1,27,18,5,54,4,144,0]),([w1,w2,w0,w3,w4,w52,w5],[115,2,6,1,9,93,12,8,20,4,3,143,11,399,15,85,27,398,101,0]),([w1,w2,w0,w3,w4,w152,w5],[84,87,7,8,2,5,39,25,3,1,6,4,9,89,18,350,86,101,0]),([w1,w2,w0,w6,w7,w4,w5],[107,2,9,1,19,6,20,14,103,11,24,97,10,128,7,85,86,0]),([w1,w2,w0,w3,w4,w51,w5],[94,108,2,9,88,1,3,170,10,15,90,28,12,4,87,85,0]),([w8,w1,w2,w0,w3,w4,w51,w5],[92,108,35,15,1,26,14,5,13,10,95,3,170,12,90,106,84,91,0]),([w1,w2,w0,w3,w4,w9,w5],[112,2,9,1,177,3,6,24,94,20,42,7,168,33,87,4,28,85,0])]
noncomputable def stop_G8x5:=[([w46,w1,w29,w2,w0,w3,w4,w5],[84,44,35,85,1,3,9,28,11,4,93,8,13,26,27,54,7,86,115,0]),([w36,w1,w2,w0,w6,w3,w4,w5],[86,97,4,3,46,32,379,10,11,37,2,18,15,1,56,5,7,23,380,107,88,102,130,94,0]),([w36,w1,w2,w0,w3,w16,w4,w5],[92,86,19,21,20,9,46,32,2,37,10,48,12,96,1,14,23,4,68,153,140,118,100,102]),([w33,w1,w2,w0,w6,w3,w4,w5],[99,114,4,18,6,97,390,11,10,7,15,5,23,376,98,127,94,0]),([w33,w1,w2,w0,w3,w16,w4,w5],[92,146,99,19,21,5,9,6,12,48,396,10,14,4,68,151,142,98]),([w92,w1,w2,w0,w6,w3,w4,w5],[95,114,59,38,15,48,97,18,14,24,9,6,110,1,99,5,124,121,96,88,0]),([w11,w64,w1,w2,w0,w3,w4,w5],[89,92,5,2,15,39,6,1,25,4,3,9,14,16,84,86,96,87,97,119,85,0]),([w1,w134,w2,w0,w3,w4,w5],[85,87,5,12,2,8,24,6,11,1,3,9,88,23,34,100,98,0]),([w193,w1,w2,w0,w3,w4,w5],[110,88,3,10,87,8,7,12,9,6,34,38,21,104]),([w1,w2,w0,w6,w3,w4,w18,w5],[86,1,4,11,6,2,3,190,14,115,12,163,19,30,51,188,5,7,84,99,87,134,97,89,90,88,107,0]),([w1,w2,w0,w3,w16,w4,w18,w5],[89,86,1,12,20,3,2,6,21,27,17,14,13,11,99,19,30,34,4,85,93,87,159,94,90,161,96,118,84,95,88,0])]
noncomputable def stop_G8x6:=[([w189,w1,w2,w0,w3,w4,w5],[85,94,2,15,14,5,88,9,3,1,8,6,52,44,11,96,105,84]),([w8,w19,w1,w2,w0,w3,w4,w5],[106,4,8,28,1,35,187,12,15,51,26,84,13,5,14,7,99,3,2,36,6,64,89,90,108,91,88,196,0]),([w8,w85,w1,w2,w0,w3,w4,w5],[92,108,106,3,6,13,28,23,7,95,1,9,85,52,5,86,133,84,0]),([w1,w10,w2,w0,w7,w3,w4,w5],[85,2,20,10,6,1,9,33,84,24,7,8,87,5,3,15,30,97,93,101,89,98,122,0]),([w19,w1,w2,w0,w6,w3,w4,w5],[86,1,4,11,6,2,15,123,223,14,99,3,9,36,89,51,5,7,84,107,88,226,90,0]),([w19,w1,w2,w0,w3,w16,w4,w5],[89,99,1,28,2,13,12,15,26,14,5,3,96,88,36,8,34,27,4,118,95,85,90,147,84,0]),([w85,w1,w2,w0,w6,w3,w4,w5],[92,86,1,11,23,2,3,9,7,85,14,84,15,77,52,5,44,121,95,124,87,192]),([w13,w19,w1,w0,w3,w4,w5],[87,4,147,5,7,1,2,11,15,6,85,26,3,13,36,84,86,17,207,0]),([w1,w2,w0,w3,w4,w22,w5],[87,4,324,11,5,3,12,8,27,125,155,84,132,7,17,30,101,0])]
noncomputable def stop_G8x7:=[([w1,w2,w0,w3,w4,w268,w5],[94,181,87,11,88,19,9,8,5,6,83,387,105]),([w1,w2,w0,w3,w4,w107,w5],[110,87,4,11,8,3,59,5,12,6,88,9,2,1,16,24,0]),([w179,w1,w2,w0,w3,w4,w5],[84,92,7,3,10,2,8,89,1,9,39,21,101]),([w203,w1,w2,w0,w6,w3,w4,w5],[99,95,58,4,191,32,86,11,97,10,1,29,20,272,102,91,0]),([w161,w1,w2,w0,w6,w3,w4,w5],[99,114,4,18,6,97,258,11,10,15,20,7,259,260,98,92,103]),([w1,w2,w72,w0,w3,w4,w5],[93,5,24,2,8,9,11,3,6,31,33,300,87,98,16,303,100,101,164,0]),([w1,w2,w235,w0,w3,w4,w5],[89,94,88,3,14,9,6,87,11,8,16,5,93,96,105])]
noncomputable def stop_G8x8:=[([w1,w29,w2,w0,w3,w16,w4,w5],[92,85,35,15,6,11,28,1,13,27,12,3,9,34,7,4,86,87,96,84,0]),([w1,w95,w2,w0,w6,w3,w4,w5],[84,103,86,1,4,95,3,9,11,18,13,10,28,123,107,97,124,85,0]),([w38,w1,w2,w0,w6,w3,w4,w5],[84,86,11,1,4,14,6,2,18,13,114,17,267,28,7,23,103,124,93,99,85,0]),([w81,w1,w2,w0,w3,w16,w4,w5],[85,86,14,12,94,2,1,21,88,19,47,8,34,4,96,118,87,84])]
noncomputable def stop_G8x9:=[([w24,w1,w2,w0,w6,w3,w4,w5],[84,7,114,8,4,1,11,23,288,3,14,289,2,17,13,5,98,85,94,104,107,88,0]),([w24,w1,w2,w0,w3,w16,w4,w5],[85,92,5,6,146,8,7,27,3,21,11,2,17,12,34,4,100,98,84,0]),([w14,w1,w2,w0,w6,w3,w4,w5],[86,4,38,6,10,3,32,307,149,31,2,19,92,12,131,93,72,11,14,7,23,84,107,308,85,0]),([w14,w1,w2,w0,w3,w16,w4,w5],[89,92,2,20,3,86,31,21,12,14,38,93,17,34,4,96,85,118,102,148]),([w1,w2,w0,w74,w3,w4,w5],[97,87,4,151,7,3,10,38,127,142,18,95,9,101,0]),([w23,w10,w2,w0,w3,w4,w5],[93,5,84,40,85,15,10,8,87,6,2,3,9,98,100]),([w1,w2,w0,w75,w3,w4,w5],[87,4,115,8,202,7,2,1,14,3,15,89,13,6,95,71,101,84,210,0]),([w1,w2,w0,w73,w3,w4,w5],[84,7,2,10,9,6,18,1,39,93,13,4,114,85,15,203,95,104,105,101,0]),([w39,w1,w2,w0,w6,w3,w4,w5],[92,107,2,15,18,1,154,23,32,95,14,4,5,86,84,90,0]),([w8,w1,w2,w0,w3,w16,w4,w5],[92,108,35,3,26,1,5,13,14,95,19,10,238,12,4,86,85,112,106,84,104]),([w1,w2,w0,w42,w3,w4,w5],[92,107,2,9,1,14,8,3,4,10,7,157,11,39,85,87,101,0])]
noncomputable def stop_G8x10:=[([w45,w1,w2,w0,w3,w4,w5],[85,14,2,5,84,7,93,8,19,1,47,11,4,101,116,105,0]),([w24,w1,w10,w0,w3,w4,w5],[85,5,84,87,9,31,8,4,6,301,2,30,15,45,3,11,12,0]),([w14,w1,w10,w0,w3,w4,w5],[93,5,8,10,87,7,4,6,85,3,25,86,304,37,15,2,45,84,100,92,89,0]),([w1,w2,w230,w0,w3,w4,w5],[89,84,94,10,87,5,3,4,9,39,96,88,105]),([w64,w1,w2,w0,w3,w16,w4,w5],[92,89,2,1,5,86,25,12,3,21,84,9,14,34,4,118,96,85]),([w159,w1,w2,w0,w3,w4,w5],[85,88,2,5,93,39,3,9,1,8,15,7,84,45,89,102,100,105,116]),([w119,w1,w2,w0,w6,w3,w4,w5],[86,1,4,95,268,103,3,9,11,18,84,10,5,73,89,121,0]),([w11,w1,w2,w0,w3,w16,w4],[94,96,88,3,10,9,11,1,86,12,24,4,255,7,5,90])]
noncomputable def stop_G8x11:=[([w1,w2,w0,w3,w4,w77,w5],[93,1,2,5,7,13,11,3,4,6,31,33,87,297,299,17,9,16,86,178,101,0]),([w1,w219,w2,w0,w3,w4,w5],[85,94,84,3,2,5,9,1,22,11,19,44,15,102,100,105,116,89,93,0]),([w8,w1,w10,w2,w0,w3,w4,w5],[84,24,2,8,26,1,12,20,10,28,35,6,15,99,13,31,23,123,3,30,87,85,97,131,108,88,371,0]),([w8,w1,w60,w2,w0,w3,w4,w5],[84,92,32,51,9,108,5,95,21,89,11,1,7,3,4,87,133,0]),([w13,w8,w1,w2,w0,w3,w4,w5],[84,7,2,6,13,3,12,31,23,5,35,1,106,17,4,97,9,86,37,36,19,21,85,93,87,108,88,212,0]),([w1,w2,w0,w3,w4,w274,w5],[89,94,88,3,14,9,6,87,12,8,34,11,5,96,105]),([w1,w2,w0,w3,w4,w153,w5],[85,87,4,5,2,8,39,7,6,1,3,9,88,23,16,86,0]),([w1,w2,w0,w7,w3,w4,w18,w5],[89,2,14,1,8,3,22,20,19,7,90,205,5,115,37,30,9,97,96,101,84,93,87,122,86,0]),([w11,w1,w2,w0,w3,w4,w18,w5],[89,11,5,2,8,3,1,14,4,90,27,32,6,17,94,96,37,30,9,45,13,16,85,87,93,161,84,86,120,119,95,88,0]),([w1,w2,w0,w7,w3,w50,w4,w5],[89,88,10,19,2,1,94,244,7,22,96,5,84,86,0]),([w1,w2,w0,w3,w16,w4,w275,w5],[89,94,19,2,11,10,8,21,1,88,254,12,86,24,96,85,0]),([w1,w70,w2,w0,w3,w4,w5],[85,2,5,14,84,24,93,8,15,1,66,11,12,96,94,105,87,0])]
noncomputable def stop_G8x12:=[([w19,w1,w2,w0,w7,w3,w4,w5],[89,1,2,14,13,15,22,5,7,90,26,6,111,123,3,36,199,96,101,85,98,0]),([w11,w19,w1,w2,w0,w3,w4,w5],[89,1,28,13,32,11,9,4,138,14,90,6,15,27,85,3,26,36,16,99,147,84,119,96,88,95,0]),([w10,w2,w101,w0,w3,w4,w5],[93,84,5,40,2,85,8,15,10,6,87,29,9,30,99,0]),([w1,w60,w2,w0,w7,w3,w4],[84,94,32,22,5,1,7,9,96,24,3,4,12,10,97,87,128,88,0]),([w11,w1,w2,w136,w0,w3,w4,w5],[89,94,11,10,15,88,225,32,1,28,4,96,85,86,0]),([w23,w2,w0,w3,w4,w5],[87,4,356,11,1,2,5,7,3,8,14,85,6,84,18,15,13,357,0]),([w1,w10,w2,w0,w6,w3,w4,w5],[84,99,24,6,2,1,15,11,9,4,10,97,3,14,30,13,5,23,87,85,86,107,88,370,0]),([w1,w10,w2,w0,w3,w16,w4,w5],[85,99,6,5,2,1,15,9,12,21,25,94,3,30,13,34,10,7,4,96,84,86,88,95,90,87,0]),([w1,w60,w2,w0,w6,w3,w4,w5],[92,84,32,51,3,6,4,95,11,1,39,9,89,86,15,45,5,124,121,0])]
noncomputable def stop_G8x13:=[([w120,w1,w2,w0,w3,w4,w5],[84,7,2,10,3,26,1,6,13,85,20,4,93,106,15,95,104,101,346,0]),([w1,w2,w0,w6,w3,w16,w4,w5],[86,88,1,19,9,2,48,7,99,14,10,96,95,5,23,4,53,118,124,121,104,0]),([w1,w2,w139,w0,w3,w4,w5],[93,14,149,8,9,12,2,38,3,4,296,13,25,6,7,92,16,28,102,148,0]),([w124,w1,w2,w0,w3,w4,w5],[97,87,140,4,3,12,5,13,14,130,9,6,18,95,16,7,101,153,0]),([w127,w1,w2,w0,w3,w4,w5],[84,7,2,10,3,8,102,18,1,9,5,4,323,318,95,105,101,0]),([w33,w11,w1,w2,w0,w3,w4,w5],[92,138,38,15,5,8,4,3,6,9,10,14,62,100,2,23,67,96,151,142,99,119,135]),([w1,w2,w0,w6,w3,w76,w4,w5],[86,1,4,11,6,2,10,18,265,114,115,12,19,121,5,7,23,103,97,89,85,90,88,107,0]),([w36,w1,w2,w0,w7,w3,w4,w5],[111,94,19,42,46,5,7,9,14,97,384,37,1,8,24,96,140,130,98,0]),([w33,w1,w2,w0,w7,w3,w4,w5],[111,94,19,42,8,9,7,14,97,395,2,5,6,24,142,127,99,0])]
noncomputable def stop_G8x14:=[([w1,w95,w2,w0,w3,w4,w5],[84,85,2,7,3,26,10,93,13,1,18,5,27,8,28,4,144,102,98,100,105,96,0]),([w1,w225,w2,w0,w3,w4,w5],[85,94,84,3,2,21,9,1,19,24,15,8,10,89,102,100,105,116,88,93,98]),([w1,w96,w2,w0,w3,w4,w5],[87,4,123,8,10,216,2,12,1,3,89,35,13,15,65,95,6,7,101,84,217,0]),([w38,w1,w2,w0,w3,w4,w5],[85,2,14,84,7,39,8,93,18,3,1,17,13,28,4,116,105,104,87,0]),([w81,w1,w2,w0,w3,w4,w5],[85,5,2,14,84,7,93,8,19,1,47,4,96,101,105,87,86,0])]
noncomputable def stop_G8x15:=[([w8,w24,w1,w2,w0,w3,w4,w5],[84,7,106,8,1,5,10,12,13,4,3,165,17,23,11,2,6,21,85,94,91,108,88,291,0]),([w8,w14,w1,w2,w0,w3,w4,w5],[106,4,8,28,31,311,3,12,35,92,32,5,13,7,23,86,93,72,19,6,50,91,89,108,84,165,312,0]),([w11,w36,w1,w2,w0,w3,w4,w5],[92,138,5,15,11,4,46,37,8,9,10,14,62,385,1,67,153,140,98,120,89,119]),([w80,w1,w2,w0,w3,w4,w5],[84,85,44,2,5,93,3,9,10,26,39,27,1,11,4,116,105,102,100,115]),([w8,w1,w2,w0,w6,w4,w5],[270,35,26,1,4,12,18,86,71,20,14,97,6,152,95,10,28,274,15,103,99,0]),([w39,w1,w2,w0,w3,w4,w5],[88,107,15,2,94,3,10,154,1,5,90,11,12,4,87,100,85,0]),([w158,w8,w1,w2,w0,w3,w4,w5],[95,106,13,69,26,97,3,6,4,285,35,11,1,16,91,0]),([w8,w207,w1,w2,w0,w3,w4,w5],[103,106,12,13,26,5,3,14,242,4,97,186,11,6,16,91,92,228]),([w80,w8,w1,w2,w0,w3,w4,w5],[84,103,44,13,35,95,18,1,9,6,4,26,115,11,0]),([w8,w1,w2,w98,w0,w3,w4,w5],[106,4,13,28,10,35,1,6,26,12,84,5,179,91,86,229,16,50,90,230,104,88,0]),([w111,w8,w1,w2,w0,w3,w4,w5],[103,12,106,13,18,10,5,95,84,9,6,4,26,35,21,16,50,108,86,97,133,89,0]),([w1,w30,w2,w0,w3,w4,w5],[85,2,5,14,84,7,93,8,26,1,3,11,4,137,105,104,87,0]),([w8,w1,w30,w2,w0,w3,w4,w5],[84,7,2,13,14,26,1,12,5,8,35,28,4,106,233,103,137,11,93,97,88,0]),([w44,w1,w2,w0,w3,w4,w5],[88,108,2,9,94,3,10,234,1,90,87,11,22,12,28,4,100,85,112,0]),([w44,w8,w1,w2,w0,w3,w4,w5],[103,108,35,26,14,13,1,88,10,3,4,236,12,91,177,97,106,84,90,0]),([w1,w2,w0,w7,w3,w4,w9,w5],[88,112,2,9,1,19,5,33,168,94,90,7,4,85,117,0]),([w26,w1,w2,w0,w3,w4,w5],[117,9,2,5,3,171,6,99,1,24,42,33,11,12,94,87,86,180,85,100,0])]
noncomputable def stop_G8x16:=[([w13,w1,w10,w0,w3,w4,w5],[85,84,2,5,93,15,26,3,10,87,29,1,6,8,45,4,99]),([w13,w1,w2,w0,w6,w3,w4,w5],[84,86,11,1,4,6,2,31,3,12,17,13,23,36,5,7,115,99,93,87,209,85,0]),([w13,w1,w2,w0,w3,w16,w4,w5],[85,86,20,12,6,1,2,21,31,3,13,25,7,17,36,34,4,89,87,84,98,93,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BN (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5)) (BL stop_G8x6))) (BN (BN (BN (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BL stop_G8x9))) (BL stop_G8x10)) (BL stop_G8x11)) (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BN (BN (BL stop_G8x14) (BL stop_G8x15)) (BL stop_G8x16))))))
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
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5)) (LL stop_B stop_W stop_I7 stop_C8x6))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9))) (LL stop_B stop_W stop_I7 stop_C8x10)) (LL stop_B stop_W stop_I7 stop_C8x11)) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)) (LL stop_B stop_W stop_I7 stop_C8x16))))))
noncomputable def stop_G9x0:=[([w19,w1,w2,w0,w3,w4,w5],[87,28,4,219,1,2,7,15,14,8,123,11,5,6,89,3,10,9,36,160,96,220,0]),([w85,w1,w2,w0,w3,w4,w5],[87,96,2,5,11,1,23,8,9,7,88,14,4,3,6,52,44,24,105,104,0]),([w36,w1,w2,w0,w3,w4,w5],[87,4,5,11,377,37,7,18,8,14,100,15,97,6,175,1,378,0]),([w33,w1,w2,w0,w3,w4,w5],[87,38,7,8,9,388,4,3,5,14,97,100,181,6,2,389,0]),([w92,w1,w2,w0,w3,w4,w5],[87,96,9,5,22,14,18,8,12,15,21,100,11,24,97,6,34,105,0]),([w1,w2,w0,w3,w4,w18,w5],[87,4,11,200,1,5,3,7,2,8,14,115,6,12,89,30,9,19,10,195,100,162,96,0]),([w1,w2,w0,w7,w3,w4,w5],[96,2,9,14,1,19,20,22,6,97,24,94,10,104,240,87,7,0]),([w11,w1,w2,w0,w3,w4,w5],[96,5,2,3,11,15,92,14,1,24,119,32,4,10,87,12,100,104,0])]
noncomputable def stop_G9x1:=[([w64,w1,w2,w0,w3,w4,w5],[87,4,25,352,1,2,104,39,3,5,12,15,8,89,11,6,96,353,0]),([w13,w1,w2,w0,w3,w4,w5],[1,2,6,93,39,7,3,5,8,4,87,204,10,19,84,85,37,9,162,36,100,104,96,160,0]),([w1,w29,w2,w0,w3,w4,w5],[1,405,10,4,104,35,44,3,27,85,8,15,87,28,97,13,11,404,7,96,0]),([w1,w10,w2,w0,w3,w4,w5],[1,363,11,4,5,2,24,10,15,87,93,8,26,6,12,84,85,100,3,160,30,104,96,162,0]),([w1,w60,w2,w0,w3,w4,w5],[96,2,5,10,22,9,8,1,87,18,93,32,21,4,194,11,89,12,100,104,88,0]),([w24,w1,w2,w0,w3,w4,w5],[87,8,5,27,7,11,317,17,4,100,10,85,287,2,3,19,84,104,96,0]),([w14,w1,w2,w0,w3,w4,w5],[87,38,31,4,306,5,3,7,8,149,100,89,1,19,256,96,0]),([w8,w1,w2,w0,w3,w4,w5],[1,133,3,4,26,104,35,12,10,8,108,20,28,97,7,13,6,14,87,11,237,0]),([w1,w2,w0,w6,w3,w4,w5],[1,2,3,124,12,104,10,4,15,6,97,11,18,107,7,14,261,87,38,39,5,0]),([w1,w2,w0,w3,w16,w4,w5],[96,2,20,9,1,19,14,92,6,21,11,12,7,10,118,87,4,100,104,0]),([w25,w1,w2,w0,w3,w4,w5],[97,87,10,3,8,315,4,11,20,12,15,23,100,6,92,331,104,314])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w1,w2,w0,w3,w4,w5],[1,2,3,105,10,12,11,20,15,7,100,104,4,116,96,14,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (17149707895551328127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 316356272488111368162381553250010431359
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨16, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨16, by omega⟩ ⟨18, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨18, by omega⟩ ⟨22, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨16, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨18, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨22, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [12]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127287__k13

theorem PEqualNP.Outside.V_meta_127287__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707895551328127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149707895551328127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127287__k13.Main.upper, PEqualNP.Outside.V_meta_127287__k13.LB.lower⟩
