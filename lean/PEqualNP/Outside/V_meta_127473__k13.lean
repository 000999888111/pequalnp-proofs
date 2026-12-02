import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127473__k13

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
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w7:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w8:=0xffffffffffaaffaaffffffffffaaffaa
def w9:=0xffff0000aaaa0000ffff0000aaaa0000
def w10:=0xffffffffffff0000ffffffffffff0000
def w11:=0xff00ff00aa00aa00ff00ff00aa00aa
def w12:=0xff00ff0000000000ff00ff00
def w13:=0xcccccccc88888888cccccccc88888888
def w14:=0xff00ff0000000000ff00ff0000000000
def w15:=0xcccc0000cccc0000cccc0000cccc0000
def w16:=0xffffff00ffaaff00ffffff00ffaaff00
def w17:=0xffffff00ffffff00ffffff00ffffff00
def w18:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w19:=0xffccff00ffccff00ffccff00ffccff00
def w20:=0xff00ffffaaffaa00ff00ffffaaffaa
def w21:=0x30303030303030303030303030303030
def w22:=0x555500000000000055550000
def w23:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w24:=0xf0f00000f0f00000f0f00000f0f0000
def w25:=0xfcfcfcfcfcfc0000fcfcfcfcfcfc0000
def w26:=0x444444440000000044444444
def w27:=0xfffff0f0fafaf0f0fffff0f0fafaf0f0
def w28:=0xffffff00ffff0000ffffff00ffff0000
def w29:=0xff000000ff000000ff000000ff0000
def w30:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w31:=0xffff000000000000ffff00000000
def w32:=0xcccccccccccc0000cccccccccccc0000
def w33:=0x33330000777700003333000077770000
def w34:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w35:=0xffff0000ffffff00ffff0000ffffff00
def w36:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w37:=0xffccff0000000000ffccff00
def w38:=0xff00ff00ff55ff00ff00ff00ff55ff00
def w39:=0xffff0000aaaa0000ffff0000aaaa
def w40:=0xfcfc5454fcfc0000fcfc5454fcfc
def w41:=0xffff0000bbbb0000ffff0000bbbb0000
def w42:=0xffffff0000000000ffffff00
def w43:=0x3333ffff2222aaaa3333ffff2222aaaa
def w44:=0xfc00fc00fc54fc54fc00fc00fc54fc54
def w45:=0xff330000ff330000ff330000ff330000
def w46:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w47:=0xffffffffffccff00ffffffffffccff00
def w48:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w49:=0xffff555500000000ffff55550000
def w50:=0xffffffffff00ff00ffffffffff00ff00
def w51:=0xffffffffffffaaaaffffffffffffaaaa
def w52:=0xcccccc00cccccc00cccccc00cccccc00
def w53:=0xfcfcfc00fcfc0000fcfcfc00fcfc0000
def w54:=0xfcfcfcfc00fc00fcfcfcfcfc00fc00fc
def w55:=0xffff0000ffaa0000ffff0000ffaa0000
def w56:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w57:=0xf0fff0fff0faf0faf0fff0fff0faf0fa
def w58:=0xffff0000ffaaff00ffff0000ffaaff00
def w59:=0xffffffffcccc0000ffffffffcccc0000
def w60:=0xffaaff0000000000ffaaff00
def w61:=0xffff000000000000ffff0000
def w62:=0xf0f05050f0f00000f0f05050f0f0
def w63:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w64:=0xccccfcfcdcdcfcfcccccfcfcdcdcfcfc
def w65:=0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w66:=0xff00ff00ff44ff44ff00ff00ff44ff44
def w67:=0xffffff00aaaaaa00ffffff00aaaaaa00
def w68:=0xff000000ff000000ff000000ff00
def w69:=0xffff5555aaaa0000ffff5555aaaa
def w70:=0xff00ff0000000000ff00ff00000000
def w71:=0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa
def w72:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w73:=0xf000f000f050f050f000f000f050f050
def w74:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w75:=0xff00ff0055550000ff00ff0055550000
def w76:=0xff00ff00ff550000ff00ff00ff550000
def w77:=0xffffffffeeeeaaaaffffffffeeeeaaaa
def w78:=0x5500000000000000550000
def w79:=0xcccc0000cccc0000cccc0000cccc
def w80:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w81:=0x33330000333300003333000033330000
def w82:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w83:=0xcccccccccc88cc88cccccccccc88cc88
def w84:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w85:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w86:=0xffccff0000000000ffccff0000000000
def w87:=0xffccff00aa88aa00ffccff00aa88aa00
def w88:=0xffccffccff88ff88ffccffccff88ff88
def w89:=0xffffccccffffccccffffccccffffcccc
def w90:=0xcccccccc00000000cccccccc
def w91:=0xff005555ff000000ff005555ff00
def w92:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w93:=0xaaff0000aaaa0000aaff0000aaaa0000
def w94:=0xf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffaa
def w95:=0xfafafafafafafafafafafafafafafafa
def w96:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w97:=0xff000000ff550000ff000000ff550000
def w98:=0xffff00ffffff0000ffff00ffffff0000
def w99:=0xffffffff00ff0000ffffffff00ff0000
def w100:=0xffffffffffeeffaaffffffffffeeffaa
def w101:=0x554455000000000055445500
def w102:=0x3300ff002200aa003300ff002200aa
def w103:=0xff000000aa000000ff000000aa0000
def w104:=0xff00ff00cc000000ff00ff00cc0000
def w105:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w106:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w107:=0x30ff30ff30ba30ba30ff30ff30ba30ba
def w108:=0x3333ffff3322ffaa3333ffff3322ffaa
def w109:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w110:=0xff000000ff000000ff000000ff000000
def w111:=0xffccffccffccffccffccffccffccffcc
def w112:=0xffff000000000000ffff000000000000
def w113:=0xffff00ccffff00ccffff00ccffff00cc
def w114:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w115:=0xffffff0000000000ffffff0000000000
def w116:=0xffffff00aaaa0000ffffff00aaaa0000
def w117:=0x4400440000000000440044
def w118:=0x555555000000000055555500
def w119:=0xfcfcfc0000000000fcfcfc00
def w120:=0xff55ff0000000000ff55ff00
def w121:=0xfcfc0000fcfc0000fcfc0000fcfc
def w122:=0xfcfc545400000000fcfc54540000
def w123:=0xff00ff00ff000000ff00ff00ff00
def w124:=0xcc00cc0088008800cc00cc00880088
def w125:=0xf000f000f050f000f000f000f050f00
def w126:=0x333333332222aaaa333333332222aaaa
def w127:=0x33333333333300003333333333330000
def w128:=0x44444444444444444444444444444444
def w129:=0x55000000555500005500000055550000
def w130:=0xcc00cc00cc44cc44cc00cc00cc44cc44
def w131:=0xcccc0000ffccff00cccc0000ffccff00
def w132:=0xccccfcfcdcdc0000ccccfcfcdcdc0000
def w133:=0xf000f00000500050f000f00000500050
def w134:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w135:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w136:=0xf0fff0fffffafffaf0fff0fffffafffa
def w137:=0xfc00fc0000540054fc00fc0000540054
def w138:=0xfcfcfcfcfcfca8a8fcfcfcfcfcfca8a8
def w139:=0xfcfcfcfcfcfcf0f0fcfcfcfcfcfcf0f0
def w140:=0xff00ff0000550000ff00ff0000550000
def w141:=0xffccff00cccc0000ffccff00cccc0000
def w142:=0xffff3030baba3030ffff3030baba3030
def w143:=0xffffff00bbbbbb00ffffff00bbbbbb00
def w144:=0xffffff00ff00ff00ffffff00ff00ff00
def w145:=0xff005500ff000000ff005500ff00
def w146:=0xfff00000fff00000fff00000fff0
def w147:=0x3300ff00000000003300ff00000000
def w148:=0x3300ffffccff00003300ffffccff00
def w149:=0xee00ee00ee00ee00ee00ee00ee00ee
def w150:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w151:=0xfc00fc00fc000000fc00fc00fc0000
def w152:=0xff0000ffaaff0000ff0000ffaaff00
def w153:=0xff00f000ff00f000ff00f000ff00f0
def w154:=0xff00ff00ee00aa00ff00ff00ee00aa
def w155:=0xff00ff00ff000000ff00ff00ff0000
def w156:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w157:=0xc0c00000c0c00000c0c00000c0c0000
def w158:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w159:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w160:=0x22222222222222222222222222222222
def w161:=0x33223322332233223322332233223322
def w162:=0x33333300777777003333330077777700
def w163:=0x3333cccc3333cccc3333cccc3333cccc
def w164:=0x50505050505050505050505050505050
def w165:=0x54545454545454545454545454545454
def w166:=0x55005500550055005500550055005500
def w167:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w168:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w169:=0xaabbaaffaaaaaaaaaabbaaffaaaaaaaa
def w170:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w171:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w172:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w173:=0xccff00ffcccc0000ccff00ffcccc0000
def w174:=0xccff00ffccee00aaccff00ffccee00aa
def w175:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w176:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w177:=0xfafff0f0fafaf0f0fafff0f0fafaf0f0
def w178:=0xfc00fc00fc54fc00fc00fc00fc54fc00
def w179:=0xfc00fc00fcfcfcfcfc00fc00fcfcfcfc
def w180:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w181:=0xfcfcfcfc00fc0000fcfcfcfc00fc0000
def w182:=0xfefefefefefefefefefefefefefefefe
def w183:=0xff00ff0044444444ff00ff0044444444
def w184:=0xff00ff00ffccffccff00ff00ffccffcc
def w185:=0xff00ff00ffffff00ff00ff00ffffff00
def w186:=0xff33f030ff33f030ff33f030ff33f030
def w187:=0xff33ff00ff77ff00ff33ff00ff77ff00
def w188:=0xff33ff33aa22aa22ff33ff33aa22aa22
def w189:=0xff33ffffff22ffaaff33ffffff22ffaa
def w190:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w191:=0xffcc0000ffccff00ffcc0000ffccff00
def w192:=0xffccff00ffcc0000ffccff00ffcc0000
def w193:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w194:=0xfffafffafffafffafffafffafffafffa
def w195:=0xfffcff00fffcff00fffcff00fffcff00
def w196:=0xfffcfffcfffcff00fffcfffcfffcff00
def w197:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w198:=0xffffff00bbbb0000ffffff00bbbb0000
def w199:=0xffffff00ffaa0000ffffff00ffaa0000
def w200:=0xffffff00ffbbff00ffffff00ffbbff00
def w201:=0xffffffff00cc00ccffffffff00cc00cc
def w202:=0xffffffff55550000ffffffff55550000
def w203:=0xffffffffaaeeaaeeffffffffaaeeaaee
def w204:=0xffffffffff330000ffffffffff330000
def w205:=0xffffffffffffff00ffffffffffffff00
def w206:=0xff00000000000000ff0000
def w207:=0xfc54fc5400000000fc54fc54
def w208:=0xff44ff4400000000ff44ff44
def w209:=0xffbbff0000000000ffbbff00
def w210:=0xc0c00000c0c00000c0c00000c0c
def w211:=0xf0f0505000000000f0f05050000
def w212:=0xf0f05050a0a00000f0f05050a0a
def w213:=0xf0fc0000f0fc0000f0fc0000f0fc
def w214:=0xfcfc005400fc0000fcfc005400fc
def w215:=0xfcfc5454a8a80000fcfc5454a8a8
def w216:=0xfcfcfcfcfcfc0000fcfcfcfcfcfc
def w217:=0xff00555500000000ff0055550000
def w218:=0xffff444400000000ffff44440000
def w219:=0xffff444444440000ffff44444444
def w220:=0xffffffff00000000ffffffff0000
def w221:=0xf0000000f0000000f0000000f0000
def w222:=0x3300ff3322ffaa003300ff3322ffaa
def w223:=0x3300ffff22ffaa003300ffff22ffaa
def w224:=0x3300ffffeeffaa003300ffffeeffaa
def w225:=0xaf00aa00af00aa00af00aa00af00aa
def w226:=0xcc00cccc88cc8800cc00cccc88cc88
def w227:=0xcc00ccff88ff8800cc00ccff88ff88
def w228:=0xccffff0088aaaa00ccffff0088aaaa
def w229:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w230:=0xff0000ffaa000000ff0000ffaa0000
def w231:=0xff0000ffff000000ff0000ffff0000
def w232:=0xff00cc00ff00cc00ff00cc00ff00cc
def w233:=0xff00ffffeeffaa00ff00ffffeeffaa
def w234:=0xffff0000ffff0000ffff0000ffff00
def w235:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w236:=0xf000f00050500000f000f0005050000
def w237:=0xf000f000f0500000f000f000f050000
def w238:=0xf0300000f0300000f0300000f030000
def w239:=0xf0f000c0f0f000c0f0f000c0f0f000c
def w240:=0xfaf00aa0faf00aa0faf00aa0faf00aa
def w241:=0xfcf00cc0fcf00cc0fcf00cc0fcf00cc
def w242:=0x11114444111144441111444411114444
def w243:=0x2233aaff2222aaaa2233aaff2222aaaa
def w244:=0x30303030ff30ff3030303030ff30ff30
def w245:=0x30ff30ff3030303030ff30ff30303030
def w246:=0x30ff30ffffbaffba30ff30ffffbaffba
def w247:=0x32323232323232323232323232323232
def w248:=0x33003300330033003300330033003300
def w249:=0x3300ff003300ff003300ff003300ff00
def w250:=0x33303330333033303330333033303330
def w251:=0x33330000ff77ff0033330000ff77ff00
def w252:=0x33330000ffff000033330000ffff0000
def w253:=0x33333300333333003333330033333300
def w254:=0x33ff000033ff000033ff000033ff0000
def w255:=0x44004400444444444400440044444444
def w256:=0x44440000444444444444000044444444
def w257:=0x50505454505054545050545450505454
def w258:=0x5400fcfc5454fcfc5400fcfc5454fcfc
def w259:=0x55445544554455445544554455445544
def w260:=0x55505550555055505550555055505550
def w261:=0x77330000777700007733000077770000
def w262:=0x88cc88cc8888888888cc88cc88888888
def w263:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w264:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w265:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w266:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w267:=0xbabababababababababababababababa
def w268:=0xbbff0000bbbb0000bbff0000bbbb0000
def w269:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w270:=0xcc00cc0000440044cc00cc0000440044
def w271:=0xccc0ccccccc0ccccccc0ccccccc0cccc
def w272:=0xcccccccc00000000cccccccc00000000
def w273:=0xcccccccccccc8888cccccccccccc8888
def w274:=0xcceecceecceecceecceecceecceeccee
def w275:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w276:=0xccff00ffffeeffaaccff00ffffeeffaa
def w277:=0xcececececececececececececececece
def w278:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w279:=0xcfcfcf00cfcfcf00cfcfcf00cfcfcf00
def w280:=0xcfcfcfcfcfcf0000cfcfcfcfcfcf0000
def w281:=0xeecceecceecceecceecceecceecceecc
def w282:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w283:=0xeeffaaffeeeeaaaaeeffaaffeeeeaaaa
def w284:=0xf000f000f050f000f000f000f050f000
def w285:=0xf030f030f030f030f030f030f030f030
def w286:=0xf0fc0000f0fc0000f0fc0000f0fc0000
def w287:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w288:=0xf300f300f300f300f300f300f300f300
def w289:=0xfc00fc0054540000fc00fc0054540000
def w290:=0xfc00fc00fc540000fc00fc00fc540000
def w291:=0xfc00fc00fcfcfc00fc00fc00fcfcfc00
def w292:=0xfcfcfcf0fcfcfcf0fcfcfcf0fcfcfcf0
def w293:=0xfcfcfcfc005400fcfcfcfcfc005400fc
def w294:=0xfcfcfcfca8a80000fcfcfcfca8a80000
def w295:=0xfcfcfcfcfcfcfc00fcfcfcfcfcfcfc00
def w296:=0xff00000000550000ff00000000550000
def w297:=0xff000000ffff0000ff000000ffff0000
def w298:=0xff00ff0000440044ff00ff0000440044
def w299:=0xff00ff00ff440000ff00ff00ff440000
def w300:=0xff00ffccff00ffccff00ffccff00ffcc
def w301:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w302:=0xff303030ff303030ff303030ff303030
def w303:=0xff33ff0077770000ff33ff0077770000
def w304:=0xffa0ffaaffa0ffaaffa0ffaaffa0ffaa
def w305:=0xffeeffaaaaaaaaaaffeeffaaaaaaaaaa
def w306:=0xfff00000fff00000fff00000fff00000
def w307:=0xfff3f0f0fff3f0f0fff3f0f0fff3f0f0
def w308:=0xffff000000ff0000ffff000000ff0000
def w309:=0xffff000033330000ffff000033330000
def w310:=0xffff0000bbbbbb00ffff0000bbbbbb00
def w311:=0xffff0000ffbbff00ffff0000ffbbff00
def w312:=0xffff0000ffffccccffff0000ffffcccc
def w313:=0xffff303030303030ffff303030303030
def w314:=0xffff3333aaaa2222ffff3333aaaa2222
def w315:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w316:=0xffffccccffff0000ffffccccffff0000
def w317:=0xfffff0f0fffafff0fffff0f0fffafff0
def w318:=0xfffff0fcfffff0fcfffff0fcfffff0fc
def w319:=0xffffff00ff33ff00ffffff00ff33ff00
def w320:=0xfffffff0fffffff0fffffff0fffffff0
def w321:=0xffffffff0000ccccffffffff0000cccc
def w322:=0xffffffff00440044ffffffff00440044
def w323:=0xffffffffaaaaeeeeffffffffaaaaeeee
def w324:=0xffffffffbbbb0000ffffffffbbbb0000
def w325:=0xfffffffffcfcfc00fffffffffcfcfc00
def w326:=0xfffffffffefeaaaafffffffffefeaaaa
def w327:=0xffffffffffaaff00ffffffffffaaff00
def w328:=0xffffffffffbbaaaaffffffffffbbaaaa
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w6,w269],[1,2]),([w264,w0],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w63,w6,w0],[1,2,5,3,0]),([w6,w72,w0],[1,2,4]),([w263,w6,w0],[3,4,2]),([w156,w6,w0],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w6,w0,w3],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w6,w72],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w6,w72,w3],[1,6,3,2,5]),([w63,w6,w0],[1,4,0]),([w21,w6,w3],[1,6,0]),([w6,w72],[1,8,2,3]),([w6,w72,w0],[1,4,7,5,2])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w6,w0,w3],[1,2,5,4,6,3,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w277,w3],[1,3]),([w0,w287],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w156,w0,w3],[2,3,1,5,0]),([w0,w3,w95],[2,3,4]),([w0,w46,w3],[4,5,2]),([w160,w0,w3],[4,5,3,1,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w6,w0,w3],[1,2,6,4,7,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x3cec3cec3cec3cec3cec3cec3cec3cec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=4) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(3,3,1)]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RL (0,[(0,0,2)]))))
def s4_t : Tabs := (6,13,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (5,4)) (RL (2,8))) (RN (RL (12,4)) (RL (12,8)))) (RN (RN (RL (5,1)) (RL (7,14))) (RL (6,14)))) (RN (RN (RN (RL (2,0)) (RL (10,9))) (RL (10,8))) (RN (RN (RL (10,14)) (RL (10,0))) (RL (2,1))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w6,w0,w285,w2],[2,1,5,3,4,8,6,18])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w6,w0,w3,w2,w111],[1,4,3,6,7,10,11,9,2,5,15,14]),([w248,w6,w0,w3,w2],[3,1,13,2,7,6,5,8,11,4,12,14,15]),([w6,w171,w0,w3,w2],[1,4,3,2,5,8,6,7,9,17,14]),([w36,w6,w0,w3,w2],[3,1,4,6,5,2,7,10,12,19,14,16,0])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w6,w0,w3,w2],[1,2,3,4,5,15,16,6,7,14,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 5 (rfl)
def s5_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,7,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (5,6)) (RL (2,6)))) (RN (RN (RL (2,0)) (RL (7,6))) (RL (4,6)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w128,w95],[1,3,2]),([w164,w46],[1,3,5])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w6,w0,w95],[2,4,3,1,0]),([w164,w6,w0],[2,4,6,1,0]),([w6,w46,w3],[5,1,3,4,2,0]),([w128,w6,w3],[5,3,2,4,1,0])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w6,w0,w3],[1,6,2,5,4,7,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,9,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w46,w3],[1,3])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w46,w3],[1,3,2,5]),([w0,w46,w3],[2,6,4]),([w6,w46,w3],[2,5,1]),([w160,w0,w3],[6,2,1,3,0]),([w128,w6,w3],[4,7,1,3,0])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w6,w0,w3],[1,4,2,3,7,8,9,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x1bee1bee1bee1bee1bee1bee1bee1bee
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=4) s7_B s6_B s6_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,1)]))) (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (2,[])) (RL (0,[(1,0,1),(3,0,2)]))) (RN (RL (0,[])) (RL (0,[(3,0,2)])))))
def s7_t : Tabs := (8,15,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (8,0)) (RL (5,13))) (RN (RL (12,13)) (RL (11,10)))) (RN (RN (RL (8,10)) (RL (12,4))) (RN (RL (7,13)) (RL (3,10))))) (RN (RN (RN (RL (1,0)) (RL (11,13))) (RN (RL (9,10)) (RL (9,0)))) (RN (RN (RL (2,0)) (RL (6,4))) (RL (5,4))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0:=[([w6,w281,w3,w2],[2,4,10,6,1,7,8,16]),([w6,w274,w3,w2],[4,13,1,5,11,14,7,16]),([w168,w46,w3,w2],[10,2,3,5,6,7,8,1,11,18]),([w166,w46,w3,w2],[2,10,3,6,1,8,7,18,21])]
noncomputable def s7_D3:=(BL s7_G3x0)
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
noncomputable def s7_G4x0:=[([w6,w46,w3,w2],[10,1,7,6,4,18,3,17,20,0]),([w168,w6,w0,w3,w2],[4,2,1,8,12,11,5,9,15,3,19,16,17,0]),([w56,w6,w0,w3,w2],[4,5,1,13,12,11,2,9,14,3,19,16,17,0]),([w6,w0,w3,w2,w18],[4,5,9,13,3,12,22,15,2,1,16]),([w166,w6,w0,w3,w2],[3,12,2,9,8,23,5,1,14,16,0])]
noncomputable def s7_D4:=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0:=[([w6,w0,w3,w2],[2,16,4,1,17,5,9,3,19,6,0])]
noncomputable def s7_D5:=(BL s7_G5x0)
theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 5 (rfl)
def s8_T : Nat := 0x1efa1efa1efa1efa1efa1efa1efa1efa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s2_B s2_L rfl,mkSlice (w:=2) s8_B s3_B s3_L rfl,mkSlice (w:=8) s8_B s6_B s6_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s8_t : Tabs := (3,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (12,14))) (RN (RL (12,13)) (RL (5,13)))) (RN (RN (RL (10,8)) (RL (10,2))) (RL (4,0)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D4 : BTree StP := BL []
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := levelEmpty
noncomputable def s8_G5x0:=[([w6,w0,w3,w2],[1,9,4,7,3,6,8,10,2,5])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0xbefcbefcbefcbefcbefcbefcbefcbefc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=8) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s9_t : Tabs := (2,10,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (9,8)) (RL (6,0))) (RL (2,0))) (RN (RL (6,14)) (RL (10,14)))) (RN (RN (RN (RL (9,1)) (RL (2,1))) (RL (12,14))) (RN (RL (15,14)) (RL (4,0))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w6,w0,w278,w3],[5,1,2,3,4,7,8]),([w267,w0,w3,w2],[5,1,2,3,7,10,9,11]),([w265,w0,w3,w2],[1,2,3,4,10,6]),([w6,w0,w3,w288],[5,1,2,3,4,6]),([w6,w72,w7,w2],[1,2,3,4,9])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w6,w72,w0,w3,w2],[4,2,3,1,6,7,8,5,0]),([w63,w6,w0,w3,w2],[1,2,3,4,5,7,8,6,9,11,12,0]),([w6,w0,w3,w7,w2],[1,2,3,4,6,7,5,8,0]),([w21,w6,w0,w3,w2],[1,2,3,4,6,8,5,7,9,11,12,0])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w6,w0,w3,w2],[1,5,2,3,8,11,6,4,7,12,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x1ff01ff01ff01ff01ff01ff01ff01ff0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,3,1])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s1_B s1_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0xffe0ffe0ffe0ffe0ffe0ffe0ffe0ffe
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s3_B s3_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x3dffcf803dffcf803dffcf803dffcf8
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,4,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0x55555555555555555555555555555555,6,[2,1,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[1,2,4,0]),(0x33333333333333333333333333333333,5,[0,3,2,4]),(0x330033003300330033003300330033,4,[2,4,0]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0x44444444444444444444444444444444,4,[2,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0x11111111111111111111111111111111,4,[2,4,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s4_B s4_L rfl,mkSlice (w:=1) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,mkSlice (w:=0) s12_B s9_B s9_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=2) s12_B s3_B s3_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSlice (w:=8) s12_B s6_B s6_L rfl,mkSlice (w:=2) s12_B s3_B s3_L rfl,mkSlice (w:=1) s12_B s5_B s5_L rfl,mkSlice (w:=9) s12_B s6_B s6_L rfl,mkSlice (w:=0) s12_B s1_B s1_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,1,3)]))) (RN (RL (1,[(3,1,3)])) (RL (0,[(1,0,3),(2,1,3)])))) (RN (RN (RL (2,[])) (RL (0,[(2,0,1)]))) (RL (0,[(3,1,3)])))) (RN (RN (RN (RL (3,[])) (RL (6,[(1,0,1)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(2,2,3),(1,0,3),(0,5,2)])))) (RN (RN (RL (12,[])) (RL (1,[(2,0,3)]))) (RL (0,[(2,0,3)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3),(2,2,3)]))) (RN (RL (0,[(1,0,3)])) (RL (5,[(0,0,2)])))) (RN (RN (RL (11,[])) (RL (6,[(1,0,2)]))) (RL (3,[(3,1,2),(3,4,3)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(1,1,2),(0,4,3)]))) (RL (2,[(1,0,2)]))) (RN (RN (RL (2,[(3,0,2)])) (RL (0,[(1,0,3),(2,4,1)]))) (RL (0,[(2,1,3)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (1,[(0,0,3)]))) (RN (RL (7,[(1,0,2)])) (RL (1,[(2,0,1)])))) (RN (RN (RL (7,[])) (RL (0,[(1,0,1)]))) (RL (3,[(2,1,2)])))) (RN (RN (RN (RL (0,[])) (RL (4,[(1,0,1)]))) (RL (3,[(1,1,2)]))) (RN (RN (RL (8,[(1,0,1)])) (RL (1,[(1,0,1)]))) (RL (4,[(1,0,1),(0,4,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (2,[(1,0,1),(0,4,3)]))) (RN (RL (3,[(3,1,2)])) (RL (1,[(3,0,3)])))) (RN (RN (RL (10,[])) (RL (1,[(1,0,3)]))) (RL (1,[(1,0,1),(2,0,2)])))) (RN (RN (RN (RL (9,[])) (RL (5,[(0,1,2)]))) (RL (1,[(0,0,3),(1,4,1)]))) (RN (RN (RL (9,[(1,0,2)])) (RL (0,[(1,0,3),(0,4,2)]))) (RL (0,[(1,1,3)])))))))
def s12_t : Tabs := (53,50,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (20,21)) (RL (12,9))) (RN (RL (23,30)) (RL (15,28)))) (RN (RN (RL (5,21)) (RL (5,1))) (RL (20,0)))) (RN (RN (RN (RL (17,21)) (RL (15,21))) (RL (12,28))) (RN (RN (RL (3,1)) (RL (10,30))) (RL (23,26))))) (RN (RN (RN (RN (RL (19,26)) (RL (18,0))) (RL (4,2))) (RN (RN (RL (6,2)) (RL (4,28))) (RL (10,26)))) (RN (RN (RN (RL (20,28)) (RL (19,27))) (RL (12,8))) (RN (RN (RL (18,26)) (RL (23,27))) (RL (15,26)))))) (RN (RN (RN (RN (RN (RL (3,2)) (RL (11,26))) (RN (RL (25,26)) (RL (23,31)))) (RN (RN (RL (10,8)) (RL (13,21))) (RL (14,26)))) (RN (RN (RN (RL (10,2)) (RL (16,9))) (RL (15,30))) (RN (RN (RL (10,9)) (RL (16,1))) (RL (25,28))))) (RN (RN (RN (RN (RL (23,21)) (RL (24,0))) (RL (24,26))) (RN (RN (RL (18,2)) (RL (14,30))) (RL (24,28)))) (RN (RN (RN (RL (4,0)) (RL (16,2))) (RL (24,8))) (RN (RN (RL (16,0)) (RL (11,30))) (RL (24,9))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0:=[([w74,w45,w23],[14,1,38])]
noncomputable def s12_D2:=(BL s12_G2x0)
theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w36,w74,w1,w23],[14,3,1,2,37,8,11,12,0]),([w3,w74,w45,w1],[14,1,8,3,4,12,38,0]),([w7,w45,w18,w23],[14,1,5,2,16,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w29,w0,w3,w190,w1],[18,5,8,3,34,4,53,12,14,49,52]),([w0,w84,w2,w18,w23],[14,4,1,2,3,5,31,12,6,8,33]),([w29,w0,w3,w74,w1],[1,2,8,4,3,32,17,12,11,34,31,80]),([w24,w0,w3,w45,w18],[14,3,1,9,2,12,5,19,8,18,52]),([w36,w0,w94,w3,w1],[2,1,11,16,8,12,13,9]),([w0,w94,w2,w1,w23],[1,13,3,4,9,8,33,14,29,22,12,51]),([w3,w7,w45,w18,w1],[2,1,14,19,18,8,3,4,12,16,0]),([w0,w3,w180,w18,w1],[4,11,5,3,1,2,16,34,53])]
noncomputable def s12_G4x1:=[([w0,w3,w186,w18,w1],[14,11,5,3,1,2,18,12,53]),([w242,w163,w3,w2,w1],[6,8,3,5,1,13,4,51,29,59]),([w36,w7,w18,w1,w23],[1,2,14,3,5,13,37,19,11,12,0]),([w6,w7,w2,w45,w23],[1,13,6,2,5,7,10,16,0]),([w29,w0,w94,w3,w1],[14,1,2,4,8,3,17,12,22,36]),([w0,w3,w45,w18,w23],[14,1,2,18,5,3,9,8,16,0]),([w36,w3,w74,w1],[3,8,2,1,38,37,4,12,11,78,86,80,103,0]),([w0,w74,w2,w1,w23],[1,4,3,2,9,31,8,11,30,12,64,0])]
noncomputable def s12_D4:=(BN (BL s12_G4x0) (BL s12_G4x1))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1))
noncomputable def s12_G5x0:=[([w0,w94,w3,w2,w1],[18,8,3,16,22,1,4,33,17,14,11,97,77,60,0]),([w6,w0,w84,w2,w23],[66,47,10,6,4,1,2,26,5,8,23,51,0]),([w24,w240,w0,w3,w2,w1],[14,3,18,6,8,1,9,5,46,19,13,33,25,56,59]),([w6,w3,w7,w2,w45,w1],[2,6,1,13,7,20,19,4,12,54,56,0])]
noncomputable def s12_G5x1:=[([w238,w6,w0,w3,w2,w1],[10,1,6,4,2,7,8,5,16,17,9,12,55,60,59,57]),([w24,w6,w271,w3,w2,w1],[10,1,6,2,7,8,9,5,16,17,19,51,25,61,63,53]),([w24,w6,w0,w135,w2,w1],[10,1,6,8,20,2,7,5,51,24,17,52]),([w121,w6,w15,w3,w2,w1],[1,15,5,6,2,19,4,58,3,7,51]),([w109,w170,w0,w3,w2,w1],[1,3,8,9,44,11,7,6,5,51,10]),([w36,w24,w0,w3,w18,w1],[1,2,3,18,17,14,9,11,13,5,12,8,25,52,0]),([w241,w6,w0,w3,w2,w1],[11,10,1,7,2,12,21,15,8,3,55,60]),([w24,w6,w0,w96,w2,w1],[1,15,10,8,6,4,2,51,3,74,66,54]),([w157,w109,w0,w3,w2,w1],[3,7,1,10,4,8,5,6,18,34,51,58,74]),([w225,w24,w0,w3,w2,w1],[14,1,2,18,8,9,13,33,22,52,62,3,5,32,19,25]),([w24,w0,w94,w3,w2,w1],[14,17,18,3,8,9,1,12,19,13,25,22,56,57,0])]
noncomputable def s12_G5x2:=[([w29,w0,w3,w18,w1,w89],[5,2,8,1,4,53,3,11,34,14,52,0]),([w29,w81,w0,w3,w18,w1],[5,2,1,8,3,14,53,4,19,34]),([w6,w0,w3,w180,w2,w1],[1,6,2,4,11,16,5,64,35,55,60,0]),([w121,w0,w3,w2,w18,w1],[4,11,5,3,1,2,16,12,18,35,29,6,32,53,69,52])]
noncomputable def s12_G5x3:=[([w24,w109,w0,w2,w1,w23],[10,3,18,6,1,56,30,31,13,25,57]),([w153,w0,w3,w18,w1,w23],[14,2,1,4,3,5,22,29,9,31,33,32,55]),([w56,w24,w0,w2,w1,w23],[18,13,1,2,5,30,9,22,8,33,3,31,25,59]),([w213,w6,w0,w3,w2,w1],[10,1,7,2,11,5,4,12,3,15,16,36,56,54,52]),([w239,w6,w0,w3,w2,w1],[10,1,7,2,9,15,12,4,11,3,21,54,60]),([w24,w0,w2,w18,w1,w23],[14,3,1,18,2,5,29,31,13,6,9,22,8,33,25,59,0]),([w29,w0,w3,w18,w1,w23],[14,2,1,4,5,3,29,9,31,22,8,76]),([w105,w6,w0,w2,w1,w23],[1,5,15,10,4,2,9,8,30,6,3,21,25,51,52]),([w24,w0,w3,w2,w304,w1],[14,17,1,4,2,8,9,30,12,33,25,3,22,52,77,63,58]),([w24,w167,w0,w2,w1,w23],[10,6,18,3,1,13,51,5,26,17,25,59])]
noncomputable def s12_G5x4:=[([w24,w6,w0,w3,w2,w45],[10,1,6,9,12,2,7,8,61,5,19,51,54,0]),([w29,w0,w3,w7,w18,w1],[2,1,3,34,32,11,53,17,14,31,52,0]),([w24,w6,w0,w3,w2,w113],[10,1,7,4,9,15,12,2,5,16,3,22,8,51,61,54]),([w146,w6,w0,w7,w2,w1],[1,7,5,4,16,2,12,58,8,9,3,10,15,36,53,52,78,56])]
noncomputable def s12_G5x5:=[([w6,w0,w3,w2,w1,w318],[10,4,1,7,2,11,5,3,15,8,12,21,16,59,57,55,60]),([w0,w3,w84,w2,w18,w1],[14,8,4,1,2,3,16,5,29,12,6,32,53,52,0])]
noncomputable def s12_G5x6:=[([w6,w0,w3,w2,w113,w23],[10,4,1,7,9,2,5,51,3,22,15,8,53,52]),([w36,w6,w7,w2,w1,w23],[1,9,11,5,10,2,7,4,13,26,51,64,0]),([w6,w0,w176,w2,w1,w23],[1,5,7,10,4,2,9,30,17,26,8,21,51,53,52]),([w6,w0,w134,w2,w1,w23],[1,5,6,4,2,7,51,30,3,9,15,54]),([w0,w3,w2,w190,w1],[90,11,22,17,5,18,4,16,3,1,68,56,89,57,0]),([w6,w0,w3,w34,w2,w1],[1,7,2,13,8,4,16,15,3,26,36,55,52,54,60]),([w6,w0,w3,w2,w45,w23],[10,1,6,2,7,5,9,12,8,16,51,54,0]),([w6,w0,w84,w96,w2,w1],[1,6,2,7,10,4,51,3]),([w6,w0,w3,w2,w186,w1],[10,1,6,2,7,11,5,12,9,60,55,0]),([w29,w24,w0,w3,w18,w1],[14,2,1,4,3,17,18,9,5,32,8,22,48,52,0]),([w6,w0,w3,w286,w2,w1],[10,4,1,6,2,7,8,17,26,16,12,56,54])]
noncomputable def s12_G5x7:=[([w0,w7,w2,w18,w1,w23],[4,5,3,1,2,9,11,31,14,30,6,12,53,64,0]),([w6,w0,w135,w7,w2,w1],[1,6,9,27,5,2,7,4,52,17,10,24,54,60]),([w36,w3,w7,w18,w1],[2,12,1,37,3,11,14,88,16,78,18,4,13,68,85,0]),([w0,w3,w45,w18,w1],[14,2,1,8,5,18,3,12,53,17,52,19,0]),([w6,w172,w7,w2,w1,w23],[1,15,13,6,2,5,4,10,66,3,20,51]),([w257,w0,w3,w134,w2,w1],[6,4,9,3,11,1,16,63,13,35,7,51]),([w0,w3,w74,w2,w1],[101,32,4,9,3,2,11,17,1,68,98,86,0]),([w6,w15,w7,w2,w1,w23],[1,15,13,6,2,5,10,4,3,20,51,66])]
noncomputable def s12_G5x8:=[([w6,w0,w84,w2,w1,w23],[1,6,2,7,10,4,51,3]),([w163,w6,w3,w2,w1],[1,11,6,51,15,58,53,8,2,5,3,7,57,0]),([w36,w0,w3,w18,w1,w23],[1,2,3,14,18,5,9,13,17,31,8,12,53,0]),([w6,w0,w3,w2,w307,w1],[10,4,1,6,2,7,12,9,17,8]),([w6,w0,w96,w2,w1,w23],[1,6,2,7,10,4,51,3])]
noncomputable def s12_D5:=(BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BL s12_G5x2)) (BN (BL s12_G5x3) (BL s12_G5x4))) (BN (BN (BL s12_G5x5) (BL s12_G5x6)) (BN (BL s12_G5x7) (BL s12_G5x8))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x7 : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x8 : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LL s12_B s12_W s12_I4 s12_C5x2)) (LN (LL s12_B s12_W s12_I4 s12_C5x3) (LL s12_B s12_W s12_I4 s12_C5x4))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x5) (LL s12_B s12_W s12_I4 s12_C5x6)) (LN (LL s12_B s12_W s12_I4 s12_C5x7) (LL s12_B s12_W s12_I4 s12_C5x8))))
noncomputable def s12_G6x0:=[([w29,w6,w0,w3,w7,w2,w1],[1,2,6,27,11,4,24,64,53,7,10,26,58,56,62,0]),([w6,w0,w96,w2,w1],[53,2,1,6,13,16,9,7,4,66,74,10,3,56,60,51,0]),([w153,w6,w0,w3,w2,w1,w23],[2,10,4,1,6,5,21,28,9,7,26,23,24,72,52,0]),([w36,w0,w3,w18,w1],[53,11,12,2,52,5,17,14,1,9,3,18,85,55,0]),([w24,w109,w0,w3,w2,w1],[10,6,4,1,3,8,9,92,18,7,21,93,67,5,11,23,65,62,61,0])]
noncomputable def s12_G6x1:=[([w146,w6,w0,w3,w2,w1],[52,13,5,23,7,4,16,61,10,76,12,75,3,54,60,0]),([w29,w6,w0,w3,w2,w1,w23],[2,10,4,1,6,5,28,21,7,9,76,26,8,43,52,0]),([w221,w24,w6,w0,w3,w2,w1],[1,10,6,2,7,20,8,15,28,24,17,19,9,25,83,61,67,65,51,52,70,0]),([w105,w6,w0,w3,w2,w1],[52,13,9,27,7,1,8,4,10,15,82,61,3,11,54,60,70,0]),([w24,w6,w170,w0,w3,w2,w1],[1,15,2,6,11,9,8,51,7,5,3,10,63,0]),([w56,w24,w0,w3,w2,w1],[14,1,6,2,7,11,9,18,22,33,15,13,79,65,53,3,5,58,52,62,69,0]),([w36,w24,w6,w0,w3,w2,w1],[1,2,7,11,9,8,51,54,13,5,21,62,52,0]),([w157,w24,w6,w0,w3,w2,w1],[1,6,10,15,4,2,51,7,20,5,3,9,63,67,65,0]),([w24,w167,w0,w3,w2,w1],[10,6,1,41,9,50,44,18,91,13,3,11,7,67,30,23,63,58,77,52,51,65,0])]
noncomputable def s12_G6x2:=[([w6,w0,w3,w2,w1,w89,w17],[2,11,1,7,5,53,15,27,8,3,4,10,6,52,62,60]),([w29,w81,w6,w0,w3,w2,w1],[1,5,2,23,6,10,53,27,7,4,19,13,60,52,0])]
noncomputable def s12_G6x3:=[([w6,w0,w3,w2,w1,w23,w320],[10,1,2,4,7,13,5,9,3,15,26,23,21,6,24,72,52,75,0]),([w121,w6,w0,w3,w2,w1],[58,5,7,6,2,11,1,4,16,51,24,3,20,28,55,52,54,0]),([w81,w6,w0,w3,w2,w1,w17],[8,2,1,7,5,10,15,53,27,4,3,19,13,6]),([w24,w6,w0,w3,w2,w301,w1],[10,1,15,8,9,13,21,20,23,28,24,2,3,19,25,6,52,70,61,67,65]),([w29,w6,w0,w3,w2,w1,w89],[1,5,23,4,20,2,6,53,27,7,10,52,62,0]),([w24,w6,w0,w2,w1,w23],[1,10,6,39,20,2,28,21,8,5,51,13,9,41,7,23,0]),([w24,w0,w3,w2,w18,w1],[14,17,1,11,9,2,18,3,22,69,67,70,8,5,6,53,68,0]),([w6,w0,w3,w7,w2,w1,w17],[2,1,7,27,11,4,24,64,53,3,10,26,6,60,62,0]),([w6,w0,w3,w2,w1,w23,w17],[10,1,2,4,7,5,13,21,3,15,26,8,56,42,6,24,9,55,52,0]),([w24,w6,w15,w0,w3,w2,w1],[15,1,7,51,9,8,10,5,6,3,2,4,19,58,84,54,67,65,0]),([w79,w24,w6,w0,w3,w2,w1],[1,7,2,6,11,8,51,15,9,10,63,5,3,95])]
noncomputable def s12_G6x4:=[([w6,w0,w3,w2,w1,w113],[61,8,4,10,12,53,5,52,3,7,56,0]),([w210,w6,w0,w3,w2,w1,w23],[1,7,2,6,4,51,20,9,10,3,8,54,0]),([w0,w3,w2,w18,w1,w23],[14,4,1,2,3,5,9,22,69,72,71,29,8,6,53,68,52,0]),([w79,w6,w0,w3,w2,w1,w23],[1,7,2,6,5,51,4,9,10,3,20,8,54,0]),([w6,w15,w3,w7,w2,w1],[51,53,7,1,9,10,4,16,58,6,13,3,2,20,15,19,0])]
noncomputable def s12_G6x5:=[([w6,w172,w0,w3,w2,w1,w23],[1,6,2,7,5,9,51,15,3,4,10,8,71,73,54,0]),([w6,w0,w3,w135,w2,w1],[52,4,9,10,27,1,6,5,7,81,61,17,54,60,55,0]),([w81,w0,w3,w2,w18,w1],[87,5,1,53,8,34,2,13,102,4,14,29,6,3,68,52,0]),([w6,w0,w3,w84,w2,w1],[58,8,7,6,1,2,16,10,4,51,24,3,23,55,52,54,0]),([w6,w0,w3,w2,w45,w1],[61,8,10,53,5,12,20,52,6,19,56,54,0]),([w6,w0,w7,w2,w48,w1],[64,51,16,1,2,7,53,29,23,28,11,62,56,0]),([w6,w0,w3,w96,w2,w1],[51,1,7,53,2,6,9,66,74,3,4,10,0]),([w6,w15,w0,w3,w2,w1,w23],[1,6,2,7,5,10,51,15,9,3,4,8,71,73,54,0]),([w6,w0,w7,w2,w1,w23],[66,1,7,6,5,2,4,9,28,26,56,53,3,64,0])]
noncomputable def s12_G6x6:=[([w0,w3,w7,w2,w18,w1],[16,53,2,9,3,1,68,11,96,69,4,29,6,32,52,0]),([w80,w6,w0,w3,w1],[52,51,9,7,1,10,4,6,2,28,11,57]),([w79,w81,w6,w3,w2,w1],[63,51,1,7,6,5,2,8,53,19,3,0]),([w36,w6,w3,w7,w2,w1],[64,12,2,51,1,11,7,10,20,13,4,53,9,62,0]),([w6,w0,w3,w176,w2,w1],[51,1,9,52,10,7,16,11,53,61,17,0]),([w6,w0,w3,w134,w2,w1],[51,1,7,63,9,11,15,53,6,3,2,57,0]),([w232,w6,w0,w3,w1],[52,51,4,5,11,10,61,59,57,55,54])]
noncomputable def s12_G6x7:=[([w0,w3,w2,w18,w1,w89],[87,11,53,22,1,2,94,17,8,4,18,14,5,6,52,0]),([w29,w0,w3,w18,w1],[52,4,5,11,1,2,14,34,53,3,22,17,99,0]),([w29,w24,w6,w0,w3,w2,w1],[2,10,4,1,6,8,20,21,52,62,7,9,5,24,23,45,43,51,0]),([w56,w0,w3,w2,w1,w23],[14,4,1,2,7,6,30,22,9,5,79,73,53,3,66,8,52,69,0]),([w24,w6,w0,w3,w2,w1,w17],[20,1,13,8,2,7,15,21,23,5,24,3,19,45,42,6,75,52,62]),([w6,w0,w3,w2,w306,w1],[52,4,8,10,1,28,6,7,16,83,12,61,17,11,54,60]),([w36,w6,w0,w3,w2,w1,w23],[1,2,7,10,5,9,51,13,54,8,21,55,52,0]),([w6,w15,w3,w2,w1,w89],[58,53,51,7,8,4,1,2,5,6,10,3,13,15,0])]
noncomputable def s12_D6:=(BN (BN (BN (BN (BL s12_G6x0) (BL s12_G6x1)) (BL s12_G6x2)) (BL s12_G6x3)) (BN (BN (BL s12_G6x4) (BL s12_G6x5)) (BN (BL s12_G6x6) (BL s12_G6x7))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LL s12_B s12_W s12_I5 s12_C6x1)) (LL s12_B s12_W s12_I5 s12_C6x2)) (LL s12_B s12_W s12_I5 s12_C6x3)) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x4) (LL s12_B s12_W s12_I5 s12_C6x5)) (LN (LL s12_B s12_W s12_I5 s12_C6x6) (LL s12_B s12_W s12_I5 s12_C6x7))))
noncomputable def s12_G7x0:=[([w24,w6,w0,w3,w2,w1],[1,10,6,56,9,7,20,2,67,65,15,70,51,23,11,21,5,3,54,52,59,57,0]),([w0,w3,w2,w18,w1],[14,8,12,32,4,57,55,3,1,2,5,11,17,9,69,53,59,0]),([w36,w6,w0,w3,w2,w1],[61,11,12,54,7,10,5,51,9,55,52,20,59,57,0]),([w63,w6,w0,w3,w2,w1],[51,53,7,1,9,2,5,58,39,6,4,8,56,100]),([w79,w6,w0,w3,w2,w1],[53,11,2,6,63,5,7,1,4,51,9,10,3,20,35,0]),([w56,w0,w3,w2,w1],[14,4,11,12,30,59,55,9,2,1,7,6,53,58,79,57,0]),([w6,w15,w0,w3,w2,w1],[53,2,6,1,13,5,8,7,9,58,84,15,51,10,3,4,19,40,59,57,56,0]),([w6,w0,w3,w2,w111,w1],[53,52,51,1,2,5,8,3,58,55,54])]
noncomputable def s12_G7x1:=[([w6,w0,w3,w7,w2,w1],[58,16,1,56,7,2,4,11,6,24,53,3,9,59,57,55,52,0]),([w29,w6,w0,w3,w2,w1],[52,4,5,10,6,11,27,21,61,55,53,81,7,59,57,60,0]),([w6,w0,w3,w2,w1,w89],[58,8,51,1,7,6,4,53,2,5,27,3,20,40,10,23,59,57,55,52,0]),([w6,w0,w3,w2,w1,w23],[1,10,4,6,2,7,56,9,73,71,51,72,28,21,3,8,54,52,0]),([w6,w0,w3,w2,w48,w1],[52,13,9,12,56,7,4,53,51,61,17,28,23,55,59,57,0]),([w6,w0,w3,w2,w1,w17],[52,13,11,5,7,4,27,21,61,55,53,82,3,6,59,57,60,0]),([w81,w6,w0,w3,w2,w1],[51,7,1,58,5,6,13,23,53,2,27,4,3,10,35,52,0])]
noncomputable def s12_D7:=(BN (BL s12_G7x0) (BL s12_G7x1))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1))
noncomputable def s12_G8x0:=[([w6,w0,w3,w2,w1],[1,10,4,6,8,16,2,7,5,57,59,56,11,12,23,9,24,55,3,0])]
noncomputable def s12_D8:=(BL s12_G8x0)
theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LL s12_B s12_W s12_I7 s12_C8x0)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearchT s12_B s12_I8 48 (rfl)
def s13_T : Nat := 0x35e035e035e035e035e035e035e035e
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s3_B s3_L rfl,mkSlice (w:=0) s13_B s3_B s3_L rfl,mkSlice (w:=0) s13_B s6_B s6_L rfl,mkSlice (w:=0) s13_B s6_B s6_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (2,[(2,0,1)]))) (RN (RL (3,[(1,0,1)])) (RL (0,[(2,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (1,[(1,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(2,0,1)]))) (RN (RL (2,[(1,0,1)])) (RL (1,[(2,0,2)])))) (RN (RN (RL (3,[])) (RL (1,[(1,0,1)]))) (RL (0,[(1,0,2)])))))
def s13_t : Tabs := (14,29,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (6,10))) (RN (RL (6,5)) (RL (2,7)))) (RN (RN (RL (3,5)) (RL (3,0))) (RN (RL (3,7)) (RL (9,10))))) (RN (RN (RN (RL (6,7)) (RL (6,12))) (RN (RL (4,0)) (RL (8,10)))) (RN (RN (RL (1,0)) (RL (4,14))) (RL (4,12))))) (RN (RN (RN (RN (RL (3,10)) (RL (9,12))) (RN (RL (2,10)) (RL (1,11)))) (RN (RN (RL (2,0)) (RL (4,5))) (RL (3,11)))) (RN (RN (RN (RL (1,5)) (RL (8,13))) (RN (RL (8,12)) (RL (6,14)))) (RN (RN (RL (8,0)) (RL (9,13))) (RL (9,5)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w92,w6,w7,w2],[5,14,6,1,19,9,32]),([w80,w0,w3,w18],[2,13,1,7,3,18,31]),([w158,w6,w7,w2],[1,11,5,10,9,8,2,32]),([w92,w0,w18,w48],[6,1,11,2,32]),([w7,w18,w48],[7,9,6,1,2,34,35]),([w0,w7,w18,w48],[7,3,2,34,6]),([w6,w7,w18,w48],[6,1,5,35,7]),([w92,w7,w2,w18],[6,1,5,2,19,35,32])]
noncomputable def s13_G3x1:=[([w235,w3,w2],[11,9,1,8,18,4,2,19]),([w149,w0,w3,w18],[2,4,1,11,3,5,9,31]),([w80,w3,w7,w18],[7,9,2,5,18,34,31]),([w80,w6,w7,w48],[7,9,5,8,31]),([w6,w275,w3,w2],[9,4,8,1,18,2,11,17,30,33]),([w159,w6,w7,w2],[7,5,10,4,1,9,2,35,33]),([w150,w0,w3,w18],[6,2,4,8,3,5,34,30]),([w266,w0,w3,w2],[3,2,1,4,9,8,5,19,16,30])]
noncomputable def s13_D3:=(BN (BL s13_G3x0) (BL s13_G3x1))
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C3x1 : K true s13_T s13_t 2 s13_D2 s13_G3x1 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LN (LL s13_B s13_W s13_I2 s13_C3x0) (LL s13_B s13_W s13_I2 s13_C3x1))
noncomputable def s13_G4x0:=[([w92,w6,w0,w3,w2],[1,3,15,14,6,11,4,25,30,31,0]),([w0,w3,w18,w48],[6,7,3,1,16,2,37,34,31,30,0]),([w6,w0,w3,w18,w48],[6,1,16,14,15,18,20,30,31,32,0])]
noncomputable def s13_G4x1:=[([w56,w0,w3,w7,w2],[3,7,10,8,13,2,5,6,17,39]),([w165,w6,w3,w7,w2],[8,5,10,7,35,9,1,14,4,17]),([w80,w6,w0,w3,w2],[3,1,12,13,7,8,10,26,33,32,0]),([w6,w46,w3,w7,w2],[8,9,1,5,10,40,2,17,33,30,0]),([w3,w7,w2,w18],[2,9,7,5,1,6,36,4,37,8,34,35,0]),([w0,w3,w7,w2,w18],[2,3,7,13,34,6,8,31,0]),([w6,w3,w7,w2,w18],[5,1,6,14,35,7,4,32,0]),([w6,w3,w7,w182,w2],[8,9,10,5,29,1,7,2,4,17,40,30,0]),([w250,w6,w0,w3,w2],[22,10,13,12,3,15,1,2]),([w56,w3,w7,w2],[9,7,19,8,35,36,2,4,39]),([w6,w3,w7,w2,w111],[7,3,10,1,19,5,2,31,33,32,0])]
noncomputable def s13_G4x2:=[([w92,w0,w3,w2,w18],[6,1,11,2,4,3,25,15,31,30,32,0]),([w6,w0,w3,w2,w197],[7,3,10,15,1,2,5,12,6,4,8]),([w6,w7,w2,w48],[7,6,1,9,17,5,36,35,32,33,0]),([w6,w0,w7,w2,w48],[7,3,17,13,12,19,23,33,32,31,0]),([w158,w6,w0,w3,w2],[10,3,1,8,11,4,9,20,2,12,30,33,0])]
noncomputable def s13_G4x3:=[([w247,w6,w0,w3,w2],[15,3,4,10,22,13,1,18,2]),([w6,w0,w3,w2,w194],[6,1,4,12,3,2,15,7,5,11,8]),([w161,w6,w0,w3,w2],[4,3,10,13,6,1,11,21,2,23,16,30,31]),([w165,w6,w0,w3,w2],[10,1,4,14,7,3,8,21,20,5,16,30,32,33]),([w259,w6,w0,w3,w2],[12,1,4,14,10,3,7,21,5,19,30,31]),([w80,w6,w3,w7,w2],[7,9,8,5,10,12,1,26,32,33,31,0]),([w63,w6,w3,w2,w18],[1,6,11,4,14,5,2,7,16,38]),([w149,w6,w0,w3,w2],[4,3,1,12,8,10,9,5,23,30,33,0]),([w63,w3,w2,w18],[1,6,4,2,9,18,11,34,37,5,8,38]),([w0,w3,w2,w18,w193],[4,1,11,2,5,34,3,6,16,10,0]),([w6,w3,w7,w2,w197],[7,9,10,2,12,17,5,1,8,36,0])]
noncomputable def s13_G4x4:=[([w6,w0,w3,w2,w193],[11,3,1,4,10,9,2,7,5,19,6,16,8]),([w56,w63,w3,w2],[9,8,1,4,18,39,19,38,2,5,31,32,34,35,0]),([w150,w6,w0,w3,w2],[6,3,4,12,1,15,8,5,30,32,33,0]),([w0,w3,w95,w2,w18],[6,1,4,3,18,2,5,32,30,31,0]),([w260,w6,w0,w3,w2],[27,4,12,14,15,1,3,5]),([w0,w46,w3,w2,w18],[4,1,2,3,11,34,5,16,30,31,0]),([w6,w0,w3,w182,w2],[8,3,1,4,10,9,18,7,2,5,6,11,16]),([w159,w6,w0,w3,w2],[7,10,1,15,3,12,2,4,30,33,31,0]),([w0,w3,w2,w18,w194],[6,1,4,5,16,2,3,11,15,37,0]),([w161,w0,w3,w2,w18],[11,2,4,6,34,1,13,3,16,10])]
noncomputable def s13_D4:=(BN (BN (BN (BL s13_G4x0) (BL s13_G4x1)) (BL s13_G4x2)) (BN (BL s13_G4x3) (BL s13_G4x4)))
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x1 : K true s13_T s13_t 3 s13_D3 s13_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x2 : K true s13_T s13_t 3 s13_D3 s13_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x3 : K true s13_T s13_t 3 s13_D3 s13_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C4x4 : K true s13_T s13_t 3 s13_D3 s13_G4x4 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LN (LN (LN (LL s13_B s13_W s13_I3 s13_C4x0) (LL s13_B s13_W s13_I3 s13_C4x1)) (LL s13_B s13_W s13_I3 s13_C4x2)) (LN (LL s13_B s13_W s13_I3 s13_C4x3) (LL s13_B s13_W s13_I3 s13_C4x4)))
noncomputable def s13_G5x0:=[([w63,w6,w3,w2],[9,8,14,32,33,1,4,12,5,38,43,30,0]),([w6,w0,w46,w3,w2],[4,10,12,15,1,3,30,33,40,2,5,41,0]),([w6,w0,w3,w2,w48],[7,6,3,1,24,15,32,31,12,28,30,33,0]),([w6,w3,w7,w2],[9,14,7,8,32,1,5,35,36,17,33,0]),([w6,w0,w3,w7,w2],[3,14,7,8,13,33,32,35,36,17,0]),([w6,w0,w3,w2,w111],[3,11,7,13,14,1,28,31,27,33,30,32,0]),([w0,w3,w2,w18],[6,4,1,31,3,13,2,11,34,37,16,30,0]),([w6,w0,w3,w2,w18],[1,4,6,11,14,30,13,31,34,37,16,0]),([w56,w0,w3,w2],[6,4,30,10,15,31,3,13,2,39,42,33,0]),([w6,w0,w3,w95,w2],[1,14,6,8,13,3,24,32,22,30,33,31,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
noncomputable def s13_G6x0:=[([w6,w0,w3,w2],[7,6,4,14,15,3,1,12,13,30,33,32,31,0])]
noncomputable def s13_D6:=(BL s13_G6x0)
theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_C6x0)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 5 (rfl)
def s14_T : Nat := 0xaffefffcaffefffcaffefffcaffefffc
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s9_B s9_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D5 : BTree StP := BL []
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := levelEmpty
noncomputable def s14_G6x0:=[([w6,w0,w3,w2,w1],[1])]
noncomputable def s14_D6:=(BL s14_G6x0)
theorem s14_C6x0 : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LL s14_B s14_W s14_I5 s14_C6x0)
theorem s14_L : LowN true s14_R s14_T 7 := lowSearchT s14_B s14_I6 48 (rfl)
def s15_T : Nat := 0x35efefe035efefe035efefe035efefe
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,5,21)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s15_B s13_B s13_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,0,s15_C.map (mkCut true s15_Z),RE,RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D6 : BTree StP := BL []
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := levelEmpty
noncomputable def s15_G7x0:=[([w6,w0,w3,w2,w1],[1])]
noncomputable def s15_D7:=(BL s15_G7x0)
theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LL s15_B s15_W s15_I6 s15_C7x0)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchT s15_B s15_I7 48 (rfl)
def s16_T : Nat := 0x3fcfefc03fcfefc03fcfefc03fcfefc
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,2,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s4_B s4_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D5 : BTree StP := BL []
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := levelEmpty
noncomputable def s16_G6x0:=[([w6,w0,w3,w2,w1],[1])]
noncomputable def s16_D6:=(BL s16_G6x0)
theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_C6x0)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 48 (rfl)
def s17_T : Nat := 0x3efe3efe3efe3efe3efe3efe3efe3efe
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s1_B s1_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0x1efe1efe1efe1efe1efe1efe1efe1efe
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s1_B s1_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0x3ffffaa03ffffaa03ffffaa03ffffaa
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,24,28),(3,0,8),(4,0,16)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,3,4,2])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s17_B s17_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w6,w0,w3,w2,w1],[1])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 48 (rfl)
def s20_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s2_B s2_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 5 (rfl)
def s21_T : Nat := 0xaffeaffeaffeaffeaffeaffeaffeaffe
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s3_B s3_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x3fe03fe03fe03fe03fe03fe03fe03fe
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s6_B s6_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w6,w0,w3,w2],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def stop_T : Nat := 0x333303ff7776ffaa333303ff7776ffaa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,0,8),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x55555555555555555555555555555555,9,[2,4,3,1,5]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,7,[0,3,4,5]),(0x33333333333333333333333333333333,7,[4,0,3,5,2]),(0xff00ff0000000000ff00ff,6,[2,0,4,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,7,[0,3,4,5]),(0x550055005500550055005500550055,6,[2,5,4,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[3,0,5,4,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[2,0,5,4,1]),(0xff00000000000000ff0000,4,[2,0,1]),(0x50505050505050505050505050505050,6,[4,3,1,5]),(0x3333000033330000333300003333,5,[0,3,5,2]),(0xf000f000f000f000f000f000f000f0,5,[0,5,4,1]),(0xffff0000ffff0000ffff0000ffff,6,[0,1,2,3,5]),(0xf0f0f0f000000000f0f0f0f,5,[3,0,1,4]),(0x3030000030300000303000003030,4,[0,3,5]),(0x11111111111111111111111111111111,6,[4,3,5,2]),(0xc000c000c000c000c000c000c000c,4,[0,5,4]),(0x30303030303030303030303030303030,5,[4,0,3,5]),(0xf0000000f0000000f0000000f0000,4,[0,5,1]),(0xf0f0000000000000f0f0000,4,[3,0,1]),(0x1111000011110000111100001111,4,[3,5,2]),(0xffff000000000000ffff0000,5,[2,3,0,1]),(0xff000000ff000000ff000000ff0000,5,[2,0,5,1]),(0xc0c00000c0c00000c0c00000c0c,4,[0,3,5]),(0xc0c0c0c000000000c0c0c0c0,4,[3,0,4]),(0x40404040404040404040404040404040,4,[3,4,5]),(0x55550000555500005555000055550000,5,[2,3,1,5]),(0x550000005500000055000000550000,4,[2,1,5]),(0xf000f00000000000f000f0,4,[0,4,1]),(0xf000f00000000000f000f,4,[0,1,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=6) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=2) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=4) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s17_B s17_L rfl,mkSlice (w:=4) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=4) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=2) stop_B s6_B s6_L rfl,mkSlice (w:=4) stop_B s21_B s21_L rfl,mkSlice (w:=16) stop_B s6_B s6_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s1_B s1_L rfl,mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s22_B s22_L rfl,mkSlice (w:=2) stop_B s3_B s3_L rfl,mkSlice (w:=6) stop_B s3_B s3_L rfl,mkSlice (w:=6) stop_B s6_B s6_L rfl,mkSlice (w:=16) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=4) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s2_B s2_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (20,[])) (RL (3,[(2,0,1)]))) (RL (3,[(2,1,3)]))) (RN (RL (11,[(1,0,1),(0,2,3)])) (RL (1,[(2,1,2)])))) (RN (RN (RL (29,[])) (RL (0,[(1,1,2),(1,2,3),(2,6,4)]))) (RN (RL (0,[(1,0,3),(0,1,3),(0,1,4)])) (RL (1,[(1,0,3),(1,1,2),(0,3,5)]))))) (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,1,2),(0,1,4)]))) (RL (0,[(1,0,3),(1,1,4),(0,5,6),(0,3,4)]))) (RN (RL (0,[(2,1,4)])) (RL (0,[(1,0,3),(3,1,4)])))) (RN (RN (RL (1,[(1,0,3),(0,1,3),(1,1,4)])) (RL (0,[(1,0,3),(0,1,3),(1,2,4)]))) (RN (RL (0,[(1,0,3),(0,3,4),(2,1,4)])) (RL (0,[(1,0,3),(3,2,4),(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(1,2,4),(0,1,4)]))) (RL (0,[(1,0,3),(1,1,4),(0,5,6),(3,3,4)]))) (RN (RL (6,[(1,1,2),(1,0,5)])) (RL (2,[(0,2,3),(1,2,3)])))) (RN (RN (RL (2,[(1,1,2),(1,5,3)])) (RL (0,[(1,0,3),(0,3,4),(3,2,4)]))) (RN (RL (0,[(1,0,3),(0,1,3),(3,6,4)])) (RL (0,[(1,3,4)]))))) (RN (RN (RN (RL (22,[])) (RL (0,[(1,1,4),(1,3,4)]))) (RN (RL (0,[(0,1,3),(1,5,2),(3,4,6)])) (RL (0,[(1,0,3),(1,1,2),(0,3,6),(0,5,6)])))) (RN (RN (RL (1,[(1,0,3),(1,1,2)])) (RL (0,[(1,0,3),(0,1,3),(1,1,2),(0,5,7)]))) (RN (RL (0,[(0,1,3),(1,5,2),(2,4,6)])) (RL (0,[(0,1,4),(3,5,0),(2,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3),(3,3,4),(0,6,1)]))) (RL (0,[(1,0,3),(3,2,4)]))) (RN (RL (1,[(1,0,3),(0,1,3)])) (RL (4,[(1,2,3),(2,4,1)])))) (RN (RN (RL (2,[(0,2,3),(1,1,2),(1,6,3)])) (RL (0,[(2,0,3),(1,1,4)]))) (RN (RL (0,[(1,0,3),(0,1,3),(3,2,4)])) (RL (17,[(1,1,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (0,[(1,1,2),(1,3,4)]))) (RL (0,[(1,0,3),(0,3,4),(3,2,4),(2,5,7)]))) (RN (RL (1,[(1,0,3),(2,1,3),(3,1,4)])) (RL (0,[(1,0,3),(1,2,4)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,3),(0,1,3),(0,2,4)]))) (RN (RL (0,[(1,0,3),(1,2,4),(1,6,1)])) (RL (1,[(1,0,3),(0,1,3),(1,5,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (1,[(1,0,3),(1,0,1),(2,5,3)]))) (RL (0,[(1,1,4),(0,1,4),(2,5,6)]))) (RN (RL (0,[(0,1,4),(1,5,2)])) (RL (0,[(3,2,4),(1,3,4)])))) (RN (RN (RL (14,[(1,0,2)])) (RL (4,[(1,0,3),(1,1,2),(3,3,5)]))) (RN (RL (9,[(1,0,3)])) (RL (0,[(1,0,3),(0,1,4)]))))) (RN (RN (RN (RL (11,[])) (RL (0,[(3,2,4),(1,0,5),(2,2,4)]))) (RN (RL (1,[(1,0,3),(1,2,3),(3,2,4)])) (RL (0,[(0,1,3),(2,2,4)])))) (RN (RN (RL (3,[(1,0,3),(0,2,3)])) (RL (0,[(2,1,4),(1,5,2)]))) (RN (RL (2,[(3,2,3),(1,5,0)])) (RL (0,[(1,1,4),(0,5,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (0,[(3,2,4),(1,5,0),(2,1,4)]))) (RL (12,[(1,0,4),(1,1,2),(0,6,4)]))) (RN (RL (22,[(1,1,2),(1,0,3)])) (RL (1,[(2,1,3),(1,4,2)])))) (RN (RN (RL (16,[(1,0,1)])) (RL (4,[(1,1,2),(3,3,4)]))) (RN (RL (7,[])) (RL (1,[(1,0,3),(0,1,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (26,[])) (RL (0,[(3,1,4),(1,3,4)]))) (RL (0,[(1,0,3),(1,1,2),(2,2,4)]))) (RN (RL (1,[(1,0,3),(1,2,4)])) (RL (0,[(1,0,3),(1,1,4),(2,6,2)])))) (RN (RN (RL (1,[(1,2,3)])) (RL (0,[(1,0,3),(0,1,3),(2,2,4),(2,5,7)]))) (RN (RL (3,[(0,1,3),(1,0,3),(0,5,2)])) (RL (0,[(2,2,4),(1,5,1),(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (27,[])) (RL (0,[(1,2,4),(0,1,4),(1,6,0)]))) (RL (0,[(1,0,3),(1,1,4),(0,5,6)]))) (RN (RL (2,[(2,2,3)])) (RL (0,[(1,0,3),(1,1,2)])))) (RN (RN (RL (3,[(1,0,3)])) (RL (0,[(1,2,3),(2,5,4)]))) (RN (RL (6,[(1,1,2),(0,4,5)])) (RL (0,[(1,0,3),(0,1,4),(1,6,2)]))))) (RN (RN (RN (RL (17,[])) (RL (0,[(1,2,4),(3,2,4)]))) (RN (RL (1,[(1,0,3),(1,1,2),(2,5,3)])) (RL (0,[(2,3,4),(1,5,2),(2,2,4)])))) (RN (RN (RL (7,[(1,1,2),(1,0,4),(0,3,4)])) (RL (0,[(0,1,3),(1,5,2),(0,4,6)]))) (RN (RL (0,[(1,2,4),(1,1,2),(0,6,4)])) (RL (0,[(0,1,4),(3,5,0),(1,3,6),(2,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(0,1,4),(3,5,0)]))) (RL (7,[(1,0,4),(1,1,2),(3,4,6)]))) (RN (RL (0,[(1,0,3),(0,3,4),(3,6,1)])) (RL (0,[(0,1,3),(1,5,2),(1,2,4)])))) (RN (RN (RL (10,[(1,0,2)])) (RL (0,[(1,0,3),(3,1,4),(1,1,4)]))) (RN (RL (1,[(1,1,3)])) (RL (0,[(2,0,3),(3,2,4),(2,2,4)]))))) (RN (RN (RN (RL (9,[])) (RL (0,[(2,1,4),(3,2,4)]))) (RN (RL (2,[(1,2,3)])) (RL (0,[(1,0,3),(1,1,2),(1,2,4)])))) (RN (RN (RL (1,[(1,0,3),(2,2,4)])) (RL (0,[(1,0,3),(0,1,3),(3,2,4),(1,7,1)]))) (RN (RL (0,[(1,1,2),(2,5,4)])) (RL (0,[(1,0,3),(0,3,4),(0,1,4)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,2),(1,5,4)]))) (RL (7,[(1,1,2),(1,0,4),(0,6,3)]))) (RN (RL (0,[(0,1,3),(1,5,2),(1,4,6)])) (RL (0,[(2,0,3),(1,1,2)])))) (RN (RN (RL (19,[(1,0,1)])) (RL (1,[(1,0,3),(2,1,4)]))) (RN (RL (4,[(1,1,2)])) (RL (3,[(1,0,3),(2,4,1)]))))) (RN (RN (RN (RL (2,[(1,1,3)])) (RL (4,[(1,2,3)]))) (RN (RL (2,[(0,2,3)])) (RL (0,[(0,1,3),(1,5,2),(2,2,4)])))) (RN (RN (RL (4,[(1,0,3),(3,1,4)])) (RL (0,[(3,2,4),(0,1,5),(1,0,6)]))) (RN (RL (0,[(2,1,3),(1,5,4)])) (RL (0,[(1,1,4),(3,3,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,2,4),(3,5,0)]))) (RL (5,[(1,0,3),(0,1,3)]))) (RN (RL (5,[(0,1,2)])) (RL (0,[(1,1,2),(1,2,4)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(2,0,3),(3,2,4),(1,5,6)]))) (RN (RL (0,[(0,1,4)])) (RL (7,[(1,1,2),(3,4,5)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(1,2,4),(0,1,4)]))) (RL (0,[(1,0,3),(1,1,2),(0,5,6),(2,2,4)]))) (RN (RL (0,[(1,1,4)])) (RL (0,[(1,0,3),(2,1,4),(1,6,2),(0,5,7)])))) (RN (RN (RL (3,[(1,0,3),(0,1,3)])) (RL (0,[(2,0,3),(3,1,4)]))) (RN (RL (1,[(1,0,3),(2,1,3),(1,5,2)])) (RL (0,[(1,0,3),(3,2,4),(2,5,6),(2,2,4)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(1,2,4),(0,1,4),(1,6,2)]))) (RL (1,[(1,0,3),(0,1,3),(1,5,2),(1,1,4)]))) (RN (RL (1,[(1,0,3),(3,2,4)])) (RL (0,[(0,1,3),(1,5,2),(0,4,6),(1,4,6)])))) (RN (RN (RL (11,[(1,0,1)])) (RL (8,[(1,0,1)]))) (RN (RL (5,[(0,1,3)])) (RL (0,[(1,0,3),(0,1,4),(2,1,4)]))))) (RN (RN (RN (RL (1,[(1,0,3),(1,2,3)])) (RL (0,[(1,0,3),(1,2,4),(1,1,2),(0,7,4)]))) (RN (RL (0,[(0,1,4),(1,1,2),(2,6,4)])) (RL (0,[(2,0,3),(1,2,4),(3,2,4)])))) (RN (RN (RL (0,[(1,1,4),(0,1,4)])) (RL (0,[(1,0,3),(0,1,3),(3,2,4),(2,5,7)]))) (RN (RL (0,[(3,2,4)])) (RL (0,[(0,1,4),(3,5,0),(1,3,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (23,[])) (RL (3,[(1,0,1)]))) (RL (0,[(1,0,3),(1,1,2),(0,6,4)]))) (RN (RL (3,[(2,0,3)])) (RL (1,[(1,2,3),(2,4,1)])))) (RN (RN (RL (2,[(1,1,3),(2,2,3)])) (RL (3,[(1,0,3),(2,1,3)]))) (RN (RL (2,[(1,1,3),(2,2,3),(3,6,4)])) (RL (0,[(2,0,3),(2,2,4)]))))) (RN (RN (RN (RL (5,[])) (RL (7,[(1,1,2),(1,4,5)]))) (RN (RL (2,[(1,1,3),(2,2,3),(1,6,0)])) (RL (0,[(1,0,3),(0,2,4),(1,6,1),(0,5,7)])))) (RN (RN (RL (6,[(1,1,2)])) (RL (0,[(1,0,3),(0,1,3),(2,2,4),(1,7,1)]))) (RN (RL (0,[(1,1,2),(0,5,4),(1,2,6)])) (RL (0,[(1,0,3),(2,1,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,0,3),(3,1,2)]))) (RL (2,[(0,2,3),(1,5,1)]))) (RN (RL (0,[(2,0,3),(3,2,4)])) (RL (0,[(2,0,3),(1,2,4)])))) (RN (RN (RL (2,[(1,1,3),(2,5,2)])) (RL (0,[(1,0,3),(3,2,4),(2,5,6)]))) (RN (RL (20,[(0,1,2)])) (RL (0,[(1,0,3),(1,1,4),(3,3,4)]))))) (RN (RN (RN (RL (6,[])) (RL (9,[(0,2,3),(1,0,3)]))) (RN (RL (3,[(1,0,3),(0,4,2)])) (RL (0,[(1,0,3),(2,2,4),(2,5,6),(2,1,3)])))) (RN (RN (RL (0,[])) (RL (0,[(3,2,4),(0,1,5)]))) (RN (RL (5,[(3,1,3)])) (RL (0,[(1,1,4),(2,5,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (24,[])) (RL (0,[(3,2,4),(1,5,0),(0,1,4)]))) (RL (0,[(1,0,3),(0,1,4),(2,5,6)]))) (RN (RL (3,[(3,1,3)])) (RL (0,[(1,2,4),(0,1,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(1,1,2),(3,3,4)]))) (RN (RL (25,[])) (RL (0,[(1,0,3),(2,2,4),(2,1,3)]))))) (RN (RN (RN (RN (RL (28,[])) (RL (0,[(1,2,4),(1,3,4)]))) (RL (8,[(1,0,2)]))) (RN (RL (6,[(1,1,2),(3,0,5)])) (RL (0,[(1,0,3),(3,2,4),(1,6,1)])))) (RN (RN (RL (1,[(1,0,3),(1,1,4)])) (RL (2,[(2,2,3),(3,5,4)]))) (RN (RL (0,[(1,0,3),(0,1,3),(2,2,4)])) (RL (0,[(1,0,3),(1,2,4),(3,2,4)])))))) (RN (RN (RN (RN (RN (RL (18,[(1,0,1)])) (RL (0,[(3,2,4),(2,0,5),(2,2,4)]))) (RL (0,[(2,1,2)]))) (RN (RL (5,[(1,0,3)])) (RL (1,[(1,1,2),(0,3,4),(1,0,5)])))) (RN (RN (RL (1,[(1,0,3),(3,1,4)])) (RL (0,[(1,2,4),(2,1,3),(1,6,4)]))) (RN (RL (4,[(1,0,3),(1,2,3)])) (RL (0,[(1,0,3),(0,1,4),(2,5,6),(2,1,4)]))))) (RN (RN (RN (RL (1,[(1,0,3),(0,1,3),(1,1,4),(3,5,6)])) (RL (0,[(1,1,2),(0,5,4)]))) (RN (RL (1,[(1,0,3),(0,2,4),(1,2,3)])) (RL (6,[(1,1,2),(3,2,4)])))) (RN (RN (RL (3,[(0,1,3)])) (RL (0,[(3,1,4)]))) (RN (RL (1,[(1,1,2),(1,3,4)])) (RL (0,[(0,1,4),(1,5,0),(2,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(1,0,3),(0,1,3),(3,6,4),(0,1,4)]))) (RL (0,[(1,1,2)]))) (RN (RL (12,[(1,1,2),(1,0,4)])) (RL (1,[(1,1,2),(2,3,4)])))) (RN (RN (RL (2,[(1,1,3),(0,2,3)])) (RL (2,[(2,2,3),(1,5,0)]))) (RN (RL (3,[(1,1,3)])) (RL (13,[(0,2,3)]))))) (RN (RN (RN (RL (21,[(1,0,3)])) (RL (0,[(0,1,4),(3,2,4)]))) (RN (RL (1,[(1,0,3),(1,1,2),(2,1,3)])) (RL (0,[(1,0,3),(1,1,2),(0,5,6),(1,2,4)])))) (RN (RN (RL (10,[(0,2,3),(1,0,2)])) (RL (2,[(3,2,3),(3,5,4)]))) (RN (RL (0,[(0,1,4),(1,5,2),(3,2,4)])) (RL (0,[(3,2,4),(1,0,5)])))))) (RN (RN (RN (RN (RN (RL (23,[(1,0,2)])) (RL (0,[(0,1,4),(1,2,4),(1,6,1)]))) (RL (5,[(2,0,3)]))) (RN (RL (0,[(1,0,3),(1,1,4)])) (RL (0,[(2,0,3)])))) (RN (RN (RL (1,[(1,0,3),(2,1,3)])) (RL (0,[(1,0,3)]))) (RN (RL (0,[(1,0,3),(1,1,2),(2,6,4)])) (RL (0,[(1,0,3),(2,2,4)]))))) (RN (RN (RN (RL (15,[(3,1,2)])) (RL (0,[(1,0,3),(1,1,2),(0,5,6)]))) (RN (RL (1,[(1,0,3),(0,1,3),(1,5,2)])) (RL (0,[(0,1,3),(1,5,2),(3,2,4)])))) (RN (RN (RL (1,[(1,0,3),(3,2,3)])) (RL (0,[(1,2,4)]))) (RN (RL (0,[(3,2,4),(2,1,3),(1,6,4)])) (RL (0,[(3,2,4),(0,1,4),(1,6,0)]))))))))))
def stop_t : Tabs := (277,123,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (11,42)) (RL (8,16))) (RN (RL (17,16)) (RL (7,23)))) (RN (RN (RL (26,19)) (RL (30,50))) (RN (RL (52,50)) (RL (15,23))))) (RN (RN (RN (RL (24,16)) (RL (1,2))) (RN (RL (35,42)) (RL (61,62)))) (RN (RN (RL (20,4)) (RL (61,47))) (RN (RL (25,27)) (RL (18,4)))))) (RN (RN (RN (RN (RL (1,0)) (RL (34,42))) (RN (RL (34,19)) (RL (52,54)))) (RN (RN (RL (34,23)) (RL (30,23))) (RN (RL (18,19)) (RL (11,2))))) (RN (RN (RN (RL (60,45)) (RL (30,31))) (RN (RL (11,19)) (RL (35,43)))) (RN (RN (RL (18,6)) (RL (34,2))) (RL (30,27)))))) (RN (RN (RN (RN (RN (RL (18,16)) (RL (9,0))) (RN (RL (52,51)) (RL (38,42)))) (RN (RN (RL (29,44)) (RL (14,6))) (RN (RL (5,4)) (RL (22,62))))) (RN (RN (RN (RL (37,44)) (RL (38,50))) (RN (RL (36,44)) (RL (61,45)))) (RN (RN (RL (7,19)) (RL (14,27))) (RN (RL (39,50)) (RL (25,16)))))) (RN (RN (RN (RN (RL (41,42)) (RL (18,50))) (RN (RL (60,44)) (RL (34,6)))) (RN (RN (RL (32,0)) (RL (24,0))) (RN (RL (60,59)) (RL (7,6))))) (RN (RN (RN (RL (29,27)) (RL (24,27))) (RN (RL (39,43)) (RL (39,51)))) (RN (RN (RL (15,27)) (RL (3,0))) (RL (37,45))))))) (RN (RN (RN (RN (RN (RN (RL (20,16)) (RL (17,19))) (RN (RL (3,2)) (RL (10,27)))) (RN (RN (RL (20,6)) (RL (48,0))) (RN (RL (12,44)) (RL (22,27))))) (RN (RN (RN (RL (21,19)) (RL (15,43))) (RN (RL (29,31)) (RL (40,2)))) (RN (RN (RL (41,45)) (RL (18,58))) (RN (RL (14,42)) (RL (28,16)))))) (RN (RN (RN (RN (RL (8,0)) (RL (34,50))) (RN (RL (26,58)) (RL (10,0)))) (RN (RN (RL (13,44)) (RL (38,44))) (RN (RL (3,19)) (RL (52,23))))) (RN (RN (RN (RL (18,2)) (RL (60,58))) (RN (RL (40,42)) (RL (36,4)))) (RN (RN (RL (10,6)) (RL (22,19))) (RL (15,44)))))) (RN (RN (RN (RN (RN (RL (41,44)) (RL (13,45))) (RN (RL (60,47)) (RL (35,50)))) (RN (RN (RL (40,0)) (RL (14,44))) (RN (RL (10,2)) (RL (20,62))))) (RN (RN (RN (RL (21,23)) (RL (17,0))) (RN (RL (26,42)) (RL (22,54)))) (RN (RN (RL (10,42)) (RL (26,50))) (RL (60,46))))) (RN (RN (RN (RN (RL (26,27)) (RL (39,44))) (RN (RL (48,16)) (RL (39,46)))) (RN (RN (RL (30,58)) (RL (22,6))) (RN (RL (30,42)) (RL (11,6))))) (RN (RN (RN (RL (39,42)) (RL (30,44))) (RN (RL (1,4)) (RL (38,31)))) (RN (RN (RL (11,27)) (RL (22,58))) (RL (1,16)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D1 : BTree StP := BL []
theorem stop_I1 : LevelNT true stop_T 1 stop_D1 := levelEmpty
noncomputable def stop_G2x0:=[([w33,w53,w8],[1,3,5,9])]
noncomputable def stop_D2:=(BL stop_G2x0)
theorem stop_C2x0 : K true stop_T stop_t 1 stop_D1 stop_G2x0 = true := rfl
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := (LL stop_B stop_W stop_I1 stop_C2x0)
noncomputable def stop_G3x0:=[([w13,w53,w1,w8],[3,1,17,5,9,36,34,0]),([w33,w7,w28,w8],[7,5,9,3,18,1,0]),([w122,w132,w2,w4],[6,16,80,129,132]),([w33,w53,w2,w4],[1,3,10,5,15,33,6,0]),([w132,w16,w4],[3,1,6,16,17,5]),([w13,w137,w1,w8],[1,3,18,21,95])]
noncomputable def stop_D3:=(BL stop_G3x0)
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w13,w53,w2,w1,w4],[3,1,6,10,5,9,33,15,36,34,0]),([w11,w13,w25,w2,w1],[10,21,3,1,8,5,16,33,36,9,6,281]),([w12,w40,w0,w17,w4],[2,10,5,31,16,1,9,6,21,18,34,20]),([w0,w289,w2,w1,w4],[2,1,10,30,21,5,24,9,36]),([w12,w0,w178,w1,w4],[10,1,9,21,5,8,16,3,36,128]),([w0,w137,w1,w4,w8],[2,1,10,21,29,18,17,6,102,5,0]),([w13,w25,w2,w1,w8],[3,1,21,80,8,10,34,6,5,33]),([w20,w0,w44,w1,w4],[6,2,15,21,1,29,20,8,3,18]),([w13,w44,w1,w5,w8],[3,16,18,27,1,10,35,95,21,20]),([w0,w53,w2,w9,w4],[1,10,30,2,19,5,56,6,21,8,219,188]),([w20,w107,w0,w1,w4],[22,3,9,10,29,21,4,7,128]),([w0,w53,w1,w4,w8],[1,2,10,19,6,17,56,9,261,152,0])]
noncomputable def stop_G4x1:=[([w91,w0,w3,w58,w4],[12,3,2,5,125,16,31,27,48,126]),([w122,w0,w2,w4,w10],[16,6,5,10,2,27,8,1,23,133,129,179]),([w12,w13,w44,w1,w4],[1,9,3,18,21,10,8,73,5,133]),([w0,w54,w1,w16,w4],[1,10,29,6,16,5,34,18,9,8,125]),([w0,w293,w1,w16,w4],[2,1,10,29,6,16,5,17,18,9]),([w33,w54,w2,w1,w4],[1,3,5,6,33,9,18,16]),([w40,w0,w17,w5,w8],[2,16,10,4,29,35,17,27,18,23,137,129]),([w40,w0,w14,w1,w8],[2,10,4,29,1,5,17,55,18,34,56,20,9])]
noncomputable def stop_G4x2:=[([w20,w246,w0,w1,w4],[3,29,10,21,20,17,7,133]),([w43,w25,w2,w1,w4],[3,1,36,6,16,10,21,5,9,8,254]),([w49,w0,w25,w2,w4],[10,21,27,16,6,2,5,36,23,129]),([w12,w15,w44,w1,w4],[1,2,5,8,9,15,10,7,21]),([w33,w7,w14,w1,w8],[7,3,17,21,55,5,9,18,1,20,0]),([w43,w7,w2,w35,w4],[3,7,18,1,16,10,15,5,17,8]),([w39,w13,w25,w2,w4],[3,1,16,6,10,21,36,5,8])]
noncomputable def stop_G4x3:=[([w12,w13,w34,w1,w4],[1,9,3,16,31,10,36,34,5,33]),([w13,w34,w1,w5,w8],[3,16,31,17,1,36,35,34,80,5,9,20]),([w0,w53,w195,w1,w4],[10,5,17,4,6,9,368,36,31,128]),([w0,w1,w27,w116,w8],[3,4,7,1,24,5,10,29,20,125,126]),([w20,w13,w7,w1,w8],[21,18,3,1,4,55,17,5,7,96,0]),([w0,w3,w1,w198,w8],[2,7,5,17,22,12,4,9,34]),([w0,w3,w140,w9,w8],[3,12,2,1,17,5,22,27,48,125]),([w42,w40,w0,w2,w4],[1,10,16,9,5,31,34,21,18,29,3]),([w33,w0,w3,w28,w8],[3,2,9,5,17,1,12,24,14,72,73,21,48,0])]
noncomputable def stop_G4x4:=[([w108,w7,w14,w1,w4],[3,7,10,36,18,6,55,24]),([w224,w0,w3,w1,w4],[1,2,7,20,12,17,4,131,146]),([w223,w0,w3,w1,w4],[1,3,2,20,8,4,7,125,15,146]),([w132,w2,w9,w4],[6,1,16,10,80,254,135,3,127,0]),([w64,w16,w4,w10],[3,6,5,18,10,1,135,139,0]),([w0,w34,w9,w5,w8],[2,10,16,17,1,36,35,5,27,19,53,20,129]),([w214,w0,w2,w1,w4],[2,1,10,29,5,8,15,18,9,6]),([w12,w0,w34,w9,w4],[10,1,2,6,31,16,19,36,5,34,21,8]),([w20,w83,w7,w1,w4],[6,18,1,21,20,17,7,4,3])]
noncomputable def stop_G4x5:=[([w13,w7,w1,w28,w8],[1,4,3,17,5,9,7,36,72,34,18,0]),([w43,w54,w2,w1,w4],[3,1,18,36,6,16,5]),([w40,w0,w2,w28,w4],[2,30,1,5,56,6,10,21,18,16,133]),([w40,w0,w2,w35,w4],[2,1,31,10,5,16,9,21,18,34,29]),([w20,w13,w7,w1,w4],[6,18,1,21,4,3,7,17]),([w0,w276,w3,w1,w4],[1,2,7,20,12,17,27,21,24,131,146]),([w215,w0,w2,w5,w4],[2,16,6,10,1,5,21,8,35,79,23,133])]
noncomputable def stop_G4x6:=[([w0,w290,w2,w1,w4],[2,1,10,30,21,5,8,9,36]),([w122,w0,w25,w2,w4],[10,16,6,56,179,21,27]),([w60,w64,w1,w16,w4],[10,31,18,3,5,17,7,133]),([w20,w0,w137,w1,w4],[10,17,21,29,55,20,18,4,146,125]),([w20,w15,w7,w1,w4],[1,20,17,9,2,7,10,55,3,21]),([w233,w0,w3,w1,w4],[1,2,7,20,12,17,4,131,146]),([w222,w0,w3,w1,w4],[1,17,3,2,7,4,20,131,5,55,146]),([w33,w7,w2,w28,w4],[7,5,6,3,33,1,10,15,18,16,0])]
noncomputable def stop_D4:=(BN (BN (BL stop_G4x0) (BN (BL stop_G4x1) (BL stop_G4x2))) (BN (BN (BL stop_G4x3) (BL stop_G4x4)) (BN (BL stop_G4x5) (BL stop_G4x6))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LN (LL stop_B stop_W stop_I3 stop_C4x1) (LL stop_B stop_W stop_I3 stop_C4x2))) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x3) (LL stop_B stop_W stop_I3 stop_C4x4)) (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LL stop_B stop_W stop_I3 stop_C4x6))))
noncomputable def stop_G5x0:=[([w0,w25,w2,w1,w4,w8],[1,2,10,21,8,19,15,17,16,6,56,5,179,149,147,0]),([w0,w25,w2,w1,w4,w326],[10,30,21,16,179,8,1,36,27,9,149,146,147]),([w43,w0,w3,w2,w35,w4],[3,4,2,7,11,9,1,124,5,0]),([w20,w0,w3,w9,w1,w8],[3,2,12,1,4,125,7,20,22,17,61,13]),([w13,w7,w2,w1,w8,w10],[21,1,3,16,4,8,80,33,7,17,34,62,6,173,137,0]),([w0,w7,w9,w17,w5,w8],[10,2,16,1,17,4,29,3,36,18,35,27,19,53,23,137,129,0]),([w0,w54,w2,w9,w1,w4],[1,10,6,29,5,16,34,15,18,9,21,8,64,188,125,225,171,0]),([w49,w32,w3,w2,w4],[168,9,3,12,134,2,6,11,126,7]),([w12,w13,w7,w1,w17,w4],[1,9,3,31,16,4,10,5,33,6,7,36,72,34,18,0])]
noncomputable def stop_G5x1:=[([w11,w0,w25,w2,w1,w4],[15,1,19,2,21,10,8,16,5,6,20,56,232,0]),([w11,w13,w7,w2,w1,w10],[10,3,5,30,9,33,21,8,1,73,16,7,36,62,4,18,0]),([w32,w25,w2,w1,w4],[179,16,8,6,19,2,21,10,4,5,15,149,147,260]),([w126,w139,w2,w1,w4,w10],[3,6,4,10,8,9,124,15,16,18,260,223]),([w0,w7,w14,w1,w16,w4],[29,10,4,6,5,17,1,30,3,55,18,19,16,24,9,125]),([w0,w3,w9,w1,w116,w8],[3,2,12,4,135,7,5,19,1,0]),([w40,w0,w2,w17,w5,w4],[2,10,29,4,9,1,5,31,27,15,18,35,6,33,23,129,0]),([w60,w21,w0,w1,w16,w4],[31,5,17,4,7,29,2,3,1,22,10,133]),([w218,w0,w3,w2,w4,w10],[7,2,6,11,124,12,32,19,48,25,129,133])]
noncomputable def stop_G5x2:=[([w30,w0,w177,w1,w16,w5],[31,5,3,35,28,6,143,91,18,29,134,24,38,20,136,124]),([w13,w7,w1,w17,w5,w8],[31,16,1,4,3,17,5,9,7,36,72,35,34,18,80,23,173,0]),([w12,w0,w1,w27,w16,w4],[31,3,5,1,10,11,22,126,19,6,18,29,91,48,125,124]),([w60,w0,w1,w27,w16,w4],[31,3,10,5,4,1,11,19,22,18,134,59,91,20,124,127]),([w12,w0,w7,w1,w67,w4],[1,9,29,10,4,2,31,3,18,72,16,5,34,8]),([w39,w0,w25,w2,w4],[10,6,16,1,2,19,33,8,21,15,147,139,216,0]),([w0,w178,w2,w1,w5,w4],[10,27,4,9,1,5,8,15,36,35,128,6,21,24,0]),([w0,w3,w192,w19,w1,w4],[2,7,5,4,17,125,6,15,124]),([w0,w3,w191,w19,w1,w4],[2,7,5,17,4,22,125,11,15,1]),([w0,w3,w2,w299,w1,w4],[2,7,5,12,8,6,19,37,30,48,146,133,132,128]),([w236,w0,w75,w2,w1,w4],[3,9,21,38,5,30,10,13,2,4,133]),([w258,w30,w0,w2,w1,w5],[2,30,29,24,33,10,26,9,16,18,35,20,58,129,127,124])]
noncomputable def stop_G5x3:=[([w162,w7,w2,w1,w5,w4],[10,3,27,16,9,4,35,33,5,7,18,21,1,23]),([w20,w0,w136,w1,w4],[151,20,13,3,22,14,10,21,135,7,4,127,125]),([w20,w0,w136,w1,w4,w8],[3,13,10,14,4,21,17,1,50,22,125,20,127]),([w20,w0,w57,w1,w4],[151,20,6,13,4,3,14,10,9,21,135,7,128]),([w11,w20,w0,w73,w1,w4],[3,13,21,10,2,20,8,17,30,1,15,4,133,151]),([w11,w13,w44,w2,w1,w5],[10,27,1,8,18,30,9,5,73,3,4,20,21,272,0]),([w12,w0,w44,w1,w4],[208,13,6,5,2,8,10,9,21,1,15,16,29,165,0]),([w0,w44,w1,w5,w4,w8],[2,16,15,29,27,1,18,35,8,6,30,21,24,365,0]),([w12,w0,w3,w1,w200,w4],[2,7,5,8,1,11,9,12,4,22,6,131,133]),([w0,w3,w9,w58,w17,w4],[3,2,12,5,14,11,22,31,45,48,125,6,126,0]),([w0,w3,w9,w16,w28,w4],[3,2,12,1,6,5,135,22,19,30,48,45]),([w0,w3,w9,w35,w16,w4],[3,2,12,1,4,11,125,31,45,19,124])]
noncomputable def stop_G5x4:=[([w12,w0,w7,w9,w17,w4],[10,2,1,5,9,31,16,34,19,6,3,36,18,21,8,20,0]),([w11,w20,w0,w57,w1,w4],[3,13,10,21,8,4,20,135,30,125]),([w20,w0,w73,w1,w4],[135,3,10,13,2,21,22,20,1,17,151,15,14]),([w11,w20,w0,w136,w1,w4],[3,31,10,8,20,21,135,30,19,18,29,125]),([w32,w65,w2,w9,w4],[179,1,11,6,12,134,19,3,2,126]),([w6,w0,w53,w195,w1,w5],[5,24,17,23,140,130,60,0]),([w0,w7,w1,w67,w5,w8],[29,10,4,2,17,1,5,16,3,18,72,35,34,19,9,53,23]),([w0,w7,w14,w9,w1,w8],[10,4,1,29,17,5,34,3,55,18,56,20,21,53,9,125,160,277,0]),([w20,w0,w3,w296,w1,w4],[2,3,20,12,4,1,125,7,30,13]),([w20,w0,w3,w55,w1,w4],[1,2,3,20,12,135,4,7,30,13,151]),([w152,w11,w0,w3,w1,w4],[3,1,2,12,11,4,125,7,20,30,16])]
noncomputable def stop_G5x5:=[([w43,w7,w2,w1,w4,w10],[3,6,7,1,36,16,10,8,195,9,18,0]),([w12,w11,w0,w44,w1,w4],[10,29,1,9,21,15,20,8,16,5,18,0]),([w0,w3,w14,w41,w1,w8],[2,7,4,12,5,1,9,34,17,44,14,20,13,0]),([w0,w3,w1,w143,w5,w8],[2,7,17,14,4,11,12,34,9,1,19,23]),([w20,w0,w3,w9,w1,w4],[1,2,3,12,4,135,7,30,13,20,151]),([w103,w20,w0,w3,w1,w4],[3,2,12,20,135,4,7,37,30,124,151]),([w12,w125,w0,w38,w1,w4],[3,21,8,5,1,10,22,13,83,9,2,31,133]),([w120,w125,w0,w2,w1,w4],[10,1,9,21,8,5,7,143,3,16,31,13,134])]
noncomputable def stop_G5x6:=[([w33,w7,w14,w2,w1,w4],[7,3,55,21,10,5,33,9,18,16,1,58,6,0]),([w39,w13,w7,w2,w4,w10],[16,6,18,1,3,4,10,21,36,7,8,137,0]),([w0,w53,w2,w1,w4],[10,6,19,5,8,1,2,219,147,266,0]),([w12,w0,w7,w1,w16,w4],[31,5,8,10,4,29,2,1,15,6,3,18,72,16,0]),([w60,w0,w7,w1,w16,w4],[31,5,17,35,2,29,4,1,10,3,18,72,16,133,0]),([w33,w0,w3,w14,w1,w8],[3,2,4,7,17,37,1,9,5,38,13,20,0]),([w0,w3,w2,w76,w9,w4],[3,2,1,6,12,5,19,44,134,7,30,22,21,48])]
noncomputable def stop_G5x7:=[([w12,w11,w107,w0,w1,w4],[3,29,22,10,21,9,4,1,48,7,128,133,0]),([w11,w33,w7,w2,w1,w5],[3,1,7,5,6,10,27,8,31,73,16,18,35,20,21,194]),([w12,w0,w3,w41,w17,w4],[2,7,5,1,9,33,12,4,14,11,22,6,34,37]),([w42,w0,w3,w9,w16,w4],[1,4,3,12,11,5,125,19,31,45,51,124,126]),([w126,w32,w65,w2,w1,w4],[2,11,19,9,3,8,124,1,41,29,58,44,127,134,129,260])]
noncomputable def stop_G5x8:=[([w15,w44,w2,w1,w5,w4],[2,30,7,15,36,18,35,5,8,29,1,24,0]),([w0,w25,w2,w9,w4,w10],[10,30,5,16,21,2,139,19,6,8,23,179,0]),([w13,w25,w2,w1,w4],[179,16,6,19,3,1,21,33,10,139,15,238,281,0]),([w207,w0,w44,w2,w1,w4],[10,6,29,5,8,15,30,21,18,9,128]),([w40,w0,w2,w4,w10],[139,6,16,2,10,5,56,29,4,1,162,27,133,0]),([w49,w0,w7,w2,w4,w10],[16,6,5,10,2,21,27,36,1,3,76,129,133,162,0]),([w12,w0,w3,w1,w143,w4],[1,2,7,5,11,9,12,4,33,30,6,131,34,133]),([w217,w0,w3,w2,w9,w4],[3,2,6,12,1,44,125,22,7,30,27,48,45,126]),([w40,w0,w2,w1,w5,w8],[2,29,10,4,1,16,33,8,15,18,35,6,56,23,129,0])]
noncomputable def stop_G5x9:=[([w12,w40,w0,w2,w1,w4],[10,29,5,4,1,16,15,34,6,18,20,33,128,255,133,131,0]),([w0,w14,w9,w1,w27,w8],[3,1,10,14,4,7,5,24,44,125,20,27,17,94,126,0]),([w0,w3,w76,w1,w4,w8],[3,2,1,19,12,8,6,125,7,22,27,24,30,44]),([w211,w49,w0,w2,w4,w10],[3,9,30,10,126,27,11,168,139]),([w0,w25,w2,w9,w4],[179,16,6,10,21,56,1,2,19,5,139,27,8,147,0]),([w32,w65,w2,w1,w4,w77],[2,9,11,1,12,8,139,124,3,142])]
noncomputable def stop_G5x10:=[([w15,w7,w2,w35,w4],[188,8,5,16,9,15,2,7,1,18,209,3,21,147,0]),([w12,w0,w3,w187,w1,w4],[3,2,5,8,1,11,9,7,22,6,15,131,27,21,48,133]),([w0,w3,w58,w1,w16,w4],[3,2,5,1,7,4,125,22,11,10]),([w0,w3,w1,w199,w16,w4],[3,2,7,4,5,134,6,10,124]),([w69,w0,w3,w16,w5,w4],[3,2,12,1,4,125,124,29,31,134]),([w30,w0,w7,w1,w16,w5],[5,29,6,24,17,10,26,3,18,35,58,20,127,125,124,143]),([w15,w25,w2,w1,w4],[254,8,9,16,2,10,36,15,1,5,3,21,147,355,0]),([w13,w25,w2,w1,w4,w10],[16,6,21,3,10,5,33,4,139,36,9,268,238])]
noncomputable def stop_G5x11:=[([w33,w7,w2,w1,w5,w8],[7,3,10,31,16,1,5,33,8,18,35,27,6,21,23,0]),([w40,w0,w14,w2,w1,w4],[2,10,4,29,55,5,9,1,18,34,16,58,6,33,133,0]),([w40,w11,w0,w2,w1,w5],[2,29,1,10,5,4,30,9,8,16,33,18,35,20,56,129,255]),([w12,w0,w9,w27,w17,w4],[3,1,10,14,11,22,126,31,19,6,27,124]),([w0,w14,w1,w27,w16,w4],[3,31,4,7,6,5,61,1,10,19,125,11,24,126]),([w39,w33,w7,w2,w5,w4],[3,7,6,16,15,1,18,36,27,21,5,35,40]),([w0,w3,w41,w17,w5,w8],[2,7,14,17,11,4,12,25,19,1,23,125,137,129]),([w12,w33,w7,w2,w1,w4],[3,5,7,1,16,33,15,10,31,21,6,18,20,194,0]),([w13,w44,w2,w1,w5,w4],[3,18,30,4,10,27,1,15,35,8,9,5,21,23,0]),([w0,w7,w2,w76,w1,w4],[30,1,21,5,8,9,10,2,3,15,36,4,133,0]),([w0,w9,w27,w17,w5,w8],[3,35,14,11,1,48,17,27,19,24,94,58,23,125,129]),([w49,w0,w2,w27,w4,w10],[6,15,11,3,27,139,124,127,136])]
noncomputable def stop_G5x12:=[([w0,w181,w2,w1,w4],[179,190,15,6,16,53,13,21,2,139]),([w83,w7,w14,w1,w4,w8],[18,3,4,21,10,1,7,55,17,30,19,24,5,160,0]),([w40,w0,w2,w5,w4,w10],[2,30,10,16,59,29,6,35,33,27,18,40,1,129]),([w20,w21,w0,w1,w4,w8],[21,4,7,29,2,3,1,22,24,17,10,20,133]),([w152,w0,w3,w1,w16,w4],[3,2,5,1,7,4,125,22,11,10]),([w148,w6,w0,w3,w1,w47],[5,2,17,57,45,25,26,50,125,24,15]),([w12,w11,w15,w7,w1,w4],[1,2,20,8,16,9,15,10,7,5,3,21,147,0]),([w0,w7,w1,w28,w4,w8],[10,4,6,17,2,9,1,19,3,72,21,56,261,277,152,0])]
noncomputable def stop_G5x13:=[([w40,w0,w2,w5,w4,w51],[2,30,10,16,27,6,1,29,21,35,33,79,18,40,359,0]),([w0,w3,w2,w303,w1,w4],[3,2,6,5,38,9,7,55,132,131,30,27,21,48,133,146]),([w0,w3,w2,w41,w28,w4],[2,7,5,6,12,1,9,44,22,30,48,37,127,133,148]),([w0,w3,w2,w41,w35,w4],[2,7,5,12,4,9,11,33,34,19]),([w0,w3,w2,w310,w1,w4],[2,7,5,12,4,9,11,33,34,128,124]),([w20,w83,w0,w3,w1,w4],[1,2,9,13,20,37,17,22,12,3,151,135,0]),([w11,w0,w3,w58,w1,w4],[3,2,1,12,11,4,125,7,20,16,30]),([w0,w2,w58,w1,w317,w4],[3,11,31,15,14,5,8,18,22,4,127,125,133]),([w0,w2,w58,w1,w27,w4],[3,11,31,15,14,4,5,24,18,127,124,125,133]),([w64,w2,w1,w16,w5,w4],[15,31,3,1,18,8,135,124,35,374])]
noncomputable def stop_G5x14:=[([w0,w3,w86,w1,w4,w100],[2,7,4,37,25,12,17,3,1,19,28,5,160,131,0]),([w37,w11,w0,w3,w1,w4],[1,2,7,11,20,8,4,125,41,30,15,0]),([w12,w154,w0,w3,w1,w4],[12,2,20,1,11,9,7,8,4,30,125,133,0]),([w12,w0,w174,w3,w1,w4],[12,1,2,20,8,7,11,9,4,30,131,133,0]),([w226,w20,w0,w3,w1,w4],[2,13,20,37,17,151,6,12,55,3,135]),([w20,w130,w0,w3,w1,w4],[1,2,9,13,14,20,8,30,3,10,66,4,151,135]),([w227,w11,w0,w3,w1,w4],[3,1,2,37,13,20,11,8,158,12,30,15,4])]
noncomputable def stop_G5x15:=[([w43,w7,w14,w2,w1,w4],[3,7,18,36,10,55,17,5,16,24,53,8]),([w12,w0,w7,w38,w1,w4],[21,5,8,10,2,15,31,1,9,6,3,36,16,4,0]),([w0,w3,w87,w1,w5,w100],[2,7,13,4,25,17,11,15,18,62,1,5,3,67,23]),([w0,w3,w87,w1,w5,w8],[3,2,7,4,14,17,11,15,53,1,19,9,5,23]),([w148,w6,w0,w3,w19,w1],[17,51,2,57,45,20,125,26,15,18,129,150]),([w78,w0,w3,w14,w9,w8],[12,4,3,2,1,17,7,27,19,20,125,0]),([w0,w34,w2,w9,w5,w4],[10,2,6,31,4,1,5,3,15,36,35,27,19,8,23,129,238,0]),([w0,w7,w75,w2,w1,w4],[1,21,5,24,30,9,10,2,3,55,36,4,133,0]),([w64,w1,w16,w5,w4],[170,139,35,3,16,18,124,1,5,0])]
noncomputable def stop_G5x16:=[([w12,w11,w13,w7,w1,w4],[21,1,9,18,3,16,4,10,15,5,7,8,0]),([w13,w34,w2,w1,w5,w4],[3,31,6,4,10,1,5,7,15,36,35,34,9,19,33,23,0]),([w42,w0,w3,w2,w41,w4],[1,2,11,7,4,12,5,9,33,19,34,128]),([w0,w3,w75,w2,w9,w4],[2,3,1,12,13,44,125,7,22,30,48,126]),([w12,w0,w3,w38,w9,w4],[3,2,12,1,11,32,5,22,125,6,27,48,124,126]),([w101,w0,w3,w86,w1,w4],[12,2,37,7,6,5,1,30,17,34,16,21,48,19,20,33,128,124]),([w0,w3,w140,w38,w1,w4],[3,2,5,12,1,6,125,7,22,83,27,21,48]),([w0,w44,w2,w1,w4,w10],[2,10,30,5,8,9,21,1,36,62,4,29,133,0]),([w0,w2,w1,w142,w5,w8],[3,13,29,15,1,135,7,16,17,6,23]),([w20,w13,w0,w3,w1,w8],[37,2,13,22,1,20,3,12,17,61,90,106,4,14,127,0]),([w20,w0,w133,w1,w4,w8],[3,21,10,2,14,4,1,22,13,24,17,55,20,133]),([w37,w169,w0,w3,w19,w1],[17,2,5,57,45,26,50,125,24,15,18,20])]
noncomputable def stop_G5x17:=[([w0,w7,w2,w58,w1,w4],[22,29,5,8,16,10,4,31,3,15,1,18,125,133,0]),([w13,w0,w3,w1,w28,w8],[2,19,22,1,5,3,17,4,9,12,24,80,14,140,127,0]),([w0,w3,w183,w1,w4,w8],[2,7,1,4,14,13,12,6,125,84,79,5,127]),([w26,w0,w3,w1,w28,w8],[2,5,17,7,19,1,12,4,22,9,3,85,44,14,127,0]),([w22,w20,w0,w3,w1,w4],[12,4,3,2,125,7,14,30,20,124,126])]
noncomputable def stop_G5x18:=[([w11,w20,w0,w7,w1,w4],[29,15,2,21,6,1,4,10,17,3,18,20,8,133,151,0]),([w0,w3,w2,w1,w198,w4],[2,7,5,6,12,4,9,33,132,131,34,133,146,0]),([w26,w20,w0,w3,w1,w4],[2,13,1,14,9,151,20,3,10,7,135]),([w12,w91,w0,w3,w9,w4],[1,12,3,2,11,126,22,6,27,48,125,124,0]),([w0,w3,w9,w28,w4,w8],[3,2,12,1,4,14,22,135,19,37]),([w22,w0,w3,w14,w55,w8],[12,2,3,4,17,1,125,38,7,27,21,19,20]),([w0,w3,w75,w1,w4,w8],[3,2,1,13,12,4,125,7,22,44,6]),([w64,w2,w9,w1,w5,w8],[15,18,3,1,16,135,7,17,6,27,23,170,137])]
noncomputable def stop_G5x19:=[([w20,w0,w7,w1,w4],[151,20,6,29,21,55,2,4,9,17,1,10,3,18,0]),([w0,w1,w27,w115,w16,w4],[3,31,4,7,6,5,61,134,10,19,11,24,124,126])]
noncomputable def stop_G5x20:=[([w13,w7,w14,w1,w8],[21,3,4,1,18,17,5,172,13,160,9,7,34,20,173,258,0]),([w42,w0,w7,w2,w9,w4],[1,16,9,31,5,34,10,4,59,18,29,3,36,2,8,0]),([w69,w0,w7,w2,w5,w4],[6,16,10,2,1,64,91,18,36,21,3,35,4,56,146,133,0]),([w20,w21,w0,w1,w4],[151,22,20,29,21,2,3,4,7,17,66,126,10,0])]
noncomputable def stop_G5x21:=[([w11,w13,w7,w1,w5,w8],[27,3,16,18,1,4,8,35,7,120,21,20,160,0]),([w0,w7,w2,w9,w28,w4],[30,10,2,1,5,56,19,6,3,18,16,21,8,219,182,0]),([w0,w7,w2,w9,w35,w4],[16,9,10,2,1,31,5,34,3,18,4,21,8,29,209,182,0]),([w0,w7,w1,w115,w16,w4],[29,10,4,6,5,17,1,30,3,18,35,19,9,16,24,125]),([w37,w102,w0,w3,w1,w4],[2,7,13,6,20,41,17,11,4,1,30,9,5,15,18,125,0]),([w12,w102,w0,w3,w1,w4],[3,2,1,9,11,7,4,20,8,30,12,5,15,131,133,0]),([w20,w270,w0,w3,w1,w4],[2,13,90,14,22,20,9,12,151,3,66,135]),([w0,w3,w38,w9,w5,w8],[3,2,11,12,1,8,125,7,16,27,58,48,19,23,129])]
noncomputable def stop_G5x22:=[([w0,w34,w1,w5,w4,w8],[2,16,10,31,1,17,6,36,35,19,9,24,269,139,0]),([w0,w25,w2,w9,w5,w4],[10,30,2,59,16,4,35,13,3,6,5,27,21,23,147,129]),([w0,w138,w2,w9,w5,w4],[10,30,4,27,16,1,5,139,6,36,35,31,21,8,23,0]),([w11,w20,w21,w0,w1,w4],[29,2,3,66,21,22,6,4,17,10,7,133,151,0]),([w20,w15,w0,w3,w1,w4],[1,2,20,17,4,135,151,132,0])]
noncomputable def stop_G5x23:=[([w15,w54,w2,w1,w4],[188,8,5,1,16,15,2,36,9,18,225,21,345,0]),([w37,w0,w3,w87,w1,w4],[6,2,7,13,1,4,5,11,30,9,15,18,34,17,33,125]),([w12,w0,w3,w87,w1,w4],[3,1,2,9,7,4,11,5,33,30,15,8,128]),([w108,w0,w3,w14,w1,w4],[3,2,6,7,4,14,13,1,28,17,128,0]),([w0,w3,w298,w1,w4,w8],[2,7,1,4,14,13,12,17,6,102,125,5,160])]
noncomputable def stop_G5x24:=[([w108,w7,w2,w1,w5,w4],[3,7,10,18,36,16,1,8,15,35,17,24,141,0]),([w13,w7,w14,w1,w4,w8],[18,3,4,21,1,7,10,55,17,19,84,5,258,0]),([w22,w0,w54,w2,w1,w4],[10,1,2,6,9,5,21,16,29,8,36,34,76,171,225]),([w0,w3,w14,w1,w4,w100],[2,7,4,37,25,12,17,3,1,19,28,5,160,131,0]),([w0,w3,w141,w1,w4,w8],[2,7,1,4,25,13,17,6,55,125,102,160,0]),([w33,w0,w3,w2,w28,w4],[3,9,2,5,6,7,33,1,14,30,21,48,133,127,132,0]),([w0,w3,w55,w28,w4,w8],[3,2,12,1,14,19,135,22,24,30,37]),([w0,w3,w1,w199,w4,w8],[3,2,7,4,14,19,1,125,10]),([w0,w3,w140,w1,w4,w8],[3,2,1,13,12,4,125,7,22,6,0]),([w49,w0,w3,w16,w4,w10],[3,2,6,12,113,19,134,139,30,124,136]),([w119,w6,w0,w34,w1,w50],[5,8,31,15,143,24,26,60,126])]
noncomputable def stop_G5x25:=[([w91,w0,w3,w9,w5,w8],[12,2,3,1,11,125,16,7,27,54,58,48,37,23,129]),([w22,w0,w3,w75,w1,w8],[12,4,5,3,2,1,125,7,44,22]),([w0,w2,w1,w27,w116,w4],[3,6,4,7,126,5,15,124,11,125,0]),([w42,w13,w7,w2,w1,w4],[1,16,9,31,4,3,35,5,33,10,18,7,36,34])]
noncomputable def stop_G5x26:=[([w15,w7,w14,w1,w4,w8],[2,7,55,36,18,10,3,21,17,6,24,5,160,0]),([w13,w54,w2,w1,w4],[3,1,6,18,31,16,15,5,10,51,9,33,34,225,173,258,0]),([w13,w25,w2,w1,w5,w4],[3,59,16,9,4,10,35,7,36,21,5,33,23,129,238]),([w13,w138,w2,w1,w5,w4],[27,16,9,1,3,4,10,7,36,35,8,21,5,33,23]),([w22,w0,w7,w14,w1,w8],[10,4,2,9,34,1,21,17,24,29,3,55,36,19,20,160]),([w0,w3,w66,w1,w35,w4],[2,7,5,12,8,4,11,126,19]),([w117,w20,w0,w3,w1,w4],[2,13,14,1,9,7,20,151,3,90,10,135])]
noncomputable def stop_G5x27:=[([w13,w7,w2,w1,w28,w4],[30,1,3,4,10,5,9,33,7,15,36,62,34,18,0]),([w13,w7,w2,w1,w35,w4],[16,9,31,1,3,4,10,5,33,7,34,18,209]),([w119,w0,w34,w2,w1,w4],[35,6,5,8,31,1,4,15,7,36,16,59,9,266,128]),([w151,w0,w25,w2,w1,w4],[15,19,5,53,21,10,4,6,16,1,122,31,8,128]),([w11,w131,w0,w3,w1,w4],[1,2,7,11,20,8,4,125,41,30,15,0]),([w0,w3,w88,w1,w28,w4],[3,2,6,5,17,4,7,1,22,15,131,14]),([w0,w3,w2,w311,w1,w4],[2,7,5,12,4,8,9,11,124,128]),([w230,w20,w0,w3,w1,w4],[3,2,20,12,135,4,7,37,30,151,124]),([w78,w20,w0,w3,w1,w4],[12,4,3,2,1,20,125,7,14,30]),([w124,w20,w0,w3,w1,w4],[2,13,37,8,20,1,6,12,17,30,15,3,4,127,151,135]),([w11,w64,w2,w9,w1,w5],[3,1,5,30,8,7,135,10,9,16,27]),([w62,w0,w16,w4,w10],[135,139,4,3,22,6,134,124,14,0])]
noncomputable def stop_G5x28:=[([w251,w0,w3,w2,w1,w4],[3,2,7,9,11,5,8,15,27,21,48,132,131,133,146]),([w42,w0,w2,w9,w27,w4],[1,11,15,3,9,126,59,4,31,5,124]),([w22,w0,w3,w14,w9,w8],[12,4,3,2,1,125,44,7,27,21,19,20]),([w37,w30,w0,w3,w19,w1],[17,2,5,57,45,26,50,125,24,15,18,20]),([w12,w43,w7,w2,w1,w4],[3,18,7,1,36,10,15,8,53,6,5,0]),([w31,w43,w7,w2,w1,w4],[3,7,6,16,18,36,10,195,9,8,384,387]),([w0,w294,w25,w2,w1,w4],[10,30,21,16,2,5,139,9,36,8,33,268,147]),([w20,w13,w0,w3,w1,w4],[1,2,9,13,37,20,151,12,3,14,135,0]),([w0,w57,w2,w76,w1,w4],[3,6,4,1,8,48,7,9,10,134,127]),([w212,w69,w0,w2,w5,w4],[3,9,35,11,59,126,30,1,44,124])]
noncomputable def stop_G5x29:=[([w12,w0,w34,w1,w4],[211,5,8,6,13,2,10,9,1,31,16,147,15,266,0]),([w0,w25,w2,w196,w1,w4],[10,21,5,8,4,19,15,217,1,6,147,149]),([w42,w0,w3,w66,w1,w4],[1,2,11,32,7,4,12,5,8,19,131]),([w22,w20,w0,w3,w1,w8],[12,2,3,4,22,20,125,7,14,1]),([w11,w20,w0,w133,w1,w4],[3,31,10,20,2,8,21,4,165,1,9,55,18]),([w60,w62,w0,w1,w16,w4],[45,3,2,5,17,14,4,10,22,1,18,133,0])]
noncomputable def stop_G5x30:=[([w11,w0,w2,w1,w142,w5],[3,8,1,29,30,7,4,129,16,126,2,9,20,19,124]),([w101,w0,w3,w14,w1,w4],[12,2,37,7,6,5,1,30,17,34,16,21,48,19,20,33,128,124]),([w209,w0,w3,w2,w1,w4],[8,2,7,12,5,4,9,13,65,145,124]),([w26,w20,w0,w3,w1,w8],[13,4,14,1,20,17,7,12,3,85,22,37,116,2,128,127]),([w91,w0,w3,w16,w5,w4],[3,2,100,12,1,4,125,29,31,19,124]),([w0,w2,w9,w27,w28,w4],[3,6,15,1,44,22,5,126,19,30,27,188,125]),([w237,w0,w2,w76,w1,w4],[3,9,21,8,5,30,10,19,2,4,133])]
noncomputable def stop_G5x31:=[([w20,w0,w133,w1,w4],[3,13,20,21,17,2,6,1,105,4,10,7,115,14,151,126]),([w69,w0,w2,w27,w5,w4],[9,15,4,3,1,11,124,6,142,127,133]),([w20,w0,w7,w1,w4,w8],[21,55,2,29,4,1,17,10,24,3,18,20,151,0]),([w0,w3,w14,w189,w1,w4],[3,2,7,4,14,13,6,15,28,8,128,0]),([w0,w2,w9,w35,w27,w4],[3,9,15,1,11,4,126,31,27,124,188]),([w20,w0,w3,w97,w1,w4],[1,2,3,20,12,4,125,7,30,13]),([w64,w2,w9,w4,w10],[135,15,139,6,3,16,27,0])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BN (BL stop_G5x3) (BL stop_G5x4)))) (BN (BN (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BL stop_G5x7)) (BL stop_G5x8)) (BN (BN (BL stop_G5x9) (BL stop_G5x10)) (BL stop_G5x11)))) (BN (BN (BN (BN (BL stop_G5x12) (BN (BL stop_G5x13) (BL stop_G5x14))) (BL stop_G5x15)) (BN (BL stop_G5x16) (BN (BN (BL stop_G5x17) (BL stop_G5x18)) (BL stop_G5x19)))) (BN (BN (BN (BL stop_G5x20) (BN (BL stop_G5x21) (BL stop_G5x22))) (BN (BN (BL stop_G5x23) (BL stop_G5x24)) (BL stop_G5x25))) (BN (BN (BN (BL stop_G5x26) (BL stop_G5x27)) (BL stop_G5x28)) (BN (BN (BL stop_G5x29) (BL stop_G5x30)) (BL stop_G5x31))))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x23 : K true stop_T stop_t 4 stop_D4 stop_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x24 : K true stop_T stop_t 4 stop_D4 stop_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x25 : K true stop_T stop_t 4 stop_D4 stop_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x26 : K true stop_T stop_t 4 stop_D4 stop_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x27 : K true stop_T stop_t 4 stop_D4 stop_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x28 : K true stop_T stop_t 4 stop_D4 stop_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x29 : K true stop_T stop_t 4 stop_D4 stop_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x30 : K true stop_T stop_t 4 stop_D4 stop_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x31 : K true stop_T stop_t 4 stop_D4 stop_G5x31 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LL stop_B stop_W stop_I4 stop_C5x1)) (LN (LL stop_B stop_W stop_I4 stop_C5x2) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LL stop_B stop_W stop_I4 stop_C5x7)) (LL stop_B stop_W stop_I4 stop_C5x8)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10)) (LL stop_B stop_W stop_I4 stop_C5x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LL stop_B stop_W stop_I4 stop_C5x14))) (LL stop_B stop_W stop_I4 stop_C5x15)) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x17) (LL stop_B stop_W stop_I4 stop_C5x18)) (LL stop_B stop_W stop_I4 stop_C5x19)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LN (LL stop_B stop_W stop_I4 stop_C5x21) (LL stop_B stop_W stop_I4 stop_C5x22))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x23) (LL stop_B stop_W stop_I4 stop_C5x24)) (LL stop_B stop_W stop_I4 stop_C5x25))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x26) (LL stop_B stop_W stop_I4 stop_C5x27)) (LL stop_B stop_W stop_I4 stop_C5x28)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x29) (LL stop_B stop_W stop_I4 stop_C5x30)) (LL stop_B stop_W stop_I4 stop_C5x31))))))
noncomputable def stop_G6x0:=[([w11,w0,w7,w2,w1,w4,w10],[15,2,19,1,21,8,10,4,30,16,5,3,62,67,9,56,29,149,147,224,0]),([w12,w33,w0,w3,w2,w1,w4],[3,2,5,1,11,7,4,33,22,32,37,6,13,20,128,124,0]),([w21,w0,w2,w9,w4,w10],[124,126,30,4,19,56,51,21,2,1,7,3,16,10,22,29,27]),([w0,w3,w19,w1,w4,w10],[139,11,125,4,6,7,2,22,5,17,15,25,124,0]),([w6,w15,w179,w2,w1,w5],[126,5,6,8,24,26,49,15,60,127,309,1,307,140,20])]
noncomputable def stop_G6x1:=[([w0,w7,w1,w17,w5,w4,w8],[10,4,31,16,2,1,17,9,3,36,72,35,139,29,19,24,166,270,0]),([w32,w7,w2,w1,w4,w10],[162,8,2,16,6,147,4,5,62,15,149,3,10,184,361,0]),([w0,w25,w2,w1,w4,w10],[190,5,6,8,16,21,149,4,2,19,10,217,262,139,0]),([w21,w0,w2,w9,w1,w5,w8],[4,3,7,16,1,8,51,135,125,10,79,6,27,23,170,0]),([w39,w33,w0,w3,w2,w5,w4],[7,2,3,4,6,11,124,9,33,13,290,131,0]),([w162,w0,w3,w2,w1,w5,w4],[3,41,13,2,9,32,5,22,1,33,73,16,48,124,127,133,0]),([w39,w13,w7,w2,w1,w5,w4],[6,16,3,4,10,1,18,27,7,35,8,9,33,76,40,187,154,194,137,0]),([w12,w11,w0,w3,w9,w1,w4],[3,2,1,12,9,11,135,4,7,30,13,20,165,0]),([w32,w139,w2,w1,w4,w10],[190,5,8,6,16,149,124,126,15,4,2,127,0]),([w93,w30,w0,w177,w2,w1,w5],[3,6,28,15,14,126,25,314,27,11,35,30,24,20,38,144,134,0])]
noncomputable def stop_G6x2:=[([w15,w0,w3,w2,w35,w4],[126,11,209,8,1,237,32,9,125,14,124,0]),([w12,w0,w7,w2,w9,w1,w4],[10,4,1,16,29,5,15,34,6,3,18,20,21,8,64,125,171,182,220,161,0]),([w0,w7,w1,w16,w5,w4],[139,9,29,16,13,2,4,10,5,1,17,162,3,24,358,0]),([w21,w0,w2,w1,w16,w5,w4],[31,4,2,7,3,29,1,8,135,10,124,366]),([w0,w3,w1,w67,w5,w4,w8],[3,2,7,4,14,13,11,125,10,189]),([w0,w3,w14,w9,w1,w4,w8],[3,2,7,4,14,1,12,135,28,13,6,172,246,0]),([w119,w6,w0,w34,w2,w1,w5],[5,15,31,8,23,49,26,143,24,60,40,136,126,0]),([w151,w6,w0,w25,w2,w1,w5],[5,24,75,53,23,130,30,26,9,47,8,60,129,127,0])]
noncomputable def stop_G6x3:=[([w0,w7,w2,w1,w4,w8,w10],[10,4,21,1,2,8,16,19,166,3,15,162,62,6,56,147,149,240,0]),([w11,w21,w0,w2,w9,w1,w5],[1,51,30,4,3,8,7,135,9,125,16,10,79,27,129,0]),([w0,w7,w2,w9,w17,w5,w4],[10,2,1,9,29,31,4,5,3,15,36,18,35,6,27,19,8,64,23,129,184,0]),([w0,w25,w2,w1,w4],[149,6,5,8,19,16,10,217,1,9,139,15,147,146,131,232,0]),([w40,w0,w2,w1,w5,w4],[139,9,2,10,16,4,29,33,35,1,15,18,23,255,133,162,0]),([w43,w0,w3,w2,w1,w4,w10],[3,4,11,2,7,1,9,124,8,6,22,14,131,0]),([w0,w3,w2,w9,w1,w116,w4],[2,7,6,3,4,126,12,5,19,125,124,241,0]),([w49,w0,w3,w2,w4,w10],[126,12,6,41,2,3,32,134,4,124,127,129,97,264,0])]
noncomputable def stop_G6x4:=[([w0,w44,w2,w1,w5,w4],[362,13,15,4,8,6,29,35,5,1,2,167,27,9,24,272,0]),([w0,w3,w2,w1,w4,w324,w10],[7,2,6,33,9,139,12,11,124,48,14,127,223]),([w26,w39,w0,w3,w2,w4,w10],[52,11,14,2,7,124,216,3,59,10,33,139,126]),([w0,w2,w9,w27,w17,w5,w4],[15,1,3,4,9,14,5,31,25,126,124,27,19,165,125,0]),([w127,w3,w2,w9,w4,w10],[139,11,134,2,7,6,12,4,19,124,88,32,126]),([w49,w0,w3,w2,w9,w5,w4],[3,2,9,12,25,4,11,7,126,124,6,27,45,125,264]),([w125,w0,w2,w38,w1,w5,w4],[3,27,1,8,5,13,4,10,7,9,134,11,23,133,127,0]),([w11,w107,w0,w2,w1,w5,w4],[3,29,1,4,7,27,30,10,8,135,11,9,67,21,285,128,0]),([w0,w3,w2,w41,w1,w5,w8],[2,7,4,12,8,14,11,1,33,129,6,13,44,23,128,295,0]),([w0,w3,w2,w76,w1,w4],[135,7,2,52,19,12,37,3,5,4,9,8,127,132,0])]
noncomputable def stop_G6x5:=[([w107,w0,w2,w1,w5,w4],[3,6,4,29,13,7,11,1,8,48,22,135,10,30,9,24,146,128,285]),([w0,w3,w2,w1,w4,w203,w10],[7,2,6,34,1,4,12,11,124,9,53,3,22,14,131]),([w0,w3,w2,w88,w1,w4,w10],[3,2,5,8,4,7,1,19,22,37,15,14,124,158,131,139]),([w0,w3,w14,w2,w41,w1,w4],[2,7,4,12,5,14,9,1,6,33,34,11,28,13,128,0]),([w69,w0,w3,w2,w9,w5,w4],[3,2,9,12,1,25,4,11,126,7,6,124,125,264,0]),([w6,w0,w181,w2,w1,w5],[233,143,8,47,5,6,31,53,130,60,129,0]),([w30,w0,w3,w1,w16,w5],[170,12,14,68,3,2,26,38,45,25,6,134,137,129,127,0])]
noncomputable def stop_G6x6:=[([w11,w0,w44,w2,w1,w5,w4],[15,29,1,35,27,30,8,4,9,165,18,67,21,297,0]),([w39,w0,w7,w2,w4,w10],[216,6,147,33,19,16,29,4,1,10,2,8,21,3,15,18,162,0]),([w0,w3,w2,w66,w1,w4,w10],[7,8,2,5,12,4,1,19,37,22,52,14,124,158,131,0]),([w11,w0,w3,w2,w41,w1,w5],[2,7,12,1,4,33,6,9,8,14,11,20,13,44,129,150,132,251]),([w11,w0,w3,w2,w76,w1,w4],[3,2,19,37,12,6,8,22,135,7,30,24,44,0]),([w145,w0,w3,w9,w4,w10],[124,134,7,11,6,12,2,4,1,3,112,37,22,19,54,129,136])]
noncomputable def stop_G6x7:=[([w33,w7,w2,w1,w5,w4],[195,3,9,7,16,33,10,31,1,59,178,35,15,18,23,194,0]),([w0,w3,w2,w41,w4,w10],[139,9,4,12,2,22,44,7,5,14,19,11,6,25,124,131,215,128,0]),([w22,w11,w0,w57,w2,w1,w5],[10,7,4,6,27,13,1,8,134,94,3,9,14,38,11,48,20,129,382]),([w0,w65,w2,w9,w4,w10],[139,11,134,3,12,6,2,19,22,27,124,126,0])]
noncomputable def stop_G6x8:=[([w0,w3,w9,w17,w5,w4,w8],[3,2,14,11,12,4,1,45,7,31,54,125,28,145,189]),([w12,w0,w3,w1,w16,w4],[135,2,7,3,13,1,14,4,22,11,5,34,241,45,10,127,0]),([w11,w0,w57,w1,w5,w4,w8],[3,13,35,14,4,1,27,125,16,11,85,28,280,172]),([w11,w0,w3,w1,w4,w8,w10],[3,2,1,19,12,11,8,6,125,22,16,7,59,24,30,44,145,128,0]),([w0,w3,w2,w9,w4,w8,w10],[3,2,1,12,4,14,19,125,7,22,21,44,6,32]),([w32,w3,w2,w9,w4,w10],[124,126,134,7,6,12,4,3,2,19,11,1,18,0]),([w31,w0,w3,w1,w16,w4],[134,4,7,124,2,11,3,1,12,22,19,133,129,136,0]),([w60,w0,w3,w1,w16,w4],[134,12,4,3,45,2,1,11,5,13,41,22,34,51,14,125,0]),([w0,w3,w9,w16,w5,w4,w51],[3,2,6,12,1,4,14,45,25,134,124,31,19,125,0]),([w12,w6,w0,w34,w1,w5],[126,140,5,6,20,8,96,269,129,24,60,0]),([w6,w0,w3,w19,w98,w5],[134,26,28,34,40,2,45,130,125,5,17,1,15,248,129])]
noncomputable def stop_G6x9:=[([w0,w7,w2,w1,w67,w5,w4],[30,29,10,4,2,1,31,5,3,6,18,35,34,16,19,8,23,162,157,133,146,0]),([w12,w13,w0,w3,w1,w17,w4],[2,1,9,13,11,32,41,5,211,33,6,12,3,14,126,0]),([w0,w3,w66,w1,w17,w5,w4],[7,4,52,2,12,8,5,1,32,124,83,14,19,126,284,0]),([w12,w0,w2,w9,w1,w27,w4],[3,15,1,11,14,4,5,126,22,18,20,27,64,188,125,124,0]),([w11,w0,w3,w2,w9,w4,w10],[12,2,1,3,6,19,4,14,134,22,11,7,21,44,32,126,215,0]),([w0,w284,w2,w38,w1,w5,w4],[3,27,13,8,1,4,7,9,10,135,15,134,6,23,146,129]),([w13,w7,w2,w1,w17,w5,w4],[1,3,10,4,5,31,9,33,7,15,36,35,34,65,6,18,19,23,154,157,173,0]),([w0,w3,w88,w1,w17,w5,w4],[3,4,7,41,2,45,5,17,124,183,15,104,19,145,126]),([w0,w3,w2,w1,w200,w5,w4],[7,2,14,4,12,5,8,1,9,124,131,19,133,146,0]),([w11,w0,w73,w1,w5,w4,w8],[3,27,2,35,4,14,13,16,135,11,1,15,28,391]),([w22,w11,w0,w73,w2,w1,w5],[10,4,6,1,7,9,135,3,134,14,38,16,15,129,136]),([w0,w3,w9,w16,w5,w4,w10],[3,2,11,6,12,14,4,13,124,7,170,25,45,128])]
noncomputable def stop_G6x10:=[([w0,w3,w2,w1,w143,w5,w4],[7,2,9,14,34,1,12,4,33,124,131,19,223,133,0]),([w0,w3,w1,w67,w5,w8],[170,7,2,3,13,14,4,11,17,1,5,34,10,22,125,23,189,0]),([w0,w3,w14,w9,w1,w8],[135,7,2,1,12,25,3,4,5,17,34,22,14,61,44,20,13,160,246,0]),([w12,w11,w0,w73,w1,w4],[135,13,3,10,1,21,9,2,158,14,165,30,15,0]),([w30,w268,w0,w3,w2,w1,w5],[6,33,12,46,28,2,9,88,144,11,25,30,29,24,20,38,127,150,132,133,251]),([w12,w0,w7,w1,w17,w4],[211,5,147,9,1,166,4,10,6,3,36,72,2,31,16,0]),([w0,w7,w2,w1,w16,w5,w4],[29,10,4,2,1,31,5,8,15,3,18,35,6,19,24,154,157,133,239,0])]
noncomputable def stop_G6x11:=[([w0,w3,w2,w187,w1,w5,w4],[3,2,32,7,4,9,1,8,5,124,15,131,19,133,146,235,0]),([w33,w0,w3,w2,w1,w5,w8],[3,2,4,7,8,54,1,11,33,13,38,45,6,37,23,144,125,0]),([w13,w0,w3,w2,w1,w8,w10],[2,19,22,37,3,41,1,11,5,33,12,8,24,34,6,14,127,158,0]),([w26,w0,w3,w2,w1,w8,w10],[2,8,7,19,1,4,12,33,11,22,3,77,44,37,6,14,128,137,295,127,158]),([w26,w12,w0,w3,w1,w17,w4],[2,13,1,11,9,7,5,211,33,3,126,6,10,31,16,14,128,284,0]),([w12,w0,w3,w9,w17,w4],[125,2,3,12,1,5,32,13,11,14,22,4,34,126,6,37,124,0]),([w12,w11,w0,w57,w1,w4],[208,13,6,20,3,165,14,11,21,135,1,9,10,2,7,4,0])]
noncomputable def stop_G6x12:=[([w26,w11,w0,w3,w2,w1,w10],[2,19,1,7,12,8,6,5,33,22,9,34,3,77,44,11,30,59,14,128,251,127]),([w32,w3,w2,w1,w4,w77,w10],[2,6,8,4,7,62,12,11,124,9,3,1,18,142,0]),([w0,w7,w2,w9,w4,w10],[139,6,16,10,4,21,5,56,19,29,2,1,162,3,8,27,147,0]),([w0,w3,w2,w1,w4,w77,w10],[7,2,6,8,1,4,12,11,124,9,3,22,25,131]),([w12,w0,w3,w2,w41,w1,w4],[2,7,5,1,12,4,11,33,22,14,6,34,20,13,128,132,0]),([w12,w0,w3,w1,w67,w4],[125,7,4,1,2,3,13,6,14,126,11,5,34,30,10,127,0]),([w0,w3,w55,w17,w5,w4,w8],[3,2,14,11,12,4,45,1,125,7,31,54,28,145,189]),([w0,w3,w1,w16,w5,w4,w8],[3,2,7,4,14,13,11,125,10,28,189]),([w0,w3,w14,w55,w1,w4,w8],[3,2,7,4,14,135,12,1,28,13,6,172,0]),([w0,w3,w2,w55,w4,w8,w10],[3,2,1,12,4,14,19,125,7,22,21,8,6,32])]
noncomputable def stop_G6x13:=[([w21,w0,w1,w16,w5,w4],[170,124,2,7,4,16,3,10,31,19,1,5,0]),([w32,w65,w2,w1,w4],[126,134,1,41,19,3,2,6,37,8,179,10,16,124,129,0]),([w6,w0,w25,w2,w196,w1,w5],[5,24,8,23,15,75,130,39,26,6,129,0]),([w6,w0,w291,w2,w1,w5],[136,8,24,143,333,23,31,5,129,1,60,126]),([w15,w7,w2,w1,w4,w10],[8,5,6,2,147,7,195,16,15,1,10,3,149,187,182,0]),([w0,w7,w2,w9,w1,w5,w8],[10,4,29,1,16,8,5,3,15,18,35,125,6,27,53,56,64,23,129,164,184,240,0]),([w37,w0,w3,w19,w1,w5,w4],[2,7,25,17,5,4,125,13,1,15,11,23,139,180]),([w11,w0,w2,w9,w1,w27,w5],[3,1,6,4,14,61,15,7,129,126,11,114,9,134,20,27,8,44,124,379]),([w0,w3,w1,w16,w5,w4,w327],[3,2,7,4,14,5,125,11,10,1,19,134,124]),([w0,w3,w9,w1,w115,w16,w4],[3,2,7,4,14,12,170,5,134,13,6,241,124,0])]
noncomputable def stop_G6x14:=[([w6,w15,w7,w2,w98,w5],[127,130,5,6,24,8,306,26,49,1,15,126,248,137]),([w93,w30,w0,w7,w2,w1,w5],[6,24,78,2,10,26,29,5,126,27,16,18,20,58,143,224,124,0]),([w33,w0,w3,w14,w2,w1,w4],[3,2,7,4,9,37,5,6,1,33,13,11,28,131,0]),([w13,w0,w3,w1,w17,w5,w8],[2,13,11,45,3,1,41,22,5,9,12,17,61,73,48,14,23,140,183,0]),([w0,w3,w2,w41,w17,w5,w4],[7,2,4,12,5,1,14,9,33,124,88,25,19,129,128,0]),([w26,w0,w3,w1,w17,w5,w8],[2,13,11,7,9,17,12,4,41,1,191,3,85,28,95,23,137,0]),([w12,w103,w11,w0,w3,w1,w4],[3,2,12,1,9,4,135,11,7,20,30,37,165,0]),([w0,w3,w2,w9,w58,w1,w4],[3,2,11,12,22,4,135,7,14,20,32,5,0]),([w11,w0,w3,w1,w16,w5,w4],[12,2,6,14,13,3,4,1,125,7,124,134,168,139])]
noncomputable def stop_G6x15:=[([w13,w7,w2,w1,w4,w10],[162,3,9,33,1,16,21,4,149,15,6,19,173,7,139,194,0]),([w0,w3,w2,w1,w4,w204],[139,125,4,9,7,8,51,6,15,2,11,124,350]),([w0,w3,w14,w1,w16,w4],[135,7,2,3,13,14,4,6,5,34,10,1,11,28,127,124,243,0]),([w0,w3,w2,w55,w4,w10],[124,125,7,11,6,12,2,4,1,19,3,51,22,32,133,129]),([w0,w2,w9,w1,w27,w5,w8],[3,11,14,15,1,4,7,61,125,6,27,8,94,44,23,165,390,126,144,0]),([w0,w2,w1,w27,w16,w5,w4],[15,31,4,3,14,1,5,61,7,134,19,124,127,375,0]),([w11,w0,w7,w2,w9,w1,w5],[1,5,30,10,2,8,29,4,9,16,3,18,35,123,20,27,56,129,147,220,169,224,0]),([w0,w3,w2,w188,w1,w4,w10],[3,2,6,7,1,4,11,124,9,53,15,22,14,131])]
noncomputable def stop_G6x16:=[([w0,w7,w14,w2,w9,w1,w4],[10,4,6,1,29,5,55,34,3,18,125,16,58,9,21,8,64,192,182,163,257,0]),([w106,w0,w2,w9,w4,w10],[168,134,3,12,6,11,19,126,97,215,139]),([w0,w1,w27,w16,w5,w4],[124,4,11,3,31,61,1,5,7,14,22,126,10,125,13,0]),([w11,w33,w0,w3,w2,w1,w5],[3,2,1,8,32,33,4,7,6,9,129,11,13,38,20,37,150,132,0]),([w11,w13,w0,w3,w2,w1,w10],[2,5,52,8,3,19,37,22,1,9,127,11,33,12,24,30,14,128,0]),([w0,w3,w9,w17,w5,w8],[170,2,7,11,14,13,3,12,4,17,1,22,54,125,23,137,129,397,189,0]),([w126,w32,w3,w2,w1,w4,w10],[4,11,19,6,37,8,62,2,3,124,12,41,18,223,0]),([w261,w30,w0,w3,w2,w1,w5],[3,9,33,2,28,46,6,97,129,14,11,78,30,27,24,20,37,127,133,134,150,132])]
noncomputable def stop_G6x17:=[([w39,w13,w0,w3,w2,w4,w10],[2,6,41,1,19,3,216,33,124,59,12,126,0]),([w0,w14,w2,w9,w1,w27,w4],[3,4,7,6,1,126,15,5,11,14,28,27,188,125,0]),([w6,w15,w54,w2,w1,w5],[184,8,26,89,23,5,47,15,140,49,6,18,130,302,303,0]),([w228,w0,w3,w2,w1,w5,w4],[11,3,2,7,4,9,14,124,15,37,8,131]),([w11,w0,w3,w9,w1,w5,w8],[3,2,11,1,12,14,4,8,125,7,16,61,13,44,6,20,145]),([w0,w2,w9,w27,w4,w10],[139,11,15,6,3,4,44,22,14,19,59,5,126,27,215,124,0])]
noncomputable def stop_G6x18:=[([w15,w7,w14,w2,w1,w4],[182,8,5,7,36,55,2,6,192,1,18,163,3,16,24,147,224,0]),([w15,w7,w2,w1,w5,w4,w8],[2,7,10,18,36,16,35,8,3,15,29,1,17,6,24,239,164,154,0]),([w22,w0,w7,w2,w1,w5,w8],[10,4,2,16,27,8,1,17,29,24,137,3,15,36,35,31,6,21,23,147,164,129,0]),([w0,w7,w2,w9,w5,w4,w10],[30,10,2,16,59,4,29,35,13,3,6,18,8,27,56,1,64,137,133,129,0]),([w12,w11,w21,w0,w1,w4],[208,22,29,21,9,2,3,20,11,4,8,7,193,66,10,126,0]),([w101,w0,w3,w2,w1,w5,w4],[2,7,11,13,4,12,25,5,124,128,34,1,67,23,202,133,146,0]),([w26,w11,w0,w3,w1,w5,w8],[13,2,14,7,12,11,6,52,4,17,3,8,77,28,16,54,1,20,160]),([w0,w3,w9,w16,w17,w5,w4],[3,4,1,12,14,2,125,25,124,31,45,19,5,189,0]),([w60,w0,w3,w1,w16,w5,w4],[12,4,14,13,3,2,125,7,1,11,168,134,139]),([w6,w15,w34,w2,w1,w5],[129,8,24,126,5,23,308,10,15,1,140]),([w6,w52,w34,w2,w1,w5],[136,8,24,126,5,23,340,10,15,1,60,140])]
noncomputable def stop_G6x19:=[([w0,w7,w14,w1,w4,w8],[172,13,29,4,2,10,6,166,17,9,3,55,1,24,367,0]),([w22,w0,w7,w14,w2,w1,w4],[10,4,2,6,21,9,55,5,29,8,3,1,36,34,16,19,58,76,192,163,0]),([w0,w54,w2,w1,w4],[165,15,31,8,171,5,6,1,29,18,9,16,190,146,0]),([w13,w0,w3,w2,w1,w28,w4],[6,2,19,1,3,5,127,9,33,12,132,4,133,128,131,0]),([w13,w0,w3,w2,w1,w35,w4],[41,2,9,32,1,4,3,5,209,33,12,73,19,126,165,140,0]),([w26,w0,w3,w2,w1,w28,w4],[52,2,19,1,9,5,7,4,127,33,3,10,131,133,132,0]),([w26,w0,w3,w2,w1,w35,w4],[9,2,32,7,5,12,4,11,33,126,3,95,19,165,132,140,0]),([w22,w11,w0,w3,w1,w5,w8],[12,2,4,3,32,11,125,7,14,38,16,1,19,6,20]),([w6,w0,w3,w86,w1,w47],[125,26,5,46,6,42,2,63,38,17,25,45,51,20,325,324,127,0])]
noncomputable def stop_G6x20:=[([w11,w0,w7,w1,w5,w4,w8],[27,15,2,4,29,16,1,35,17,3,18,8,6,30,21,24,364,172,0]),([w0,w7,w2,w9,w5,w4,w51],[30,10,2,16,27,4,1,139,3,6,36,35,64,18,31,21,8,56,357,0]),([w0,w3,w86,w19,w1,w4],[348,125,34,4,7,6,25,17,13,2,15,11,28,163,161,244,0]),([w0,w3,w2,w9,w99,w4],[124,125,7,11,6,32,2,4,12,1,3,13,22,51,126]),([w0,w3,w2,w9,w28,w4],[126,52,12,2,5,7,19,44,1,4,22,125,3,6,37,14,127,0]),([w0,w3,w2,w9,w35,w4],[126,7,41,2,12,5,4,9,32,1,3,125,34,31,19,209,124,213,0]),([w15,w0,w3,w14,w1,w4,w8],[2,7,4,25,13,1,17,6,135,172,160,28,0]),([w6,w0,w3,w192,w19,w1,w5],[5,2,23,25,17,38,130,140,48,15,24,150,127,0]),([w6,w0,w3,w191,w19,w1,w5],[5,2,23,17,38,140,26,130,15,18,150,0])]
noncomputable def stop_G6x21:=[([w42,w0,w7,w2,w1,w4],[147,16,5,214,9,22,4,59,35,31,2,8,3,15,36,239,0]),([w26,w42,w0,w3,w2,w1,w4],[9,13,1,2,7,5,11,32,214,33,3,126,10,132,223,128,0]),([w12,w11,w13,w0,w3,w1,w4],[2,37,1,9,13,11,3,20,30,127,16,5,12,8,106,4,14,165,135,0]),([w11,w0,w3,w9,w1,w16,w5],[3,2,1,12,14,6,8,4,125,7,61,13,44,129,243,136,134]),([w243,w30,w0,w3,w2,w1,w5],[63,3,2,14,68,52,38,8,25,127,79,61,98,78,9,131,141,133]),([w22,w120,w0,w3,w2,w1,w4],[12,4,2,9,11,3,125,7,5,124,213]),([w22,w12,w0,w3,w38,w1,w4],[12,4,9,3,1,2,11,125,7,22,6,5,126,0]),([w62,w11,w0,w2,w9,w1,w5],[3,1,2,6,8,4,7,135,9,136,61,11,15,32,129,0]),([w62,w0,w2,w9,w4,w10],[135,124,4,15,11,6,3,1,22,32,134,127,0])]
noncomputable def stop_G6x22:=[([w13,w0,w3,w14,w1,w4,w8],[2,13,14,3,4,22,1,37,172,12,6,50,5,135,349,160,0]),([w26,w0,w3,w14,w1,w4,w8],[2,13,14,7,4,12,6,172,3,50,5,135,160,0])]
noncomputable def stop_G6x23:=[([w13,w7,w14,w2,w1,w4],[21,173,4,18,3,9,192,15,1,6,5,33,163,7,16,19,84,292,0]),([w13,w7,w2,w1,w5,w8],[27,173,4,18,3,16,1,33,164,175,7,10,34,31,6,21,23,137,289,253,0]),([w22,w11,w21,w0,w2,w1,w5],[2,7,4,3,6,1,9,27,29,24,48,129,16,10,20,21,126,124,130]),([w37,w0,w3,w19,w1,w4],[214,5,17,25,2,7,45,1,42,11,125,296,124,161,0]),([w31,w0,w3,w19,w1,w4],[139,11,125,4,7,5,2,6,17,1,124,19,15,0]),([w12,w0,w3,w19,w1,w4],[211,5,125,4,8,1,2,7,42,11,25,6,45,13,124,163,161,0]),([w12,w0,w3,w2,w1,w4,w77],[32,25,2,7,1,4,11,8,22,12,53,6,161,3,132,128,0]),([w31,w0,w3,w2,w1,w4,w77],[4,6,7,2,11,12,124,8,9,19,3,131]),([w0,w3,w14,w88,w1,w4],[158,13,3,2,14,7,4,5,6,17,15,1,11,28,131,161,155,0]),([w22,w0,w3,w14,w1,w4,w8],[12,4,2,3,37,7,6,125,14,1,19,28,0]),([w0,w2,w9,w27,w5,w4,w51],[15,6,11,3,4,1,14,31,59,25,126,124,0]),([w0,w3,w1,w115,w16,w4],[170,7,2,3,13,14,4,5,6,34,134,10,1,127,124,0]),([w69,w0,w3,w2,w5,w4],[126,12,41,6,2,3,1,4,98,125,124,127,7,0])]
noncomputable def stop_G6x24:=[([w12,w11,w15,w0,w3,w1,w4],[2,1,20,11,8,9,135,4,41,30,14,7,165,0]),([w108,w0,w3,w2,w1,w5,w4],[3,11,2,7,4,13,14,1,8,132,6,17,28,145,0]),([w42,w0,w3,w2,w9,w4],[126,11,7,13,51,12,1,4,125,3,32,34,9,41,2,124,213,0]),([w0,w3,w1,w67,w16,w5,w4],[3,2,7,4,14,1,125,10,6,19,5,189,124]),([w0,w3,w14,w9,w1,w16,w4],[3,2,7,4,14,135,12,1,11,28,13,6,5,241,0]),([w12,w11,w0,w3,w97,w1,w4],[3,2,1,9,12,4,20,125,11,7,30,16,13,0]),([w22,w0,w3,w2,w9,w5,w8],[12,4,2,3,11,32,7,125,1,44,27,6,19,23,0]),([w49,w0,w3,w2,w1,w4],[168,134,7,9,2,12,3,1,11,126,6,124]),([w0,w3,w85,w19,w1,w5],[130,5,1,23,2,4,7,134,140,125,15,132])]
noncomputable def stop_G6x25:=[([w219,w0,w3,w2,w1,w4],[124,127,9,11,25,2,4,32,1,14,5,28,10,7,128]),([w11,w0,w57,w2,w1,w4,w10],[3,19,1,4,10,21,6,8,22,11,48,7,134,67,9,44,27,133,232,280,0]),([w49,w0,w3,w2,w9,w4,w10],[3,2,9,12,6,139,11,126,168,134,0]),([w0,w2,w9,w27,w5,w4,w10],[15,6,11,3,4,14,13,126,35,25,124,59,27]),([w129,w30,w0,w7,w2,w1,w5],[9,24,10,26,2,78,6,58,27,126,29,16,124,89,20])]
noncomputable def stop_G6x26:=[([w13,w7,w2,w1,w5,w4,w10],[30,3,16,59,4,10,33,35,7,36,178,9,21,40,1,173,137,129,154,0]),([w0,w7,w2,w1,w99,w4],[139,190,6,21,5,16,15,4,31,3,36,2,162,0]),([w0,w7,w2,w1,w28,w4],[147,6,5,219,166,19,4,10,62,2,1,17,133,257,0]),([w0,w7,w2,w1,w35,w4],[165,147,5,16,9,237,4,22,3,15,31,2,220,0]),([w21,w0,w2,w38,w1,w5,w4],[4,7,51,66,8,1,9,135,124,125,10,352]),([w11,w0,w3,w19,w1,w5,w4],[6,2,7,25,4,1,13,125,8,124,11,15,67,28,139,180,169,0]),([w0,w3,w2,w87,w1,w5,w4],[3,2,7,4,6,14,1,5,15,124,128,9,8,19,33,23,0]),([w13,w0,w3,w14,w1,w8],[158,13,2,1,160,4,14,85,5,9,12,37,3,20,0]),([w26,w0,w3,w14,w1,w8],[158,13,2,14,7,4,160,85,1,5,9,3,28,10,20,0]),([w22,w0,w3,w14,w2,w9,w4],[12,2,4,3,9,13,7,125,6,11,28,126,0]),([w6,w32,w25,w2,w1,w5],[233,130,5,47,8,6,126,49,60,127,0]),([w37,w70,w6,w0,w3,w19,w1],[17,2,57,45,51,23,20,50,26,125,71,93,103,43,40,15,18,130,0]),([w129,w93,w30,w0,w3,w2,w5],[12,2,9,28,3,126,25,50,6,27,45,37,11,42,30,20,125,134,136,124])]
noncomputable def stop_G6x27:=[([w0,w25,w2,w1,w5,w4],[147,16,5,6,8,4,59,35,149,217,36,24,146,139,268,0]),([w0,w138,w2,w1,w5,w4],[147,16,5,6,206,4,27,35,1,8,15,36,233,31,190,21,0]),([w102,w0,w3,w2,w1,w5,w4],[3,2,14,13,7,4,6,1,131,12,11,5,15,17,53,28,146,133,124,0]),([w0,w3,w2,w1,w4,w59,w8],[2,7,4,13,1,25,125,8,35,6,145,164,124,149]),([w22,w0,w3,w14,w1,w8],[135,7,4,3,2,13,37,5,17,34,12,38,14,1,22,20,160,0]),([w71,w15,w7,w2,w1,w5],[124,127,130,7,8,49,16,15,126,5,6,142]),([w6,w0,w295,w2,w1,w5],[130,74,5,23,8,26,47,39,6,49,10,31,143,185])]
noncomputable def stop_G6x28:=[([w13,w7,w2,w1,w5,w4,w8],[18,3,4,31,1,16,10,253,7,15,8,6,21,289,173,0]),([w13,w7,w2,w1,w5,w4,w51],[30,3,16,27,4,10,1,7,36,35,8,178,9,21,64,33,18,40,236,0]),([w0,w3,w2,w1,w5,w4,w328],[7,2,6,14,11,12,4,124,8,9,19,131,133,146]),([w37,w0,w3,w2,w19,w1,w4],[2,7,5,25,8,4,1,13,125,22,15,11]),([w0,w3,w2,w1,w5,w4,w100],[2,7,4,13,25,12,11,8,3,1,17,6,28,212,164,131,0]),([w20,w0,w3,w1,w4,w8],[3,2,13,12,14,22,4,17,135,1,37,7,151,128,0]),([w22,w0,w3,w75,w2,w1,w4],[12,2,9,3,4,6,22,126,7,5,0]),([w0,w3,w38,w1,w5,w4,w8],[3,2,11,32,7,4,125,12,16,1,19,134,124,0]),([w6,w0,w34,w2,w1,w5,w325],[5,15,31,6,8,24,26,143,50,1,126,60,96,23,247]),([w82,w0,w3,w19,w1,w5],[134,1,4,140,23,125,124,2,15,18,130]),([w30,w0,w3,w19,w1,w5],[125,26,46,63,17,25,155,2,45,42,68,6,38,150,0])]
noncomputable def stop_G6x29:=[([w0,w3,w2,w1,w4,w59,w47],[2,7,5,4,8,13,125,37,1,35,6,124]),([w11,w13,w0,w3,w1,w5,w8],[54,2,13,3,41,1,11,22,52,9,8,12,61,117,30,20,160,0]),([w0,w3,w66,w1,w5,w4,w8],[2,7,4,11,14,13,12,125,8,52,28,342,164,132]),([w0,w3,w2,w1,w322,w4,w8],[2,7,4,13,1,14,12,8,11,125,17,6,5,164,132,392]),([w0,w3,w9,w16,w4,w10],[139,11,12,4,6,3,22,44,2,14,5,134,19,45,168,0]),([w37,w6,w0,w3,w19,w1,w47],[5,42,2,17,45,25,26,50,125,24,57,86,23]),([w37,w6,w0,w3,w19,w1,w50],[8,51,2,57,32,25,50,26,125,43,15,130])]
noncomputable def stop_G6x30:=[([w118,w0,w7,w2,w1,w5,w4],[16,9,27,10,4,2,1,5,147,29,3,36,35,34,21,23,157,154,240]),([w12,w11,w0,w7,w1,w4],[208,6,29,20,21,15,2,8,166,11,4,9,1,10,3,18,147,0]),([w26,w12,w11,w0,w3,w1,w4],[2,13,52,14,12,1,7,9,37,20,3,30,16,5,79,4,273,165,135,127,0]),([w0,w3,w9,w1,w16,w5,w8],[3,2,7,4,1,14,17,12,125,11,61,13,44,23,389,144]),([w22,w0,w3,w38,w1,w5,w8],[12,2,4,11,3,32,125,7,16,1,19,134,144,0]),([w22,w0,w3,w2,w55,w5,w8],[12,2,8,4,7,32,11,3,125,1,27,6,19,134,0]),([w82,w15,w7,w2,w1,w5],[124,24,140,126,7,15,49,1,5,130,142]),([w6,w15,w7,w2,w35,w5],[140,126,5,47,49,8,26,89,15,9,305,291,137,0]),([w30,w15,w7,w2,w1,w5],[127,5,6,8,74,78,89,10,2,26,18,24,47,126,155,182]),([w6,w0,w3,w86,w19,w1,w47],[5,2,57,45,26,17,25,28,125,1,15,50,43,38,0]),([w169,w0,w3,w19,w1,w5],[125,26,46,63,17,25,155,2,45,42,68,6,38,150,0]),([w71,w0,w3,w19,w1,w5],[134,4,1,7,124,2,17,40,130,5,125,15])]
noncomputable def stop_G6x31:=[([w101,w0,w3,w19,w1,w5,w4],[2,7,13,4,25,11,1,5,139,6,15,12,18,62,34,67,23,202,124,125,180,0]),([w22,w12,w11,w0,w3,w1,w4],[12,4,9,1,3,2,11,125,7,14,30,20,126,0]),([w6,w15,w25,w2,w1,w5],[233,130,5,8,47,6,126,49,15,127,0])]
noncomputable def stop_G6x32:=[([w22,w21,w0,w2,w1,w5,w8],[2,4,7,3,16,31,8,135,1,29,24,10,27,6,23,137]),([w78,w0,w3,w2,w9,w5,w8],[12,4,2,3,8,7,1,11,134,27,6,19,125,0]),([w104,w6,w0,w3,w1,w5,w47],[5,2,57,32,53,28,43,25,125,50,47,48,1,15,30,6,38,20]),([w93,w30,w0,w3,w1,w16,w5],[3,2,50,12,14,6,38,170,25,134,45,30,136,243,124,0]),([w11,w15,w7,w2,w1,w5,w4],[2,18,15,7,35,36,1,8,30,16,5,3,29,67,24,147,157,195,228,169,0]),([w22,w12,w0,w3,w2,w9,w4],[12,4,11,1,3,2,125,32,22,7,27,20,213,124,131,0]),([w22,w11,w0,w3,w2,w9,w5],[12,4,7,9,32,2,1,125,3,6,11,27,20,19,134,136,129,124]),([w62,w0,w2,w1,w16,w5,w4],[3,4,7,14,1,8,135,134,124,45,372,0]),([w22,w69,w0,w3,w2,w5,w4],[12,2,9,3,4,11,124,6,7,142,27,126]),([w37,w147,w6,w0,w3,w19,w1],[5,2,57,45,17,23,26,50,125,24,93,103,43,40,15,18,20,0]),([w6,w0,w173,w3,w1,w5,w47],[5,2,46,17,28,26,43,125,38,1,49,47,20,127])]
noncomputable def stop_G6x33:=[([w0,w3,w2,w41,w5,w4,w10],[7,2,6,4,12,11,124,14,9,88,19,25,127,129,148]),([w83,w0,w3,w14,w1,w4,w8],[2,13,14,3,172,22,37,6,12,1,17,28,5,135,160,0]),([w117,w0,w3,w14,w1,w4,w8],[2,13,14,7,12,172,6,3,1,17,28,5,135,273,160,0]),([w0,w3,w2,w9,w16,w4,w10],[3,4,1,12,2,14,44,135,7,19,22,32,124]),([w15,w7,w2,w85,w1,w5],[130,1,8,127,5,6,23,15,49,7,18,36,16,265,134])]
noncomputable def stop_G6x34:=[([w43,w7,w2,w1,w5,w4],[3,7,6,36,18,16,10,1,53,197,35,15,9,8,228,195,0]),([w0,w7,w2,w38,w1,w5,w4],[27,15,4,1,5,8,10,31,9,3,124,36,125,21,146,133,235,0]),([w0,w3,w2,w189,w1,w5,w4],[3,2,7,4,13,14,11,1,53,8,15,6,28,128,145,0]),([w12,w43,w0,w3,w2,w1,w4],[3,4,14,13,1,2,7,11,22,53,8,6,5,132,128,0]),([w31,w43,w0,w3,w2,w1,w4],[4,6,3,2,7,11,124,9,8,19,131,0]),([w0,w3,w1,w28,w4,w8],[135,2,7,3,22,19,4,6,1,261,10,44,246,128,0]),([w78,w0,w3,w14,w1,w4,w8],[12,4,2,3,37,7,125,14,1,19,28,6,0]),([w0,w3,w19,w305,w1,w5],[125,327,5,23,4,6,11,7,1,2,25,13,15,132,265])]
noncomputable def stop_G6x35:=[([w0,w3,w2,w41,w5,w4,w51],[7,2,6,4,12,11,124,14,9,33,79,88,19,25,131]),([w6,w0,w34,w1,w5,w50],[143,49,8,5,26,39,31,74,126,50,10,339,140,136,247,0]),([w12,w13,w7,w2,w1,w4],[173,31,4,18,22,3,16,15,171,5,33,161,6,7,20,194,0]),([w31,w13,w7,w2,w1,w4],[6,173,18,4,27,16,3,162,187,21,23,7,9,370]),([w43,w0,w3,w14,w2,w1,w4],[3,4,2,7,14,13,6,1,5,11,38,17,53,128,244,0]),([w0,w3,w1,w16,w4,w10],[134,124,7,2,4,1,3,6,12,22,14,127,129,136,0])]
noncomputable def stop_G6x36:=[([w0,w3,w14,w2,w1,w4,w77],[2,7,4,37,12,9,25,8,1,163,3,11,19,38,6,53,155,128,0]),([w208,w0,w3,w2,w66,w1,w4],[14,7,8,2,5,12,4,1,13,22,37,52,161,128]),([w120,w0,w3,w2,w38,w1,w4],[3,2,13,8,5,4,7,37,12,1,135,11,0]),([w21,w0,w14,w1,w4,w8],[135,7,21,3,4,2,172,29,10,1,19,24,341,0]),([w11,w0,w3,w2,w1,w4,w59],[118,2,1,25,7,4,13,8,125,11,124,169,126,149,163]),([w0,w3,w2,w141,w1,w4],[126,6,5,219,8,163,125,55,4,25,13,244,0]),([w20,w0,w3,w1,w4],[3,2,13,20,12,37,135,151,4,14,128,7,124,127,133,0]),([w0,w3,w2,w58,w1,w4],[135,7,2,41,25,32,12,3,4,8,5,11,127,124,0]),([w62,w0,w2,w9,w1,w5,w8],[3,2,4,7,11,1,135,15,61,17,6,32,23,170,144,0]),([w11,w0,w3,w97,w2,w9,w5],[3,2,8,1,12,9,4,125,7,11,27,6,20,37,129,136,124,134])]
noncomputable def stop_G6x37:=[([w11,w21,w0,w1,w5,w4,w8],[27,2,7,4,3,29,11,16,1,17,10,21,24,354,172]),([w102,w0,w3,w19,w1,w5,w4],[2,7,13,1,4,25,6,17,125,139,11,5,15,3,18,62,67,28,180,124,169,0]),([w104,w0,w3,w2,w1,w4,w59],[5,2,7,53,4,125,6,1,9,11,35,8,124,126,149]),([w91,w0,w3,w2,w9,w5,w4],[3,2,9,12,1,25,4,126,7,27,37,124,125,213,0]),([w118,w0,w3,w2,w9,w5,w4],[3,2,11,12,4,9,13,7,126,23,125,395])]
noncomputable def stop_G6x38:=[([w11,w13,w7,w2,w1,w5,w4],[18,3,1,15,4,27,35,30,16,5,7,8,9,67,21,84,192,194,0]),([w0,w2,w1,w142,w5,w4],[126,7,11,124,30,4,3,15,1,135,19,29,22,0]),([w154,w0,w3,w2,w1,w5,w4],[12,2,25,7,8,4,1,53,13,11,6,28,133,124,146,131,169,0]),([w0,w174,w3,w2,w1,w5,w4],[12,2,6,25,7,8,4,1,13,169,11,53,28,133,124,146,131,0]),([w11,w0,w3,w88,w1,w5,w4],[54,3,2,6,41,7,4,14,1,145,104,13,5,15,28,163]),([w11,w20,w0,w3,w1,w4],[3,2,13,12,37,20,77,6,22,135,4,1,7,14,151,0]),([w62,w0,w1,w16,w5,w4],[170,124,7,4,11,3,125,45,1,5,0]),([w6,w0,w53,w2,w1,w5],[127,130,5,26,6,24,8,23,337,60,126,0]),([w37,w6,w0,w3,w2,w1,w47],[5,2,8,57,32,25,26,50,125,24,15,20])]
noncomputable def stop_G6x39:=[([w0,w34,w2,w1,w5,w4],[147,6,5,8,180,1,4,35,31,2,217,36,19,24,269,0]),([w22,w11,w0,w7,w2,w1,w5],[10,4,2,6,5,27,1,9,53,8,29,24,16,31,3,30,36,35,20,21,129,169,236]),([w0,w3,w19,w1,w5,w4,w47],[2,7,4,25,5,17,125,11,15,1,19,28,124,161]),([w131,w0,w3,w2,w1,w4],[135,237,5,11,8,2,1,13,4,25,161,15,132,0]),([w12,w0,w3,w66,w1,w4],[158,12,32,2,1,7,5,11,8,37,22,14,208,6,131,132,163,161,0]),([w0,w3,w183,w2,w1,w4],[158,13,2,7,4,12,52,5,37,9,14,33,28,124,131,163,0]),([w12,w124,w11,w0,w3,w1,w4],[2,13,3,37,1,9,20,158,11,30,12,15,4,8,165,0]),([w11,w0,w73,w2,w9,w1,w5],[1,7,10,2,8,6,5,4,135,9,16,15,61,27,136]),([w0,w3,w2,w38,w9,w5,w4],[3,4,25,9,12,1,32,125,7,27,19,124,126,129,136,213,0]),([w30,w0,w283,w3,w2,w1,w5],[12,2,25,68,32,63,28,6,8,105,61,66,42,37,127,141,131,133])]
noncomputable def stop_G6x40:=[([w12,w15,w7,w2,w1,w4],[188,8,5,1,16,2,15,7,36,18,161,6,3,21,147,228,351,0]),([w31,w15,w7,w2,w1,w4],[16,7,2,8,5,6,147,195,15,1,10,187,23,3,149,182,220,0]),([w83,w7,w2,w1,w5,w4,w8],[18,3,4,31,10,1,16,8,253,7,15,17,6,21,164,157,0]),([w22,w39,w0,w7,w2,w5,w4],[9,16,10,2,4,124,18,121,27,3,1,91,290,0]),([w0,w3,w14,w19,w1,w4],[158,2,5,7,4,17,42,13,6,25,125,11,28,163,161,347,0]),([w37,w0,w3,w2,w1,w4],[125,214,5,1,11,2,8,25,32,7,296,15,146,161,0]),([w0,w3,w75,w2,w1,w4],[126,12,52,2,7,5,13,9,38,37,4,3,125,127,132,0]),([w12,w11,w130,w0,w3,w1,w4],[2,37,1,9,14,12,20,158,11,13,30,3,66,4,165,0]),([w12,w0,w3,w38,w1,w4],[135,2,7,13,1,9,12,3,11,37,5,34,4,22,6,127,0]),([w49,w0,w3,w2,w9,w4],[139,11,3,12,6,2,44,22,134,32,168,27,54,124]),([w64,w2,w9,w1,w5,w4],[139,6,15,16,18,3,126,5,124,35,1,27,156,135,373,0])]
noncomputable def stop_G6x41:=[([w11,w13,w7,w2,w1,w5],[173,18,4,1,27,8,5,6,167,3,33,9,169,16,7,20,21,292,0]),([w22,w12,w0,w7,w2,w1,w4],[1,16,10,4,2,31,5,15,21,29,8,6,3,36,34,20,76,182,235,171,161,236,0]),([w0,w3,w87,w19,w1,w5,w4],[2,7,13,4,25,1,6,5,15,3,18,62,34,11,17,23,124,125,0]),([w0,w3,w19,w1,w5,w4,w100],[2,7,13,4,25,11,1,17,15,12,18,62,6,28,212,164,125,139,0]),([w0,w3,w19,w1,w5,w4,w8],[2,7,4,11,25,13,125,17,15,6,28,124,164,139,346,0]),([w42,w13,w0,w3,w2,w1,w4],[1,32,41,2,9,13,5,3,214,33,132,12,126,0]),([w12,w0,w3,w9,w1,w16,w4],[3,2,1,12,14,4,5,135,22,18,13,11,124,142,0]),([w60,w0,w3,w9,w1,w16,w4],[3,2,12,1,14,4,5,134,22,18,13,11,124,142,0]),([w11,w0,w57,w2,w9,w1,w5],[10,7,1,8,14,6,4,293,11,9,20,27,44,383,136,129])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BN (BL stop_G6x5) (BL stop_G6x6))) (BN (BN (BL stop_G6x7) (BL stop_G6x8)) (BL stop_G6x9)))) (BN (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BN (BL stop_G6x12) (BL stop_G6x13))) (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BN (BL stop_G6x16) (BL stop_G6x17))))) (BN (BN (BN (BN (BN (BL stop_G6x18) (BL stop_G6x19)) (BL stop_G6x20)) (BL stop_G6x21)) (BN (BN (BN (BL stop_G6x22) (BL stop_G6x23)) (BN (BL stop_G6x24) (BL stop_G6x25))) (BN (BN (BL stop_G6x26) (BL stop_G6x27)) (BN (BL stop_G6x28) (BL stop_G6x29))))) (BN (BN (BN (BN (BL stop_G6x30) (BL stop_G6x31)) (BL stop_G6x32)) (BN (BN (BL stop_G6x33) (BL stop_G6x34)) (BL stop_G6x35))) (BN (BN (BL stop_G6x36) (BN (BL stop_G6x37) (BL stop_G6x38))) (BN (BN (BL stop_G6x39) (BL stop_G6x40)) (BL stop_G6x41))))))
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
theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8)) (LL stop_B stop_W stop_I5 stop_C6x9)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LN (LL stop_B stop_W stop_I5 stop_C6x12) (LL stop_B stop_W stop_I5 stop_C6x13))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LN (LL stop_B stop_W stop_I5 stop_C6x16) (LL stop_B stop_W stop_I5 stop_C6x17))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19)) (LL stop_B stop_W stop_I5 stop_C6x20)) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23)) (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x26) (LL stop_B stop_W stop_I5 stop_C6x27)) (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LL stop_B stop_W stop_I5 stop_C6x29))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LL stop_B stop_W stop_I5 stop_C6x31)) (LL stop_B stop_W stop_I5 stop_C6x32)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)) (LL stop_B stop_W stop_I5 stop_C6x35))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x36) (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40)) (LL stop_B stop_W stop_I5 stop_C6x41))))))
noncomputable def stop_G7x0:=[([w12,w6,w15,w7,w2,w1,w5],[184,8,5,26,60,15,130,239,140,198,24,49,47,20,138,127,137,0]),([w31,w6,w15,w7,w2,w1,w5],[129,126,26,47,130,124,8,15,24,174,127,0]),([w93,w30,w0,w3,w2,w1,w5],[126,63,12,28,2,3,52,26,125,25,14,50,313,127,32,137,38,155,129,0]),([w33,w0,w3,w2,w1,w5,w4],[124,178,9,11,2,33,4,32,3,100,1,132,203,128,0]),([w0,w3,w2,w1,w114,w10],[126,124,5,128,129,136,10,17,6,144,142]),([w15,w0,w3,w2,w1,w4,w10],[124,126,8,149,6,125,1,11,187,0]),([w90,w0,w3,w2,w1,w4,w10],[124,127,126,6,11,128,19,35,131,149,343]),([w0,w7,w2,w1,w4,w10],[149,6,5,8,9,190,19,4,1,15,166,2,16,3,62,162,203,0]),([w37,w6,w0,w3,w2,w1,w5],[125,287,5,43,25,23,8,2,32,212,286,28,15,57,20,40,198,0]),([w220,w6,w0,w3,w2,w1],[129,142,130,136,131,144,5,6,17,10,137])]
noncomputable def stop_G7x1:=[([w29,w21,w0,w2,w1,w5,w4],[135,124,2,7,4,3,16,6,126,29,10]),([w6,w0,w7,w2,w1,w5,w99],[143,124,47,5,130,6,129,31,40,60,0]),([w6,w0,w7,w2,w1,w28,w5],[127,130,5,6,23,24,199,26,17,60,126,141,0]),([w6,w0,w7,w2,w1,w35,w5],[140,130,5,23,47,9,26,199,143,141,0]),([w22,w0,w3,w2,w1,w5,w202,w4],[12,2,9,4,7,11,3,126,124,6,142,181,178]),([w0,w7,w2,w9,w1,w5,w4],[139,9,10,4,16,29,2,5,35,1,166,197,3,15,18,27,64,23,146,220,154,162,0])]
noncomputable def stop_G7x2:=[([w103,w0,w3,w2,w1,w5,w4],[124,125,7,4,9,11,12,2,3,51,54,22,1,19,14,127,133,200,129]),([w11,w0,w57,w2,w1,w5,w4],[385,13,7,167,4,1,14,10,27,8,3,6,371,11,293,9,207,168,0]),([w106,w0,w2,w1,w4,w10],[126,149,6,134,7,22,3,11,19,2,10,59,1,136,127,146,0]),([w6,w0,w3,w86,w19,w1,w5],[125,26,5,46,45,2,17,110,39,42,310,25,218,51,23,43,28,133,127,150,130,212,0]),([w39,w13,w0,w3,w2,w1,w5,w4],[2,6,41,4,14,3,124,197,13,12,18,9,33,126,0]),([w0,w3,w2,w9,w1,w5,w8],[125,7,4,41,51,12,1,8,25,3,2,77,11,14,22,129,6,13,44,164,388,134,0]),([w6,w0,w3,w2,w1,w5,w59,w47],[5,2,46,26,25,8,39,38,125,71,49,6,28,198,0])]
noncomputable def stop_G7x3:=[([w0,w3,w14,w2,w9,w1,w4],[125,7,4,52,126,1,12,5,3,2,25,34,6,127,14,11,28,13,163,124,279,275,0]),([w0,w2,w9,w1,w27,w5,w4],[124,9,15,11,4,3,14,1,5,126,25,22,7,143,27,64,134,146,131,136,0]),([w6,w15,w7,w14,w2,w1,w5],[127,130,78,26,60,304,5,8,218,47,24,140,81,131,0]),([w6,w0,w279,w2,w1,w5],[130,136,8,9,74,126,31,24,150,66,3,63,86,141,138]),([w234,w6,w0,w3,w1,w5],[129,148,5,145,136,10,128,144,20,1,137,130]),([w6,w52,w292,w2,w1,w17,w5],[130,124,5,24,23,8,126,136,1,15,60,31,9,18,138,0]),([w11,w0,w73,w2,w1,w5,w4],[380,13,7,186,4,1,27,8,3,14,10,6,381,16,135,15,2,9,167,139,0]),([w11,w0,w3,w2,w9,w1,w5],[125,7,12,1,2,14,52,8,25,22,77,129,83,9,136,275,11,20,13,44,169,0]),([w6,w0,w54,w2,w1,w5],[140,199,40,8,47,9,143,5,49,26,23,18,130,148,0]),([w104,w6,w0,w3,w2,w1,w5,w59],[53,2,46,25,38,51,6,26,125,39,71,43,8,49,28,129,150,0]),([w105,w6,w52,w2,w1,w5],[130,136,8,28,142,42,131,137,1,138,148])]
noncomputable def stop_G7x4:=[([w0,w3,w2,w1,w5,w4,w59],[126,11,149,6,154,25,125,13,4,124,35]),([w0,w3,w2,w9,w4,w10],[3,2,11,139,12,22,135,14,19,4,6,7,5,215,44,124,21,32,128,181,0]),([w13,w0,w3,w2,w1,w4,w10],[124,149,41,19,6,1,37,33,2,4,12,3,126,158,127,128,139,231,0]),([w26,w0,w3,w2,w1,w4,w10],[124,149,52,19,11,2,33,1,4,37,126,3,10,7,158,127,128,250,231,0]),([w0,w3,w2,w55,w1,w5,w4,w8],[3,2,7,4,11,14,1,8,12,125,6,13,134,175,196,145,124,0]),([w12,w0,w3,w1,w17,w4],[126,22,5,2,7,128,11,4,41,3,1,9,13,211,6,10,0]),([w6,w15,w0,w3,w2,w98,w5],[127,130,6,5,38,142,8,248,1,24,176,131,144,0]),([w0,w3,w2,w55,w1,w5,w4],[125,124,7,4,11,6,12,2,3,51,14,22,1,65,13,146,133,129,200,145,0]),([w22,w0,w3,w2,w1,w4,w10],[134,124,9,7,2,4,3,1,126,11,12,22,6,32,181]),([w0,w3,w2,w1,w16,w5,w4],[125,7,4,13,14,3,2,1,8,168,12,139,134,0])]
noncomputable def stop_G7x5:=[([w0,w3,w2,w1,w67,w5,w4],[126,7,52,2,3,4,13,14,125,1,5,34,257,10,6,22,132,127,200,0]),([w21,w0,w2,w9,w1,w5,w4],[126,124,7,2,16,4,30,3,51,66,10,1,27,29,193,135,201,0]),([w0,w3,w2,w45,w1,w5,w4],[139,125,4,9,7,2,11,8,124,15,13,37,14,0]),([w6,w0,w3,w184,w1,w17,w5],[125,124,34,40,136,5,2,26,23,1,15,57,60,45,84,30,140,127]),([w0,w7,w2,w1,w17,w5,w4],[147,180,5,9,22,13,166,4,3,10,2,17,24,139,154,270,0]),([w6,w0,w3,w2,w141,w1,w5],[134,127,5,6,23,8,2,38,140,78,18,24,218,130,131,0]),([w6,w0,w3,w2,w1,w319,w5],[125,129,40,124,5,8,9,136,23,1,15,57,28,144])]
noncomputable def stop_G7x6:=[([w0,w3,w1,w17,w5,w4,w8],[170,2,7,11,3,13,4,45,41,145,1,17,10,22,65,124,139,128,200,0]),([w29,w0,w3,w2,w9,w5,w4],[125,124,7,4,13,11,6,2,12,3,32,51,14,22,1,129,131,0]),([w12,w0,w3,w2,w9,w1,w4],[135,2,7,1,41,12,4,3,22,14,5,34,11,25,171,20,13,124,161,131,0]),([w0,w3,w2,w1,w4,w8,w10],[135,2,7,22,3,19,4,41,8,1,37,145,10,11,6,44,124,127,128,0]),([w103,w11,w0,w3,w2,w1,w5,w4],[3,2,1,14,12,13,4,7,125,54,11,6,8,168,167,207,145,134,139,124,0]),([w61,w0,w3,w2,w9,w5,w4],[126,124,7,2,13,11,4,125,3,6,10,181,127]),([w31,w0,w3,w2,w9,w1,w4],[126,124,7,11,2,4,12,6,134,3,32,181,127,0])]
noncomputable def stop_G7x7:=[([w21,w0,w2,w1,w4,w10],[135,51,6,149,22,19,16,4,2,10,3,7,21,193,201,0]),([w0,w3,w2,w9,w1,w5,w4,w8],[3,2,7,4,11,14,1,12,125,6,13,134,175,196,145,124,0]),([w6,w0,w34,w2,w1,w17,w5],[130,5,23,8,24,26,15,39,126,159,283,1,65,129,152,0]),([w6,w131,w0,w3,w2,w1,w5],[134,140,26,8,23,38,5,125,198,32,318,15,130,0]),([w6,w0,w7,w1,w17,w5,w50],[143,126,5,49,26,39,99,338,34,31,74,43,17,50,129,137,128,152,0]),([w6,w0,w179,w2,w1,w5],[127,5,6,24,143,49,297,23,8,26,9,1,18,148,0]),([w245,w6,w0,w2,w1,w5],[127,136,24,156,8,63,74,150,6,126,138,141]),([w37,w6,w0,w3,w19,w1,w5],[287,5,25,23,17,2,46,45,42,43,212,40,125,286,39,28,20,129,202,198,0]),([w31,w6,w0,w3,w19,w1,w5],[125,129,43,134,5,136,17,15,144,39,38,40,132,247,137,130,0]),([w6,w0,w3,w14,w19,w1,w5],[125,140,26,5,23,134,39,17,2,71,15,43,28,132,130,129,198,0]),([w12,w6,w0,w3,w19,w1,w5],[125,140,5,26,23,8,134,2,90,129,6,45,28,15,18,150,218,130,0])]
noncomputable def stop_G7x8:=[([w123,w6,w0,w7,w1,w5],[127,124,5,40,9,8,152,10,24,1,18,133,129,148]),([w0,w3,w2,w41,w1,w5,w4],[139,9,4,12,2,7,11,33,14,1,132,128,250,131,0]),([w0,w3,w2,w9,w17,w5,w4],[125,7,4,13,14,9,5,12,32,1,25,2,3,126,139,124,54,396,0]),([w11,w0,w3,w2,w1,w4,w10],[135,2,7,22,19,37,12,3,4,8,1,52,149,11,145,6,44,124,128,0]),([w37,w6,w0,w3,w2,w19,w1,w5],[8,2,57,32,51,25,23,26,125,150,28,15,46,43,40,130,0])]
noncomputable def stop_G7x9:=[([w0,w65,w2,w1,w4,w10],[126,30,5,231,11,2,134,19,4,10,7,3,1,149,133,376,0]),([w0,w3,w1,w16,w5,w4],[3,13,14,2,139,7,4,11,125,168,12,1,5,124,17,131,0]),([w6,w0,w7,w1,w144,w5],[129,143,9,23,5,124,8,18,24,1,10,127,133,131]),([w6,w52,w3,w19,w1,w17,w5],[136,134,17,28,23,234,5,125,1,15,18,137])]
noncomputable def stop_G7x10:=[([w36,w0,w3,w2,w1,w4,w10],[124,125,149,6,34,11,19,37,15,7,2,4,158,128,126,0]),([w13,w0,w3,w2,w1,w17,w5,w4],[2,1,13,9,3,5,32,180,33,124,12,14,126,128,230,127,0]),([w26,w0,w3,w2,w1,w17,w5,w4],[2,13,9,7,1,5,180,33,124,3,126,10,14,32,128,400,186,127,0]),([w11,w0,w3,w2,w9,w1,w5,w4],[12,2,7,1,6,4,14,125,3,11,9,13,124,126,168,134,167,207,145,0]),([w32,w3,w2,w1,w4,w10],[126,6,134,7,4,3,41,19,62,2,8,124,10,37,1,18,137,149,132,0]),([w32,w0,w3,w2,w1,w4,w10],[126,124,149,41,6,8,134,19,378,231,127,0]),([w6,w15,w7,w2,w1,w17,w5],[129,130,8,24,124,23,126,5,1,15,140,9,0]),([w6,w52,w7,w2,w1,w17,w5],[130,124,5,24,23,8,126,136,1,15,60,140,9,0]),([w42,w6,w0,w7,w2,w1,w5],[143,126,5,47,49,26,9,39,235,34,31,103,23,132,138,130,0])]
noncomputable def stop_G7x11:=[([w39,w0,w7,w2,w1,w5,w4],[271,197,6,16,4,29,35,1,33,124,27,3,18,2,76,154,147,187,0]),([w127,w3,w2,w1,w4,w10],[126,149,6,134,7,1,3,11,19,2,10,59,129,132,127,377,0]),([w39,w0,w3,w2,w4,w10],[126,134,7,22,14,4,41,3,6,2,33,8,19,10,216,181,0]),([w145,w0,w3,w9,w1,w5,w4],[125,124,7,4,11,12,2,126,3,22,1,54,14,129,143,156,136,200,145,0]),([w123,w21,w6,w0,w1,w5],[136,127,130,25,124,17,24,1,126,152,129]),([w26,w39,w0,w3,w2,w1,w5,w4],[52,2,11,25,4,7,124,14,197,3,13,10,9,33,139,126,398,0]),([w29,w0,w7,w2,w1,w5,w4],[271,139,4,15,6,16,31,2,162,9,29,3,36,19,24,166,369,0]),([w61,w0,w7,w2,w1,w5,w4],[139,147,4,35,5,16,166,30,59,15,36,2,23,162,133,149,236]),([w21,w6,w0,w1,w144,w5],[136,156,24,25,127,124,17,1,126,143,130])]
noncomputable def stop_G7x12:=[([w118,w0,w3,w2,w1,w5,w4],[126,11,7,3,2,4,9,13,5,125,32,34,142,12,14,41,1,22,132,127,0]),([w0,w3,w9,w1,w16,w5,w4],[139,12,2,11,14,3,4,125,7,1,5,200,13,131,64,0]),([w21,w0,w14,w2,w1,w4],[126,51,192,6,193,4,7,2,10,3,16,19,1,24,21,17,29,201,0]),([w21,w0,w2,w1,w5,w4,w8],[175,193,31,4,7,29,2,3,1,8,16,267,10,170,6,21,124,135,0]),([w52,w3,w2,w1,w5,w4],[125,7,4,126,72,132,18,13,3,2,6,146]),([w6,w0,w7,w2,w1,w98,w5],[127,130,58,5,6,26,335,126,49,17,1,141,0]),([w6,w52,w175,w2,w1,w5],[130,142,42,28,6,131,5,8,234,23,4,1,137,24,148,0])]
noncomputable def stop_G7x13:=[([w22,w21,w0,w2,w1,w5,w4],[126,124,2,7,16,9,4,3,135,29,10,1,21,27,288,0]),([w11,w13,w0,w3,w2,w1,w5,w4],[2,54,13,22,3,6,167,4,14,132,11,5,12,67,50,128,127,230,207,169,0]),([w12,w11,w0,w3,w1,w4],[3,2,13,128,12,37,208,6,20,135,11,4,1,14,9,7,30,16,0]),([w6,w15,w7,w2,w1,w5,w50],[184,8,26,89,5,24,99,49,74,226,15,18,126,300,210,81,134,130,137]),([w6,w15,w7,w2,w1,w5,w10],[129,126,5,6,24,8,124,130,15,127,40,0]),([w0,w7,w2,w1,w114,w5],[129,143,9,23,59,5,124,18,10,17,58,132,133,131])]
noncomputable def stop_G7x14:=[([w12,w0,w7,w2,w1,w4],[171,166,31,5,8,15,4,2,22,16,29,6,3,18,190,146,0]),([w31,w0,w7,w2,w1,w4],[187,166,6,5,8,4,10,16,2,9,29,27,22,21,23,18,162,147,133,149,360,0]),([w11,w0,w3,w97,w2,w1,w5,w4],[12,2,4,7,1,9,8,6,3,125,54,11,13,37,124,134,168,139,0]),([w22,w39,w0,w3,w2,w5,w4],[126,11,7,3,2,4,9,125,124,25,14,32,1,98,12,41,142,0]),([w6,w0,w3,w2,w19,w1,w5,w47],[5,2,57,32,26,8,25,28,71,125,1,15,50,43,23,155,0]),([w11,w13,w0,w3,w2,w1,w5],[167,183,13,54,155,5,8,1,6,2,33,3,11,12,9,20,186,0])]
noncomputable def stop_G7x15:=[([w0,w3,w2,w66,w1,w5,w4],[167,191,13,4,25,7,2,1,8,124,12,52,132,131,294,0]),([w26,w12,w0,w3,w2,w1,w4],[158,32,2,14,1,11,7,4,161,5,33,3,171,10,20,132,294,125,127,0]),([w26,w31,w0,w3,w2,w1,w4],[127,124,52,25,1,33,11,2,4,32,14,191,3,19,10,7,133,0]),([w0,w3,w2,w88,w1,w5,w4],[183,4,13,7,14,8,2,1,42,41,124,3,104,22,127,132,133,150,131,229,0]),([w22,w12,w0,w3,w2,w1,w4],[135,4,7,1,3,2,11,22,32,5,13,34,12,14,41,37,20,124,161,127,242,131,0]),([w0,w3,w97,w2,w1,w5,w4],[125,124,7,9,4,2,11,3,12,22,1,13,37,54,129,136,146,133,142]),([w22,w31,w0,w3,w2,w1,w4],[134,124,7,9,4,2,11,3,126,12,14,19,0]),([w0,w3,w2,w38,w1,w5,w4],[125,7,4,13,8,54,12,1,168,3,2,9,139,124,133,146,129,242,0])]
noncomputable def stop_G7x16:=[([w43,w0,w3,w2,w1,w5,w4],[197,6,13,132,11,14,2,4,1,53,9,8,7,128,124,131,0]),([w229,w6,w0,w2,w1,w5],[124,143,24,8,5,9,18,129,1,10,138,140]),([w216,w6,w0,w2,w1,w5],[129,143,9,40,5,124,8,18,1,10,58,138,127]),([w62,w0,w2,w9,w1,w5,w4],[126,124,7,11,4,3,6,125,15,5,1,32,14,156,146,135,386,0]),([w21,w82,w0,w2,w1,w5],[140,126,7,4,16,29,3,1,24,27,145,124,152,148,128]),([w21,w30,w0,w2,w1,w5],[127,25,74,156,126,50,47,26,2,6,3,66,27,24,143]),([w6,w0,w280,w2,w1,w5],[130,136,8,24,47,126,75,68,150,66,3,6,141,138]),([w6,w0,w3,w2,w1,w5,w204],[125,129,9,124,5,8,38,136,6,15,57,144,140,0]),([w6,w0,w3,w2,w1,w5,w47],[125,26,5,46,8,25,2,32,68,71,42,63,69,51,202,6,23,210,153,138,0])]
noncomputable def stop_G7x17:=[([w26,w11,w0,w3,w2,w1,w5],[167,191,155,14,5,9,1,33,8,2,54,6,3,28,12,7,11,20,19,227,186,0]),([w26,w11,w0,w3,w2,w1,w5,w4],[2,13,14,6,7,12,1,167,54,3,186,11,5,67,50,227,328,132,127,169,0]),([w82,w0,w7,w2,w1,w5],[140,5,16,9,143,49,4,8,1,24,29,27,130,10,18,124,145,148,128,0]),([w0,w7,w2,w85,w1,w5],[127,199,1,6,40,5,8,49,4,9,18,148,133,0]),([w30,w0,w7,w2,w1,w5],[127,5,6,74,143,8,78,2,26,24,47,29,27,9,10,126,18,0]),([w155,w6,w0,w7,w2,w1,w5],[143,130,5,24,26,8,39,334,40,30,6,31,1,132,138,126]),([w11,w15,w0,w3,w2,w1,w5,w4],[2,1,6,8,7,25,4,125,13,169,167,11,28,124,126,207,0]),([w22,w11,w0,w3,w2,w1,w5],[125,4,7,8,13,54,12,1,9,3,2,83,77,22,129,136,14,11,20,134,169,274,0]),([w22,w11,w0,w3,w2,w1,w5,w4],[12,4,2,7,9,32,3,1,6,125,14,11,19,134,124,178,126,0]),([w12,w6,w0,w7,w1,w17,w5],[130,140,5,23,9,270,143,17,129,6,24,60,86,26,0]),([w6,w0,w25,w2,w1,w5],[174,5,30,23,262,47,143,49,8,39,26,24,15,126,75,136,0])]
noncomputable def stop_G7x18:=[([w11,w0,w7,w2,w1,w5,w4],[167,166,29,27,4,15,1,2,35,6,8,9,256,16,3,18,21,162,147,0]),([w0,w3,w2,w1,w5,w4,w77],[206,6,25,11,2,7,4,13,12,124,8,9,1,53,154,128,131,0]),([w78,w0,w3,w2,w1,w5,w4,w8],[12,4,2,13,3,7,11,54,134,8,14,1,6,125,124,0]),([w68,w6,w0,w3,w19,w1,w5],[134,129,17,28,23,136,125,5,15,144,45,1,132,137,130,0]),([w70,w6,w0,w3,w19,w1,w5],[125,155,45,26,5,38,17,2,25,42,57,50,129,43,140,51,1,20,150,127,202,0]),([w82,w15,w0,w3,w2,w1,w5],[124,126,38,140,142,8,1,7,16,24,148,138,131,152,0]),([w6,w15,w0,w3,w2,w35,w5],[130,291,8,38,26,142,131,5,23,45,140,86,148,152,144,0]),([w30,w15,w0,w3,w2,w1,w5],[127,125,155,63,26,107,8,25,38,126,0]),([w0,w3,w19,w1,w5,w4],[180,25,6,5,2,1,7,11,13,4,125,124,42,17,154,0]),([w83,w0,w3,w2,w1,w5,w4,w8],[2,13,14,11,175,22,4,32,3,229,12,17,8,6,196,164,132,0]),([w117,w0,w3,w2,w1,w5,w4,w8],[2,13,14,7,4,12,11,8,3,175,1,17,6,28,249,196,227,164,132,0]),([w15,w0,w3,w2,w85,w1,w5],[130,127,6,1,265,8,71,134,4,131,144,0])]
noncomputable def stop_G7x19:=[([w22,w0,w7,w2,w1,w5,w4],[124,2,9,16,178,4,31,59,10,1,5,203,29,3,36,76,154,184,0]),([w15,w0,w3,w14,w2,w1,w4],[125,4,192,5,6,8,1,25,13,163,126,11,28,155,0]),([w22,w0,w3,w2,w1,w5,w8],[125,4,7,3,2,11,13,8,51,54,12,1,77,41,22,134,129,14,6,164,0]),([w68,w6,w15,w7,w2,w1,w5],[129,130,26,58,8,126,124,1,15,24,159,140,0]),([w70,w6,w15,w7,w2,w1,w5],[184,155,26,126,49,127,15,24,47,8,5,1,6,20,58,138,130,137,0]),([w15,w7,w2,w1,w5,w4],[6,157,154,18,36,16,2,7,15,8,184,1,35,147,195,228,3,0]),([w12,w21,w0,w2,w1,w4],[135,31,8,4,171,29,2,7,22,3,10,16,133,201,0]),([w31,w21,w0,w2,w1,w4],[126,7,16,51,193,4,187,2,6,21,10,3,29,27,124]),([w13,w0,w3,w2,w1,w5,w8],[175,32,183,4,14,11,164,2,1,8,33,12,3,6,19,23,252,137,229,0]),([w26,w0,w3,w2,w1,w5,w8],[175,14,13,191,4,164,8,2,11,1,33,3,28,10,7,6,23,137,249,0]),([w71,w0,w7,w2,w1,w5],[127,5,6,1,143,8,49,4,24,16,29,27,9,130,10,18,142,124,128,0]),([w21,w0,w2,w1,w114,w5],[136,156,13,58,127,124,17,20,132,143])]
noncomputable def stop_G7x20:=[([w0,w7,w14,w2,w1,w4],[192,166,5,9,8,55,4,2,22,6,29,21,18,16,19,24,147,133,256,0]),([w11,w21,w0,w2,w1,w5,w4],[167,193,29,27,4,7,1,2,3,6,8,66,9,201,16,10,21,135,124,0]),([w12,w15,w0,w3,w2,w1,w4],[135,161,8,4,13,1,25,171,11,125,132,131,0]),([w31,w15,w0,w3,w2,w1,w4],[125,124,8,187,6,11,126,1,149,0]),([w6,w0,w2,w302,w1,w5],[129,156,24,8,150,124,140,1,65,138]),([w6,w0,w2,w1,w313,w5],[129,156,150,58,124,126,17,1,20,56,127,138]),([w0,w3,w2,w9,w1,w16,w5,w4],[3,4,7,2,1,14,125,12,124,13,200,134,0]),([w21,w71,w0,w2,w1,w5],[127,130,7,4,16,3,29,1,6,27,142,128,124,143,126]),([w147,w6,w0,w3,w19,w1,w5],[125,155,45,26,34,28,2,25,51,17,57,42,129,43,23,1,50,20,38,150,133,127,202,0]),([w256,w71,w0,w3,w2,w1,w5],[124,127,134,38,33,52,25,14,11,10,7,24,2,142,133])]
noncomputable def stop_G7x21:=[([w0,w3,w2,w1,w314,w5,w4],[126,11,42,14,3,13,4,6,2,132,125,1]),([w13,w0,w3,w2,w1,w5,w4,w8],[2,13,14,11,3,4,22,175,32,12,183,6,50,196,298,164,132,229,0]),([w13,w0,w3,w2,w1,w5,w4,w51],[41,2,9,13,32,3,206,33,124,6,12,1,14,126,178,230,0]),([w26,w0,w3,w2,w1,w5,w4,w8],[2,13,14,7,4,11,12,175,191,3,1,6,50,196,399,164,132,249,0]),([w26,w0,w3,w2,w1,w5,w4,w51],[52,2,11,13,7,206,124,33,3,10,1,9,32,14,126,276,186,0]),([w0,w3,w2,w9,w1,w4,w10],[126,124,7,2,6,12,11,134,3,1,4,22,19,14,149,0]),([w0,w3,w2,w9,w5,w4,w10],[126,7,41,2,13,6,12,14,4,3,125,124,25,139,32,127,181,0]),([w0,w3,w14,w1,w4,w8],[3,2,13,14,7,4,135,172,1,6,12,128,22,28,278,0]),([w22,w0,w3,w2,w1,w5,w4,w8],[12,4,2,11,3,13,7,125,54,14,134,1,6,124,0]),([w6,w0,w7,w2,w185,w1,w5],[143,124,24,5,126,23,129,9,17,1,60,31,0]),([w21,w0,w2,w85,w1,w5],[127,130,7,4,16,3,29,1,6,27,23,145,152,148,128,126])]
noncomputable def stop_G7x22:=[([w0,w3,w2,w19,w1,w5,w4],[125,180,5,4,25,8,1,7,2,13,124,15,154,0]),([w13,w0,w3,w2,w1,w5,w4,w10],[41,2,6,13,3,4,124,100,127,12,33,149,133,131,178,230,0]),([w26,w0,w3,w2,w1,w5,w4,w10],[52,2,11,13,7,4,124,12,127,3,9,33,131,133,276,250,186,0]),([w11,w0,w3,w1,w5,w4,w8],[3,2,13,14,12,4,11,1,128,8,6,41,83,54,7,22,77,125,145,278,0]),([w0,w3,w2,w9,w5,w4,w51],[126,7,41,2,13,6,12,4,125,3,124,14,32,25,1,139,181,0]),([w22,w0,w3,w2,w1,w202,w4],[139,134,7,4,9,3,2,22,11,12,6,19,32,181])]
noncomputable def stop_G7x23:=[([w0,w3,w2,w1,w201,w4],[171,34,6,25,8,13,2,7,4,125,1,42,124,9,11,154,128]),([w0,w3,w2,w188,w1,w5,w4],[252,4,13,7,14,2,6,11,154,34,42,124,119,53,1,22,9,133,146,131,0]),([w22,w0,w3,w14,w2,w1,w4],[125,4,7,3,2,9,126,52,1,5,13,37,34,12,14,11,28,163,127,124,274,0]),([w32,w3,w2,w1,w5,w4],[125,7,4,126,11,132,18,13,3,2,6,146]),([w273,w3,w2,w1,w5,w4],[125,7,4,126,11,132,18,13,2,6,127,146])]
noncomputable def stop_G7x24:=[([w13,w7,w2,w1,w5,w4],[157,6,27,16,18,3,4,162,173,15,59,9,31,1,33,194,7,154,0]),([w13,w0,w3,w14,w2,w1,w4],[158,4,9,37,14,1,2,163,3,6,5,33,12,11,19,50,127,131,155,0]),([w26,w0,w3,w14,w2,w1,w4],[158,13,4,52,14,2,163,1,5,33,3,10,7,11,50,9,127,131,155,0]),([w0,w3,w2,w1,w99,w4],[135,13,1,6,51,4,7,8,37,11,3,124,10,139,2,132,128,146,0]),([w78,w0,w3,w2,w1,w5,w4],[124,125,7,4,2,11,6,3,12,51,13,54,9,14,22,1,129,127,133,394]),([w0,w3,w2,w1,w28,w4],[126,6,5,2,7,128,4,1,3,127,19,10,17,132,146,279,0]),([w0,w3,w2,w1,w35,w4],[126,7,41,2,5,4,128,9,3,32,1,237,10,124,0]),([w22,w0,w3,w2,w38,w1,w5,w4],[12,2,4,7,9,32,3,125,1,124,19,134,126,178,0]),([w244,w6,w0,w2,w1,w5],[130,136,8,47,156,31,68,23,140,99,150,138,141])]
noncomputable def stop_G7x25:=[([w0,w3,w2,w1,w4,w59],[149,6,8,25,2,154,11,4,13,125,9,1,124,35,7,0]),([w11,w130,w0,w3,w2,w1,w5,w4],[2,54,1,12,13,6,8,22,167,14,11,5,3,66,169,67,28,186,132,163,0]),([w22,w0,w3,w2,w9,w5,w4],[124,2,9,12,4,11,3,13,54,1,7,126,25,22,181,136,125,0]),([w129,w30,w0,w3,w2,w1,w5],[126,63,12,28,2,3,26,9,125,68,107,32,52,14,137,155,127,134,129,0]),([w124,w11,w0,w3,w2,w1,w5,w4],[2,13,54,1,3,7,6,8,167,12,11,5,15,67,14,28,252,132,186,145,163,0]),([w6,w0,w34,w2,w1,w5],[159,5,23,6,283,24,143,8,49,26,39,9,136,1,15,130,0])]
noncomputable def stop_G7x26:=[([w0,w7,w2,w1,w5,w4,w8],[175,166,31,4,29,15,2,1,8,16,199,3,18,35,6,21,162,147,154,0]),([w0,w7,w2,w1,w5,w4,w51],[271,206,6,13,16,33,27,4,35,124,3,2,64,29,154,0]),([w6,w0,w173,w3,w2,w1,w5],[127,155,125,26,5,8,28,6,126,1,49,43,20,38,0]),([w71,w15,w0,w3,w2,w1,w5],[124,130,127,8,38,142,24,126,131,0]),([w6,w32,w65,w2,w1,w5],[130,142,42,26,131,69,39,23,8,5,70,38,136,148,0]),([w106,w6,w32,w2,w1,w5],[130,136,8,38,142,42,126,62,150,138,137])]
noncomputable def stop_G7x27:=[([w42,w0,w3,w2,w1,w4],[126,128,7,4,5,2,41,9,3,1,13,34,10,32,132,214,0]),([w6,w0,w3,w19,w1,w5,w47],[5,46,2,25,26,45,17,28,43,42,68,125,69,38,202,210,39,51,23,130,150,144,212,0]),([w6,w0,w3,w19,w1,w5,w10],[125,129,5,40,134,136,17,15,38,144,25,127,137,130,323,0]),([w6,w0,w3,w19,w1,w5,w50],[125,26,5,63,8,25,42,32,68,2,38,57,322,210,140,51,150,0]),([w104,w6,w0,w3,w2,w1,w5],[125,155,321,5,25,70,9,53,2,28,43,8,1,15,57,6,20,320,0]),([w262,w30,w0,w3,w2,w1,w5],[127,155,109,32,14,38,2,26,5,33,9,28,183,12,78,3,133,131,145,0]),([w255,w30,w0,w3,w2,w1,w5],[127,155,14,28,32,52,2,26,63,5,33,9,38,191,3,10,66,133,131,0])]
noncomputable def stop_G7x28:=[([w0,w7,w2,w1,w5,w4,w10],[147,149,6,5,166,16,13,4,35,2,24,1,133,154,232,146,178,0]),([w15,w0,w3,w2,w1,w5,w4,w8],[2,11,7,4,13,25,1,8,125,175,164,132,6,28,196,344,0]),([w12,w13,w0,w3,w2,w1,w4],[158,32,161,1,41,171,14,5,33,12,3,20,132,127,131,0]),([w31,w13,w0,w3,w2,w1,w4],[127,124,41,14,1,32,4,2,6,183,3,19,12,18,133,0]),([w6,w0,w7,w2,w1,w5,w205],[130,143,5,74,47,9,40,34,240,39,31,26,6,23,132,138,0]),([w6,w32,w139,w2,w1,w5,w10],[126,124,5,8,24,6,130,136,15,60,127,40,0]),([w0,w3,w2,w1,w5,w4,w203],[298,6,14,13,2,7,4,227,11,25,124,12,53,9,154,131,0]),([w0,w3,w2,w1,w5,w4,w323],[126,11,7,3,4,2,6,25,13,132,125,10]),([w6,w32,w7,w2,w1,w5,w10],[126,124,5,8,24,6,130,136,15,60,127,40,0]),([w6,w0,w25,w2,w1,w5,w10],[126,5,47,6,8,26,49,39,174,130,262,56,129,127,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4))) (BN (BN (BL stop_G7x5) (BN (BL stop_G7x6) (BL stop_G7x7))) (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BL stop_G7x11)))) (BN (BN (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BN (BL stop_G7x14) (BL stop_G7x15))) (BN (BL stop_G7x16) (BN (BL stop_G7x17) (BL stop_G7x18)))) (BN (BN (BN (BL stop_G7x19) (BL stop_G7x20)) (BN (BL stop_G7x21) (BL stop_G7x22))) (BN (BN (BN (BL stop_G7x23) (BL stop_G7x24)) (BL stop_G7x25)) (BN (BN (BL stop_G7x26) (BL stop_G7x27)) (BL stop_G7x28))))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10))) (LL stop_B stop_W stop_I6 stop_C7x11)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)) (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LL stop_B stop_W stop_I6 stop_C7x15))) (LN (LL stop_B stop_W stop_I6 stop_C7x16) (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x19) (LL stop_B stop_W stop_I6 stop_C7x20)) (LN (LL stop_B stop_W stop_I6 stop_C7x21) (LL stop_B stop_W stop_I6 stop_C7x22))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x23) (LL stop_B stop_W stop_I6 stop_C7x24)) (LL stop_B stop_W stop_I6 stop_C7x25)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LL stop_B stop_W stop_I6 stop_C7x27)) (LL stop_B stop_W stop_I6 stop_C7x28))))))
noncomputable def stop_G8x0:=[([w254,w6,w0,w3,w2,w1,w5],[129,145,9,148,136,8,144,10,1,28,128,141,130]),([w252,w6,w0,w3,w2,w1,w5],[129,128,132,131,40,144,136,17,1,10,28,126]),([w6,w0,w7,w2,w1,w17,w5],[159,5,23,326,24,9,143,26,8,39,49,137,126,1,15,65,148,141,0]),([w21,w6,w0,w2,w1,w17,w5],[130,159,5,23,26,330,126,39,10,17,1,9,65,24,128,141,137,156,0]),([w6,w0,w3,w2,w45,w1,w5],[129,132,140,2,8,9,40,57,43,136,144,1,15,70,14,128,0]),([w6,w15,w0,w3,w2,w1,w17,w5],[136,130,8,38,142,159,131,5,23,1,129,137,140,0]),([w6,w0,w3,w2,w309,w1,w5],[129,132,127,33,40,2,9,8,46,32,28,1,49,14,138,136,153,222,0]),([w6,w52,w0,w3,w2,w1,w17,w5],[130,136,8,28,234,142,131,5,39,23,1,137,159,140,0]),([w42,w6,w0,w3,w2,w1,w5],[126,128,46,26,242,69,5,2,39,34,17,10,9,32,93,23,141,138,148,0])]
noncomputable def stop_G8x1:=[([w29,w0,w3,w2,w1,w5,w4],[125,7,4,1,393,6,13,3,2,12,11,124,126,32,128,144,132,0]),([w61,w0,w3,w2,w1,w5,w4],[126,11,7,4,128,2,13,3,127,124,6,204,10,1,132,205,144,0]),([w6,w0,w3,w2,w1,w316,w5],[136,130,142,42,126,70,38,141,17,22,137,138]),([w6,w0,w3,w1,w17,w5,w50],[126,128,26,317,39,43,42,32,69,5,28,50,34,1,17,145,129,137,0]),([w6,w0,w3,w2,w1,w113,w5],[136,130,131,42,28,132,137,17,1,140,126,138]),([w90,w6,w0,w3,w2,w1,w17,w5],[124,126,34,159,23,50,39,32,128,137,17,22,49,176,127,0])]
noncomputable def stop_G8x2:=[([w39,w0,w3,w2,w1,w5,w4],[125,7,4,126,11,25,1,3,8,33,2,197,13,221,10,22,6,76,142,132,128,0]),([w68,w29,w6,w0,w3,w1,w5],[130,124,128,129,28,136,144,148,11,32,1,10,0]),([w6,w0,w3,w1,w144,w5],[128,26,8,32,136,25,38,3,12,68,63,124,129,51,23,131,144,138,0]),([w123,w6,w0,w3,w1,w5],[145,128,9,3,28,8,2,25,14,129,40,5,152,144,138,6,48,1,10,58,0]),([w6,w0,w3,w2,w1,w5,w59],[132,26,70,2,9,43,125,46,25,34,38,8,129,150,101,39,71,141,0]),([w12,w6,w15,w0,w3,w2,w1,w5],[125,140,26,198,8,39,134,28,5,71,86,43,20,23,138,176,131,144,152,130,0]),([w31,w6,w15,w0,w3,w2,w1,w5],[136,130,8,38,127,142,43,129,174,137,132,0]),([w6,w52,w3,w2,w1,w17,w5],[130,142,42,26,5,28,131,23,39,8,2,32,1,65,18,137,159,0])]
noncomputable def stop_G8x3:=[([w0,w3,w2,w1,w17,w5,w4],[126,128,4,7,13,5,2,9,22,3,180,10,6,17,157,145,132,177,0])]
noncomputable def stop_G8x4:=[([w6,w0,w3,w2,w1,w5,w201],[140,132,128,26,5,39,8,2,9,43,57,25,15,71,137,148,0]),([w36,w6,w0,w3,w2,w1,w17,w5],[140,130,5,23,137,9,159,145,128,32,8,1,15,60,28]),([w6,w0,w3,w2,w1,w5,w321],[125,129,46,26,28,39,25,43,132,17,1,10,126,141]),([w6,w0,w3,w2,w1,w312,w5],[130,127,137,38,132,148,17,22,10,126,136,138]),([w6,w0,w3,w2,w1,w315,w5],[136,130,28,126,42,32,132,17,1,138,148,137,145]),([w6,w0,w3,w110,w1,w17,w5],[130,136,42,145,126,38,142,144,17,5,1,32,20,129,128,159,0]),([w6,w0,w3,w2,w1,w5,w99],[134,128,26,8,46,130,39,42,6,5,43,129,32,137,153,138,0]),([w6,w0,w3,w2,w1,w28,w5],[130,145,26,42,128,39,6,5,46,23,38,127,17,2,141,138,142,153,0]),([w6,w0,w3,w2,w1,w35,w5],[130,145,26,46,128,69,5,2,9,23,42,140,17,141,0]),([w6,w0,w175,w2,w1,w17,w5],[130,234,5,23,142,26,131,42,39,17,1,2,65,28,129,159,156,0])]
noncomputable def stop_G8x5:=[([w6,w0,w7,w14,w2,w1,w5],[127,199,26,39,5,8,23,49,6,10,47,24,126,81,132,138,148,128,137,130,0]),([w0,w3,w2,w1,w4,w10],[3,2,6,8,5,149,4,7,1,126,19,37,22,128,12,11,205,134,0]),([w6,w15,w0,w3,w14,w2,w1,w5],[134,127,26,5,8,71,39,218,126,43,28,92,132,138,140,131,0]),([w0,w3,w2,w9,w1,w5,w4],[3,2,11,139,7,4,25,9,125,12,168,1,14,221,157,177,13,64,132,128,204,144,0]),([w61,w31,w6,w0,w3,w2,w1],[124,130,28,131,136,129,144,1,20,39,17,10,128,0]),([w29,w6,w0,w7,w2,w1,w5],[129,40,124,53,31,6,10,47,26,143,24,39,148,9,5,8,1,87,159,132,130,128,0]),([w12,w6,w0,w7,w2,w1,w5],[143,8,31,15,26,363,140,23,47,40,24,5,18,148,20,138,127,137,130,0]),([w61,w6,w0,w7,w2,w1,w5],[129,9,124,8,75,5,23,10,58,143,26,39,47,131,24,1,82,132,138,203,126,128,0]),([w31,w6,w0,w7,w2,w1,w5],[127,143,332,26,47,24,9,5,8,10,40,148,39,18,82,137,132,133,138,203,0]),([w6,w0,w3,w2,w112,w1,w10],[129,142,130,5,38,6,40,137,136,17,10,24,39,144,128,0])]
noncomputable def stop_G8x6:=[([w21,w6,w0,w14,w2,w1,w5],[127,267,39,26,5,8,23,130,3,6,47,24,81,132,152,128,138,140,0]),([w29,w21,w6,w0,w2,w1,w5],[130,124,8,47,39,136,24,31,126,10,1,87,148,141,138,156,129,0]),([w12,w21,w6,w0,w2,w1,w5],[156,130,353,31,26,47,140,43,25,23,8,24,5,20,138,133,141,152,128,0]),([w61,w21,w6,w0,w2,w1,w5],[126,124,5,58,8,39,136,75,129,10,1,20,82,131,130,133,141,138]),([w31,w21,w6,w0,w2,w1,w5],[126,47,301,26,130,127,5,25,128,39,6,24,40,82,138,141,137,143,0])]
noncomputable def stop_G8x7:=[([w22,w0,w3,w2,w1,w5,w4],[12,4,9,2,11,178,7,125,13,3,54,124,1,126,14,76,132,205,221,144,0]),([w105,w6,w0,w2,w1,w17,w5],[130,159,5,23,9,142,32,126,2,10,17,1,60,65,28,153,136,152,0]),([w6,w0,w3,w2,w184,w1,w5],[127,132,28,5,128,2,40,8,52,25,1,15,57,29,24,45,137,153,138,148,0]),([w6,w52,w3,w2,w1,w5],[132,32,26,28,2,126,86,46,40,5,18,8,42,130,39,150,1,138,125,0]),([w13,w0,w3,w2,w1,w5,w4],[157,9,32,41,132,1,33,14,183,4,13,2,124,12,3,177,131,0]),([w26,w0,w3,w2,w1,w5,w4],[157,9,14,13,132,11,2,4,191,1,52,124,33,3,10,7,356,177,131,0]),([w249,w6,w0,w3,w1,w5],[145,128,141,28,14,9,17,25,3,144,2,40,138,152,11,48,5,1,10,24,148]),([w6,w0,w3,w2,w308,w1,w5],[129,145,32,128,148,137,8,28,136,1,10,144,130,142]),([w6,w0,w3,w297,w2,w1,w5],[129,128,124,131,38,136,144,17,1,10,20,126]),([w6,w0,w3,w2,w185,w1,w5],[126,128,26,51,312,39,42,23,28,32,129,17,1,137,138,141,153,0]),([w71,w0,w3,w2,w1,w5],[128,4,7,8,32,25,142,1,11,40,127,12,141,133,22,185,138,0])]
noncomputable def stop_G8x8:=[([w36,w6,w0,w3,w2,w1,w5,w10],[134,137,8,174,9,34,71,128,39,70,15,6,38,130,140,0]),([w6,w32,w3,w2,w1,w5,w10],[130,142,42,6,5,46,131,39,8,2,69,70,48,38,30,24,44,18,137,174,0]),([w6,w32,w0,w3,w2,w1,w5,w10],[136,130,8,69,174,142,6,5,39,137,131,282,127,0]),([w0,w3,w14,w2,w1,w4],[128,7,13,4,14,5,127,3,2,6,12,1,131,133,11,28,17,132,146,245,0]),([w68,w21,w6,w0,w2,w1,w5],[130,58,267,26,156,140,57,8,25,31,5,1,23,87,132,152,138,137,128,126,0]),([w70,w21,w6,w0,w2,w1,w5],[156,201,26,127,24,126,75,5,6,25,50,47,17,1,20,138,128,141,130,143,0]),([w6,w0,w3,w2,w1,w5,w205],[130,142,42,128,26,34,28,39,32,40,5,17,1,69,9,138,6,23,141,153,0]),([w6,w0,w65,w2,w1,w5,w10],[130,142,30,282,5,26,46,131,17,10,2,39,38,44,129,174,133,0]),([w106,w6,w0,w2,w1,w5,w10],[126,174,5,6,40,142,39,130,26,10,17,38,44,153,127,136,0])]
noncomputable def stop_G8x9:=[([w0,w7,w2,w1,w5,w4],[157,6,29,16,59,10,4,2,166,1,8,9,35,31,146,3,15,18,137,141,0]),([w0,w3,w2,w1,w5,w4,w10],[126,11,128,4,7,5,2,6,13,3,149,10,1,157,142,204,132,177,0]),([w68,w6,w0,w7,w2,w1,w5],[140,199,26,58,143,15,8,5,23,9,24,31,1,18,87,132,137,159,130,148,0]),([w70,w6,w0,w7,w2,w1,w5],[143,256,26,127,24,6,75,5,8,10,50,9,47,1,18,131,20,138,132,133,137,152,0]),([w0,w282,w3,w2,w1,w5],[132,128,7,1,8,6,2,3,25,40,5,50,9,143,133,10,30,29,137,138,150])]
noncomputable def stop_G8x10:=[([w0,w3,w2,w1,w5,w4,w8],[128,7,13,4,14,3,2,175,8,11,196,12,22,125,145,6,132,0]),([w0,w3,w2,w1,w5,w4,w51],[126,125,7,4,41,6,13,3,32,2,33,8,206,10,22,64,14,204,157,142,132,177,0]),([w6,w0,w3,w19,w1,w5],[159,132,23,34,2,26,25,17,28,40,42,6,43,39,73,1,57,144,222,0]),([w68,w6,w15,w0,w3,w2,w1,w5],[136,130,28,8,131,142,129,144,1,38,159,132,137,152,140,0]),([w70,w6,w15,w0,w3,w2,w1,w5],[125,155,127,5,38,8,26,6,126,43,1,20,28,138,176,144,148,0]),([w127,w6,w3,w2,w1,w5,w10],[130,174,9,5,142,12,6,39,131,40,17,26,38,44,129,141,176,127,0]),([w15,w0,w3,w2,w1,w5,w4],[157,6,154,8,25,13,125,1,11,4,124,2,9,7,128,177,0]),([w79,w0,w3,w2,w1,w5,w4],[125,157,6,41,4,25,13,132,1,7,129,10,126,177,0]),([w90,w0,w3,w2,w1,w5,w4],[127,9,13,4,128,14,7,11,132,2,8,124,35,157,131,177,0])]
noncomputable def stop_G8x11:=[([w21,w0,w2,w1,w5,w4],[157,6,29,4,2,16,59,3,7,126,1,31,193,8,201,10,137,0]),([w6,w15,w7,w2,w1,w5],[132,138,24,23,5,6,8,18,60,2,26,15,49,9,47,137,1,3,0]),([w29,w6,w0,w3,w1,w17,w5],[130,124,5,131,6,144,129,222,136,1,10,20,148]),([w12,w6,w0,w3,w1,w17,w5],[126,145,32,2,90,42,23,5,39,43,69,17,6,28,48,96,159,142,137,140,0]),([w6,w0,w3,w2,w300,w1,w5],[125,129,132,32,25,130,28,48,8,1,10,30,24,141,138,153]),([w90,w6,w0,w3,w2,w1,w5,w10],[127,124,5,126,40,128,39,174,17,49,43,6,131,176,0]),([w253,w6,w3,w2,w1,w17,w5],[130,159,142,5,12,9,32,23,131,60,40,17,1,65,28,129,141,176,140]),([w6,w0,w7,w110,w2,w1,w5],[129,143,6,23,8,124,24,5,18,1,10,9,31,65,138,130,141,140,148,0]),([w6,w0,w7,w2,w112,w1,w5],[129,143,9,23,124,5,8,18,1,10,58,39,24,56,132,138,133,127,131,0]),([w21,w6,w0,w110,w2,w1,w5],[130,124,8,24,25,136,156,129,1,31,65,138,152,141,140,126,0]),([w21,w6,w0,w2,w112,w1,w5],[126,124,58,156,136,25,127,17,1,20,39,56,132,138,143,130,0]),([w6,w0,w3,w2,w19,w1,w5],[159,132,23,34,25,28,2,26,8,125,39,42,40,73,1,57,144,0])]
noncomputable def stop_G8x12:=[([w36,w0,w3,w2,w1,w5,w4],[157,128,13,154,14,34,6,11,4,2,8,124,15,7,9,125,177,0]),([w6,w0,w3,w2,w1,w98,w5],[130,142,26,128,46,5,28,6,42,127,17,1,40,141,0]),([w0,w3,w2,w1,w114,w5],[128,13,26,42,129,14,3,68,2,63,23,136,6,131,84,144,0]),([w21,w6,w0,w2,w1,w5,w50],[156,46,8,26,31,329,24,66,47,25,5,43,58,126,125,210,1,140,81,143,137]),([w21,w6,w0,w2,w1,w5,w10],[126,130,288,26,47,111,6,5,39,8,24,40,10,138,56,128,137,133,203,141,0]),([w11,w0,w3,w2,w1,w5,w4],[128,13,7,4,12,167,8,54,22,2,6,3,207,14,125,245,11,9,132,157,177,0]),([w61,w6,w0,w3,w2,w1,w10],[129,142,130,5,6,144,131,136,128,17,10,137])]
noncomputable def stop_G8x13:=[([w0,w3,w2,w85,w1,w5],[145,7,13,4,1,128,127,6,3,2,133,10,152,148,23,141,185,131,144,0]),([w6,w32,w3,w2,w1,w5],[132,38,26,70,2,126,43,5,46,39,8,18,148,42,150,62,9,137,222,125,0]),([w12,w0,w3,w2,w1,w4],[128,32,8,7,4,171,3,2,1,5,22,12,11,135,13,14,6,41,185,0]),([w31,w0,w3,w2,w1,w4],[128,7,4,32,25,5,6,127,12,2,11,3,142,1,19,23,133,132,146,205,221,0]),([w6,w15,w0,w3,w2,w1,w5,w50],[125,26,226,5,8,38,43,25,210,39,319,1,46,92,127,156,148,0]),([w6,w15,w0,w3,w2,w1,w5,w10],[136,130,8,38,142,6,174,5,131,137,127,129,0]),([w82,w0,w3,w2,w1,w5],[145,1,7,4,128,8,25,41,140,3,2,9,40,152,10,11,185,141,130,0]),([w206,w6,w0,w3,w2,w1,w5],[125,129,124,38,3,32,136,144,8,1,10,6,20,128,131,148]),([w231,w6,w0,w3,w2,w1,w5],[129,145,131,124,130,144,136,17,1,10,28]),([w30,w0,w3,w2,w1,w5],[128,26,46,8,32,12,68,25,38,127,2,6,5,63,131,133,0]),([w155,w6,w0,w3,w2,w1,w5],[134,128,8,42,39,130,28,32,52,40,5,48,1,2,6,30,24,138,141,153,142,0])]
noncomputable def stop_G8x14:=[([w6,w0,w7,w2,w1,w5,w50],[143,226,336,26,31,15,8,24,47,58,125,5,49,1,18,81,127,156,137,152,0]),([w6,w0,w7,w2,w1,w5,w10],[174,5,6,203,47,130,39,26,143,49,8,24,137,15,75,126,56,142,141,128,0])]
noncomputable def stop_D8:=(BN (BN (BN (BL stop_G8x0) (BN (BN (BL stop_G8x1) (BL stop_G8x2)) (BL stop_G8x3))) (BN (BL stop_G8x4) (BN (BL stop_G8x5) (BL stop_G8x6)))) (BN (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BN (BL stop_G8x9) (BL stop_G8x10)))) (BN (BL stop_G8x11) (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BL stop_G8x14))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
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
theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2)) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LL stop_B stop_W stop_I7 stop_C8x6)))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10)))) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14))))))
noncomputable def stop_G9x0:=[([w29,w6,w0,w3,w2,w1,w5],[53,42,23,2,136,26,3,39,32,263,28,128,40,6,46,8,129,43,138,148,9,1,87,141,153,259,0]),([w6,w0,w3,w14,w2,w1,w5],[128,46,26,39,145,8,140,5,6,3,2,152,23,10,43,28,92,127,138,148,185,141,153,131,0]),([w12,w6,w0,w3,w2,w1,w5],[128,8,42,32,26,46,145,25,69,23,130,5,2,43,152,138,6,28,20,40,153,140,141,0]),([w61,w6,w0,w3,w2,w1,w5],[8,46,12,6,26,136,2,39,28,204,9,128,70,5,23,129,43,138,131,40,1,82,141,153,205,0]),([w31,w6,w0,w3,w2,w1,w5],[128,46,26,311,6,8,25,43,127,5,38,2,3,9,133,39,23,10,40,108,82,138,143,141,153,205,148,0]),([w6,w0,w3,w2,w1,w17,w5],[5,12,2,23,259,46,130,26,32,9,159,39,28,128,8,1,153,65,6,141,138,131,263,0])]
noncomputable def stop_G9x1:=[([w79,w6,w0,w3,w2,w1,w5],[132,138,52,28,34,8,25,39,125,43,3,176,9,148,46,1,10,128,141,0]),([w90,w6,w0,w3,w2,w1,w5],[132,138,32,52,34,23,128,8,9,50,40,46,43,39,176,141,22,49,137,0]),([w6,w0,w7,w2,w1,w5],[138,5,6,23,39,299,29,24,26,8,2,10,47,9,1,15,49,153,0]),([w6,w15,w0,w3,w2,w1,w5],[132,138,38,5,6,23,8,25,39,176,9,43,144,1,3,46,128,0]),([w6,w272,w0,w3,w2,w1,w5],[132,128,138,69,70,5,9,8,40,176,22,46,10,3,185,137,0]),([w6,w0,w3,w110,w2,w1,w5],[145,42,38,128,8,2,136,25,14,3,6,23,144,5,48,1,138,30,24,9,32,65,153,129,141,263,0]),([w6,w0,w3,w2,w112,w1,w5],[128,26,101,221,63,129,25,14,51,9,3,8,23,1,42,138,39,40,44,144,153,131,136,141,204,0]),([w21,w6,w0,w2,w1,w5],[138,25,5,6,23,331,26,24,2,39,8,3,46,47,9,10,1,0]),([w6,w0,w3,w2,w1,w5,w50],[128,46,26,8,32,315,12,226,50,2,43,38,5,25,1,69,92,6,125,145,141,156,153,0]),([w6,w0,w3,w2,w1,w5,w10],[5,12,2,6,130,46,26,205,43,39,174,70,8,128,40,38,131,153,44,23,141,138,204,0])]
noncomputable def stop_G9x2:=[([w6,w171,w0,w3,w2,w1,w5],[145,138,32,5,28,3,8,128,9,40,141,1,42,10,176,137,0]),([w36,w6,w0,w3,w2,w1,w5],[132,138,14,93,34,9,8,43,39,128,57,28,40,176,1,15,137,141,0]),([w0,w3,w2,w1,w5,w4],[3,2,6,13,14,7,4,157,5,22,11,128,8,12,177,9,185,0]),([w68,w6,w0,w3,w2,w1,w5],[145,26,46,128,28,8,316,5,2,9,3,40,25,140,6,32,1,10,87,259,152,141,153,148,0]),([w70,w6,w0,w3,w2,w1,w5],[128,101,70,26,245,46,8,6,25,5,28,127,2,50,9,138,43,1,20,38,153,131,141,222,133,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2)))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2)))
noncomputable def stop_G10x0:=[([w6,w0,w3,w2,w1,w5],[5,3,2,6,25,23,26,138,185,46,32,8,12,28,40,153,9,43,39,1,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14757447158207152213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 272226850908739648885264523222699278421
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨32, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨32, by omega⟩ ⟨44, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨44, by omega⟩ ⟨60, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨32, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨44, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨60, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127473__k13

theorem PEqualNP.Outside.V_meta_127473__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757447158207152213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757447158207152213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127473__k13.Main.upper, PEqualNP.Outside.V_meta_127473__k13.LB.lower⟩
