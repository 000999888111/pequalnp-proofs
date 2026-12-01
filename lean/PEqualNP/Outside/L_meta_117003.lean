import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117003
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 256
def zero : Sig := 0
def one : Sig := BitVec.allOnes 256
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
  | zero => obtain ⟨rfl,hp⟩ := h; exact stop hp
  | succ k ih => obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h; exact binary hd ha hb hab hf tail (ih tail)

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

abbrev Row := Fin 256
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin; split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by simp [neg,zero,one])
  · rintro rfl; exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h; split at h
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
  · apply bit_ext; intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i zero).foldr (prime false) one
  | .or => (g.inputs.map fun i => w.getD i zero).foldr (prime true) zero
  | .not => match g.inputs with | [] => neg zero | i :: _ => neg (w.getD i zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [],w => w
  | g::gs,w => execute gs (w++[gv w g])
def represented (w : List Sig) (a : Sig) : Prop := a ∈ w ∨ ¬proper a
def Repr (u : Bool) (w : List Sig) (a : Sig) : Prop := represented w (nrm u a)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h; have := congrArg (bit 0) h; rw [nrm_bit,bit_one] at this; exact Bool.noConfusion this
theorem neg_laws : neg zero = one ∧ neg one = zero := by constructor <;> decide +kernel
theorem bin_idem (d : Nat) (a : Sig) (h : d < 2 ∨ a ≠ one) :
    bin d a a = a ∨ ¬proper (bin d a a) := by
  by_cases h0 : d=0
  · subst h0; left; simp [bin]
  by_cases h1 : d=1
  · subst h1; left; simp [bin]
  right; intro hp; apply hp.1; apply bit_ext; intro i; rw [bit_bin,bit_zero]
  split_ifs <;> simp_all
theorem bin_const (d : Nat) (a b : Sig) (h : ¬proper a ∨ ¬proper b) :
    bin d a b = a ∨ bin d a b = b ∨ bin d a b = neg a ∨ bin d a b = neg b ∨ ¬proper (bin d a b) := by
  have case_eq (x : Sig) (hx : ¬proper x) : x = zero ∨ x = one := by
    by_cases hz : x = zero; exact Or.inl hz; by_cases ho : x = one; exact Or.inr ho; exact (hx ⟨hz,ho⟩).elim
  rcases h with ha | hb
  · rcases case_eq a ha with rfl | rfl
    · by_cases h0 : d=0
      · subst h0; right; right; right; right; intro hp; exact hp.1 (by simp [bin,zero])
      by_cases h1 : d=1
      · subst h1; right; left; simp [bin,zero]
      by_cases h2 : d=2
      · subst h2; right; right; right; right; intro hp; exact hp.1 (by simp [bin,zero])
      · right; left; apply bit_ext; intro i; rw [bit_bin,bit_zero]; simp [h0,h1,h2]
    · by_cases h0 : d=0
      · subst h0; right; left; apply bit_ext; intro i; rw [bit_bin,bit_one]; simp
      by_cases h1 : d=1
      · subst h1; right; right; right; right; intro hp; exact hp.2 (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
      by_cases h2 : d=2
      · subst h2; right; right; right; left; apply bit_ext; intro i; rw [bit_bin,bit_one,bit_neg]; simp
      · right; right; right; right; intro hp; exact hp.1 (by apply bit_ext; intro i; rw [bit_bin,bit_one,bit_zero]; simp [h0,h1,h2])
  · rcases case_eq b hb with rfl | rfl
    · by_cases h0 : d=0
      · subst h0; right; right; right; right; intro hp; exact hp.1 (by simp [bin,zero])
      by_cases h1 : d=1
      · subst h1; left; simp [bin,zero]
      by_cases h2 : d=2
      · subst h2; left; apply bit_ext; intro i; rw [bit_bin,bit_zero]; simp [h0,h1]
      · right; right; right; right; intro hp; exact hp.1 (by apply bit_ext; intro i; rw [bit_bin,bit_zero]; simp [h0,h1,h2])
    · by_cases h0 : d=0
      · subst h0; left; apply bit_ext; intro i; rw [bit_bin,bit_one]; simp
      by_cases h1 : d=1
      · subst h1; right; right; right; right; intro hp; exact hp.2 (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
      by_cases h2 : d=2
      · subst h2; right; right; right; right; intro hp; exact hp.1 (by apply bit_ext; intro i; rw [bit_bin,bit_one,bit_zero]; simp [h0,h1])
      · right; right; left; apply bit_ext; intro i; rw [bit_bin,bit_one,bit_neg]; simp [h0,h1,h2]
theorem bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (n1 : u=true → a≠one ∧ b≠one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  by_cases hp : proper a ∧ proper b
  · have ham : a ∈ w := ha.resolve_right (fun h => h hp.1)
    have hbm : b ∈ w := hb.resolve_right (fun h => h hp.2)
    by_cases heq : a = b
    · subst heq
      have hi : d < 2 ∨ a ≠ one := by rcases hd with h | ⟨rfl,_⟩; exact Or.inl h; exact Or.inr (n1 rfl).1
      rcases bin_idem d a hi with eq | np
      · exact Or.inl (Or.inl (eq.symm ▸ ham))
      · exact Or.inl (Or.inr np)
    · exact Or.inr ⟨d,a,b,hd,ham,hbm,hp.1,hp.2,heq,rfl⟩
  · have hnp : ¬proper a ∨ ¬proper b := by tauto
    rcases bin_const d a b hnp with eq | eq | eq | eq | np
    · exact Or.inl (eq.symm ▸ ha)
    · exact Or.inl (eq.symm ▸ hb)
    · rcases ha with hm | np
      · by_cases h2 : d < 2
        · exact Or.inl (Or.inr fun hp' => by
            rcases hnp with ha' | hb'
            · exact ha' (proper_neg (eq ▸ hp'))
            · rcases (show b = zero ∨ b = one by by_cases hz : b=zero; exact Or.inl hz; by_cases ho : b=one; exact Or.inr ho; exact (hb' ⟨hz,ho⟩).elim) with rfl | rfl
              · have : bin d a zero = zero ∨ bin d a zero = a := by
                  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
                  · exact Or.inl (by simp [bin,zero])
                  · exact Or.inr (by simp [bin,zero])
                rcases this with h0 | h0
                · exact hp'.1 h0
                · have hne : a ≠ neg a := fun e => by
                    have := congrArg (bit 0) e; rw [bit_neg] at this; cases bit 0 a <;> simp at this
                  exact hne (h0.symm.trans eq)
              · have : bin d a one = a ∨ bin d a one = one := by
                  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
                  · exact Or.inl (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
                  · exact Or.inr (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
                rcases this with h0 | h0
                · have hne : a ≠ neg a := fun e => by
                    have := congrArg (bit 0) e; rw [bit_neg] at this; cases bit 0 a <;> simp at this
                  exact hne (h0.symm.trans eq)
                · exact hp'.2 h0)
        · exact Or.inl (Or.inr fun hp' => by
            rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
            · omega
            · omega
            · have ha1 : a = one := by
                apply bit_ext; intro i
                have h0 := congrArg (bit i) eq; rw [bit_bin, bit_neg] at h0; rw [bit_one]
                cases ha0 : bit i a <;> cases hb0 : bit i b <;> simp_all
              exact (n1 hu).1 ha1
            · have hb1 : b = one := by
                by_contra hne
                rcases hnp with ha' | hb'
                · exact ha' (proper_neg (eq ▸ hp'))
                · have hb0 : b = zero := by by_cases hz : b=zero; exact hz; exact (hb' ⟨hz,hne⟩).elim
                  subst hb0
                  exact hp'.1 (by apply bit_ext; intro i; rw [bit_bin,bit_zero]; simp)
              exact (n1 hu).2 hb1)
      · exact Or.inl (Or.inr fun hp' => np (proper_neg (eq ▸ hp')))
    · rcases hb with hm | np
      · by_cases h2 : d < 2
        · exact Or.inl (Or.inr fun hp' => by
            rcases hnp with ha' | hb'
            · rcases (show a = zero ∨ a = one by by_cases hz : a=zero; exact Or.inl hz; by_cases ho : a=one; exact Or.inr ho; exact (ha' ⟨hz,ho⟩).elim) with rfl | rfl
              · have : bin d zero b = zero ∨ bin d zero b = b := by
                  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
                  · exact Or.inl (by simp [bin,zero])
                  · exact Or.inr (by simp [bin,zero])
                rcases this with h0 | h0
                · exact hp'.1 h0
                · have hne : b ≠ neg b := fun e => by
                    have := congrArg (bit 0) e; rw [bit_neg] at this; cases bit 0 b <;> simp at this
                  exact hne (h0.symm.trans eq)
              · have : bin d one b = b ∨ bin d one b = one := by
                  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
                  · exact Or.inl (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
                  · exact Or.inr (by apply bit_ext; intro i; rw [bit_bin,bit_one]; simp)
                rcases this with h0 | h0
                · have hne : b ≠ neg b := fun e => by
                    have := congrArg (bit 0) e; rw [bit_neg] at this; cases bit 0 b <;> simp at this
                  exact hne (h0.symm.trans eq)
                · exact hp'.2 h0
            · exact hb' (proper_neg (eq ▸ hp')))
        · exact Or.inl (Or.inr fun hp' => by
            rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
            · omega
            · omega
            · have ha1 : a = one := by
                by_contra hne
                rcases hnp with ha' | hb'
                · have ha0 : a = zero := by by_cases hz : a=zero; exact hz; exact (ha' ⟨hz,hne⟩).elim
                  subst ha0
                  exact hp'.1 (by apply bit_ext; intro i; rw [bit_bin,bit_zero]; simp)
                · exact hb' (proper_neg (eq ▸ hp'))
              exact (n1 hu).1 ha1
            · have hb1 : b = one := by
                apply bit_ext; intro i
                have h0 := congrArg (bit i) eq; rw [bit_bin, bit_neg] at h0; rw [bit_one]
                cases ha0 : bit i a <;> cases hb0 : bit i b <;> simp_all
              exact (n1 hu).2 hb1)
      · exact Or.inl (Or.inr fun hp' => np (proper_neg (eq ▸ hp')))
    · exact Or.inl (Or.inr np)

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (by cases d <;> simp [allowed]) ha hb (by simp)
    unfold Repr; simp only [nrm_false] at h ⊢; rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr; rw [eq]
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
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by unfold Repr; rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with | .not => true | _ => false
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
      apply bit_ext; intro i; cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil => simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]; exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil => simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]; exact prime_rep d (get_rep w i) (get_rep w j)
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
      intro a ha; have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl; exact hu; exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv; obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha; have hn : a ≠ z := fun hh => hm (hh ▸ ha); simpa [hn] using sub a ha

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
    rw [List.countP_cons]; cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with | none => exact (bit_zero _).symm | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih => change bit i (prime false _ _) = (_ && _); rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih => change bit i (prime true _ _) = (_ || _); rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg,bit_zero]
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
noncomputable def cost {R} (a : Wire R) : Nat := by classical exact if Constant a then 1 else 0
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
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h; exact two op h ha hb (ih h)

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
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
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
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v,rfl⟩ := h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h; obtain ⟨w,rfl⟩ := g; cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w::bank) v :=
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
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,by simp [cost,ca,cb]⟩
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
  rw [e,←cx,←cy]; exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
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
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩; rw [mass_cons,mass_cons]; omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht; omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) : (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α) (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) : (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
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
      rw [kept_fin,kept_fin,er]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;> by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j; by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table,bit_prime,bit_table,bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const; cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a; refine Or.inl ?_; rw [←nrm_neg,←this]; exact List.mem_map_of_mem (List.mem_map_of_mem hm)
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
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'; exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left; intro a ha; exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit; rw [table_observe] at hm; unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs; exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩; intro beq; exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [BitVec.ofNat 256 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, BitVec.ofNat 256 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, BitVec.ofNat 256 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, BitVec.ofNat 256 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, BitVec.ofNat 256 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, BitVec.ofNat 256 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, BitVec.ofNat 256 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, BitVec.ofNat 256 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 8).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 0 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
theorem input_list : List.ofFn (fun j : Fin 8 => inputs.getD j.val zero) = inputs := rfl

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h; apply BitVec.eq_of_getLsbD_eq; intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩; have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b; rw [bit_rename,bit_rename,hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto; obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn; subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm; exact raw_required run roots a hs r s hd iso
  by_contra! small; exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const; cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr; exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) : mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]; omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs; obtain ⟨i,j,hd,hiso⟩ := necessary a hs; exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he; subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv; obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv; obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]; exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv; obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv; obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]; exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _; rw [sz]; omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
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
    let ka := decide (a ∈ U); let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [←List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row) (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧ (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔ ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih => simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1; have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]; apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) : covered (!u) sig ws = BitVec.allOnes n := by apply cover_sound h rfl correct; simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true) (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r; have h := congrArg (bit (f r)) eq; change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true) (eq : masked d a = zero) :
    restrictRows f (observe a) = fun _ => false := by
  funext r; have he := congrArg (bit (f r)) eq; change bit (f r) a = false; rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true) (eq : masked d a = d) :
    restrictRows f (observe a) = fun _ => true := by
  funext r; have he := congrArg (bit (f r)) eq; change bit (f r) a = true; rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv); rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by funext r; simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)
theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1) (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm; rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]; exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none
theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true) (ws : List Sig) :
    ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho; exact ⟨false,masked_zero dom hz⟩; exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 256-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(256-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 256 (256-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)
theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit; rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]; by_cases h : r.val < 256-d.val <;> simp [shifted,h,r.isLt]
theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp
theorem bit_mux (r : Row) (m a b : Sig) : bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,decide_true,Bool.true_and]; exact bool_mux _ _ _
theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]; cases bit r m.1 <;> cases bit r m.2.1 <;> rfl
def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) : bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with | nil => rfl | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) : Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))
theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧ ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩
theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL
theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) : Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r; rw [←bit_moved,all,bit_one]
  · intro a ha; rw [←observe_rename]; exact supp a ha
  · rw [obs]; exact observe_proper properG
  · rw [obs]; exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) && roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩
def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha; obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)
theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok; exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) : Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card; intro a ha; obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run; omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)
theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha; obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]; exact ⟨false,funext bit_zero⟩
  · rw [h]; exact ⟨true,funext bit_one⟩

def subcube (z o : Nat) : Sig :=
  if z &&& o != 0 then zero else
  (List.range 8).foldl (fun acc j =>
    if z.testBit j then acc &&& ~~~(inputs.getD j zero)
    else if o.testBit j then acc &&& (inputs.getD j zero)
    else acc) one
def fixRows (z o : Nat) : List Move :=
  (List.range 8).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 256 (1 <<< j)
    if z.testBit j then some (zero,x,step) else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15; let j := v >>> 4
  let a := inputs.getD i zero; let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 256 d)
def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
    (a,Fin.ofNat 256 r,Fin.ofNat 256 (r ||| (1 <<< i)))
def mixedPairs (support hints : Nat) : List (Sig × Row × Row) :=
  (selected support).map fun (i, w) =>
    let j := (hints >>> (4 * i)) &&& 15
    let r : Nat := if j < 8 then 1 <<< j else 0
    (w, Fin.ofNat 256 r, Fin.ofNat 256 (r ||| (1 <<< i)))
def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
def colFree (m z o : Nat) := m ^^^ (m &&& (z ||| o))

def essOK (m hints : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && (xs.map Prod.fst == vars m)
theorem plain_low {u} {m hints cap : Nat} (ok : essOK m hints = true)
    (a : Impossible u (graphGoal m) cap (vars m).toFinset) : Lower u (vars m) (graphGoal m) (cap+1) := by
  simp only [essOK,Bool.and_eq_true,beq_iff_eq] at ok
  apply lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 _ a
  intro v hv; apply essential_ok ok.1.2 v; rw [ok.2]; exact List.mem_toFinset.mpr hv

def countLowOK (m hints L : Nat) : Bool :=
  let xs := graphPairs m hints
  properB (graphGoal m) && checkEssential (graphGoal m) (vars m) xs && decide (L ≤ (xs.map Prod.fst).toFinset.card - 1)
theorem countLow_sound {u m hints L} (ok : countLowOK m hints L = true) :
    Lower u (vars m) (graphGoal m) L := by
  simp only [countLowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro p bank hr ha
  exact ok.2.trans (lower_count (proper_of _ ok.1.1) (graphPairs m hints) ok.1.2 p bank hr ha)

def carryOK (old rep : Nat) (swaps : List Nat) :=
  (properB (graphGoal old) && plainWord (graphGoal old) && (vars old).all plainWord) && properB (graphGoal rep) &&
    checkMap (swaps.map swapRows) (vars old) (graphGoal old) (vars rep) (graphGoal rep)
theorem carry_of {u old rep L swaps} (ok : carryOK old rep swaps = true)
    (h : Lower u (vars rep) (graphGoal rep) L) : Lower u (vars old) (graphGoal old) L := by
  simp only [carryOK,Bool.and_eq_true] at ok
  exact lower_map ok.2 (proper_of _ ok.1.1.1.1) ok.1.1.1.2 ok.1.1.2 (proper_of _ ok.1.2) h

def liftMaskOK (m base hints L baseL : Nat) : Bool :=
  let xs := graphPairs (m - base) hints
  properB (graphGoal m) && properB (graphGoal base) &&
    checkLift (fixRows (m - base) 0) (graphGoal m) (vars m) (vars base) (graphGoal base) xs &&
    decide (L ≤ baseL + (xs.map Prod.fst).toFinset.card)
theorem liftMask_sound {u m base hints L baseL} (ok : liftMaskOK m base hints L baseL = true)
    (h : Lower u (vars base) (graphGoal base) baseL) : Lower u (vars m) (graphGoal m) L := by
  simp only [liftMaskOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro p bank hr ha
  exact ok.2.trans (lift_ok ok.1.2 (proper_of _ ok.1.1.1) (proper_of _ ok.1.1.2) h p bank hr ha)

def zeroSliceOK (m s : Nat) : Bool :=
  let fixed := m - s
  let moves := fixRows fixed 0
  properB (graphGoal s) && (movedWord moves (subcube fixed 0) == one &&
    checkMap moves (vars m) (graphGoal m) (vars s) (graphGoal s))
theorem zeroSlice_sound {u m s l} (ok : zeroSliceOK m s = true)
    (prior : Lower u (vars s) (graphGoal s) l) : Slice u (vars m) (graphGoal m) (subcube (m - s) 0) l := by
  simp only [zeroSliceOK, Bool.and_eq_true, beq_iff_eq] at ok
  exact slice_correct ok.2.2 ok.2.1 (proper_of _ ok.1) prior

def mixedColumnOK (m z o q support hints L base : Nat) : Bool :=
  let ms := fixRows z o
  let free := colFree m z o
  let G := movedWord ms (graphGoal m)
  let xs := mixedPairs support hints
  let count := (xs.map Prod.fst).toFinset.card
  properB G && checkMap ms (vars m) (graphGoal m) (vars free) G &&
    (movedWord ms (subcube z o) == one) &&
    (if q = 0 then checkEssential G (vars free) xs && decide (L ≤ count - 1)
     else properB (graphGoal q) &&
       checkLift (fixRows (colFree free q 0) 0) G (vars free) (vars q) (graphGoal q) xs &&
       decide (L ≤ base + count))
theorem mixedColumn_sound {u : Bool} {m z o q support hints L base : Nat}
    (prior : Lower u (vars q) (graphGoal q) base)
    (ok : mixedColumnOK m z o q support hints L base = true) :
    Slice u (vars m) (graphGoal m) (subcube z o) L := by
  let ms := fixRows z o; let free := colFree m z o; let G := movedWord ms (graphGoal m); let xs := mixedPairs support hints
  change (((properB G && checkMap ms (vars m) (graphGoal m) (vars free) G) &&
    (movedWord ms (subcube z o) == one)) && _) = true at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  apply slice_correct ok.1.1.2 ok.1.2 (proper_of _ ok.1.1.1)
  intro p bank hr ha; have h := ok.2
  by_cases hq : q = 0
  · simp only [hq, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.trans (lower_count (proper_of _ ok.1.1.1) xs h.1 p bank hr ha)
  · simp only [hq, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.trans (lift_ok h.1.2 (proper_of _ ok.1.1.1) (proper_of _ h.1.1) prior p bank hr ha)
theorem mixedBaseZero {u} : Lower u (vars 0) (graphGoal 0) 0 := fun _ _ _ _ => Nat.zero_le _

abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2
def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True
theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩
theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat < c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) : Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run; obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv; obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm; exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound; omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl; intro a h; rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl; intro a h; rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) := fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op; let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)
theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut; exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut; exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool => simp only [he,Option.map_some,Option.some.injEq] at h; subst c; exact build_valid slice cs he

abbrev Bits := BitVec 128
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals
def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) : (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [i.isLt]
def pairSig (r s : Fin 128 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 128 → Row) := ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 128 r s (pairSig r s) :=
  ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 128 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)
theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h; rw [h]; unfold bv; split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) : faithful r s (dbin d x y) := by
  change x.2 = _ at hx; change y.2 = _ at hy; simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]
def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]; simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]; simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with | none => exact faithful_default _ _ | some v => exact all _ (List.mem_of_getElem? e)

def asRow (cols : Nat → Bits) (i : Fin 128) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 8 => (cols j.val).getLsbD i.val))).toFin.cast (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem input_coords : ∀ (j : Fin 8) (r : Row), bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r; fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 128) (j : Fin 8) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 8 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor := (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) : j<8 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h; simp only [List.mem_range] at hv
  split at hh
  · cases hh; exact ⟨hv,rfl⟩
  · contradiction
theorem raw_faithful (m) (p q : Nat → Bits) : ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha; obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha; obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

def liftGoal (m : Nat) (v : Nat → Bits) : Bits :=
  let x := fun j => if m.testBit j then v j else 0
  (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 0 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 128) (j : Fin 8) :
    bit (asRow v i) (vertex m j.val) = ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 128) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<8) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide)]

abbrev Cov := Bits × Bits × Bits
def addCov (z : Bits) (c : Cov) : Cov := (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z), (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))
def coverage (d : Bool) (v : List Decor) : Cov := v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)
def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits := c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))
private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl
private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [addCov,BitVec.getLsbD_or]; cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl
private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) := if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) := delOne (delOne ws a ka) b kb
theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) : ws.Perm (a::ws.erase a) := List.perm_cons_erase ha
theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 = (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _; rw [cov_perm d (delOne_perm a ha)]; exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))
theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]; exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a; simp only [List.mem_toFinset]; exact ⟨h.1 a,h.2 a⟩

def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693921
  (n*(n+971)) % 2305843009213693921
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b
theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]
def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j<8
  · let i : Fin 8 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by rw [← input_list]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 256 ≤ 2^j := by change 2^8 ≤ 2^j; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) : movedRow q (movedRow p r) = r := by
  apply agree_inputs; intro a ha; rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha); rw [eq]
def autoOK (T : Sig) (p : List Move) := (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h; have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a; simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩; simpa only [inv] using hw
    · intro ha; exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run; exact hi k hk run

def rowSig (ws : List Sig) (r : Row) : Nat :=
  ws.foldr (fun w acc => acc * 2 + (if bit r w then 1 else 0)) 0

private theorem shift_bit_succ (n : Nat) (b : Bool) (i : Nat) :
    (n * 2 + if b then 1 else 0).testBit (i + 1) = n.testBit i := by
  cases b
  · simp [Nat.testBit_succ, Nat.mul_comm]
  · simp only [ite_true]
    rw [Nat.testBit_succ, show (n * 2 + 1) / 2 = n by omega]

theorem rowSig_bit (ws : List Sig) (r : Row) :
    ∀ i < ws.length, (rowSig ws r).testBit i = bit r (ws.getD i zero) := by
  induction ws with
  | nil => intro i hi; simp at hi
  | cons w ws ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [rowSig, List.foldr_cons, List.getD_cons_zero]
      cases bit r w <;> simp [Nat.testBit_zero]
    | succ i =>
      simp only [rowSig, List.foldr_cons, List.getD_cons_succ]
      exact (shift_bit_succ (rowSig ws r) (bit r w) i).trans (ih i (by simpa using hi))

theorem rowSig_ge (ws : List Sig) (r : Row) :
    ∀ i, ws.length ≤ i → (rowSig ws r).testBit i = false := by
  induction ws with
  | nil => intro i _; simp [rowSig]
  | cons w ws ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [rowSig, List.foldr_cons]
      exact (shift_bit_succ (rowSig ws r) (bit r w) i).trans (ih i (by simpa using hi))

def isPow2B (d : Nat) : Bool := d != 0 && (d &&& (d - 1)) == 0

theorem isPow2B_sound {d : Nat} (h : isPow2B d = true) :
    ∃ a, d = 1 <<< a := by
  simp only [isPow2B, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  refine ⟨Nat.log2 d, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  have hlog : d.testBit (Nat.log2 d) = true := Nat.testBit_log2 h.1
  have hpow : (1 <<< Nat.log2 d).testBit j = decide (j = Nat.log2 d) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases he : Nat.log2 d = j
    · subst he; simp
    · simp [he, Ne.symm he]
  rw [hpow]
  by_cases hj : j = Nat.log2 d
  · subst hj; simpa using hlog
  · simp only [hj, decide_false]
    by_cases hlt : j < Nat.log2 d
    · by_contra htrue
      have htb : d.testBit j = true := by simpa using htrue
      have hsub : (d - 1).testBit (Nat.log2 d) = true := by
        have hle : 2 ^ Nat.log2 d ≤ d := Nat.log2_self_le h.1
        have hgt : 2 ^ Nat.log2 d < d := by
          have hne : d ≠ 2 ^ Nat.log2 d := by
            intro eq
            rw [eq, Nat.testBit_two_pow] at htb
            simp [Nat.ne_of_gt hlt] at htb
          omega
        have hlt2 : d < 2 ^ (Nat.log2 d + 1) := Nat.lt_log2_self
        have h1 : 2 ^ Nat.log2 d ≤ d - 1 := by omega
        have h2 : d - 1 < 2 ^ (Nat.log2 d + 1) := by omega
        have hl : Nat.log2 (d - 1) = Nat.log2 d := by
          apply le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h2)
          · exact (Nat.le_log2 (by omega)).mpr h1
        rw [← hl]
        exact Nat.testBit_log2 (by omega)
      have hand := congrArg (fun x => x.testBit (Nat.log2 d)) h.2
      simp [Nat.testBit_and, hlog, hsub] at hand
    · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_log2_self (n := d))
        (Nat.pow_le_pow_right (by decide) (by omega)))

theorem read_once_step {T : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat}
    (hab : a ≠ b) (hfresh : bin d a b ∉ insert a (insert b U))
    (tail : Live true T k (insert (bin d a b) U))
    (hcard : (insert a (insert b U)).card = k + 2) :
    a ∉ U ∧ b ∉ U ∧ (insert (bin d a b) U).card = k + 1 := by
  have hzU : bin d a b ∉ U := fun hm => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have htail := live_size tail
  rw [Finset.card_insert_of_notMem hzU] at htail
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have hU : U.card = k := by omega
  have haU : a ∉ U := by
    intro hm
    have : a ∈ insert b U := Finset.mem_insert_of_mem hm
    rw [Finset.insert_eq_of_mem this] at hcard
    omega
  have hbU : b ∉ U := by
    intro hm
    rw [Finset.insert_eq_of_mem hm] at hcard
    have : (insert a U).card ≤ U.card + 1 := Finset.card_insert_le a U
    omega
  exact ⟨haU, hbU, by rw [Finset.card_insert_of_notMem hzU, hU]⟩

private def binBool (d : Nat) (x y : Bool) : Bool :=
  if d = 0 then x && y else if d = 1 then x || y else if d = 2 then x && !y else !x && y

private theorem unate_step_a (d : Nat) (hd : d < 4) (pz ra sa rb : Bool)
    (h1 : binBool d ra rb = pz) (h2 : binBool d sa rb = !pz) :
    ra = (if d = 3 then !pz else pz) ∧ sa = !(if d = 3 then !pz else pz) := by
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases ra <;> cases sa <;> cases rb <;> simp [binBool] at h1 h2 ⊢

private theorem unate_step_b (d : Nat) (hd : d < 4) (pz ra rb sb : Bool)
    (h1 : binBool d ra rb = pz) (h2 : binBool d ra sb = !pz) :
    rb = (if d = 2 then !pz else pz) ∧ sb = !(if d = 2 then !pz else pz) := by
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases ra <;> cases rb <;> cases sb <;> simp [binBool] at h1 h2 ⊢

theorem read_once_unate {T : Sig} {k : Nat} {S : Finset Sig}
    (h : Live true T k S) (hcard : S.card = k + 1) :
    ∀ w ∈ S, ∃ pol : Bool, ∀ r s : Row,
      (∀ v ∈ S, v ≠ w → bit r v = bit s v) →
      bit r T = true → bit s T = false → bit r w = pol ∧ bit s w = !pol := by
  induction h using Live.ind with
  | stop hp =>
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨true, fun r s _ hr hs => ⟨hr, hs⟩⟩
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    obtain ⟨haU, hbU, htc⟩ := read_once_step hab hfresh tail hcard
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have ih' := ih htc
    intro w hw
    rcases Finset.mem_insert.mp hw with hwa | hw'
    · subst w
      obtain ⟨pz, hpz⟩ := ih' (bin d a b) (Finset.mem_insert_self _ _)
      refine ⟨if d = 3 then !pz else pz, fun r s hagree hr hs => ?_⟩
      have hagrU : ∀ v ∈ U, bit r v = bit s v := fun v hv =>
        hagree v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => haU (e ▸ hv))
      have hagrB : bit r b = bit s b :=
        hagree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm hab)
      have hz_agree : ∀ v ∈ insert (bin d a b) U, v ≠ bin d a b → bit r v = bit s v := by
        intro v hv hne
        exact hagrU v ((Finset.mem_insert.mp hv).resolve_left hne)
      obtain ⟨hzr, hzs⟩ := hpz r s hz_agree hr hs
      rw [bit_bin] at hzr hzs
      rw [← hagrB] at hzs
      exact unate_step_a d hd4 pz (bit r a) (bit s a) (bit r b) hzr hzs
    · rcases Finset.mem_insert.mp hw' with hwb | hwU
      · subst w
        obtain ⟨pz, hpz⟩ := ih' (bin d a b) (Finset.mem_insert_self _ _)
        refine ⟨if d = 2 then !pz else pz, fun r s hagree hr hs => ?_⟩
        have hagrU : ∀ v ∈ U, bit r v = bit s v := fun v hv =>
          hagree v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => hbU (e ▸ hv))
        have hagrA : bit r a = bit s a :=
          hagree a (Finset.mem_insert_self _ _) hab
        have hz_agree : ∀ v ∈ insert (bin d a b) U, v ≠ bin d a b → bit r v = bit s v := by
          intro v hv hne
          exact hagrU v ((Finset.mem_insert.mp hv).resolve_left hne)
        obtain ⟨hzr, hzs⟩ := hpz r s hz_agree hr hs
        rw [bit_bin] at hzr hzs
        rw [← hagrA] at hzs
        exact unate_step_b d hd4 pz (bit r a) (bit r b) (bit s b) hzr hzs
      · obtain ⟨pw, hpw⟩ := ih' w (Finset.mem_insert_of_mem hwU)
        refine ⟨pw, fun r s hagree hr hs => ?_⟩
        have hagrA : bit r a = bit s a := hagree a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hwU))
        have hagrB : bit r b = bit s b := hagree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hwU))
        have hz_agree : ∀ v ∈ insert (bin d a b) U, v ≠ w → bit r v = bit s v := by
          intro v hv hne
          rcases Finset.mem_insert.mp hv with rfl | hvU
          · simp [bit_bin, hagrA, hagrB]
          · exact hagree v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hne
        exact hpw r s hz_agree hr hs

def HasAndCorner (T : Sig) (S : Finset Sig) (x y : Sig) : Prop :=
  ∃ p np1 np2 : Row, bit p T = true ∧ bit np1 T = false ∧ bit np2 T = false ∧
    (∀ v ∈ S, v ≠ x → bit p v = bit np1 v) ∧ (∀ v ∈ S, v ≠ y → bit p v = bit np2 v)

def HasOrCorner (T : Sig) (S : Finset Sig) (x y : Sig) : Prop :=
  ∃ n pn1 pn2 : Row, bit n T = false ∧ bit pn1 T = true ∧ bit pn2 T = true ∧
    (∀ v ∈ S, v ≠ x → bit n v = bit pn1 v) ∧ (∀ v ∈ S, v ≠ y → bit n v = bit pn2 v)

private theorem no_square_bool (d : Nat) (hd : d < 4)
    (pz pa pb np1a np2b na nb pn1a pn2b : Bool) :
    ¬(binBool d pa pb = pz ∧ binBool d np1a pb = !pz ∧
      binBool d pa pb = pz ∧ binBool d pa np2b = !pz ∧
      binBool d pn1a nb = pz ∧ binBool d na nb = !pz ∧
      binBool d na pn2b = pz ∧ binBool d na nb = !pz) := by
  rintro ⟨h1, h2, _, h4, h5, h6, h7, _⟩
  have h4' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4' with rfl | rfl | rfl | rfl
  · simp only [binBool, ite_true] at h1 h2 h4 h5 h6 h7
    cases pz
    · cases pa <;> cases pb <;> cases np1a <;> cases np2b <;> simp at h1 h2 h4
    · cases pa <;> cases pb <;> cases na <;> cases nb <;> cases pn1a <;> cases pn2b <;> simp at h1 h2 h4 h5 h6 h7
  · simp only [binBool, ite_true, ite_false, Nat.reduceEqDiff] at h1 h2 h4 h5 h6 h7
    cases pz
    · cases pa <;> cases pb <;> cases na <;> cases nb <;> cases pn1a <;> cases pn2b <;> simp at h1 h2 h4 h5 h6 h7
    · cases pa <;> cases pb <;> cases np1a <;> cases np2b <;> simp at h1 h2 h4
  · simp only [binBool, ite_true, ite_false, Nat.reduceEqDiff] at h1 h2 h4 h5 h6 h7
    cases pz
    · cases pa <;> cases pb <;> cases np1a <;> cases np2b <;> simp at h1 h2 h4
    · cases pa <;> cases pb <;> cases na <;> cases nb <;> cases pn1a <;> cases pn2b <;> simp at h1 h2 h4 h5 h6 h7
  · simp only [binBool, ite_true, ite_false, Nat.reduceEqDiff] at h1 h2 h4 h5 h6 h7
    cases pz
    · cases pa <;> cases pb <;> cases np1a <;> cases np2b <;> simp at h1 h2 h4
    · cases pa <;> cases pb <;> cases na <;> cases nb <;> cases pn1a <;> cases pn2b <;> simp at h1 h2 h4 h5 h6 h7

theorem read_once_no_square {T : Sig} {k : Nat} {S : Finset Sig}
    (h : Live true T k S) (hcard : S.card = k + 1) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(HasAndCorner T S x y ∧ HasOrCorner T S x y) := by
  induction h using Live.ind with
  | stop hp =>
    intro x hx y hy hne
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := Finset.mem_singleton.mp hy
    exact (hne rfl).elim
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    obtain ⟨haU, hbU, htc⟩ := read_once_step hab hfresh tail hcard
    have ih' := ih htc
    have ab_case : ¬(HasAndCorner T (insert a (insert b U)) a b ∧ HasOrCorner T (insert a (insert b U)) a b) := by
      rintro ⟨⟨p, np1, np2, hpT, hnp1T, hnp2T, ha1, ha2⟩, ⟨n, pn1, pn2, hnT, hpn1T, hpn2T, ho1, ho2⟩⟩
      obtain ⟨pz, hpz⟩ := read_once_unate tail htc (bin d a b) (Finset.mem_insert_self _ _)
      have liftU (r s : Row) (hagr : ∀ v ∈ U, bit r v = bit s v) :
          ∀ v ∈ insert (bin d a b) U, v ≠ bin d a b → bit r v = bit s v := by
        intro v hv hne; exact hagr v ((Finset.mem_insert.mp hv).resolve_left hne)
      have hz1 := hpz p np1 (liftU p np1 (fun v hv => ha1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => haU (e ▸ hv)))) hpT hnp1T
      have hz2 := hpz p np2 (liftU p np2 (fun v hv => ha2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => hbU (e ▸ hv)))) hpT hnp2T
      have hz3 := hpz pn1 n (liftU pn1 n (fun v hv => (ho1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => haU (e ▸ hv))).symm)) hpn1T hnT
      have hz4 := hpz pn2 n (liftU pn2 n (fun v hv => (ho2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) (fun e => hbU (e ▸ hv))).symm)) hpn2T hnT
      have hpb : bit p b = bit np1 b := ha1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm hab)
      have hpa : bit p a = bit np2 a := ha2 a (Finset.mem_insert_self _ _) hab
      have hnb : bit n b = bit pn1 b := ho1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Ne.symm hab)
      have hna : bit n a = bit pn2 a := ho2 a (Finset.mem_insert_self _ _) hab
      have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
      rw [bit_bin, bit_bin] at hz1 hz2 hz3 hz4
      rw [← hpb] at hz1
      rw [← hpa] at hz2
      rw [← hnb] at hz3
      rw [← hna] at hz4
      exact no_square_bool d hd4 pz (bit p a) (bit p b) (bit np1 a) (bit np2 b)
        (bit n a) (bit n b) (bit pn1 a) (bit pn2 b)
        ⟨hz1.1, hz1.2, hz2.1, hz2.2, hz3.1, hz3.2, hz4.1, hz4.2⟩
    intro x hx y hy hne ⟨hand, hor⟩
    have sym_and : ∀ u v, HasAndCorner T (insert a (insert b U)) u v → HasAndCorner T (insert a (insert b U)) v u :=
      fun _ _ ⟨p, np1, np2, h1, h2, h3, h4, h5⟩ => ⟨p, np2, np1, h1, h3, h2, h5, h4⟩
    have sym_or : ∀ u v, HasOrCorner T (insert a (insert b U)) u v → HasOrCorner T (insert a (insert b U)) v u :=
      fun _ _ ⟨n, pn1, pn2, h1, h2, h3, h4, h5⟩ => ⟨n, pn2, pn1, h1, h3, h2, h5, h4⟩
    have to_zu : ∀ w ∈ U, ∀ c, (c = a ∨ c = b) →
        HasAndCorner T (insert a (insert b U)) c w → HasAndCorner T (insert (bin d a b) U) (bin d a b) w := by
      intro w hw c hc ⟨p, np1, np2, hpT, hnp1T, hnp2T, ha1, ha2⟩
      refine ⟨p, np1, np2, hpT, hnp1T, hnp2T, ?_, ?_⟩
      · intro v hv hvn
        have hvU := (Finset.mem_insert.mp hv).resolve_left hvn
        exact ha1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU))
          (fun e => by rcases hc with rfl | rfl; exact haU (e ▸ hvU); exact hbU (e ▸ hvU))
      · intro v hv hvn
        rcases Finset.mem_insert.mp hv with rfl | hvU
        · have ea : bit p a = bit np2 a := ha2 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hw))
          have eb : bit p b = bit np2 b := ha2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hw))
          simp [bit_bin, ea, eb]
        · exact ha2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn
    have to_zu_or : ∀ w ∈ U, ∀ c, (c = a ∨ c = b) →
        HasOrCorner T (insert a (insert b U)) c w → HasOrCorner T (insert (bin d a b) U) (bin d a b) w := by
      intro w hw c hc ⟨n, pn1, pn2, hnT, hpn1T, hpn2T, ho1, ho2⟩
      refine ⟨n, pn1, pn2, hnT, hpn1T, hpn2T, ?_, ?_⟩
      · intro v hv hvn
        have hvU := (Finset.mem_insert.mp hv).resolve_left hvn
        exact ho1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU))
          (fun e => by rcases hc with rfl | rfl; exact haU (e ▸ hvU); exact hbU (e ▸ hvU))
      · intro v hv hvn
        rcases Finset.mem_insert.mp hv with rfl | hvU
        · have ea : bit n a = bit pn2 a := ho2 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hw))
          have eb : bit n b = bit pn2 b := ho2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hw))
          simp [bit_bin, ea, eb]
        · exact ho2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · subst x
      rcases Finset.mem_insert.mp hy with hya | hy'
      · exact hne hya.symm
      · rcases Finset.mem_insert.mp hy' with hyb | hyU
        · subst y; exact ab_case ⟨hand, hor⟩
        · have hzw : bin d a b ≠ y := fun e => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e ▸ hyU)))
          exact ih' (bin d a b) (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hyU) hzw
            ⟨to_zu y hyU a (Or.inl rfl) hand, to_zu_or y hyU a (Or.inl rfl) hor⟩
    · rcases Finset.mem_insert.mp hx' with hxb | hxU
      · subst x
        rcases Finset.mem_insert.mp hy with hya | hy'
        · subst y; exact ab_case ⟨sym_and _ _ hand, sym_or _ _ hor⟩
        · rcases Finset.mem_insert.mp hy' with hyb | hyU
          · exact hne hyb.symm
          · have hzw : bin d a b ≠ y := fun e => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e ▸ hyU)))
            exact ih' (bin d a b) (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hyU) hzw
              ⟨to_zu y hyU b (Or.inr rfl) hand, to_zu_or y hyU b (Or.inr rfl) hor⟩
      · rcases Finset.mem_insert.mp hy with hya | hy'
        · subst y
          have hzw : bin d a b ≠ x := fun e => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e ▸ hxU)))
          exact ih' (bin d a b) (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hxU) hzw
            ⟨to_zu x hxU a (Or.inl rfl) (sym_and _ _ hand), to_zu_or x hxU a (Or.inl rfl) (sym_or _ _ hor)⟩
        · rcases Finset.mem_insert.mp hy' with hyb | hyU
          · subst y
            have hzw : bin d a b ≠ x := fun e => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e ▸ hxU)))
            exact ih' (bin d a b) (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hxU) hzw
              ⟨to_zu x hxU b (Or.inr rfl) (sym_and _ _ hand), to_zu_or x hxU b (Or.inr rfl) (sym_or _ _ hor)⟩
          · obtain ⟨p, np1, np2, hpT, hnp1T, hnp2T, ha1, ha2⟩ := hand
            obtain ⟨n, pn1, pn2, hnT, hpn1T, hpn2T, ho1, ho2⟩ := hor
            refine ih' x (Finset.mem_insert_of_mem hxU) y (Finset.mem_insert_of_mem hyU) hne ⟨⟨p, np1, np2, hpT, hnp1T, hnp2T, ?_, ?_⟩, ⟨n, pn1, pn2, hnT, hpn1T, hpn2T, ?_, ?_⟩⟩
            · intro v hv hvn
              rcases Finset.mem_insert.mp hv with rfl | hvU
              · simp [bit_bin, ha1 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hxU)),
                  ha1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hxU))]
              · exact ha1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn
            · intro v hv hvn
              rcases Finset.mem_insert.mp hv with rfl | hvU
              · simp [bit_bin, ha2 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hyU)),
                  ha2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hyU))]
              · exact ha2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn
            · intro v hv hvn
              rcases Finset.mem_insert.mp hv with rfl | hvU
              · simp [bit_bin, ho1 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hxU)),
                  ho1 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hxU))]
              · exact ho1 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn
            · intro v hv hvn
              rcases Finset.mem_insert.mp hv with rfl | hvU
              · simp [bit_bin, ho2 a (Finset.mem_insert_self _ _) (fun e => haU (e ▸ hyU)),
                  ho2 b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (fun e => hbU (e ▸ hyU))]
              · exact ho2 v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU)) hvn

def swRow (w s : Nat) : Row := Fin.ofNat 256 ((w >>> s) &&& 255)

def checkSwWit (T : Sig) (ws : List Sig) (w : Nat) : Bool :=
  if w &&& 1 == 0 then
    let rp1 := swRow w 1; let rn1 := swRow w 9
    let s1 := rowSig ws rp1; let t1 := rowSig ws rn1
    let d1 := s1 ^^^ t1
    if !isPow2B d1 then false else
    let rp2 := swRow w 17; let rn2 := swRow w 25
    let s2 := rowSig ws rp2; let t2 := rowSig ws rn2
    let d2 := s2 ^^^ t2
    d1 == d2 && ((s1 &&& d1) != (s2 &&& d1)) &&
      bit rp1 T && !bit rn1 T && bit rp2 T && !bit rn2 T
  else
    let rp := swRow w 1; let rn1 := swRow w 9
    let sp := rowSig ws rp
    let d1 := sp ^^^ rowSig ws rn1
    if !isPow2B d1 then false else
    let rn2 := swRow w 17
    let d2 := sp ^^^ rowSig ws rn2
    if d1 == d2 || !isPow2B d2 then false else
    let rn := swRow w 25; let rp1 := swRow w 33
    let sn := rowSig ws rn
    let d3 := sn ^^^ rowSig ws rp1
    if d1 != d3 then false else
    let rp2 := swRow w 41
    let d4 := sn ^^^ rowSig ws rp2
    d2 == d4 &&
      bit rp T && !bit rn1 T && !bit rn2 T && !bit rn T && bit rp1 T && bit rp2 T

def checkSwList (T : Sig) (ws : List Sig) (wits : List Nat) : Bool :=
  wits.any (checkSwWit T ws)

theorem sig_xor_pow2 {ws : List Sig} (nd : ws.Nodup) {r s : Row} {a : Nat}
    (hx : (rowSig ws r ^^^ rowSig ws s) = 1 <<< a) :
    a < ws.length ∧ (∀ v ∈ ws, v ≠ ws.getD a zero → bit r v = bit s v) := by
  have hba : (rowSig ws r).testBit a ≠ (rowSig ws s).testBit a := by
    have h1 := congrArg (fun x => x.testBit a) hx
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
    simp only [decide_true] at h1
    intro heq; rw [heq, Bool.xor_self] at h1; exact Bool.noConfusion h1
  have halt : a < ws.length := by
    by_contra hge
    have h1 := rowSig_ge ws r a (by omega)
    have h2 := rowSig_ge ws s a (by omega)
    exact hba (h1.trans h2.symm)
  refine ⟨halt, fun v hv hne => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hia : i ≠ a := by
    intro eq; subst eq
    apply hne
    simp [List.getD_eq_getElem?_getD, hi]
  have h1 := congrArg (fun x => x.testBit i) hx
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
  have hne' : a ≠ i := Ne.symm hia
  simp only [hne', decide_false] at h1
  have htb : (rowSig ws r).testBit i = (rowSig ws s).testBit i := by
    cases hA : (rowSig ws r).testBit i <;> cases hB : (rowSig ws s).testBit i <;> simp_all
  rw [rowSig_bit ws r i hi, rowSig_bit ws s i hi] at htb
  simpa [List.getD_eq_getElem?_getD, hi] using htb

private theorem live_nonempty {u T k S} (h : Live u T k S) : S.Nonempty := by
  induction h using Live.ind with
  | stop _ => exact Finset.singleton_nonempty _
  | binary _ _ _ _ _ _ _ => exact Finset.insert_nonempty _ _

theorem checkSwWit_sound {T : Sig} {ws : List Sig} (nd : ws.Nodup) {w : Nat}
    (hok : checkSwWit T ws w = true) :
    ¬Live true T (ws.length - 1) ws.toFinset := by
  intro hlive
  have hlen : 0 < ws.length := by
    cases ws with
    | nil =>
      have hne := live_nonempty hlive
      simp at hne
    | cons _ _ => simp
  have hcard : ws.toFinset.card = (ws.length - 1) + 1 := by
    rw [List.toFinset_card_of_nodup nd]; omega
  unfold checkSwWit at hok
  split at hok
  · dsimp only at hok
    split at hok; · contradiction
    next hp2n =>
      have hp2 : isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9)) = true := by
        cases hc : isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9))
        · exfalso; exact hp2n (by simp [hc])
        · rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hok
      obtain ⟨⟨⟨⟨⟨hd12, hpol_ne⟩, hp1T⟩, hn1T⟩, hp2T⟩, hn2T⟩ := hok
      obtain ⟨a, ha⟩ := isPow2B_sound hp2
      have hx1 : (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9)) = 1 <<< a := ha
      have hx2 : (rowSig ws (swRow w 17) ^^^ rowSig ws (swRow w 25)) = 1 <<< a := hd12.symm.trans ha
      obtain ⟨ha_lt, hagr1⟩ := sig_xor_pow2 nd hx1
      obtain ⟨_, hagr2⟩ := sig_xor_pow2 nd hx2
      have hwa : ws.getD a zero ∈ ws.toFinset := by
        rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]
        exact List.getElem_mem ha_lt
      obtain ⟨pol, hpol⟩ := read_once_unate hlive hcard (ws.getD a zero) hwa
      have e1 := (hpol (swRow w 1) (swRow w 9) (fun v hv => hagr1 v (List.mem_toFinset.mp hv)) hp1T hn1T).1
      have e2 := (hpol (swRow w 17) (swRow w 25) (fun v hv => hagr2 v (List.mem_toFinset.mp hv)) hp2T hn2T).1
      have htb_eq : (rowSig ws (swRow w 1)).testBit a = (rowSig ws (swRow w 17)).testBit a := by
        rw [rowSig_bit ws _ a ha_lt, rowSig_bit ws _ a ha_lt, e1, e2]
      apply hpol_ne
      rw [ha]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases hj : a = j
      · subst hj; simp [htb_eq]
      · simp [hj]
  · dsimp only at hok
    split at hok; · contradiction
    next hp1n =>
      have hp1 : isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9)) = true := by
        cases hc : isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9))
        · exfalso; exact hp1n (by simp [hc])
        · rfl
      split at hok; · contradiction
      next hp2n =>
        have hne_p2 : (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9)) ≠ (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 17)) ∧
            isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 17)) = true := by
          constructor
          · intro eq; exact hp2n (by simp [eq])
          · cases hc : isPow2B (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 17))
            · exfalso; exact hp2n (by simp [hc])
            · rfl
        split at hok; · contradiction
        next hd13n =>
          have hd13 : (rowSig ws (swRow w 1) ^^^ rowSig ws (swRow w 9)) = (rowSig ws (swRow w 25) ^^^ rowSig ws (swRow w 33)) := by
            by_contra hne; exact hd13n (by simp [hne])
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hok
          obtain ⟨⟨⟨⟨⟨⟨hd24, hpT⟩, hn1T⟩, hn2T⟩, hnT⟩, hp1T⟩, hp2T⟩ := hok
          obtain ⟨a, ha⟩ := isPow2B_sound hp1
          obtain ⟨b, hb⟩ := isPow2B_sound hne_p2.2
          have hab : a ≠ b := by
            intro eq; subst eq; exact hne_p2.1 (ha.trans hb.symm)
          obtain ⟨ha_lt, hagr_a1⟩ := sig_xor_pow2 nd ha
          obtain ⟨hb_lt, hagr_b1⟩ := sig_xor_pow2 nd hb
          obtain ⟨_, hagr_a2⟩ := sig_xor_pow2 nd (hd13.symm.trans ha)
          obtain ⟨_, hagr_b2⟩ := sig_xor_pow2 nd (hd24.symm.trans hb)
          have hwa : ws.getD a zero ∈ ws.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]
            exact List.getElem_mem ha_lt
          have hwb : ws.getD b zero ∈ ws.toFinset := by
            rw [List.mem_toFinset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]
            exact List.getElem_mem hb_lt
          have hne_w : ws.getD a zero ≠ ws.getD b zero := by
            intro eq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt, Option.getD_some] at eq
            exact hab ((List.Nodup.getElem_inj_iff nd).mp eq)
          exact read_once_no_square hlive hcard _ hwa _ hwb hne_w
            ⟨⟨swRow w 1, swRow w 9, swRow w 17, hpT, hn1T, hn2T,
              fun v hv => hagr_a1 v (List.mem_toFinset.mp hv),
              fun v hv => hagr_b1 v (List.mem_toFinset.mp hv)⟩,
             ⟨swRow w 25, swRow w 33, swRow w 41, hnT, hp1T, hp2T,
              fun v hv => hagr_a2 v (List.mem_toFinset.mp hv),
              fun v hv => hagr_b2 v (List.mem_toFinset.mp hv)⟩⟩

theorem checkSwList_sound {T : Sig} {ws : List Sig} {wits : List Nat} (nd : ws.Nodup)
    (hok : checkSwList T ws wits = true) :
    ¬Live true T (ws.length - 1) ws.toFinset := by
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hok
  exact checkSwWit_sound nd hw

def compactNext (path : Nat) (ws : List Decor) : List Decor :=
  let a := ws.getD (path &&& 31) defaultDecor
  let b := ws.getD ((path >>> 5) &&& 31) defaultDecor
  let d := (path >>> 10) &&& 3
  ws ++ [dbin d a b]

def walkCompact : Nat → Nat → List Decor → List Decor
  | 0, _, ws => ws
  | depth + 1, path, ws => walkCompact depth (path >>> 12) (compactNext path ws)

theorem walkCompact_faithful (depth path : Nat) (ws : List Decor) {r s}
    (base : ∀ v ∈ ws, faithful r s v) : ∀ v ∈ walkCompact depth path ws, faithful r s v := by
  induction depth generalizing path ws with
  | zero => exact base
  | succ depth ih =>
    apply ih; intro v hv; rcases List.mem_append.mp hv with hb | hz
    · exact base _ hb
    · obtain rfl := List.mem_singleton.mp hz; exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def rowWires : List Decor → Nat → List Decor
  | [], _ => []
  | v :: bank, mask => if mask.testBit 0 then v :: rowWires bank (mask >>> 1) else rowWires bank (mask >>> 1)

theorem rowWires_faithful (bank : List Decor) (mask : Nat) {r s}
    (base : ∀ v ∈ bank, faithful r s v) : ∀ v ∈ rowWires bank mask, faithful r s v := by
  induction bank generalizing mask with
  | nil => simp [rowWires]
  | cons v bank ih =>
    have hv := List.forall_mem_cons.mp base; unfold rowWires; split
    · exact List.forall_mem_cons.mpr ⟨hv.1, ih _ hv.2⟩
    · exact ih _ hv.2

abbrev Domains := Array (Sig × Nat)
abbrev Perms := Array (List Nat)
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev PoolSpecs := Nat → Option PoolSpec

def buildChoices (bank : List Sig) : List (Nat × Nat × Nat) → List Choice
  | [] => []
  | (op, ia, ib) :: rest =>
    let c : Choice := (op, bank.getD ia zero, bank.getD ib zero)
    c :: buildChoices (bank ++ [choiceVal c]) rest

def materializeSpec (u : Bool) (m : Nat) (dom : Domains) (spec : PoolSpec) : Option BoundPool :=
  dom[spec.1]?.bind (fun d => materialize u (vars m) (buildChoices (vars m) spec.2) d.1 d.2)

def extraPoolList (u : Bool) (m : Nat) (dom : Domains) (specs : PoolSpecs) (picks : List Nat) : List BoundPool :=
  picks.filterMap (fun pid => (specs pid).bind (materializeSpec u m dom))

theorem extraPoolList_valid {u m dom specs picks}
    (valid : ∀ d ∈ dom, Slice u (vars m) (graphGoal m) d.1 d.2) :
    ∀ pool ∈ extraPoolList u m dom specs picks, ValidPool u (vars m) (graphGoal m) pool := by
  intro pool hp
  obtain ⟨pid, _, hbind⟩ := List.mem_filterMap.mp hp
  cases hs : specs pid with
  | none => simp [hs] at hbind
  | some sp =>
    simp only [hs, Option.bind_some, materializeSpec] at hbind
    cases hd : dom[sp.1]? with
    | none => simp [hd] at hbind
    | some d =>
      simp only [hd, Option.bind_some] at hbind
      exact materialize_sound (valid d (Array.mem_of_getElem? hd)) hbind

abbrev CompactGrid := Nat × Nat × (Nat → Bits) × (Nat → Bits)
def CompactGrid.mask (g : CompactGrid) := g.1
def CompactGrid.top (g : CompactGrid) := g.2.1
def CompactGrid.pos (g : CompactGrid) := g.2.2.1
def CompactGrid.neg (g : CompactGrid) := g.2.2.2

abbrev CompactTable := (Nat → Nat) × (Nat → Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → List Nat) × (Nat → Nat → List Nat)
def CompactTable.count (t : CompactTable) := t.1
def CompactTable.path (t : CompactTable) := t.2.1
def CompactTable.live (t : CompactTable) := t.2.2.1
def CompactTable.picks (t : CompactTable) := t.2.2.2.1
def CompactTable.bucket (t : CompactTable) := t.2.2.2.2

def chartAt (g : CompactGrid) (t : CompactTable) (k i : Nat) : List Decor :=
  let bank := walkCompact (g.top - k) (t.path k i) (rawDecor g.mask g.pos g.neg)
  rowWires bank (t.live k i)

def wordsAt (g : CompactGrid) (t : CompactTable) (k i : Nat) : List Sig :=
  (chartAt g t k i).map Prod.fst

def compactNextSig (path : Nat) (ws : List Sig) : List Sig :=
  let a := ws.getD (path &&& 31) zero
  let b := ws.getD ((path >>> 5) &&& 31) zero
  let d := (path >>> 10) &&& 3
  ws ++ [bin d a b]

def walkCompactSig : Nat → Nat → List Sig → List Sig
  | 0, _, ws => ws
  | depth + 1, path, ws => walkCompactSig depth (path >>> 12) (compactNextSig path ws)

def rowWiresSig : List Sig → Nat → List Sig
  | [], _ => []
  | v :: bank, mask => if mask.testBit 0 then v :: rowWiresSig bank (mask >>> 1) else rowWiresSig bank (mask >>> 1)

def wordsAtFast (g : CompactGrid) (t : CompactTable) (k i : Nat) : List Sig :=
  rowWiresSig (walkCompactSig (g.top - k) (t.path k i) (vars g.mask)) (t.live k i)

private theorem getD_fst (ws : List Decor) (i : Nat) : (ws.getD i defaultDecor).1 = (ws.map Prod.fst).getD i zero := by
  induction ws generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem walkCompactSig_eq (depth path : Nat) (ws : List Decor) :
    walkCompactSig depth path (ws.map Prod.fst) = (walkCompact depth path ws).map Prod.fst := by
  induction depth generalizing path ws with
  | zero => rfl
  | succ depth ih =>
    simp only [walkCompactSig, walkCompact, compactNextSig, compactNext]
    rw [← ih]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, dbin, getD_fst]

private theorem rowWiresSig_eq (bank : List Decor) (mask : Nat) :
    rowWiresSig (bank.map Prod.fst) mask = (rowWires bank mask).map Prod.fst := by
  induction bank generalizing mask with
  | nil => rfl
  | cons v bank ih =>
    simp only [List.map_cons, rowWiresSig, rowWires]
    split <;> simp [ih]

theorem wordsAtFast_eq (g : CompactGrid) (t : CompactTable) (k i : Nat) :
    wordsAtFast g t k i = wordsAt g t k i := by
  unfold wordsAtFast wordsAt chartAt
  have hraw : (rawDecor g.mask g.pos g.neg).map Prod.fst = vars g.mask := by
    simp [rawDecor, vars, List.map_map, Function.comp_def]
  rw [← hraw, walkCompactSig_eq, rowWiresSig_eq]

def applySwaps : List Nat → List Sig → List Sig
  | [], xs => xs
  | p::ps,xs => xs.map (movedWord ((p::ps).map swapRows))

theorem applySwaps_valid {u T k xs} {p : List Nat}
    (ok : autoOK T (p.map swapRows).reverse = true)
    (ih : Impossible u T k (List.toFinset xs)) :
    Impossible u T k (applySwaps p xs).toFinset := by
  cases p with
  | nil => exact ih
  | cons a p =>
    have := rotate_excluded ih (((a::p).map swapRows).reverse) ok
    simpa only [List.reverse_reverse,applySwaps] using this

def linkedCandidates (g : CompactGrid) (t : CompactTable) (perms : Perms) (k tag : Nat) :=
  (t.bucket k tag).filterMap (fun code =>
    let name := code / perms.size
    if name < t.count k then
      perms[code % perms.size]?.map (fun swaps => applySwaps swaps (wordsAtFast g t k name))
    else none)

theorem linkedCandidates_valid {u g t perms k}
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (prev : ∀ i < t.count k, Impossible u (graphGoal g.mask) k (wordsAt g t k i).toFinset) :
    ∀ tag xs, xs ∈ linkedCandidates g t perms k tag → Impossible u (graphGoal g.mask) k xs.toFinset := by
  intro tag xs hx
  obtain ⟨code,_,he⟩ := List.mem_filterMap.mp hx
  dsimp only at he
  split at he
  next small =>
    cases eq : perms[code % perms.size]? with
    | none => simp [eq] at he
    | some p =>
      simp only [eq,Option.map_some,Option.some.injEq] at he
      subst xs; rw [wordsAtFast_eq]; exact applySwaps_valid (autos p (Array.mem_of_getElem? eq)) (prev _ small)
  next => contradiction

abbrev NodePool := BoundPool × List Sig × List Sig × Nat
def cacheOnePool (u : Bool) (front : List Sig) (p : BoundPool) : NodePool :=
  (p, front.filter (fun a => !(availableB u p.domain p.wires a)),
    p.wires.map (masked p.domain), front.countP (isMaskedConstant p.domain))
def maskedAvailable (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) : Bool :=
  let m := masked d a
  m == zero || m == d || pool.any (fun v => v==m) ||
    (u && (let c := masked d (neg a); pool.any (fun v => v==c)))
def cachedPoolCut (u : Bool) (a : NodePool) (k : Nat) (rest : List Sig) (op : Choice) (z : Sig) : Bool :=
  let (c,missing,bank,maxCon) := a
  if c.bound + maxCon + 1 ≤ k + c.paid then false else
  if !(missing.all (fun w => !(rest.contains w))) then false else
  let con := c.bound + (z::rest).countP (isMaskedConstant c.domain)
  if con ≤ k+c.paid then false else
  let extra := !(maskedAvailable u c.domain bank z)
  decide (k+c.paid+extra.toNat < con) &&
    (!extra || (allowedB u op.1 && (!missing.contains op.2.1 && !missing.contains op.2.2)))

theorem cachedCut_ok {u p k rest op front}
    (sub : ∀ w ∈ rest, w ∈ front) (ha : op.2.1 ∈ front) (hb : op.2.2 ∈ front)
    (ok : cachedPoolCut u (cacheOnePool u front p) k rest op (choiceVal op) = true) :
    scalarPoolCut u p k rest op = true := by
  let miss := front.filter (fun a => !(availableB u p.domain p.wires a))
  let extra := !(availableB u p.domain p.wires (choiceVal op))
  have know (w) (hm : w ∈ front) (hn : w ∉ miss) : availableB u p.domain p.wires w = true := by
    by_contra h; apply hn; apply List.mem_filter.mpr; exact ⟨hm, by simpa using h⟩
  dsimp only [cachedPoolCut, cacheOnePool] at ok
  split at ok; · contradiction
  change (if !(miss.all (fun w => !(rest.contains w))) then false else _) = true at ok
  cases hall : miss.all (fun w => !(rest.contains w)) with
  | false => simp only [hall, Bool.not_false, ite_true] at ok; exact Bool.noConfusion ok
  | true =>
    simp only [hall, Bool.not_true, Bool.false_eq_true, ite_false] at ok
    split at ok; · contradiction
    have hmiss' : ∀ w ∈ miss, w ∉ rest := by
      intro w hw hmem
      have hw' := List.all_eq_true.mp hall w hw
      simp [hmem] at hw'
    change (_ && (!extra || (allowedB u op.1 && (!miss.contains op.2.1 && !miss.contains op.2.2)))) = true at ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
    change ((_ && rest.all (availableB u p.domain p.wires)) && (!extra || choiceOK u p.domain p.wires op)) = true
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
    refine ⟨⟨ok.1, ?_⟩, ?_⟩
    · intro w hw; apply know w (sub w hw); intro no; exact hmiss' w no hw
    · rcases ok.2 with h | ⟨allowed, ah, bh⟩
      · exact Or.inl h
      · right; simp only [choiceOK, Bool.and_eq_true]
        exact ⟨allowed, know _ ha (by simpa using ah), know _ hb (by simpa using bh)⟩

def cachedClose (u : Bool) (pools : List NodePool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) (z : Sig) : Bool :=
  pools.any (fun p => cachedPoolCut u p k rest op z) ||
    (let ws := z::rest; (links (keySet ws)).any (sameWords ws))

theorem cachedClose_sound {u raw T} {pools : List BoundPool} {links k rest op front}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op::rest).Nodup)
    (sub : ∀ w ∈ rest, w ∈ front) (ha : op.2.1 ∈ front) (hb : op.2.2 ∈ front)
    (ok : cachedClose u ((pools.map (cacheOnePool u front)).filter (fun p => p.2.1.length ≤ 2)) links k rest op (choiceVal op) = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  simp only [cachedClose,Bool.or_eq_true,List.any_eq_true] at ok
  rcases ok with ⟨c,hc,cut⟩ | ⟨w,hw,eq⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hc)
    exact scalarPoolCut_sound (pValid p hp) nd (cachedCut_ok sub ha hb cut)
  · rw [sameWords_sound eq]; exact lValid _ _ hw

def cached_opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem cached_opsOf_mem {u d} (h : allowed u d) : d ∈ cached_opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [cached_opsOf]
  · cases u <;> simp [cached_opsOf]
  · simp [cached_opsOf]
  · simp [cached_opsOf]

def cached_moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst

def allPairs (P : Decor → Decor → Bool) : List Decor → Bool
  | [] => true
  | a :: bs => bs.all (P a) && allPairs P bs

def evalOneStep (u : Bool) (T : Sig) (ws : List Decor) (cov : CovPair)
    (npools : List NodePool) (links : Nat → List (List Sig)) (swWits : List Nat)
    (fallback : Nat → List Decor → Bool) (cap op : Nat) (a b z : Decor)
    (ca cb cz : Bits) (ka kb : Bool) : Bool :=
  let len := 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
  let rs := restCov cov.1 ca cb ka kb
  if (rs ||| cz) != BitVec.allOnes 128 then true else
  let restD := delTwo ws a b ka kb
  let rest := restD.map Prod.fst
  if cachedClose u npools links (cap - 1) rest (movedChoice op a b) z.1 then true
  else if u && len == cap && checkSwList T (z.1 :: rest) swWits then true
  else fallback (cap - 1) (z :: restD)

def evalPairOp (u : Bool) (T : Sig) (ws : List Decor) (cov : CovPair)
    (npools : List NodePool) (links : Nat → List (List Sig)) (swWits : List Nat)
    (fallback : Nat → List Decor → Bool) (cap : Nat) (a b : Decor) (op : Nat) : Bool :=
  let d := !u
  let ca := column d a.2
  let cb := column d b.2
  let z := dbin op a b
  if !properB z.1 || ws.any (fun v => v.1 == z.1) then true else
  let cz := column d z.2
  evalOneStep u T ws cov npools links swWits fallback cap op a b z ca cb cz false false &&
    evalOneStep u T ws cov npools links swWits fallback cap op a b z ca cb cz true false &&
    evalOneStep u T ws cov npools links swWits fallback cap op a b z ca cb cz false true &&
    evalOneStep u T ws cov npools links swWits fallback cap op a b z ca cb cz true true

def evalPair (u : Bool) (T : Sig) (ws : List Decor) (cov : CovPair)
    (npools : List NodePool) (links : Nat → List (List Sig)) (swWits : List Nat)
    (fallback : Nat → List Decor → Bool) (cap : Nat) (a b : Decor) : Bool :=
  (cached_opsOf u).all (evalPairOp u T ws cov npools links swWits fallback cap a b)

def checkNodeStep (u : Bool) (T : Sig) (pools : List BoundPool)
    (linksAt : Nat → Nat → List (List Sig)) (swWits : List Nat) (fallback : Nat → List Decor → Bool)
    (cap : Nat) (ws : List Decor) : Bool :=
  let words := ws.map Prod.fst
  if words.contains T then false
  else if cap == 0 then true
  else
    let cov := preCov u ws
    let npools := (pools.map (cacheOnePool u words)).filter (fun p => p.2.1.length ≤ 2)
    let links := linksAt (cap - 1)
    allPairs (evalPair u T ws cov npools links swWits fallback cap) ws

def checkNodeRec (u : Bool) (T : Sig) (pools : List BoundPool)
    (linksAt : Nat → Nat → List (List Sig)) (swWits : List Nat) : Nat → Nat → List Decor → Bool
  | 0, cap, ws => checkNodeStep u T pools linksAt swWits (fun _ _ => false) cap ws
  | fuel' + 1, cap, ws => checkNodeStep u T pools linksAt swWits (checkNodeRec u T pools linksAt swWits fuel') cap ws

theorem cached_keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem cached_mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]
theorem cached_unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail
theorem cached_kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔ v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map; have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,cached_mem_delone wn,cached_mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (cached_unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (cached_unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩
theorem cached_binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (cached_moveFront ws d a b ka kb).toFinset = (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v; have av := List.mem_map_of_mem (f:=Prod.fst) ha; have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [cached_moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    cached_kept_value nd ha hb,cached_keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all
theorem cached_childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x; simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    cached_keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]; tauto

theorem allPairs_at {P : Decor → Decor → Bool} {ws : List Decor}
    (h : allPairs P ws = true)
    {a b : Decor} (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) : P a b = true ∨ P b a = true := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · exact Or.inl (h.1 b ((List.mem_cons.mp hb).resolve_left (Ne.symm ne)))
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr (h.1 a haTail)
      · exact ih h.2 haTail hbTail

theorem checkNodeStep_sound {u raw T r s} {pools : List BoundPool}
    {linksAt : Nat → Nat → List (List Sig)} {{swWits : List Nat}} {fallback : Nat → List Decor → Bool}
    (pairs : properPairs T r s) (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (cap : Nat) (ws : List Decor)
    (lv : ∀ k < cap, ∀ tag xs, xs ∈ linksAt k tag → Impossible u T k xs.toFinset)
    (fb : ∀ ws', (∀ v ∈ ws', faithful r s v) → (ws'.map Prod.fst).Nodup →
      fallback (cap - 1) ws' = true → Impossible u T (cap - 1) (ws'.map Prod.fst).toFinset)
    (faith : ∀ w ∈ ws, faithful r s w) (nd : (ws.map Prod.fst).Nodup)
    (check : checkNodeStep u T pools linksAt swWits fallback cap ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  unfold checkNodeStep at check; dsimp only at check
  split at check
  · contradiction
  next hout =>
    have out : T ∉ ws.map Prod.fst := by simpa using hout
    split at check
    next hcz =>
      have hc : cap = 0 := by simpa using hcz
      subst hc; intro k hk run
      have ke : k = 0 := by omega
      subst ke
      exact out (List.mem_toFinset.mp (run.1.symm ▸ Finset.mem_singleton_self _))
    next hcnz =>
      have hne0 : cap ≠ 0 := by simpa using hcnz
      have hcap : 0 < cap := by omega
      apply enum_step nd out
      intro a ha b hb d hd ka kb ne fresh pro len
      obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha; obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
      have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
      have one (a b : Decor) (d : Nat) (aa : a ∈ ws) (bb : b ∈ ws) (ne' : a.1 ≠ b.1) (ka kb : Bool)
          (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
          (hp : evalOneStep u T ws (preCov u ws) ((pools.map (cacheOnePool u (ws.map Prod.fst))).filter (fun p => p.2.1.length ≤ 2))
            (linksAt (cap - 1)) swWits fallback cap d a b (dbin d a b) (column (!u) a.2) (column (!u) b.2) (column (!u) (dbin d a b).2) ka kb = true) :
          Impossible u T (cap - 1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
        rw [←cached_binary_front nd aa bb ne']
        let z := dbin d a b; let restD := delTwo ws a b ka kb; let rest := restD.map Prod.fst
        let child := z.1 :: rest
        have hz1 : z.1 = bin d a.1 b.1 := rfl
        have sub : restD.Sublist ws := keep_sub _ _ _ _ _
        have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fr ((sub.map _).subset hm), nd.sublist (sub.map _)⟩
        have ab' : a ≠ b := fun e => ne' (congrArg Prod.fst e)
        have leq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
          change _ = (z.1 :: rest).length; rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ aa bb ab',Nat.add_comm 1]
        intro k hk h
        have hsz := live_size h; change child.toFinset.card ≤ k + 1 at hsz
        rw [List.toFinset_card_of_nodup ndc] at hsz
        unfold evalOneStep at hp; dsimp only [preCov] at hp
        change (if 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) > cap then true else _) = true at hp
        rw [leq, if_neg (by omega)] at hp
        have sep := cover_required h (pair_sep pairs)
        have g : (coverage (!u) restD).1 = covered (!u) (pairSig r s) rest := cov_word _ _ (fun v hv => faith _ (sub.subset hv))
        have rz : (coverage (!u) restD).1 = restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb := cover_two (!u) a b aa bb ab' ka kb
        have hf := faithful_bin d (faith _ aa) (faith _ bb)
        change column (!u) (pairSig r s z.1) ||| covered (!u) (pairSig r s) rest = _ at sep
        change z.2 = pairSig r s z.1 at hf
        rw [←hf,←g,rz,BitVec.or_comm] at sep
        have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 128) = false := by simpa using sep
        change (if ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 128) then true else _) = true at hp
        rw [be, if_neg Bool.false_ne_true] at hp
        split at hp
        next hcl => exact cachedClose_sound (op:=movedChoice d a b) (rest:=rest) pv (lv (cap - 1) (by omega)) ndc (sub.map _).subset (List.mem_map_of_mem aa) (List.mem_map_of_mem bb) hcl k hk h
        next =>
          split at hp
          next hsw =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsw
            rcases hsw with ⟨⟨rfl, hcl⟩, hsc⟩
            have hk_eq : k = child.length - 1 := by omega
            subst hk_eq
            exact checkSwList_sound ndc hsc h
          next =>
            have fchild : ∀ v ∈ z :: restD, faithful r s v := by
              intro v hv; rcases List.mem_cons.mp hv with rfl | hvr; exact hf; exact faith _ (sub.subset hvr)
            exact fb (z :: restD) fchild ndc hp k hk h
      have unskip (a b : Decor) (d : Nat) (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst) :
          (!properB (dbin d a b).1 || ws.any (fun v => v.1 == (dbin d a b).1)) = false := by
        have ppB : properB (dbin d a b).1 = true := by simpa [properB,proper,dbin] using pr
        have frB : ws.any (fun v => v.1 == (dbin d a b).1) = false := by
          apply Bool.eq_false_iff.mpr; intro hh; obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
          have hxv : x.1 = bin d a.1 b.1 := beq_iff_eq.mp he
          exact fr (hxv ▸ List.mem_map_of_mem hx)
        simp [ppB, frB]
      rcases allPairs_at check haW hbW ab with hh | hh
      · have hd' := List.all_eq_true.mp hh d (cached_opsOf_mem hd)
        dsimp only [evalPairOp] at hd'
        rw [unskip a b d pro fresh] at hd'; simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hd'
        exact one a b d haW hbW ne ka kb pro fresh (by cases ka <;> cases kb <;> first | exact hd'.1.1.1 | exact hd'.1.2 | exact hd'.1.1.2 | exact hd'.2)
      · rw [cached_childTwo_swap _ nd _ _ d hd]
        have hd' := List.all_eq_true.mp hh (flipOp d) (cached_opsOf_mem (flip_flip hd).1)
        dsimp only [evalPairOp] at hd'
        rw [unskip b a (flipOp d) (bin_flip hd a.1 b.1 ▸ pro) (bin_flip hd a.1 b.1 ▸ fresh)] at hd'
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at hd'
        exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro) (bin_flip hd a.1 b.1 ▸ fresh)
          (by cases kb <;> cases ka <;> first | exact hd'.1.1.1 | exact hd'.1.2 | exact hd'.1.1.2 | exact hd'.2)

theorem checkNodeRec_sound {u raw T r s} {pools : List BoundPool} {linksAt : Nat → Nat → List (List Sig)} {{swWits : List Nat}}
    (pairs : properPairs T r s) (pv : ∀ p ∈ pools, ValidPool u raw T p) :
    ∀ fuel cap ws,
      (∀ k < cap, ∀ tag xs, xs ∈ linksAt k tag → Impossible u T k xs.toFinset) →
      (∀ w ∈ ws, faithful r s w) → (ws.map Prod.fst).Nodup →
      checkNodeRec u T pools linksAt swWits fuel cap ws = true →
      Impossible u T cap (ws.map Prod.fst).toFinset := by
  intro fuel
  induction fuel with
  | zero =>
    intro cap ws lv faith nd check
    exact checkNodeStep_sound pairs pv cap ws lv (fun _ _ _ h => by simp at h) faith nd check
  | succ fuel' ih =>
    intro cap ws lv faith nd check
    exact checkNodeStep_sound pairs pv cap ws lv
      (fun ws' f' nd' h' => ih (cap - 1) ws' (fun k' hk' => lv k' (by omega)) f' nd' h') faith nd check

def compactNode (u : Bool) (g : CompactGrid) (t : CompactTable) (dom : Domains)
    (specs : PoolSpecs) (perms : Perms) (swAt : Nat → Nat → List Nat) (fuel k i : Nat) : Bool :=
  let ws := chartAt g t k i
  let words := ws.map Prod.fst
  let pools := extraPoolList u g.mask dom specs (t.picks k i)
  decide words.Nodup && checkNodeRec u (graphGoal g.mask) pools (linkedCandidates g t perms) (swAt k i) fuel k ws

theorem compactNode_sound {u g t dom specs perms swAt fuel k i}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice u (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (prev : ∀ k' < k, ∀ j < t.count k', Impossible u (graphGoal g.mask) k' (wordsAt g t k' j).toFinset)
    (check : compactNode u g t dom specs perms swAt fuel k i = true) :
    Impossible u (graphGoal g.mask) k (wordsAt g t k i).toFinset := by
  simp only [compactNode,Bool.and_eq_true,decide_eq_true_eq] at check
  have f : ∀ v ∈ chartAt g t k i, faithful (asRow g.pos) (asRow g.neg) v :=
    rowWires_faithful _ (t.live k i) (walkCompact_faithful (g.top - k) (t.path k i)
      (rawDecor g.mask g.pos g.neg) (raw_faithful g.mask g.pos g.neg))
  exact checkNodeRec_sound pairs (extraPoolList_valid valid) fuel k (chartAt g t k i)
    (fun k' hk' => linkedCandidates_valid autos (prev k' hk')) f check.1 check.2

def allPairsRow (P : Decor → Decor → Bool) : Nat → List Decor → Bool
  | _, [] => true
  | 0, a :: bs => bs.all (P a)
  | r + 1, _ :: bs => allPairsRow P r bs

theorem allPairs_of_rows {P : Decor → Decor → Bool} :
    ∀ (ws : List Decor), (∀ r < ws.length - 1, allPairsRow P r ws = true) → allPairs P ws = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: bs, h => by
    rw [allPairs, Bool.and_eq_true]
    exact ⟨h 0 (by simp),
      allPairs_of_rows (b :: bs) (fun r hr => h (r + 1) (by simp only [List.length_cons] at hr ⊢; omega))⟩

def allPairsCell (P : Decor → Decor → Bool) (r c : Nat) : List Decor → Bool
  | [] => true
  | a :: bs =>
    match r with
    | 0 => match bs[c]? with | none => true | some b => P a b
    | r' + 1 => allPairsCell P r' c bs

theorem allPairsRow_of_cells {P : Decor → Decor → Bool} :
    ∀ (r : Nat) (ws : List Decor),
      (∀ c < ws.length - 1 - r, allPairsCell P r c ws = true) → allPairsRow P r ws = true
  | r, [], _ => by cases r <;> rfl
  | 0, a :: bs, h => by
    simp only [allPairsRow, List.all_eq_true]
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hb
    have hcell := h c (by simp only [List.length_cons]; omega)
    simp only [allPairsCell, List.getElem?_eq_getElem hc] at hcell
    exact hcell
  | r + 1, _ :: bs, h =>
    allPairsRow_of_cells r bs (fun c hc => h c (by simp only [List.length_cons]; omega))

def compactNodeHead (_u : Bool) (g : CompactGrid) (t : CompactTable) (k i : Nat) : Bool :=
  let words := (chartAt g t k i).map Prod.fst
  decide words.Nodup && !words.contains (graphGoal g.mask)

def compactNodeRow (u : Bool) (g : CompactGrid) (t : CompactTable) (dom : Domains)
    (specs : PoolSpecs) (perms : Perms) (swAt : Nat → Nat → List Nat) (fuel k i r : Nat) : Bool :=
  let ws := chartAt g t k i
  let words := ws.map Prod.fst
  let pools := extraPoolList u g.mask dom specs (t.picks k i)
  let cov := preCov u ws
  let npools := (pools.map (cacheOnePool u words)).filter (fun p => p.2.1.length ≤ 2)
  let links := linkedCandidates g t perms (k - 1)
  let fb := match fuel with
    | 0 => fun _ _ => false
    | fuel' + 1 => checkNodeRec u (graphGoal g.mask) pools (linkedCandidates g t perms) (swAt k i) fuel'
  allPairsRow (evalPair u (graphGoal g.mask) ws cov npools links (swAt k i) fb k) r ws

def compactNodeCell (u : Bool) (g : CompactGrid) (t : CompactTable) (dom : Domains)
    (specs : PoolSpecs) (perms : Perms) (swAt : Nat → Nat → List Nat) (fuel k i r c : Nat) : Bool :=
  let ws := chartAt g t k i
  let words := ws.map Prod.fst
  let pools := extraPoolList u g.mask dom specs (t.picks k i)
  let cov := preCov u ws
  let npools := (pools.map (cacheOnePool u words)).filter (fun p => p.2.1.length ≤ 2)
  let links := linkedCandidates g t perms (k - 1)
  let fb := match fuel with
    | 0 => fun _ _ => false
    | fuel' + 1 => checkNodeRec u (graphGoal g.mask) pools (linkedCandidates g t perms) (swAt k i) fuel'
  allPairsCell (evalPair u (graphGoal g.mask) ws cov npools links (swAt k i) fb k) r c ws

theorem compactNode_of_rows {u g t dom specs perms swAt fuel k i}
    (hk : k ≠ 0)
    (hhead : compactNodeHead u g t k i = true)
    (hrows : ∀ r < (chartAt g t k i).length - 1, compactNodeRow u g t dom specs perms swAt fuel k i r = true) :
    compactNode u g t dom specs perms swAt fuel k i = true := by
  simp only [compactNodeHead, Bool.and_eq_true, Bool.not_eq_true'] at hhead
  simp only [compactNode, Bool.and_eq_true]
  refine ⟨hhead.1, ?_⟩
  cases fuel with
  | zero =>
    unfold checkNodeRec checkNodeStep
    simp only [hhead.2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hk]
    exact allPairs_of_rows _ hrows
  | succ fuel' =>
    unfold checkNodeRec checkNodeStep
    simp only [hhead.2, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hk]
    exact allPairs_of_rows _ hrows

theorem compactNodeRow_of_cells {u g t dom specs perms swAt fuel k i r}
    (hcells : ∀ c < (chartAt g t k i).length - 1 - r, compactNodeCell u g t dom specs perms swAt fuel k i r c = true) :
    compactNodeRow u g t dom specs perms swAt fuel k i r = true :=
  allPairsRow_of_cells r _ hcells

def chartBlock (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && chartBlock test start n
theorem chartBlock_one {test : Nat → Bool} {i : Nat} (h : test i = true) :
    chartBlock test i 1 = true := by
  simp [chartBlock, h]
theorem chartBlock_at {test start n} (ok : chartBlock test start n = true) (i) (a : start ≤ i) (b : i < start+n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [chartBlock,Bool.and_eq_true] at ok
    by_cases h : i=start+n
    · simpa only [h] using ok.1
    · exact ih ok.2 (by omega)
theorem chartBlock_join {test start a b} (left : chartBlock test start a = true) (right : chartBlock test (start+a) b = true) :
    chartBlock test start (a+b) = true := by
  induction b with
  | zero => simpa using left
  | succ b ih =>
    simp only [chartBlock,Bool.and_eq_true] at right
    simp only [Nat.add_succ,chartBlock,Bool.and_eq_true]
    exact ⟨by change test (start + (a+b)) = true; rw [← Nat.add_assoc]; exact right.1, ih right.2⟩
theorem chartBlock_join_eq {test : Nat → Bool} {start a b p2 n : Nat}
    (hp : start + a = p2) (hn : a + b = n)
    (left : chartBlock test start a = true) (right : chartBlock test p2 b = true) :
    chartBlock test start n = true := by
  subst hp; subst hn; exact chartBlock_join left right
theorem compactHalves {test : Nat → Bool} {start n : Nat}
    (first : chartBlock test start (n / 2) = true) (last : chartBlock test (start + n / 2) (n - n / 2) = true) :
    chartBlock test start n = true := by
  have eq : n / 2 + (n - n / 2) = n := by omega
  simpa only [eq] using chartBlock_join first last

theorem compactAll {u g t dom specs perms swAt fuel}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice u (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (blocks : ∀ k ≤ g.top, chartBlock (compactNode u g t dom specs perms swAt fuel k) 0 (t.count k) = true) :
    ∀ k ≤ g.top, ∀ i < t.count k, Impossible u (graphGoal g.mask) k (wordsAt g t k i).toFinset := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk i hi
    exact compactNode_sound pairs valid autos (fun k' hk' => ih k' hk' (by omega))
      (chartBlock_at (blocks k hk) i (by omega) (by simpa using hi))

theorem compactPairs {g : CompactGrid}
    (yes : liftGoal g.mask g.pos = BitVec.allOnes 128) (no : liftGoal g.mask g.neg = 0) :
    properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg) := by
  intro i; constructor
  · rw [bit_liftGoal,yes,BitVec.getLsbD_allOnes]; exact decide_eq_true i.isLt
  · rw [bit_liftGoal,no]; simp

abbrev SliceSpec := Nat × Nat × Nat × Nat × Nat × Nat × Nat
def specDomain (s : SliceSpec) : Sig × Nat := (subcube s.1 s.2.1, s.2.2.2.2.2.1)
def certifiesSlice (m : Nat) (earlier : List (Nat × Nat)) (s : SliceSpec) : Bool :=
  let (z,o,q,support,hints,L,base) := s
  ((q == 0 && base == 0) || earlier.contains (q,base)) &&
    ((z == m-q && o == 0 && L == base && zeroSliceOK m q) || mixedColumnOK m z o q support hints L base)
theorem certifiesSlice_sound {u m earlier s}
    (prior : ∀ e ∈ earlier, Lower u (vars e.1) (graphGoal e.1) e.2)
    (ok : certifiesSlice m earlier s = true) : Slice u (vars m) (graphGoal m) (specDomain s).1 (specDomain s).2 := by
  obtain ⟨z,o,q,support,hints,L,base⟩ := s
  simp only [certifiesSlice,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  have lower : Lower u (vars q) (graphGoal q) base := by
    rcases ok.1 with ⟨rfl,rfl⟩ | he; exact mixedBaseZero; exact prior (q,base) he
  rcases ok.2 with ⟨⟨⟨rfl,rfl⟩,rfl⟩,h⟩ | h; exact zeroSlice_sound h lower; exact mixedColumn_sound lower h
theorem compactDomains_valid {u m earlier specs ds}
    (prior : ∀ e ∈ earlier, Lower u (vars e.1) (graphGoal e.1) e.2)
    (ok : List.all specs (certifiesSlice m earlier) = true)
    (matchDs : (specs.map specDomain).toArray = ds) : ∀ d ∈ ds, Slice u (vars m) (graphGoal m) d.1 d.2 := by
  subst ds; intro d hd; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hd)
  exact certifiesSlice_sound prior (List.all_eq_true.mp ok _ hs)
theorem compactAutos_valid {T : Sig} {ps : Perms}
    (ok : ps.toList.all (fun p => autoOK T (p.map swapRows).reverse) = true) :
    ∀ p ∈ ps, autoOK T (p.map swapRows).reverse = true := by
  intro p hp; exact List.all_eq_true.mp ok _ (Array.mem_toList_iff.mpr hp)

theorem compactRoot {u g t dom specs perms swAt fuel}
    (pairs : properPairs (graphGoal g.mask) (asRow g.pos) (asRow g.neg))
    (valid : ∀ d ∈ dom, Slice u (vars g.mask) (graphGoal g.mask) d.1 d.2)
    (autos : ∀ p ∈ perms, autoOK (graphGoal g.mask) (p.map swapRows).reverse = true)
    (blocks : ∀ k ≤ g.top, chartBlock (compactNode u g t dom specs perms swAt fuel k) 0 (t.count k) = true)
    (existsRoot : 0 < t.count g.top)
    (root : wordsAt g t g.top 0 = vars g.mask) :
    Impossible u (graphGoal g.mask) g.top (vars g.mask).toFinset := by
  rw [←root]; exact compactAll pairs valid autos blocks _ (Nat.le_refl _) 0 existsRoot

def readCompactBits (table : Nat → Nat) (start width : Nat) : Nat :=
  let i := start / 4096; let j := start % 4096; let low := table i >>> j
  let result := if j + width ≤ 4096 then low else low ||| (table (i+1) <<< (4096-j))
  result &&& ((1 <<< width)-1)

def readCompactIDs (table : Nat → Nat) (start width : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => readCompactBits table start width :: readCompactIDs table (start + width) width n

def readPal (w : Nat → Nat) (fo uo ow ew no iw pw i : Nat) : List Nat :=
  let ui := readCompactBits w (no + iw * i) iw
  let v := readCompactBits w (uo + ew * ui) ew
  let n := v >>> ow
  readCompactIDs w (fo + pw * (v &&& ((1 <<< ow) - 1))) pw n

def countZeros16 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => if v &&& 1 == 1 then 0 else 1 + countZeros16 n (v >>> 1)

def readUnaryBuf (w : Nat → Nat) (pos : Nat) : Nat → Nat × Nat
  | 0 => (0, pos)
  | fuel+1 =>
    let v := readCompactBits w pos 16
    if v == 0 then
      let (q, p') := readUnaryBuf w (pos + 16) fuel
      (16 + q, p')
    else
      let z := countZeros16 16 v
      (z, pos + z + 1)

def readRiceDeltaIDs (w : Nat → Nat) (rk pos prev : Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let (q, p1) := readUnaryBuf w pos 64
    let r := readCompactBits w p1 rk
    let cur := prev + ((q <<< rk) + r)
    cur :: readRiceDeltaIDs w rk (p1 + rk) (cur + 1) n

def readPalRice (w : Nat → Nat) (fo uo ow ew no iw rk i : Nat) : List Nat :=
  let ui := readCompactBits w (no + iw * i) iw
  let v := readCompactBits w (uo + ew * ui) ew
  let n := v >>> ow
  readRiceDeltaIDs w rk (fo + (v &&& ((1 <<< ow) - 1))) 0 n

def lookupCHD (w : Nat → Nat) (doff soff B S db cb sb tm i : Nat) : List Nat :=
  let d := readCompactBits w (doff + db * (i % B)) db
  let off := (i / B + d) % S
  let v := readCompactBits w (soff + sb * off) sb
  if v >>> cb == (i / 104729) % tm then [v &&& ((1 <<< cb) - 1)] else []

def readPoolSpec (w : Nat → Nat) (off count pid : Nat) : Option PoolSpec :=
  if pid < count then
    let v := readCompactBits w (off + 32 * pid) 32
    let dom := v &&& 1023
    let len := (v >>> 10) &&& 3
    let c1 := ((v >>> 12) &&& 3, (v >>> 14) &&& 15, (v >>> 18) &&& 15)
    let c2 := ((v >>> 22) &&& 3, (v >>> 24) &&& 15, (v >>> 28) &&& 15)
    some (dom, if len == 0 then [] else if len == 1 then [c1] else [c1, c2])
  else none

def idPerms : Perms := #[[]]
def emptyList2 (_ _ : Nat) : List Nat := []

theorem noNotReuse {gates : List Gate} (fit : ∀ g ∈ gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (h : ∀ g ∈ gates, g.op ≠ GateOp.not) :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg; obtain ⟨ops,arity⟩ := fit g hg; refine ⟨?_,arity⟩
  rcases ops with a | b | c; exact Or.inl a; exact Or.inr b; exact (h g hg c).elim

def sp145 : Nat → Bits
  | 0 => BitVec.ofNat 128 0xffffffffffffffffffffffffffffffdd
  | 4 => BitVec.ofNat 128 0xffffffffffffffffffffffffffffffbb
  | 7 => BitVec.ofNat 128 0x66
  | _ => 0
def sq145 : Nat → Bits
  | 0 => BitVec.ofNat 128 0x48
  | 4 => BitVec.ofNat 128 0x30
  | 7 => BitVec.ofNat 128 0x6
  | _ => 0
def pm145 : Perms := ([[], [116], [64], [112, 64], [64, 112], [112]] : List (List Nat)).toArray
def ss145 : List SliceSpec := []
def dom145 : Domains := (ss145.map specDomain).toArray
def w145 : Nat → Nat
  | 0 => 0x7
  | _ => 0
def ps145 : PoolSpecs := readPoolSpec w145 0 0
def cnt145 (k : Nat) : Nat := match k with
  | 3 => 1
  | _ => 0
def lv145 (k i : Nat) : Nat := match k with
  | 3 => readCompactBits w145 (0+3*i) 3
  | _ => 0
def g145 : CompactGrid := (145,3,sp145,sq145)
def t145 : CompactTable := (cnt145,(fun _ _ => 0),lv145,emptyList2,emptyList2)
def chk145 (k : Nat) := compactNode true g145 t145 dom145 ps145 pm145 emptyList2 0 k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound145 : Lower true (vars 145) (graphGoal 145) 4 := by
  refine plain_low (hints := 4) (by decide +kernel) ?_
  apply compactRoot (g := g145) (t := t145) (dom := dom145) (specs := ps145) (perms := pm145) (swAt := emptyList2) (fuel := 0)
  · exact compactPairs (g := g145) (by decide +kernel) (by decide +kernel)
  · apply compactDomains_valid (earlier := []) (specs := ss145)
    · simp
    · decide +kernel
    · rfl
  · exact compactAutos_valid (by decide +kernel)
  · intro k hk; change k ≤ 3 at hk; interval_cases k <;> decide +kernel
  · decide +kernel
  · rfl

theorem bound146 : Lower true (vars 146) (graphGoal 146) 4 :=
  carry_of (swaps := [16]) (by decide +kernel) bound145

theorem bound193 : Lower true (vars 193) (graphGoal 193) 4 :=
  carry_of (swaps := [100, 84]) (by decide +kernel) bound145

theorem bound196 : Lower true (vars 196) (graphGoal 196) 4 :=
  carry_of (swaps := [100, 84, 32, 16]) (by decide +kernel) bound145

theorem bound147 : Lower true (vars 147) (graphGoal 147) 5 :=
  liftMask_sound (hints := 68) (by decide +kernel) bound146

theorem bound149 : Lower true (vars 149) (graphGoal 149) 5 :=
  liftMask_sound (hints := 1796) (by decide +kernel) bound145

theorem bound150 : Lower true (vars 150) (graphGoal 150) 5 :=
  carry_of (swaps := [16]) (by decide +kernel) bound149

theorem bound195 : Lower true (vars 195) (graphGoal 195) 5 :=
  carry_of (swaps := [100, 84, 33]) (by decide +kernel) bound149

theorem bound197 : Lower true (vars 197) (graphGoal 197) 5 :=
  carry_of (swaps := [100, 84, 33]) (by decide +kernel) bound147

theorem bound198 : Lower true (vars 198) (graphGoal 198) 5 :=
  carry_of (swaps := [100, 84, 32, 16]) (by decide +kernel) bound149

theorem bound210 : Lower true (vars 210) (graphGoal 210) 5 :=
  carry_of (swaps := [98, 82, 50, 16]) (by decide +kernel) bound149

theorem bound212 : Lower true (vars 212) (graphGoal 212) 5 :=
  carry_of (swaps := [100, 66, 82, 32, 48, 16]) (by decide +kernel) bound149

theorem bound151 : Lower true (vars 151) (graphGoal 151) 6 :=
  liftMask_sound (hints := 1860) (by decide +kernel) bound150

def sp211 : Nat → Bits
  | 0 => BitVec.ofNat 128 0xfffffffffffffffffffffffffffc16ad
  | 1 => BitVec.ofNat 128 0x791a
  | 4 => BitVec.ofNat 128 0xfffffffffffffffffffffffffffde037
  | 6 => BitVec.ofNat 128 0x270c8
  | 7 => BitVec.ofNat 128 0x38f40
  | _ => 0
def sq211 : Nat → Bits
  | 0 => BitVec.ofNat 128 0x12a0
  | 1 => BitVec.ofNat 128 0x5118
  | 4 => BitVec.ofNat 128 0xa006
  | 6 => BitVec.ofNat 128 0x26008
  | 7 => BitVec.ofNat 128 0x10c40
  | _ => 0
def pm211 : Perms := ([[], [97, 64]] : List (List Nat)).toArray
def ss211 : List SliceSpec := [(1,0,210,0,0,5,5),(16,0,195,0,0,5,5)]
def dom211 : Domains := (ss211.map specDomain).toArray
def w211 : Nat → Nat
  | 0 => 0x1210500042025901210028082e040c000a020e04440442024321030002202351f45f0000000100000000
  | _ => 0
def ps211 : PoolSpecs := readPoolSpec w211 0 2
def cnt211 (k : Nat) : Nat := match k with
  | 6 => 1
  | _ => 0
def lv211 (k i : Nat) : Nat := match k with
  | 6 => readCompactBits w211 (64+5*i) 5
  | _ => 0
def pid211 (k i : Nat) : List Nat := match k with
  | 6 => readPal w211 69 71 2 4 75 1 1 i
  | _ => []
def swW211 (idx : Nat) : Nat := readCompactBits w211 (88+49*idx) 49
def sw211 (k i : Nat) : List Nat := match k with
  | 6 => (readPalRice w211 76 81 3 6 87 1 0 i).map swW211
  | _ => []
def g211 : CompactGrid := (211,6,sp211,sq211)
def t211 : CompactTable := (cnt211,(fun _ _ => 0),lv211,pid211,emptyList2)
def chk211 (k : Nat) := compactNode true g211 t211 dom211 ps211 pm211 sw211 0 k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound211 : Lower true (vars 211) (graphGoal 211) 7 := by
  refine plain_low (hints := 68) (by decide +kernel) ?_
  apply compactRoot (g := g211) (t := t211) (dom := dom211) (specs := ps211) (perms := pm211) (swAt := sw211) (fuel := 0)
  · exact compactPairs (g := g211) (by decide +kernel) (by decide +kernel)
  · apply compactDomains_valid (earlier := [(210,5),(195,5)]) (specs := ss211)
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl
      · exact bound210
      · exact bound195
    · decide +kernel
    · rfl
  · exact compactAutos_valid (by decide +kernel)
  · intro k hk; change k ≤ 6 at hk; interval_cases k <;> decide +kernel
  · decide +kernel
  · rfl

def sp214 : Nat → Bits
  | 1 => BitVec.ofNat 128 0xfffffffffffffffffffffffff3a436db
  | 2 => BitVec.ofNat 128 0xc36b1c
  | 4 => BitVec.ofNat 128 0xfffffffffffffffffffffffff82e64ab
  | 6 => BitVec.ofNat 128 0x516c714
  | 7 => BitVec.ofNat 128 0xfd99860
  | _ => 0
def sq214 : Nat → Bits
  | 1 => BitVec.ofNat 128 0x5c43290
  | 2 => BitVec.ofNat 128 0x8e22b08
  | 4 => BitVec.ofNat 128 0x82a440a
  | 6 => BitVec.ofNat 128 0x5144414
  | 7 => BitVec.ofNat 128 0x18060
  | _ => 0
def pm214 : Perms := ([[], [98], [100, 33], [97, 65, 33], [65], [98, 65], [66, 33, 97], [66, 97]] : List (List Nat)).toArray
def ss214 : List SliceSpec := [(2,0,212,0,0,5,5),(16,0,198,0,0,5,5),(64,0,150,0,0,5,5),(4,0,210,0,0,5,5),(68,0,146,0,0,4,4),(18,0,196,0,0,4,4)]
def dom214 : Domains := (ss214.map specDomain).toArray
def w214 : Nat → Nat
  | 0 => 0x184a4842101219454144080c0c841402128296420a0018505b0888088101818644044080c0c109010840486191811020303210500042025c08480044044800021220a09147ff31149dfc038a4ecf18c29b94600c425c75e0324c080490a288806c37fa8bffffe40240210780bf81dc05901107f81891090ad20fa0c1811f489e1f0881b0365fb77effe4a1c80ca24808a44200a4420480420000000010000000400000002000000050000000300000000
  | _ => 0
def ps214 : PoolSpecs := readPoolSpec w214 0 6
def cnt214 (k : Nat) : Nat := match k with
  | 5 => 5
  | 6 => 3
  | 7 => 1
  | _ => 0
def pth214 (k i : Nat) : Nat := match k with
  | 5 => readCompactBits w214 (192+24*i) 24
  | 6 => readCompactBits w214 (559+12*i) 12
  | _ => 0
def lv214 (k i : Nat) : Nat := match k with
  | 5 => readCompactBits w214 (312+7*i) 7
  | 6 => readCompactBits w214 (595+6*i) 6
  | 7 => readCompactBits w214 (853+5*i) 5
  | _ => 0
def pid214 (k i : Nat) : List Nat := match k with
  | 6 => readPal w214 613 616 1 2 620 1 3 i
  | 7 => readPalRice w214 858 863 3 6 869 1 0 i
  | _ => []
def bkt214 (k i : Nat) : List Nat := match k with
  | 5 => lookupCHD w214 407 416 3 11 3 6 13 127 i
  | 6 => lookupCHD w214 676 697 7 13 3 5 12 127 i
  | _ => []
def swW214 (idx : Nat) : Nat := readCompactBits w214 (870+49*idx) 49
def sw214 (k i : Nat) : List Nat := match k with
  | 5 => (readPalRice w214 347 365 5 8 397 2 0 i).map swW214
  | 6 => (readPalRice w214 623 643 5 9 670 2 0 i).map swW214
  | _ => []
def g214 : CompactGrid := (214,7,sp214,sq214)
def t214 : CompactTable := (cnt214,pth214,lv214,pid214,bkt214)
def chk214 (k : Nat) := compactNode true g214 t214 dom214 ps214 pm214 sw214 0 k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound214 : Lower true (vars 214) (graphGoal 214) 8 := by
  refine plain_low (hints := 302057024) (by decide +kernel) ?_
  apply compactRoot (g := g214) (t := t214) (dom := dom214) (specs := ps214) (perms := pm214) (swAt := sw214) (fuel := 0)
  · exact compactPairs (g := g214) (by decide +kernel) (by decide +kernel)
  · apply compactDomains_valid (earlier := [(212,5),(198,5),(150,5),(210,5),(146,4),(196,4)]) (specs := ss214)
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl
      · exact bound212
      · exact bound198
      · exact bound150
      · exact bound210
      · exact bound146
      · exact bound196
    · decide +kernel
    · rfl
  · exact compactAutos_valid (by decide +kernel)
  · intro k hk; change k ≤ 7 at hk; interval_cases k <;> decide +kernel
  · decide +kernel
  · rfl

theorem bound199 : Lower true (vars 199) (graphGoal 199) 6 :=
  carry_of (swaps := [100, 84, 33]) (by decide +kernel) bound151

theorem bound213 : Lower true (vars 213) (graphGoal 213) 7 :=
  carry_of (swaps := [100, 33]) (by decide +kernel) bound211

def sp215 : Nat → Bits
  | 0 => BitVec.ofNat 128 0xffffffffffa1076a1400247c60051aad
  | 1 => BitVec.ofNat 128 0x241005a01e03b3b083e44a
  | 2 => BitVec.ofNat 128 0x5aeab24400c882807c6130
  | 4 => BitVec.ofNat 128 0xffffffffffb81304fb3db401f3ce20e7
  | 6 => BitVec.ofNat 128 0x4fe0fb8bc03d1e0ccb4318
  | 7 => BitVec.ofNat 128 0x17cc017ffbd3e00f309c00
  | _ => 0
def sq215 : Nat → Bits
  | 0 => BitVec.ofNat 128 0x2107621400207460050a80
  | 1 => BitVec.ofNat 128 0x41010200201e6e0814448
  | 2 => BitVec.ofNat 128 0x205604400c88290642120
  | 4 => BitVec.ofNat 128 0x40200088b4dc00114a2026
  | 6 => BitVec.ofNat 128 0x8b01401a61508048a4018
  | 7 => BitVec.ofNat 128 0x104001020800000a109000
  | _ => 0
def pm215 : Perms := ([[], [100, 33]] : List (List Nat)).toArray
def ss215 : List SliceSpec := [(1,0,214,0,0,8,8),(4,0,211,0,0,7,7),(2,0,213,0,0,7,7),(64,0,151,0,0,6,6),(16,0,199,0,0,6,6),(66,0,149,0,0,5,5),(20,0,195,0,0,5,5),(68,0,147,0,0,5,5),(18,0,197,0,0,5,5),(17,0,198,0,0,5,5),(70,0,145,0,0,4,4),(22,0,193,0,0,4,4)]
def dom215 : Domains := (ss215.map specDomain).toArray
def w215 : Nat → Nat
  | 0 => 0x8784302111061800001c07c867625186fd7b0040a8831d92498a240e6c3b5493e3dbe40606fca72641bf0690c48385714184b5e222223c3ddd3a2383754330622222e2ca2862226420ae6ca8a51c5a96928e4c4a864442024150344c4020482880c718b102f920bae0ad8a25ffffbdffffffed7fbdddedf7bddffffdfffdffffbfffbdfdfefffeffff7dbffdff7fffedfdffffbfefefbfea62651c52451e51c51e62251c52251a52251e60a51a62051a51851a61051a60851a60051a51c41a61441c62a41a62a41a62a41862a41862a41e51a41c51a41a51a41a51a41a62650a61e50a51e50a41e50a51a50a41a50a52640a61e40a51e40a62a40a52240a51a40a50a40a62e30a62630a52630a51e30e50e30a40e30a51a30a50a30b09fc7f1617b0aab406766580ef6f9f5cc40c14a34e00c14a30e14a34830350feb3c5014e00c548356cc98003454d800464cb800524498004654f8002654f80000000009435518002650e80056d0d8005610d8005350d800465478002654780036d078003650780056d0580054505800515058001694d80056c85800514858000014e4000014d4000014f4000014c400000000080010e4000010d400000000050010c4000014740000145400000000070010740000105400000c74000000000300000004000c54000000000b0000000a0000000600085400000000020000000100000000
  | 1 => 0x42018081c8414021282940001414a0240a82a28068487908280061416e040c001a121d490d08145057808280030103c08480145054c809080140416420a0008404aa82a28028083c08480044044e022200240426404440060207042404210121524342011011c0a080a040607020600050107022202210121908180011011b3ff1f128bc5b35260ce2e8edae5f0801c3a7e76f587aae441f3f0f2e9fc1fc0590c95c47517ce1fc1f805b5fc11080600006601dc000400cba798765432104d13c49a8591f6b26715a54963662312021570048c040cc360b7d5028110671fafeab83f00095604d686ed20f606c5507ee5d4c3b2a19085cf7832b64cc85ade99629b4566c8ac93318a012f61d056431c743046450454db93b44457578d5a5064a394e0e882a2bfffffffffffffffffffffffff9471469461471069061079429439029038c28c288212b7f00cd34109e12252a5e2592f696705a7e6526dd887c31be16a3ca91937cbda5e2d8a9225e9445891d51728dd8a31624aa671d5a5405de454fa09867f006002b35d4ef76495d670df897f014d58d3f1e06d41b67439fa541c5571e7f0029c3017d0e4e6180107dc305400804108906304e90150af181ddf37a06b5a06717b56859ca30780ae6b16a48107314831040039ea4aca4251718a1c286006f146f331d1682ae352422890827b139999c4c46582269111068429111
  | 2 => 0x302060014505709050084a0a58444044080c0ca0b0a0140417091908120213a10300022023908180015051e840c000a020f020600054146a584840021210000428214542a0a8a00c040e505450060206a48684030103c25242108090c840c0028a0ae4206000d090f05090028a0a9c243
  | _ => 0
def ps215 : PoolSpecs := readPoolSpec w215 0 47
def cnt215 (k : Nat) : Nat := match k with
  | 5 => 1
  | 6 => 3
  | 7 => 44
  | 8 => 14
  | 9 => 1
  | _ => 0
def pth215 (k i : Nat) : Nat := match k with
  | 5 => readCompactBits w215 (1504+48*i) 48
  | 6 => readCompactBits w215 (1588+36*i) 36
  | 7 => readCompactBits w215 (1823+24*i) 24
  | 8 => readCompactBits w215 (5581+12*i) 12
  | _ => 0
def lv215 (k i : Nat) : Nat := match k with
  | 5 => readCompactBits w215 (1552+10*i) 10
  | 6 => readCompactBits w215 (1696+9*i) 9
  | 7 => readCompactBits w215 (2879+8*i) 8
  | 8 => readCompactBits w215 (5749+7*i) 7
  | 9 => readCompactBits w215 (7165+6*i) 6
  | _ => 0
def pid215 (k i : Nat) : List Nat := match k with
  | 7 => [2] ++ readPal w215 3231 3381 5 8 3509 4 6 i
  | 8 => [0,1,2,4,5,8,9] ++ readPalRice w215 5847 6077 8 11 6231 4 3 i
  | 9 => readPalRice w215 7171 7174 2 4 7178 1 0 i
  | _ => []
def bkt215 (k i : Nat) : List Nat := match k with
  | 5 => lookupCHD w215 1562 1564 2 3 1 1 8 127 i
  | 6 => lookupCHD w215 1771 1773 2 5 1 3 10 127 i
  | 7 => lookupCHD w215 4640 4755 23 59 5 7 14 127 i
  | 8 => lookupCHD w215 6732 6817 17 29 5 5 12 127 i
  | _ => []
def swW215 (idx : Nat) : Nat := readCompactBits w215 (7179+49*idx) 49
def sw215 (k i : Nat) : List Nat := match k with
  | 6 => (readPalRice w215 1723 1752 5 8 1768 1 2 i).map swW215
  | 7 => (readPalRice w215 3685 4017 9 13 4420 5 2 i).map swW215 ++ [423324861759619,317771745468451,423350634061993,180897647304739,422798728691977,423350631956617,184899013608583]
  | 8 => (readPalRice w215 6287 6520 8 12 6676 4 1 i).map swW215 ++ [317771745468451,423324861759619,180897647304739,184899013345411,423350631956617,286027711316257,316805914755331,422798728691977]
  | _ => []
def g215 : CompactGrid := (215,9,sp215,sq215)
def t215 : CompactTable := (cnt215,pth215,lv215,pid215,bkt215)
def chk215 (k : Nat) := compactNode true g215 t215 dom215 ps215 pm215 sw215 1 k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem domains215 : ∀ d ∈ dom215, Slice true (vars 215) (graphGoal 215) d.1 d.2 := by
  apply compactDomains_valid (earlier := [(214,8),(211,7),(213,7),(151,6),(199,6),(149,5),(195,5),(147,5),(197,5),(198,5),(145,4),(193,4)]) (specs := ss215)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bound214
    · exact bound211
    · exact bound213
    · exact bound151
    · exact bound199
    · exact bound149
    · exact bound195
    · exact bound147
    · exact bound197
    · exact bound198
    · exact bound145
    · exact bound193
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pairs215 : properPairs (graphGoal 215) (asRow sp215) (asRow sq215) :=
  compactPairs (g := g215) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem autos215 : ∀ p ∈ pm215, autoOK (graphGoal 215) (p.map swapRows).reverse = true :=
  compactAutos_valid (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k5p0 : chartBlock (chk215 5) 0 1 = true := by decide +kernel
theorem lev215k5 : chartBlock (chk215 5) 0 1 = true := c215k5p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k6p0 : chartBlock (chk215 6) 0 3 = true := by decide +kernel
theorem lev215k6 : chartBlock (chk215 6) 0 3 = true := c215k6p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k7p0 : chartBlock (chk215 7) 0 22 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k7p1 : chartBlock (chk215 7) 22 22 = true := by decide +kernel
theorem lev215k7 : chartBlock (chk215 7) 0 44 = true := compactHalves c215k7p0 c215k7p1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k8p0 : chartBlock (chk215 8) 0 14 = true := by decide +kernel
theorem lev215k8 : chartBlock (chk215 8) 0 14 = true := c215k8p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem c215k9p0 : chartBlock (chk215 9) 0 1 = true := by decide +kernel
theorem lev215k9 : chartBlock (chk215 9) 0 1 = true := c215k9p0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem excluded215 : Impossible true (graphGoal 215) 9 (vars 215).toFinset := by
  apply compactRoot (g := g215) (t := t215) (dom := dom215) (specs := ps215) (perms := pm215) (swAt := sw215) (fuel := 1) pairs215 domains215 autos215
  · intro k hk
    change k ≤ 9 at hk
    interval_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact lev215k5
    · exact lev215k6
    · exact lev215k7
    · exact lev215k8
    · exact lev215k9
  · decide +kernel
  · rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bound215 : Lower true (vars 215) (graphGoal 215) 10 :=
  plain_low (hints := 1604) (by decide +kernel) excluded215

theorem bound247 : Lower true (vars 247) (graphGoal 247) 11 :=
  liftMask_sound (hints := 1348) (by decide +kernel) bound215

theorem bound255 : Lower true (vars 255) (graphGoal 255) 12 :=
  liftMask_sound (hints := 25924) (by decide +kernel) bound247

namespace Final

def target8 (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def witnessCirc : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [6, 16]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [18, 17]⟩], 19⟩

lemma witnessBasis : ∀ g ∈ witnessCirc.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witnessCirc, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witnessFanIn : PEqualNP.MetaComplexity.FanInTwo witnessCirc := by
  intro g hg
  obtain ⟨hop, hlen⟩ := witnessBasis g hg
  refine ⟨?_, hlen⟩
  rcases hop with h | h <;> simp [h]

lemma witnessSize : witnessCirc.gates.length = 12 := rfl

def sample8 (r : Row) (i : Fin 8) : Bool := bit r (inputs.getD i.val zero)
lemma sampled8 (r : Row) : List.ofFn (sample8 r) = inputs.map (bit r) := by
  rw [← input_list, List.map_ofFn]; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma table8 : ∀ r : Row, bit r (graphGoal 255) = target8 (sample8 r) := by decide +kernel

lemma eval8 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates inputs).getD i zero) = (C.wires (List.ofFn (sample8 r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled8]; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma witnessExec : (execute witnessCirc.gates inputs).getD witnessCirc.output zero = graphGoal 255 := by
  decide +kernel

lemma witnessCorrect (x : Fin 8 → Bool) : witnessCirc.eval (List.ofFn x) = target8 x := by
  let r : Row := (BitVec.ofBoolListLE (List.ofFn x)).toFin.cast (by simp)
  have hx : sample8 r = x := by
    funext i
    rw [sample8, input_coords]
    change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD i.val = x i
    simp only [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [i.isLt]
  rw [← hx]
  have h1 := (eval8 witnessCirc witnessFanIn witnessCirc.output r).symm
  rw [witnessExec] at h1
  exact h1.trans (table8 r)

lemma fullProper : proper (graphGoal 255) := proper_of _ (by decide +kernel)

lemma fullLower : Lower true inputs (graphGoal 255) 12 := bound255

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma binaryLower (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target8 x) :
    12 ≤ C.gates.countP (fun g => !isNot g) := by
  have goalEq : (execute C.gates inputs).getD C.output zero = graphGoal 255 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (eval8 C legal C.output r).trans ((computes (sample8 r)).trans (table8 r).symm)
  have out := get_rep (u := true) (execute C.gates inputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 (graphGoal 255) = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates inputs legal (by simp) fullProper
    (out.resolve_right (fun h => h fullProper))
  have ns : inputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have steps := list_run run S.toList (Finset.nodup_toList _) (by simp)
  have supply0 : supply true (inputs.map observe) (S.toList.map observe) := by
    intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper fullProper)
    steps (inputs.map observe) Reach.start supply0
  have hq := fullLower q bank built hit
  omega

lemma replace (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x) = target8 x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x) = target8 x := by
  classical
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates, o, noNotReuse fit mono, Nat.le_refl _, correct⟩
  push Not at mono
  obtain ⟨g, hg, hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot, hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg; simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using fit g hg
  have lower := binaryLower (Circuit.mk gates o) legal correct
  change 12 ≤ gates.countP (fun g => !isNot g) at lower
  exact ⟨witnessCirc.gates, witnessCirc.output, witnessBasis,
    (by simpa only [witnessSize] using (show 12 ≤ gates.length by omega)), witnessCorrect⟩

end Final
end PEqualNP.Outside.L_meta_117003

theorem PEqualNP.Outside.L_meta_117003 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _oneNot correct
  exact PEqualNP.Outside.L_meta_117003.Final.replace gates o fit correct
