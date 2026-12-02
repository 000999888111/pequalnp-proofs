import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128445__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xbbbb33ffbbbb33ffbbbb33ffbbbb33ffbbbb33ffbbbb33ffbbbb33ffbbbb33ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x1111111133ff33ff1111111133ff33ff1111111133ff33ff1111111133ff33ff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf5f5f5f50fff0ffff5f5f5f50fff0ffff5f5f5f50fff0ffff5f5f5f50fff0fff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf3f3f3f303ff03fff3f3f3f303ff03fff3f3f3f303ff03fff3f3f3f303ff03ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff5f5afaffffffffff5f5afaffffffffff5f5afaffffffffff5f5afafffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xafaf0fffafaf0fffafaf0fffafaf0fffafaf0fffafaf0fffafaf0fffafaf0fff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xbbbb1111bbbbffffbbbb1111bbbbffffbbbb1111bbbbffffbbbb1111bbbbffff
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf3f3f3f30303fffff3f3f3f30303fffff3f3f3f30303fffff3f3f3f30303ffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xabab03ffabab03ffabab03ffabab03ffabab03ffabab03ffabab03ffabab03ff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf1f1f1f103ff03fff1f1f1f103ff03fff1f1f1f103ff03fff1f1f1f103ff03ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfbfbf1f1ababfffffbfbf1f1ababfffffbfbf1f1ababfffffbfbf1f1ababffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbbb1111bbbb33ffbbbb1111bbbb33ffbbbb1111bbbb33ffbbbb1111bbbb33ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffff5f5afaf0ffffffff5f5afaf0ffffffff5f5afaf0ffffffff5f5afaf0fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf3f3f3f3030303fff3f3f3f3030303fff3f3f3f3030303fff3f3f3f3030303ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfbfbf1f1abab03fffbfbf1f1abab03fffbfbf1f1abab03fffbfbf1f1abab03ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(10, 2), (18, 2), (11, 3), (10, 8), (11, 9), (11, 27), (18, 16), (18, 19), (26, 24), (26, 27)]
def r1sG : List Nat := [10, 18, 11, 10, 11, 11, 18, 18, 26, 26]
def r2sG : List Nat := [2, 2, 3, 8, 9, 27, 16, 19, 24, 27]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [12142057226754]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0b3dffc34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8338a9eb4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(33, 1), (10, 2), (34, 2), (11, 3), (35, 3), (10, 8), (11, 9), (41, 9), (33, 32), (34, 32), (41, 40), (42, 40)]
def r1sG : List Nat := [33, 10, 34, 11, 35, 10, 11, 41, 33, 34, 41, 42]
def r2sG : List Nat := [1, 2, 2, 3, 3, 8, 9, 9, 32, 32, 40, 40]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf95ceaa7e5d9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00ce001e0d9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(33, 1), (12, 4), (13, 5), (12, 8), (13, 9), (41, 9), (12, 44), (13, 45), (33, 32), (33, 37), (41, 40), (41, 45)]
def r1sG : List Nat := [33, 12, 13, 12, 13, 41, 12, 13, 33, 33, 41, 41]
def r2sG : List Nat := [1, 4, 5, 8, 9, 9, 44, 45, 32, 37, 40, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb33dabf4
  | 4, 0 => 0x90d2d7508ccd959580b37b3d6d6501a2452e8215
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000ce222000022220c0c00000c0f3330000000088880000000330000003300c8c80000000303000003030
  | 0, 1 => 0x333300003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x4206484064406744265442034
  | 5, 0, 0 => 0x42064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x301fb5f21f21f21cfef210de
  | 0, 1 => 0xfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x307ab5539fc0a80cf8ac0ac6
  | 0, 1 => 0xff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(10, 2), (34, 2), (12, 4), (14, 6), (10, 8), (12, 8), (12, 44), (14, 46), (34, 32), (34, 38), (42, 40), (42, 46)]
def r1sG : List Nat := [10, 34, 12, 14, 10, 12, 12, 14, 34, 34, 42, 42]
def r2sG : List Nat := [2, 2, 4, 6, 8, 8, 44, 46, 32, 38, 40, 46]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527343618]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69bcb7b41a528307633677dc1a
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1555400015402a8000002a80000000005555aaaa0000000141400001414222200002222005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7514cd14a8c46884
  | 5, 0, 0 => 0x7514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffcfd0fdf020ecf9b302
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0cf003ffc0acca8b30f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(33, 1), (20, 4), (20, 16), (20, 21), (20, 52), (33, 32), (33, 37), (33, 49)]
def r1sG : List Nat := [33, 20, 20, 20, 20, 33, 33, 33]
def r2sG : List Nat := [1, 4, 16, 21, 52, 32, 37, 49]
def mpG : Nat := 0xff
def pool6G : List Nat := [36425953444865]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 8
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9736108a585c042a531db19e4b506e33447c45c430c22fcb2f79f19622d1617b
  | 5, 0 => 0x9c09c6a7531db19e4e565e094b506e33327f83aa218c661015d5e500
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00033000000000000c000c000c000c22002200220022cc00cc000000033000000330000440044004400443000300030003
  | 0, 1 => 0x3300330030003088000000880003200320022002200000000cc00cf3003000330030c0000000c000022002200220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x251b432c5432544254b43a944325847654432104
  | 5, 0, 0 => 0x325945032544e325450254b43254053a25453254d5
  | 6, 0, 0 => 0x32544
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff001ee1e11e1ee1
  | 0, 1 => 0xff00e11e1e1ee1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc905ac9f09c36a5
  | 0, 1 => 0xfa88d90fde18c8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_51 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

def isoMv_54 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_29

namespace S_47
def pairsG : List (Nat × Nat) := [(33, 1), (10, 2), (34, 2), (11, 3), (35, 3), (12, 4), (13, 5), (14, 6), (15, 7), (10, 8), (12, 8), (11, 9), (13, 9), (41, 9), (12, 44), (13, 45), (14, 46), (15, 47), (33, 32), (34, 32), (33, 37), (34, 38), (35, 39), (41, 40), (42, 40), (41, 45), (42, 46), (43, 47)]
def r1sG : List Nat := [33, 10, 34, 11, 35, 12, 13, 14, 15, 10, 12, 11, 13, 41, 12, 13, 14, 15, 33, 34, 33, 34, 35, 41, 42, 41, 42, 43]
def r2sG : List Nat := [1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 9, 9, 44, 45, 46, 47, 32, 32, 37, 38, 39, 40, 40, 45, 46, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 24
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x35cba1
  | 4, 0 => 0xdb8797e8c56d93c270ac062a295a3a651f54e86e
  | 5, 0 => 0xf47f6ff5f2898410ec21ea69e951ac40e14790c3bda4b1c1b2f0e612b124032daa98da92a611253785850d467c1ba1ea7167d63b6f9af3566ecdfdf56ce020e06b133dfb6716144b546b4505323fab0b3125dd2b25ef70e40534535604ac06ac
  | 6, 0 => 0xe9475e4dddfd62dfd975ad84cec1e1d5ccf4fef0bcaa8a54a7be4e76a2db35a47f3856a21f8672b607f2e62c05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000ccccfcfc0000fcfcffff00000000ff000000ff00fefe0000ccccfefe00000000fc000000fc00f0f00000f0f0
  | 0, 1 => 0xff00000000ffff00000000ff00fefe0000fefefcfc0000fc00aaaa0000aaaaffff0000ff00fafa00000000
  | 0, 2 => 0x50500000505ff0000000000ffff000000ff00ff000000ff0f0f00000f0ffafa0000fafaaaaa0000fffff0f00000f000
  | 0, 3 => 0xfff00000fff0ffff0000f0f0030300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x2b02042ac0a44a0074208c04290604
  | 5, 0, 0 => 0x2980aa290c05396a501d4a03aa8e529d53a296403d14a60814a43aa6e5248077294075354a401e2a52200754960752940753d407539aa5230c05
  | 5, 0, 1 => 0x2900ac290078b95253014a5200f754d80752a4075395253aa6a92c8075
  | 6, 0, 0 => 0x494803a980501d5450100753940521d5350149201d4ba200ea6290075518a4b00ea629007539809280ea501486029725200ea6
  | 7, 0, 0 => 0x5200ea5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd6b0b9ed6bdffeffc2015f83ffeafff2b9fffc2015d03dfea003d5e0
  | 0, 1 => 0x3dfea003dfeafffffffd6bdffead6b959fffffffad42011
  | 0, 2 => 0x5280206f802000ffc201507c0015ffc2a1fad7fdf9ad7fffb003d5e0
  | 0, 3 => 0xf83ffeaffff5f52942001
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc63019ee73c1fefffc000f83fe00e73c19ee73c000e03c000e73c1e0
  | 0, 1 => 0x1ff0003fff0003e00e73f9ffe73c000a52b959ffffe00e73c000
  | 0, 2 => 0x18c0606f83c000fffc1ff07c01ff18c3e1fe73f9f9a52bfffe73c000
  | 0, 3 => 0xff3ffe0fffc1e018c3e01
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 35
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x17c5df35
  | 5, 0 => 0xf4a9f5c1ec5e1b31e9bee8a2e7d665d6dd229a27d22b5c18cfe76057bbd3fe5bb4166494a835d8cba3ae23709b5d59889a3f85aa999076a398fa57c1823f9d0e7fec207767dfd0b4666ea14b605f724c600da1ef58b675d3542ec0784cf6d8ee497af4c93b576e7938108ef92de72b081e84921819fcdcbd16539e7e137fdc2e0f49110e0d7c2e2902b33bc6
  | 6, 0 => 0xec19ac9ce2354b11db303c9fd37ae575d0d157b6cb56f506b610816d983672418151f4be7bde9db26bca2ef067219c70578aea2549b826cb3f42ac8c3c6da0a33c08d0233b576e792c66de4114f99a1c14de6d040bf0396e058fe465058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1020001c20400018408006488000000002001922040002840000070800004110200000002001044000003080410c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xba4d39cb393a83a73965318276543121
  | 5, 1 => 0x8c7
  | 6, 0 => 0xd88d8dd88d88d8ddd8388383
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(33, 1), (18, 2), (34, 2), (35, 3), (20, 4), (22, 6), (18, 16), (20, 16), (18, 19), (20, 21), (20, 52), (22, 23), (22, 54), (33, 32), (34, 32), (33, 37), (33, 49), (34, 38), (35, 39), (35, 51), (50, 48), (50, 51), (50, 54)]
def r1sG : List Nat := [33, 18, 34, 35, 20, 22, 18, 20, 18, 20, 20, 22, 22, 33, 34, 33, 33, 34, 35, 35, 50, 50, 50]
def r2sG : List Nat := [1, 2, 2, 3, 4, 6, 16, 16, 19, 21, 52, 23, 54, 32, 32, 37, 49, 38, 39, 51, 48, 51, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38633600057857]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 3
  | 5 => 40
  | 6 => 62
  | 7 => 9
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x658828e14a973ae61e463aae
  | 5, 0 => 0xf75bdc30e6ee2ca4d406fb6cd384820abe0790e0b59fecdda457dc309f87de599b3d07e69b22d4419242c5158cf3d8088bb810a08bb771f78b9d3e52875267df8056d83d740e9ec56ac6a260641ab4a7601e2a46540c4f1f518c533e4d851dbd48458b0147406f374639deba4596788c3e4624382f2488cc29f2a074235fe80f22b257691ec068cf1b0ce9d91a5b5eb71690b7c91417e0180fbb1d040928218b
  | 6, 0 => 0xe540dfadbe4f6e8cbde63789bb2ae187a52812d9a1394aaca0a32fcd990c6155941ee1eb928aab738fd40b788b412338856379f18092c7077e36a1b87dac210e7cb2619479ebcb4579d197a072c2b7ec6a05bd78697e1bb968c866b26793abb4602887c15f214d135c4907235a3bd4ed59d1959f59a155e64e45fa3b4e181c2540c6c3393c61b9213c505ec43c111c86379e153f2e91394b2c7c9cd62693b26c26930a9225905e7a1e286fb21db2c3561bda94ab1bc853511b71fea3186a9eb3157048001485fba713a671bc12c3ee3b128b312f1171435f10aca41e0ffabc5e0e2d2d670ba0f6eb09e256f409c8234f0843af1800d1709f
  | 7, 0 => 0xbef1a836ba2e0454963660d18c58126467d0cec2236d2b7b2352f7d61249c6e8003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000fffe00fe00000000fe000000fe0000ff0000000000fff000f000f000f0cc00cc00cc00ccaa00aa00aa00aa0000ff00ff0000
  | 0, 1 => 0xff000000ff0000fc00fc00fc00fcf000f000ff00ff00000000ff00ffff00ff00ff0000ff000000000000aa00aa00aa0000f000ff00000000
  | 0, 2 => 0xee00ee00ee00eefe00fe00cc00ccfe00fe00fe00fe0f000f000f000ff000f000f000fff000f000f00000ff00ff00000000aa00aa00a800a8
  | 0, 3 => 0xffff00f000ff00f0fa000000fa0000ff00ee00ff00eeee000000ee0000ff00ff000000ff0000ff00000000ff00ee00000000
  | 0, 4 => 0xff00fc00ff00fcfc000000fc000011001100110011ee00ee00ee0000f100f100f100f1cc00cc00cc00ff0000ff00ff00ff0f000f000f0000
  | 0, 5 => 0xf000ff00f000ffaa00ff00aa00ffff00ff00aa00aaff00ff00ee00ee00000000550055ff000000aa00000100010001000155005500550055
  | 0, 6 => 0xaa00aa00ff00ffff000000ff00ffff00aa00aa00aaff00ff00f000f005000500050005ff000000f00000ff00aa00ff00aafa00fa00fa00fa
  | 0, 7 => 0xfc00fc00000000ff00ff00fa00fa000000000f000ffa00fa00000000ff00ff00ff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1850c1410308140c20404
  | 5, 0, 0 => 0x45e74205517036c154450d7054b2835c1568308165583c35c1544f58305515450c15081507314f48204c544f4c20551482047544f383414f38d04c52ca0c225480c20475
  | 5, 0, 1 => 0x44f06551510c1947544f38d05513c390153c80c2054f5c150c50d704731515c1507544f8c3055114e0c1544f38325513c388152c308185513c206052830817d513d20895
  | 5, 0, 2 => 0x442a141d51543047544f089514ba83081544f0c1a54b2830a85467983054f0c194c5
  | 6, 0, 0 => 0x44f3a60c162d13c3089645e3c30a864713ce0c164700c2047646f0c2047644f0c2b81645c3c35c1644f2830a864430811d9600f0d704c5b513ce0c160113d705450110d70475b113c35c1644f0c206b6
  | 6, 0, 1 => 0x2d13c35c162cf283081678f0c204c645e0c2047645e3f008164763c3081644a0c2047644fa8308164753c3081644f3830476d2d3c30816471283081644f0c207360113c3065544fc83081644f0d70656
  | 6, 0, 2 => 0xf0c2a0c54710c2047644fe4308160113c2a1450110c2a0753cd0c204c644f38304c60113d50c1544f0c2a07644f5435c16e113c3081600b283081544f0c2dc1644f0c205f644f5700c16d113c30a86
  | 6, 0, 3 => 0x2d10c204762d13c30a86d8f0c204c644f0c206160030811cc544f3bc0c1644f2835c16ed13c308163c30811cc644f0c2059644f08150762ed3c3081644f0c207a6d110c20476
  | 7, 0, 0 => 0x45e3c3081644f283081644fc0308160113c35c152d13c308160113c205450110c2047544f0c204764713c30816
  | 8, 0, 0 => 0x113c30815
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc01bff803780ff9700000003d61f965b86d0048fffff
  | 0, 1 => 0xe03fe5f97ff800ff9001ff2ffffffc000006d0048fe00d
  | 0, 2 => 0xfff2dfffe5bffffffffe14f003d60007ac3ff0068da009
  | 0, 3 => 0x1c07fc800f587fffffe032c5ff80347f006ffe00d
  | 0, 4 => 0xfcbffdc07fc8003487ff96f003d61f965b87ffffffe14f
  | 0, 5 => 0x1ffd7a3f8037ff006fff96f003fe5c0000000000725ff6
  | 0, 6 => 0x1b7ff7c07fcbed004fffebde4828dc07ac3edffd8dbeb9
  | 0, 7 => 0x7e400cfffd7a0005086d004ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdc07fbe500348f8079143f8d3c61b864b96c58486ebc0
  | 0, 1 => 0xf23f81ba7cfa34fff800bffffff81e450016c58046f400
  | 0, 2 => 0xdf365fbe74bb7cf9fb961cf8d3c7f1a7803ffa002d8b08
  | 0, 3 => 0x7ffe7fc348f807f9fefd23601ffd0fc370007f9400
  | 0, 4 => 0xff3ffda07c00832686f9b00adfde1b864fc375ffb961c0
  | 0, 5 => 0x8dfc7ebfacfffff84ffff2f0001ede47c00830605274f6
  | 0, 6 => 0x5b17ffe47fffecf84fffe3020c18de47803ecfe4ef9f39
  | 0, 7 => 0x6e9400fffe7200073f7ca007fffc9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 58
  | 6 => 97
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4e43a9bea623ca5e5fad4d7e59b5ebbd44682d9d2af9be4cad0e089bffcbb83bf0963b6bbc0772cb7486a6ba5e2e6eb94cf060b8c5812648851a3e1841473ba79ed0b5279e67d3778cc0df2783c4791750fb80c7481377f746703da743163206d6cc14564abcd316060f6be6046c319595aa6a7579ceba052e9da264fe2d2b44752c6274307efb442edbc0f418c2a683cf1e2553a5add39356a32e5308d60882dc0d5a325b22e8924c591ba236d2b7b235e529a2352f7d621c92a14192493dd1635af2f15f2d63e14aae80710f1d9f410d7a64f109eab7a1061f8f80f31ae2c0c8ccfdc08a2a958
  | 6, 0 => 0x732590316edab9be6ec086196ddf7d246cf22bba6beba3996b56a6106b454bb36adaf0ae688ac3ec68111a2b64ee17b563f25c0d60769a715f12804e57227ddb56baafed567cb6dc531f1314511544f247cf14f8479e5ac5416dcc4a3e5066413d08c2323c7becc639f23b4437b716ff32abd2bd326207383135faf82f7892332aa13bac2a78abc326f831bc25dd97ca25cd91e9235e529a231ed2f321ce839f2182bb76216887d11cddcc081b3fc826183709d6176ca1a01617511115f3423f14a6b23413d1ffbe13c0a56112bc9db91249c6e81085cab80fe011240efe92320e50dca6066ea6de03de457102faf5b5023080a901e5f44700d5415c00804d26
  | 6, 1 => 0xe5b18cb7d891550bd3806238d33b93bac5095a34b437223baaabda57a912d827a82ef62ba6a2efcea5e2e6eba3c9ec139661eed3965315f2954c8cce91f62c1390aa02728f028b4c8dfb50e08c5f2bff8a68fb87863cd9078603f16f84d010b8811e803b802b286e7fb17ead7df95a5e7cd87af27cab8c4a7a374195783eeb3e765aec5e
  | 7, 0 => 0xede69525bf98b147a5e2e6eba3f876e69661eed344608fe22932dee32659db2811927a610ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a202000384040020880b240a2010100c4028d0088040046881000021000000a2000001840400010808000e1000000c200020388040c011008080a2010001c2040010440000000000000510200188202c932080600649008000210200000004000284000c071008380a20100082204000284080c0510080000001
  | 1 => 0x4088080085101001902020030440400648808000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4c61c734349140f34d18e00d3012c42892071851000c2040
  | 5, 1 => 0x4c671b34c28e682640200600347517593195514
  | 6, 0 => 0x9211e37875e25a01de3c75598421c681f1d700d3de5dd347
  | 6, 1 => 0x79680d36518d34054034720734d5e35567878071c71cd015
  | 6, 2 => 0x1e11c750701e8008161cd3548164cf00279d01581534d4d6
  | 6, 3 => 0x3
  | 7, 0 => 0xd000007000000347
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 40 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 40 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(33, 1), (10, 2), (18, 2), (34, 2), (11, 3), (35, 3), (10, 8), (11, 9), (41, 9), (11, 27), (18, 16), (18, 19), (26, 24), (26, 27), (33, 32), (34, 32), (33, 49), (35, 51), (41, 40), (42, 40), (41, 57), (43, 59), (50, 48), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [33, 10, 18, 34, 11, 35, 10, 11, 41, 11, 18, 18, 26, 26, 33, 34, 33, 35, 41, 42, 41, 43, 50, 50, 58, 58]
def r2sG : List Nat := [1, 2, 2, 2, 3, 3, 8, 9, 9, 27, 16, 19, 24, 27, 32, 32, 49, 51, 40, 40, 57, 59, 48, 51, 56, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 29
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5cbc67e8
  | 4, 0 => 0xf2c82874e7383928ce90fc128e7a510d33898c88255b84c31110512e
  | 5, 0 => 0xf9565e14ec490353e7dd75cec9f14586c62be9b5c6162c0fbe055dc8bc6de6cbbb78fa15b93be7d5a71c11baa576a76f85cbb5408587c492801570617a2f5a5a797e9de3656394445bf39d3a533c5b155247928d44c40fa43dbfdf0837bc70d83428d8c331a80ded2f4793971c2b91e0104d9148
  | 6, 0 => 0xe4fac21bcf7e460ebc640ccdbc5f363ea967b5099d544d899374a8b27d6da2187d43f9b46ecbae435bafac8c3d56226338da78c0104786800d6ebd47059a46bb
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f00f0f0f0f0c0c0c00c0c0c0c0c0c0c0cf0f0f0f0f0f0000a0a0a0a0a0a0a0af0f00000f0f0000c0c0c0c0c0c0c00a0a0a0a0a0a0000
  | 0, 1 => 0x505050505050505303030303030303c0c0c000c0c0c00f0f0f0f00000000f0f0f0f0f000f00a0a0a0a08080808f0f0f0f0c0c0c0cc0c0c0c0c000c00
  | 0, 2 => 0xf0000000f0000000000f000f000000000000f0ff030f030f030f03f0f0f000f0f0f000000f0f00000f0f00000000f0f0f0ff000f000f000f00
  | 0, 3 => 0xf0f0c0c0f0f0c0cf0f0f0f0a0a0a0af0f0a0a0f0f0a0ae0e0e0e0e0e0e0e808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x588a04608234588aa4489034388a04308a34208234
  | 5, 0, 0 => 0x20a0372b0451d945028eaac150a35988a38ab05028156c28e4ac9886e5814728aad822bd5828154ab488a356406e928a057c558283dcac115a35
  | 5, 0, 1 => 0x4140af560a19c29c8228d56c10dcac1506e564c457a9d8228d58228eea280dd15608a81a916228d5902be4a4140a05
  | 6, 0, 0 => 0x32051c940c140af560a051e19828146f66705028d92c140a36db05028d99a140a3602d8228d402814715030501b95828146e60105028d48c140a3660a1928d80c988a35
  | 7, 0, 0 => 0xc140a35
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffaafbfbfffd2d0dd0ec7c03c04faafbf8374121
  | 0, 1 => 0xf22f138154101fa0fb5bffc129fffcfec3743b1fffffffeab2fa
  | 0, 2 => 0xf00a4000c040000b4b3d73d3ff0ff583fc3fb000fb5b3c33d2
  | 0, 3 => 0x3eabefefff0ee7f77fb5ffffffc2202b0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff03ffea00a88a8fbfffe00accaec7f33e00a88a802b32a00
  | 0, 1 => 0x53351395dd5c1a88a803ffc000fffcf02b32a30fffa8faa22200
  | 0, 2 => 0x300fc000c3f00007ff7df7c1ffcff000cc1ff000ffff3c33c0
  | 0, 3 => 0x3f33e3efffaec7f33fb1accaefea22a30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 34
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe4d9e50a
  | 5, 0 => 0xf0dd32cce3c4be77e1adeda6ddc13115dd0d473ddb92a81cd92a199ecc833fdfcc317199baebfd49a828d88c944c7ddc8e23c449795292f66b7ed9ce670f24d1670c46a4641c84cb5862d81751cc3901518fca974d507cb849ce25c849a5ccad480b13b738c9eb16358da44b2f725ec1287b72fb207e66fa12a67e2d0f0260ba0ed2da210c6a4ba3
  | 6, 0 => 0xff8168a2ff13f26aebb17d13df9b2bafdd329d31bb341e12b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf30f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000610002100c910041100000020e1000000100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x87311165180120817363311351432011
  | 5, 1 => 0x20
  | 6, 0 => 0x1110030100033000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(33, 1), (12, 4), (20, 4), (13, 5), (12, 8), (13, 9), (41, 9), (12, 44), (13, 29), (13, 45), (20, 16), (20, 21), (20, 52), (28, 24), (28, 29), (28, 60), (33, 32), (33, 37), (33, 49), (41, 40), (41, 45), (41, 57)]
def r1sG : List Nat := [33, 12, 20, 13, 12, 13, 41, 12, 13, 13, 20, 20, 20, 28, 28, 28, 33, 33, 33, 41, 41, 41]
def r2sG : List Nat := [1, 4, 4, 5, 8, 9, 9, 44, 29, 45, 16, 21, 52, 24, 29, 60, 32, 37, 49, 40, 45, 57]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 19
  | 5 => 184
  | 6 => 167
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7a2b905f6cc1d38de40b583d7bd3cf3c76bbefbaafbc76a9fabfd519e536ffe8d21a1268b5b86098757f86b71bcb51f5f0d5bd35407ae5f4e3e81273141d5202bac3f9c09e6f563083cb532
  | 5, 0 => 0x57f6541e5758fe55564fd5f6558cbd415507004654a84f8e53b285e752949776527527805204394e50b2909e4b61ddbb48bba2e04712da5744afdd2a44512c724270c9c241e4b66340da7a23401ff2cd3c4ce0553bafebb73a24ad3d3957224336ff55bb365f3c8635da45f235566f1d3505778d34ca5bbe324fbdff31e8ee42317af41c3159427d2f7217c02d455dd7288ac71027afc8812444db1023b78a99234b39ad22cd16db217ebc012119b7321dfaa2761da0f9b11b5d1a511b1e90f11ad106f21a098082129b4c3d123c07f61175b3f60ef22e1c0eb7adf10defeb110d63d7b20c9b83390b48de8b0a105bd409844875058f4a7503f026fd031b2553
  | 5, 1 => 0xb5b7f731b5254638b49478f4b430110db2b38b90b04c152aafc994ecaf589e78ad783bc8acee8b2cabe1ec29ab44b9d2a68a230ba4ea823fa3107a7ba2bb1664a1f2c1eba1941133a166ae8ca144ef18a107fdd49d7c73a79cf060489ba60e379b49b8c9999edab597e650a69628286694a121dd926eeed391485c5190e9ab999056c20c8eae150d8e800e5a8df3fafb8d676e348b5b8609860f258f849f463d7dab303e7d5789437d104b187c1b39f17517cdda74e2469474b91d2268d008a6687157ee6770ca3065df823065661b2f6419671361ee216d600fef4e5e406de65d9b48db5cf348025ce70ddc5c6734a35b98b2ba5b3990b659136e6d58c70047
  | 5, 2 => 0xfe5a55e6fc7d30fefc7626e0fbf11d9ffb6b020efa6c9fa0f99c2468f5af62e7f2d541e5f1be7355f16f3739edd15c7eed6f2358ec8ab5a5e9e879f0e9ab8079e8004a91e7bacac7e6de1d96e6cf64a1e670b3e9e61dbf77e587f24fe5670cf4e4fbdef0e3db9710e3c28daedfe1c04edd78e61bdc339289da99496dda87ff13d8bce03ad788b13ed404dd53d318c2a0d2931018d046be94c9d65a45c9cb5459c9c2e9b8c87a9341c7ee7fe2c7a15f78c330a410c32b28cbc2f3be63c29f156cc22096d2c17fbc9ac12042a6c0942f47bc255142bc0c1004bbfaae96b90ec94b
  | 6, 0 => 0x651a294264fbdfd96496f22961c1332d5ee01e1c5e540abd5d91ecdf5791265b562b84ff55796df94dfe21e24d41b2eb4c06e7864b29f2c94abf1a164a9ddf6a49ef23e7499f19ae494068f6449fb97144099ede43bf601d438ca306437d8b7f43008fa741b06599412fc6e540a3b3863e64798d3e0a75e93bfb07063848117737bbfe1836c334983537f89934e41ba731a0703c3159427d2f78dfcd2eeccc6e2e2278742de2902e2dbb72532d3836de2c9b71eb2c3cc1332c0bb75d2962e93a28f2ca8b236752912308a1d922023a5521232dd1207b33cc1a404ce9195f743018558c0a121598db1135381f0ff49f000e5b602608f8b3900112603d00006513
  | 6, 1 => 0xd210ff83ce9245e3ccb48c12c72d62cfc41f274ac3e55a68bfbe005bba1d8ec7b79a6cebb70e598cb6caffc3b67a6c83b61bbbcbb4d3ee5bb447dafcb0b46aecac64fa5cabd57362a9fceee3a6e0c42ea6821376a5e25b97a5b82e9ea02439fb9e755e2c9dbc80f79cd1aaf79ad404d69a0f4b3799574d2198cb39c298c15e1497d04698974433398fcb14e88f735cf98f647bb78e9c273e8e1013df8b84ec7a8b2efece8af95795848fb5f983cd2fa28268ca7381ff879c81d6f8c07f6599de7dffc10e7df1c1a47d1812c87d0dd7437c14e9957778d37b744bcd4e70235e056fdb83b86c6881536b3e973e6a00ee9669393e0e66fc82f56682e66266096fec
  | 6, 2 => 0xff18b6cdfdf10938fc3f9204f908b37af71871dff6b9c127f68c5e80f64c7153f62dadc8f3ab496ff34c98b7f256cf10f2500e80f204cb47f1da522cf0bb3d21eedada71ee343dd0ed5c34eaed448ad2eb4d7ffeeaf3f0adeaadceb4e3e94d9de3cdf8a1e1c2782ee122cf0de0679819dff51e1cdf966d64df41321cde67d8a8dab5d8dfd8d4ca31d7f91da1d5faf238d5012384d4547410d378c9f4
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2cc9e836fc57e2f84c50133acc2a4578bb9bca21db0ed7073a323d1d6938a2981788d0285782e51cd390efd9136487f011acbddc71944d73e1010b7e4
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c080c0c0c003333000033330000c0c0c0c0c0c0c001111111111111111cccccccc00000003333303033330000c0c0c000c0c0c002222222222222222
  | 0, 1 => 0xcccc0000ccc000030303030300030008888888888888802222222222220000484848484848484b300330033003300c8c8c8c888880003030303030303030
  | 0, 2 => 0x8888888844444444303030303030333cccccccc000000c3333000030300000ccccccccc0c0c00303030300000000000000000cccccccf232000032320000
  | 0, 3 => 0x888888888888cccc3030303030303030000cccc0000cccc00000000000003344444444444400033333333303030308484848484848487030303003030303
  | 0, 4 => 0x8888888888888083333333333333300888888888c8c8c8f300330333003303c4c4c4c4444444462222222202020200000000000cc00cf333333333003300
  | 0, 5 => 0x8888888800000000000000032323232c8c8c8c8c8c8c8cb2323232000000008080808080808080000000003030303ccccccccccc0ccc0000003300000033
  | 0, 6 => 0xcccccccc44444445111111100000000cccccc0ccccccc0e222020222220202cc88cc88cc88cc03232323222222222cc88cc88cc00cc03030303020202020
  | 0, 7 => 0xcccccc00c0c0c003302330233023302ccccccc0ccccccc333333000000000004040404444444471313131313131314040404040404040011001100330033
  | 0, 8 => 0x8888880088888801111111111113333cc0ccc0ccc0ccc0f030302030303020cccccccc0c0c0c0c303030300000000cccccc00cccccc03333333333033303
  | 0, 9 => 0x40404040404040733033303300330088888888888088833331111333311110000000000c000c3300330033033303c8c8c8c8c0c0c0c3333332233333322
  | 0, 10 => 0xcccccccc8888888b333332200000000c080c080c000c003333333300000033000000c0000000c3333333033333300cccc0000cccc00cf333332233333300
  | 0, 11 => 0xc000c00cc00cf232320032323200cc04cc04cc04cc0400033330000303000000c0c0000cccf333303033333030c0c0c0c0c0c00001111111110101010
  | 0, 12 => 0xc8c80000c8c80000000111111118c8c8c8c8c8c8c8c2020202020202020c0c0c0c0ccc0ccc303033303030333cccccccccccc0003333333301010101
  | 0, 13 => 0xcccc8888cccc0003303330333003300ccc0ccc0ccc0cc03333333320202020ccccc0c0ccccc000000000033333300cccc4444cccc0001111111113131313
  | 0, 14 => 0x8888808088888083333303033003000cccccccccc88cc8a222222222002200c8c8c8c8c800c803131313130303030cccc0000cccc0c0d313131313131313
  | 0, 15 => 0xccccc8c8ccccc8c8000000000003333cccc8080cccc8083333222233332222000000008888888b333030333330303cc44cc44cc00cc03333010133330101
  | 1, 0 => 0x3333333333333030c0c08080c0c08080000030300000303cccccccccccc888b33333333232323200000000c0c0c0c0000111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3060016415060800403140e00413061200406050011403020500403060500403100e004030f0e0040306050d40306050c403060a0b4060a09084030607004030605044030201004
  | 4, 0, 1 => 0x3060a194060a18004060a08174
  | 5, 0, 0 => 0x306001e28503060a08275260306080c503060a082550306240800503060a2308503140a08225030608042150306001e215200306041e503060a081f50a08041d1150a001e1d115030608001c503060a081b51a060a12045
  | 5, 0, 1 => 0x306080038503060a0822537060a083650335060800503060a0834526030605005030633080c503060a321e5033108001d5060a08302f5060a08002e5060a2d2c2b5060a12002a5260306080d5030608042852903060e005
  | 5, 0, 2 => 0x410608041154106001e115060a080c115400306001e5033f06080050306080500503063e001e5033d0601005263c06080052008001d11503060a083b5030608010451a03060e005030601001e503060a3a3950a100800115
  | 5, 0, 3 => 0xa2c08001d503064a08005060a2c082b5140a0800115030a2d2b1d5060a2d2b11503060a492b50348060847503060a08465030645041e51a060a122250341064400503062d0e00543060a00425030a08221d5060a0822115
  | 5, 0, 4 => 0x6450800115540306080050352020800503060800535035206080051a140a12005035106080050350060800503060a2b4f503064e080452606080011503064e001e503063308005200306084d503414c08045030608004b5
  | 5, 0, 5 => 0x41062c080050341060500503063108045030631001e50341062d2b500030605004035a0a59005034106080d503060a08585570a082f1d50341060822556410608005030a041e1d503060855005060a041e115034508001d5
  | 5, 0, 6 => 0x200308041d5200608041152003001e1d503065e080052006001e115030a1008045030a10001e503065d08005030a08005c5060a08122251a0a12001d5060a08120c557060a080c5030a08005b503080e001d506080e00115
  | 5, 0, 7 => 0x574106082f503060a656450306080063520030f0800503410208005030608006250608002811503060a221e5034106041e561060a3208503060a0c1e5033506001e503060a341e560060a08005030608005f50308001d215
  | 5, 0, 8 => 0x608010011526030608045260306001e5030608006a503690a08045060a2c0804503060a08685060a2c001e540030608005030a080067503140a0804503140a001e503063e0800503061201005060a082f665030a32081d5
  | 5, 0, 9 => 0x3020a001e503066e001e5200306080d56103060500503060a2d30520030608225060800116a503414c08005200306080c5030601002b50306450804503066d080056c060a082f51a410612005036b060800520031008005
  | 5, 0, 10 => 0x75030608745034e08001d50341063208520030605005200314080052003062d2b50306730800503060a7204557060a2f1e51303060800503710a080050345001e1d50645001e11503060a2d70503020a08045576f060a085
  | 5, 0, 11 => 0xa2c10080050306080e0450306790804503060e001e5030a2d102b503780a0800503060a2d77503760608005
  | 6, 0, 0 => 0x61035a0a0800600200308001d5002006080011561060a081200603060a00041e66157060a0800603060a08007b603060a08043961a0341060800603060a08041e60341060800116000306310800503410608002f603060a001e64603060a2d002b6037a060a08006
  | 6, 0, 1 => 0x6103060a001e6034106080047603060a08043661a060a081200603060a001e4260003060a08225000341060804500034106001e5030a0812001d60003060a080c557037c060a086060a0800117b657030a08001d657060a08001160341062d0800657060a08002f6
  | 6, 0, 2 => 0x26030608005030a08002b1d6060a08002b11600060a2c0800503060a080411603060a08007e6035a060a0804603060a001e116035a060a001e60003060a2d2b503060a082f04603060a002f1e620030608001e6036f060a08006037d060a080066103060a08046
  | 6, 0, 3 => 0x3060a3208006570341060800661200306080060003060a041e503060a2d0804603060a2d001e629200306080060302060a0800675200306080060003064508005200306080004626034106080067c060a08001161a03060a08046037c060a082b61a03060a001e6
  | 6, 0, 4 => 0x37a060a001e6000306080e00503060a65001e603060a08008061a035a060a006201a0306080064303060a001e6037f060a0800620035a060800603060a3a0800603060a08006660057060a082f53703060a080460003020a08005034106081200603060a08002a6
  | 6, 0, 5 => 0x5703060a080465703060a001e6035a060a2d00603484106080060003060800215002003060804500200306001e5000a08001d1152003062d0800603060a0800646001a060a1200503064508001e66103060a080c603410608002b66c03060a08006034c060a08006
  | 6, 0, 6 => 0x26200306080068303060a080061a03140a08006030a08001e1d6060a08001e1168203060a080060003060a320850341060800286266103060800603060a0800816000306080028503060a0800396030a2d100800603060a081204603060a12001e61a03060a08226
  | 6, 0, 7 => 0x3060a0830006200306080074661060a080011603060a085900620570306080060041060800115060a2d2c080060341060801006037c060a08046037c060a001e60003060801005030a0800041d6060a08000411603060a082b04603060a002b1e6060a080011816
  | 6, 0, 8 => 0x20037c0608006033d41060800603060a080084620030608002b6200306080e0061a030a08001d61a060a080011603410608001e60003064e0800503060a0800706030a08001d1165a060a0800116030a08002f1d65703060a2d08603060a082f2b600030645001e5
  | 6, 0, 9 => 0x4303060a0800600060a001e115030a2d08001d6060a2d080011603060a490800603060a088500603060a2d082b6200306080021603060a0800226034106080004603060a08007761a03060a002b603060a08000c603413c060800603060a3a080463703060a08006
  | 6, 0, 10 => 0x3060a0865006034c060a0804603060a08004f68603060a0800600030a08041d500060a080411500030a001e1d5
  | 7, 0, 0 => 0x3060a2d080061a03060a0800603060a0800116035a060a0800603060a08002f66103060a08006000341060800503060a080004603060a08001e600030a08001d500060a0800115037c060a0800603060a08002b603060a08120065703060a080060020030608005
  | 7, 0, 1 => 0x3060a080450003060a001e5
  | 8, 0, 0 => 0x3060a08005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fef80fc0403fef80fc96fc01040fc0403fefbf0369
  | 0, 1 => 0x3f0100e3bafc0da7f0041fff35f8e3fafc01040ffbe
  | 0, 2 => 0xfff35ff0041fc01040fc04fffffc0000003fef80fc04
  | 0, 3 => 0xfc0feff0041fc0fec0000003f013fffff000ca000000
  | 0, 4 => 0xfc0da7ffffffc0da7fe3fb03f25bf0369007013fe3fb
  | 0, 5 => 0xfc01040ffbefffffff0041000ca000000fffffc70001
  | 0, 6 => 0xfff35c00000fffffff0041ff8feff0369ff8fec00328
  | 0, 7 => 0xe3fffbfe3fbe3fffb8004003f2580ffbe03f25801c04
  | 0, 8 => 0xe00da00ffbeff8fec0ffbefc0107f0041e3fffbfe3fb
  | 0, 9 => 0x38e3fafc0da40fc960070138e3fafffffffffff
  | 0, 10 => 0xfc0da7f0041038eebf00410000038fffe03f013fffff
  | 0, 11 => 0x1c70178fffee38febf03fbfc0fec0ffbe03f0100fc96
  | 0, 12 => 0xfc0fec0fc96fc0da7f0041fc7117f0041fff117f0041
  | 0, 13 => 0xfff117fe3fbe3fffbf036903fef80ffbe03f0100fc96
  | 0, 14 => 0xca00e3baff8feff0369ff8fec0ffbe03f013ffcd7
  | 0, 15 => 0xfffffc003ba03fcb3fff6d000ca3ffc45e38fe80fc04
  | 1, 0 => 0x3fffff03fcb3f0041fffdb7fffff03fef800092
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4b6e024fd004b6e009b496fe4a036ff80436e0364b69
  | 0, 1 => 0x93e4012d380d92d8364b0092439f8e3f0db6e012db8e
  | 0, 2 => 0xd8985ad247ffe4a3a4d900ff6e012928001b5fe4d900
  | 0, 3 => 0xd92dfed24716c0bfc0000f26d203fdb8e6dbc612b6f1
  | 0, 4 => 0xd92c23ffff0d9bde79e3f16eda5b64b0800303fff3f0
  | 0, 5 => 0xd808000496fdb6fbf69280492c2002471ffeff83000f
  | 0, 6 => 0xfeda5899080f7ffc644961fbafc36dbe9fb8fc12db88
  | 0, 7 => 0xf36e03ce3f1fbfffbc9280249059bff9e02421811c0f
  | 0, 8 => 0xd12d809b4fff79fc52db88fedbc6d0000f3ffc3ff7f1
  | 0, 9 => 0x249043af3f0d92da2dfd9600203b8e7f1db6e3befff9
  | 0, 10 => 0xff6fa7e92804b0e03f928f08003befff093f43fefff0
  | 0, 11 => 0x14303f4dbe0e79fc1b028e2401ff6ff8e4b6e0099086
  | 0, 12 => 0x480bbc02416fdbde640061b4b1fef247ffffe03fb690
  | 0, 13 => 0xdbfc03de3f0ebefc3fdb88dbfe0006d70b7f6009b4f7
  | 0, 14 => 0xd92c236f380ffefe764360db4f81bdb8e93f5c6db4f7
  | 0, 15 => 0xdbffbc0007fdbfc236ff690125a6dfd71e7cfc2dfd10
  | 1, 0 => 0x3fff8e4b6c2090071ffffa7fdbef01243890096
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 135 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 135 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 135 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 135 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 178
  | 6 => 200
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9eb220b6800599ea58ca57065657fd702a7ef4ce17cc7127133115a7
  | 5, 0 => 0x4e486e494e13d6ee4c7910384c1a5f804bbaea064b6fc64f4b24831649ef23e749d658414977a78945816c3d449fb9714455b75a42cf7a7a426b12b74243671b41392adb3ed311113ea08f613e9937c83e46fdb23bea28ae3b8b77f63b35c29d3acd5ffa3aa9af3e394c2e3338c3001138a1b82a3756adab361da4c735b5602535788ad132b0f4842f6a06052de2902e2d75a4bc24a73a9522ec88f5228ca40f204d1a9e1e1038de14db3ea214bf25be147a7c8013de290811defc6011d6d30110a372a810542b001010b7e40d64d728092ea5f508b46d5107fcdf9a07cdde7f067e0ae3062e0e23050d8bc204bacbc502a29839008c8f5c002ddea400007bfd
  | 5, 1 => 0xbc425ffcb8b01893b7ade4e5b74e6f6bb721d186b6c25c0cb5d6409ab50b2ceeb47f198fb0ed7073b02845a4af2c4c1bac5ce297ac5c9811ac4461baaa48019aa71efd5ba692e9fca5b82e9ea4353d8fa25c65aca0ca90869817ff1b94f909f78e4bdbe78e03d37688f189aa88a78b84872e01f08655d116852180377f81ee867df1c1a47c936b097b674cfd79f46cea799998c9788d0285782e51cd7766822173750c13734c16e972d594b5716ca02d7070a0726eaa85556b3550aa6aa80ce86a48090d66fc82f5664165e96634ac31653667d85ffc3f905f70fa2d5d45be945cbf28d25b29552e597bb01857395e0955d90bb555796df950927eaa50442788
  | 5, 2 => 0xffa1cb45fde5870afdc126c9fda7f1d1fd0db40cfc87ad2cfb1eda63f99701bdf902ff5cf4bf56f8f47f4c57f20b3972f15fc29def7a097deca9e150ec30d88beb82f204eb3a1e25e3e339b9e3c1d732e335c3d3e2dcb610e24e2a76d8cf73ebd86beb13d81e6830d7dfd7b4d7644c78d73bf515d6cef520d6600f05d378c9f4d33f8bacd2b01556d1c4b385d0841e41cfa23d38cf2eff93ce676a73caa5cedaca219a70ca19bb7bc6382b7bc5117cbfc46c6283c2cce36ec26e32b6c240d00fc1e21f57bfe7f90a
  | 6, 0 => 0x5636ac86523d81b051b16e514d74c1dd4c65983e4c1a5f804a751f1f48cb8ba9473ecbde4637ada745ab9a4844460e5c4441741444265af943e2c35c43bc545e42e5c3df4294d34c4287132742831b0e419231bb4149bbcb40bda86c3fbc9c7e3b801f05399ca66b393df5b33922758b38c30011367fbd94332976b233054d3b327939dc2dc3c7bc2d299f7e2ae9efc32957a37728938e0125a9ce35243ffb4422b8f4bb2100ebab1ef1044d1c91f8e41c751f171886e889163e719b145db8a313fbf5f7124c7d4711a25b8110b83c470f85a7b30d14f4620b8b0e640afefb0505cb228a0573aab804c36f2003b5e5e901fcf090018aaa500182928b0165ceae
  | 6, 1 => 0xad8e852dac97ef53ac092051ab5134f3a7305970a4d17b18a44567b9a3b1d4eba323d1d6a0ffbe869ff788ff9ed5c8239de7d92b9cfe46fe996a3d37995ce7229852f4fe9816f00696035f1193fd4e97938a2981928b072691ef97289132a11390b5a53b8ef5cb2c8e58c91a8d1646688b14505d8afb7ec6887aeae8857113ac856ec4e784c6062c8201200281a26f4a817645f37c198fe07bac8feb7b80e0d17aa3c06379bff56a77e32820761bee367445d9ac7276daf270587f90704f405f6ed843656d7ea7976d628eb36cb46a0c6921a5eb6877815a67f910586711cf2a6685bbcb653667d864c593d55f3e9b105c2c0a365b9ff6d75b4da48d59e07bb9
  | 6, 2 => 0xf0bdfbf4f09884d1ee3f4a8eee1b43fdee19129ded35f4afed04c123eca9e150e9c8cc3fe7ad1545e72101e6e7146636e708ad03e702f0b4e6a9fc4be68852d7e6804f56e5537acfe4f948cde4c76770e2065f60e02f146adff5a6efdb02d8fadaa42842d857ce59d614e71ed612a0ecd5fe33e3d5b63666d59c4180d1df93b0d1191397cf0e756bcef24d01ce755129cd133ccacc187508cc003137c7d0788ec7902569c771c7d6c5ba9f02c5a62dd3c57e2f84c4440b20c330bf9ac1ca31ebc13e1e8cc0e48d2fc047a1b7be2129a2bcaa5343b750cc4db6ac893fb4e69fc1b4d8ae86b3a11441b2b79cd3b27f1410af7648c1af2a4383aeea3562ae1a988c
  | 6, 3 => 0xfffcab18ff343c92fe6b3c8cfbdcfa7dfb7e49c5fad67edcf24fe464f21735f1
  | 7, 0 => 0xe8865fd0dda09adcd3b21256c7ac3e4dc2be4c71b479dde18cff9f0a6eaa85556921a5eb6888f6dc66c80b75653667d8433ec29130ead9672f8f293226460bbe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192202c50288058a07100800021000000c2000021040082051009040e20142804402850188040040080c00c9201609804029131080404031008000a10082192402000384021062900800000026808240200000004006008000000000208804020032440200629008080a2010101c40206028805a020900410c9200
  | 1 => 0x20880800c510100180202003044040042880800021010010220200100404a2011008004110048082402500388050a071008180e20162804402c50188040005080904022012080c40200310406026210080006101629884020a0388040007080c1081201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1000000
  | 5, 0 => 0x2923094503093cc30c38d28c28b28728c2ca2481c61440c2
  | 5, 1 => 0x28b8a13a01df79d70c29c6db244686099617156315394293
  | 5, 2 => 0x98a20c26288c4c822548a44820c6a428a88628c2a28e4323
  | 5, 3 => 0x18c0dcb1b32ba8aa6518820ca2731c84932222328890c31b
  | 5, 4 => 0x383b0cbe17086ee3891a489c186b402036ac30c2840c2b08
  | 5, 5 => 0xb0a301169c5430cc0830c91b30c
  | 6, 0 => 0x90c90c20a226d8a20cd48221188188224d24288ce1c9f221
  | 6, 1 => 0x3b490a22120a234934a4c873a4887323493232984a20a234
  | 6, 2 => 0x388a6130e26120ea4c28831bd0c308a4823490a22471b308
  | 6, 3 => 0x934e76234939d0a848e24870e3598c908321d48dc690c19f
  | 6, 4 => 0x30c875237d29de1d0c8487dc6c8a4c28c33920ce08d0a934
  | 6, 5 => 0x28e20a1b4324e5c6f4a5c86499cd9b30a2a9848a7822130c
  | 6, 6 => 0x329ca984a208
  | 7, 0 => 0x28828a28a28a20a20a20a28a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 184 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(33, 1), (10, 2), (18, 2), (34, 2), (11, 3), (35, 3), (12, 4), (20, 4), (13, 5), (14, 6), (22, 6), (15, 7), (10, 8), (12, 8), (11, 9), (13, 9), (41, 9), (11, 27), (12, 44), (13, 29), (13, 45), (14, 46), (15, 31), (15, 47), (18, 16), (20, 16), (18, 19), (20, 21), (20, 52), (22, 23), (22, 54), (26, 24), (28, 24), (26, 27), (28, 29), (28, 60), (30, 31), (30, 62), (33, 32), (34, 32), (33, 37), (33, 49), (34, 38), (35, 39), (35, 51), (41, 40), (42, 40), (41, 45), (41, 57), (42, 46), (43, 47), (43, 59), (50, 48), (50, 51), (50, 54), (58, 56), (58, 59), (58, 62)]
def r1sG : List Nat := [33, 10, 18, 34, 11, 35, 12, 20, 13, 14, 22, 15, 10, 12, 11, 13, 41, 11, 12, 13, 13, 14, 15, 15, 18, 20, 18, 20, 20, 22, 22, 26, 28, 26, 28, 28, 30, 30, 33, 34, 33, 33, 34, 35, 35, 41, 42, 41, 41, 42, 43, 43, 50, 50, 50, 58, 58, 58]
def r2sG : List Nat := [1, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 8, 9, 9, 9, 27, 44, 29, 45, 46, 31, 47, 16, 16, 19, 21, 52, 23, 54, 24, 24, 27, 29, 60, 31, 62, 32, 32, 37, 49, 38, 39, 51, 40, 40, 45, 57, 46, 47, 59, 48, 51, 54, 56, 59, 62]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 26
  | 6 => 352
  | 7 => 505
  | 8 => 142
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfac77171ee8dd794e8a42ccee399e75ae2f5f4a7d7f5108bc6433028c371fdbac1b4bda3bd65dc40adc588109177181b915cddc27dfbc30d78d0a27a7856ede76d26a3525f0bf0335863c9a2569395bc40e3f0262ca953e228f1a2211b1186e204674300011c0a93
  | 6, 0 => 0x23a8b0992359a317234831e62337243522ebff491f1f37181e996b171e41fb611e35f1351e11185c1dde58651d6c783b1d63dc411d4a39ee1bd145a41b83d92e1a9f341f19b705a917a96ecc17273df916dbb1b71600351314cd421d149a0353143901e313dc9aa6136a42dd134700dd11d719a3109486d90fd72f710f7bdc100f757f440ed50ad10ec4f2f00ddf9c550ced10d60cc241c30b9d4ce60a9842ff09f05b0c09e179f20936b6800927faf1088c79fb07f1c28d07cbaed307c56c0e07b36a670735847a07355ac0070895d106cc3d2e05b823ad03dcf0700399a4e6038781a4024f70a801c0632200f432a9009d6a3c009d3f6b00937796003c5300
  | 6, 1 => 0x4ba0153e4af7ec8949c360a94910ac7c47bde16146e5918046d36a304693b7a5463a3a0445c96b7b458505e8441eb4734268b78641d4990f4148a38b40a3b398409789304059310a3f8890643e962a593e5dea503d956de43d80ef473d36283f3b7644a73b30f23539c11df7398235fd3975bb453869b98a385ae14138291f6b3768890f3647c3993572fbbe34d05885348638ef33fd341133eacdfe331b26f33209c3cc31069eab30c42434300d00c62f5d42eb2f19cddd2e9c61b02e0a5b382d6b89382cd8103b2bc2fd7f2bb3ab7f2b6410dd2af46d6f29dbb701292ff1d828e811a828ba8d11289078d827c834df2760e5092663c0db256e4ed12451186b
  | 6, 2 => 0x8058cdb97fae25547f869e297edb9a9e7eb639627da68a6a7d4c20257ccef7017c8151797aa683977a1aefef799353ac78f1b3f57841af9e7792b7677681300675bc7672759262397582c30a74ca1e4074b77f2d74297a2b73f8f18e739ca098704a1b476e8728466e2c36f76d6975816d5cca0a6c246f6c6bcd3ab96a3db57969f63e9769b22b1c69ad4ed0694775d866b021db669d2d4865bc40d065ae5f7b64e1505d64b40bd36449e9ad62a6d99d625a61e15fbedbaa5fa373865e4b7d185e2862285e1415745d9f25995b3a49455a20b2e0570ed9be5677ba6353995ca552e8aa9052dcf5155210aad1507b8bee4df61c0a4d67bd714d38a4a34d05ab74
  | 6, 3 => 0xad679fe5ad1d7d20accf40ceac540c1daa083d06a9e3d9c7a9d951eaa9c5230aa8880653a830e1bda5ebc353a5b84c07a4ad7b54a434b043a2c471e5a2b0e52fa24fe3bfa224f8e5a1d369dc9f60fe8c9e3f02f89da9c2549d92bdec9d839d279d3d30a699bd0b2a994720f798b3d94c979323239772d87296deb9fb966cc39d96599027963a368f95ca4c43953bb17893cf05899371718d9347697491ad8c2290ebccfb8fc7fee08f6aa0e78e9500848e836fa38e37adf18d46de9a8d3039788b58e8a58a1d15d089fef2ad893a980789105c1d8615cc7b8557aeba84775144840a037783858d7e837b60a28375f9ff83010cfb818b62a981035d2280a2987a
  | 6, 4 => 0xe81ba853e7a1f8e8e7295021e6b6a718e698c915e65faf41e5de7aaae5d551abe5996220e39afe98e341cedde2aad8ace254ebf9e183785fe12dccf6e11bcd60e06323e3df42df88de0592dfdd0d4e8fdae906f7d9872800d94659e1d89e9fe2d8060980d72d2913d6ea1166d6151cd1d5498647d3b532edd15fd399d0fd2538cec33f9fce4f5a4bcdaf47d9cd511173c8fe4bb2c76087dec5fd5fd8c264aa12c0554debc04fdfc1bec66134bcb3438cbc63a85abc213d14b9b0bb1fb876ec42b801eb5db7b2899fb77c8520b6c95ce3b3dfb96fb3d7092bb38530adb35a6bf8b3559e04b28cd1bcb2493fabb1a6a0c7b13f708fb0264d69af85fabfaf260d04
  | 6, 5 => 0xff1da555fea3267bfd16c432fd0fe0affc27f665fc1d887df9559d1df924e755f8701aabf80f1b91f7adaebbf68c7318f615d186f4b51d39f2d1b34cf2839d4ef260cb89f2358e22f111cfb4f09260bcf0585042f04588a0ef26e246ee45a7d2edbdfa38ed92d83eeca2a9ccebb9014aeb4cd050eb32985fea5d7f8ce8a42cce
  | 7, 0 => 0x1fc8cd881faa3b091f8a507e1e0943ad1d9f1c171d87447f1cb8bbfe1c6ef0421b2b199d1b089812196c97d418fc4ac618f4e10a18d128cc18c0fcbb181b6ec817f4d7db174c4c2615613a26143162c813946f951357233a1348089f1347f58c12f061ee1248354211fe7cb511d719a310a1b9c310993b0c107306690fa809c70f27162b0f20ffba0eeac9300ee8082b0e81c45e0dffae9a0cf20c9c0c8a59720c0ba82f0bfab2b30b6ee8fc0b66943c0b575f4c0ae82a630a128a00097f42550895d51907d5316f075c902005c0e5f604f5e95404b9ec7204b7811a0484aa6f043d33b903dcf07003d6b1e301dd076b01d838ff015f401000bcc88900a53ed9
  | 7, 1 => 0x3cf461413cf37ed13cad01233ca5cde93c9177293c90f9c23bd2d7673ba62e7e3b0fb5c53aeff1ee3a6e42b23a0506b33a03437e39867ae239628f2c394ce6cf38b7381e386957cf3830cd0837e1825b371fff31371be0213705adbc36c90eb0347babe733f8b6f933e033d933b367ee3330131b32e95e9632e886163246e65f30f40e0b30d423802f90630a2f6e533c2f3364f52f244e602ed7f5742ddbe4da2d7eac952d20343a2aec9ad02a8f35402a260c4a2a097271284cca4a27e35cdc26723f6726595e7524de429724bc32c92497a929241eb84723ae6b39231f6da021c06e8b21883b57217b85262137771720a9da74203a7a5d20173e4b20135a99
  | 7, 2 => 0x607909e85fa09a8a5e68a6715d97f1e35d2bb71d5ca382945bf22aa55bb9c0fe5b212d615ab8a9c85a69bac6596c8b375851dd4f572e2d7f56853fd15669b5d754d7b0a454b6e70b541c295e53b36f745364203352eb007352090bb651ccfdab51a21169518fdc6150fcb6f250f4e59f50e477c750d06add4f8f68f94f39f6e54eba6ac44ea20ec04e53ea954e0048744cc0f5cc4c6a110a4b59af924a84bee04a04c69849e90971494691ea492cd155490a18124887d50147ccdcce45c85bdc451fe2d5447bd52e4442bbc54442105b439a32fc4369589142c78bf942658e87422508f840b04b7940afe27d3f36e8fe3f1aeb343f120aec3f0915563e6fe7d7
  | 7, 3 => 0x8232e664822a5526813346f9812d9ba480c56a2580a2987a807c89c6801601327f5292427e9f37be7e3df9a07d5f803b7ce0be447cbde0847bb9dc7c7a39a61377aedbf976bbf7e376af784d768b95547665cece7603aaa775ca69537588598475871613751d7b8574fb6bb774d2ee7474963ae57391f6697304cc457292923471cee00e71c2dcea71aff3b77197baf07192f2c971565cc47107bc097079b34b6fc1a6c46eec8df16e61040b6e3dcf9d6dd6706a6c873f416be204266bd5d9be6b97dde56b33d05d699ee824693b83b4691de15368ee3319687c60376739e7116681ab7d657d2755656aca3b639931cf62a6d99d6245d47961dd38bd61861427
  | 7, 4 => 0x9e50b2d69e2c29369dc5ba499daa7bcd9d4e037f9d3df8079d39d1049d2176fd9cee44459c5e1d7b9c1ee6b29b6f9ad19aeb9b1c9acbf7249a96a7f69a43ff8699ffef8899b37ab199b00cd09985cad8997eaf00995be1e1991ed08b9845da0c979dc3ba97173fd79714869997089a95963db8869553881e95348f2594ed445194726a8693a98caf93a3cb7a935e706b91afeed5917dbe8f916913d291119e628fa4fd5f8ed3aa658ecc8e8d8eaf20c58e5f9cce8ceba3478cdc88ac8cdc75998c65c2838aa3ab5689eaf3ab899aac428991e55988f6710c8792deb7870c485c865f7def8649d18c86453eb985b1d8b3855f036e842838608421ed8983e79ad9
  | 7, 5 => 0xbde64102bbf2c6b6bbd22795bbcc6f41bb6e382eba11faf3b9dde73fb9c476c0b8fe78c3b8852f28b8847b2bb6a9c21db6418130b625f736b5fbe2fdb53d433bb5339f04b4bef9b9b334208fb2a00218b299699db2908128b1c54d15b1200722b0b39c0bb0701990afdfd378afc635eaaf2bc6ccaec582ffae102bf4ad483ea5ad1dd3c2ac41adb0ac40f81cac2a5629ab49c28aab1e96f3ab141e4aaacf9ddaaa970c85aa68a38daa19eb2ca90b794ba902d349a7e70519a71f6b9ca7132ca2a6a8eec5a621bb44a559407da555cad0a55590d1a54da927a4d1a43aa3427329a29ebe27a1f2eaa6a1e14a57a18ed7a9a08c16d29f67cab99f37421c9e932383
  | 7, 6 => 0xe0f74a87df0bc77bdec3813bdd4d1724dd10cae8dbf4b8b4db7824f2db4c7b37da894ae3da34e9b4d9ca3983d87cf77dd852b343d84578c6d80d915cd69eb6ddd5a576d8d588a78ad3e15ec6d3df7f59d32f5de1d125fadacfd421abcfc7868ccf267fdecf16e621cedefb63cdef35bdcdc38fa7cd8e344dcd1ff732cc4f5352cc10b5f6cb94d994cb5c48ffcb127958ca9136ffca5b1702c9ce4e2dc95db0b5c8d10e7ac71e4066c602485cc532c1fdc48380a3c3f229dac3e5b604c3d2616fc33b6215c2cd95ebc27483e6c2427bd8c23bc2aac1bf43c7c146f4f7c1089cd1bff1fad5bfe96698bfb26798bf5cdbe9bf0d5617beab9042be8a4ea9be85ba02
  | 7, 7 => 0xffd9bec6ffc40709ff0316fafef3837bfeba0621fd68a7d9fcc01d83fc73654afbbcee2bfba33aaefb88fb78fb735c8efb3e6e67fb31eed1fa5536affa2fd5f9fa2aaaddf9c44b15f94ab239f918b169f88f2d3bf82e5cddf7fdd440f7566a5bf5d8d348f4d2a7daf3ea4ca2f381ac17f1970112f14b850af05077f0efa703a7ef7db586ef767b0aef489e5feef3d63dee8febc4ebe8a748ebc159e9eb3f3040eaa5f6f1ea04b1c2e9c5cdc5e8cf8ba4e7f1941ae77177a8e75f8da2e6e489dbe6b4013ee61bbf4ee5086cfce4d830d8e43cc951e40a83f6e2cbffe1e262d16fe1c68e82
  | 8, 0 => 0x793e9902752759ff73a4843a6d6359866cd46e566bee9c076afb3f026a75398c65435741644d1520636f1d965e26d6a45b8a9b5458bcfd2355e7a0d65547c2ff538b1ad84f5d08d54cfebf194b51ab2744aae862443331984307780a41e4c453409f8ab43f6fb3563f1911403d3ccd433ce83b323a2919be387f886f3749f8bd36fa74a834bd92e3326fbc0130452eee2f55b7b22eb1aa0b2c9d909e2b180f542aa950482a430c7b26c74c0625029ba3248902c72290b61e1ebffca51d0c61251c1a73291b9b06e31ae554351ab4cb9819ce3c52180f157b16ed244d140ddc3212d88d170edbf9e70d2c2e290a5133e10a4a180908692cc301dd076b01737d88
  | 8, 1 => 0xd6494dafd6363344d60dee68d2b37aa2d2517d30d202c94dd1e73f53cddc3d11cd869532cd1f9ae5ca37f440c9d17411c87c4895c629ebaac5825014c4c41b66c2d474bfbfb0bb14bda29274bd880469bab4727aba11faf3b9ed7153b8db3bf4b68d3f41b4e018a8b434c19ab35f0bd7b1f1f8aeb1838f47ad7136f2ac719787a8fc3611a8aceb64a89dd0c9a89dbdb6a0c6aa12a08ce91fa05bcc13a039bc459deb9d439d717a869c31e4e49bb803d999661cd895cb9afe94ea21509479d44290dec3a2909436918ed4acb68d8425078c27a784881c49d686ac8c4884fccbd184135e95813e6f72807372d07f5a79ec7d55c27b7d475c447c3a52057c22c855
  | 8, 2 => 0xfffdfc59fda7dea2f85e47c0f6b22f67f147f2cff071128bec854585e95ac8b5e7311744e6527f1ce2182b15dd659b15dd039da3db1e2406
  | 9, 0 => 0xf8c4e5c0ee12c54de8e0e302e5f2c308d43a869fc02871debc1d1430b03b1c5f8f8b65ae4e31041e4dcf06ac46d957713e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0fffffffff00000000ffff0000fcfc0000fcfcfcfcfc00fc00f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffff0f000000000aaaaaaaaaaaa0000ffffff00000000ffffffffffff00ff00fffffffffcfcfc00fcfcfcfc00000000ffff0000ffff0000ff00ff00ff00ff00
  | 0, 2 => 0xfffffffffcfcfcfcfcfcfcfcf0f0f0f0ffffffff00000000ffffff0003030303030303ffffff0000ffff00ffaaaaaaaaaaaaaaffffffffffffffff00
  | 0, 3 => 0xffffffffaaaaaaaafffff0f0fffff0f0fafafafafafa0000aaaaaaaaaa55aa55fefefefe00000000fcfcfc00fcfcfc00fcfcfcfc03030303fcfcfcfcfcfcfc00
  | 0, 4 => 0xfefe0000fefe0000000000ffffffff00ffffffff000000fff0f0f0f0f0f0f0ffffff0000fffc0000aaaaaaaaaaaa00ffa9a9a9a9a9a9a9a95555555555555555
  | 0, 5 => 0xffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f000ffffffff030303030303030300000000aaaaaaaaa8a8a8a80303030303030303aaaaaaaaaaaaaa00
  | 0, 6 => 0xffffff00ffffff00aaaa0202aaaa0202aaaa0000aaff00000000000000ff00ff00000000fcfcfcfcfefefefecccccccc0000ffff0000ffffff03ff03ff03ff03
  | 0, 7 => 0xff00ff00ff03ff03ffff0000ffff5555ffff00ffffff0000000000ff000000ffaaaaaaaaaaaaa8a8f0f0f0f0f0faf0faf0f0f000ffffff001111111133333333
  | 0, 8 => 0xffffff55ffffff00ffff5555ffff0000ffffff00fcfcfc005555555555550000fffafffaff00ff00fffffcfcfffffc00aaaaaaaaaaaafffffffffffcffffff00
  | 0, 9 => 0xfffcfcfcfca8a8a8a8fefefefefe00fe00f2f2f2f2f2f2f2f2f0f0f0f0f0fff0ffaaaaaaaa000000000000000055555555ccccccccccccccff
  | 0, 10 => 0xaaaaaaaaaa00aa00aaaaaaaa00ff00ffffffff0000000000f3f3f3f3f0f0f0f0fffffffffcfcfcfcfffcfffcff00ff00ff55ff55ff00ff00ffff5555ffff5500
  | 0, 11 => 0xaa00aa00ff00ff0303030303ff03fffffffffff0f0f0f00f0f0f0f0f0f0f00ff02ff02ff02ff02aaaaaa00ffffff005555555555555050ffffffffffaaffaa
  | 0, 12 => 0x5555555555555500ffffffff00aa00aa00000000fefefefefefefe00fefefe00fffffcfcff00fc00aaaaaaaaababababff00ff03ff00ff03ffaaffaaff00ff00
  | 0, 13 => 0xffffffff05050505ffff0101ffff0101fefefefefefefefeffff0505ffff0505fafafafa00000000fffffffcfffffffc0000000f00ff00fffffcfffcfffcff00
  | 0, 14 => 0xfffffffaffffff00ffffff00ffffffffa8a8a8a8a8a8a8a80000000000550055f0f0f0f0fafafafafffffff000000000fffffffffffcfffcffff0000ffff00aa
  | 0, 15 => 0xaaaaaaaaaaffaaff0000000000aa00aaff55ff55ff55ff00aaaaaaaaaaaaa0a0cccccccccceecceeff01ff01ff01ff010000aaaa0000ffff5555555554545454
  | 1, 0 => 0xffffffffff03ff03ffffffaa00000000ffffff03ffffff03aaaaaaaaaaaaaaa00003000300ff00ffffffffff01010101f0f0f0f0f5f5f5f5000000ffffffffff
  | 1, 1 => 0xfefefefefcfcfcfcfffafffafffaff00000000000000ffff000000ff00000000ff03ff03ff00ff000000000000fc00fcffffaaaaffffaaaa0000000003030303
  | 1, 2 => 0xf1f1f1f1f1f1f1f1000000fc000000fcf0f0f0f0f0f0f0a0abababababababab0202020202020202aaaaaaaaaaa8aaa80000fefe0000fefe00000000fafafafa
  | 1, 3 => 0xf0f0f0f0f0f0ffffaaaaaaaaaaaaafafeeeeeeeeccccccccfefefefefefecccc030303ff030303ff01010101030303030000ffff0000fcfcfffffff0ff00ff00
  | 1, 4 => 0xf0000000f0505050505050505ffffffaaffffffaa55555555575757570005000500ff00ff0101010101010101abababab03030303ffff0000ffff0303
  | 1, 5 => 0xf0f0f0f00000000aaaaaaaaffff0000ffffffffaaaaaaaafffffffff0f0f0fff0f0f0ff00000f0f00000f0f5555555500000000fffffff0fffffff0
  | 1, 6 => 0xffffffffffffffaa00000000050505055555555550505050fffffffffafafafafffffafaaaaaaaaafafafafafaf0faf0aaaaaaffaaaaaafff5f5f5f5f0f0f0f0
  | 1, 7 => 0x54545454545454540000000000005555ffffffffffffaaaafffffffffffff0f0fffffffffffffff0fffffffafffffffafffffcfcfffffcfcfffffefefffffefe
  | 1, 8 => 0xffffff00aaaaaa00ffffffaaaaaaaaaa00000000fffff0f05555555555005500fffffffffff0fff0ffff0303ffff0303fffffcfcffff0000ffffff00f0f0f000
  | 1, 9 => 0xfffffffffefefefe0000030300000303a0a0a0a0aaaaaaaafffffff0f0f0f0f00000000000000f0ffefefefeaaaaaaaafffffafafffffafafffffffffffffafa
  | 1, 10 => 0xfcfcfcfcfcfc0000aaaa0000ffff0000fafafafafa00fa00fffffafaffff000000000000000f000fffffffffa8a8a8a8fffffffffffafffafffffffffffffcfc
  | 1, 11 => 0xfafafafaf0f0f0f00000005500000055fafafa00fafafa00fffff0f0ff00f0000000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40918010e51f1e081d075040901071c509081601065091b1a010050908190100509180100175091615001450409010013504120107115100f01070e50d0901070050c0901070650b090a010050908070605504030201005
  | 5, 0, 1 => 0x4091801285042702010050409180100525120107005090107002652509240700504230201005040901072250409080121504091801205
  | 6, 0, 0 => 0x81b16010031604090816013660401070035346040916020120609081615003360408320100316100901070017604093016012060c2509010700610040901002962f1f1e082e0761004092d070e60c042316010062c090801002b6040908012a2960c09010029176
  | 6, 0, 1 => 0x44009160100604093f1601006040901072014604373e0107006081b27160100604373d01070062f2509010700609081500291761f09081d01076090700053c17604090816013b604093a07003460901390700176040801202931604090800380560437092407006
  | 6, 0, 2 => 0x4092d070034609161a01001760c0409240700604091601203460445091601006100901072817610040901074460443010700316043001002931604120901072060437120107006044209160100625040901070061004092d072060c040901074160407000531346
  | 6, 0, 3 => 0x4095107200560412091601006040901070e34604370918010060c0450010700604092d07004f60908164e014a60409160100146082716010017604094d16010060908070e051760409084c002960409164b003460908074a0549610040901480060447460107006
  | 6, 0, 4 => 0x580409160157604090107283c604090107005660c090107001462f04120107006105509010728637092d070017609070005171460c0427160100610040916010e60c0409070e056040901070e4f60409085400296370916012017653080a01003160409521601206
  | 6, 0, 5 => 0x4090107204f60c091601201765d2509010700610041e01070e60908160a012a610040907005c604091a01002960c04091801006090801070649604090a1a01006030816010017604095b160100604090107005a604090801075960c070005311760408161500316
  | 6, 0, 6 => 0x43709012029637091b16010060409081601626043d0107003c60437093201006040961160100609510107201765303080a010060c040316010062f040918010060446080720056040960010029604090107205f60408270100296100409160120604091601005e6
  | 6, 0, 7 => 0x9086b010749604030801002960446510107206046a091a01006040901070069604091601004f60409681601006043709010767666090107003460908012029176090816010065604096416010060c0901070e1760c0901074a49604630916010060908161520176
  | 6, 0, 8 => 0x4090816730065337090a010065d09010700146107209010700604090720053c671040902010060c04090107676460801072017604700107003460c6f09010700609300100291760c040901202961004092d07286046e08160100604096d020100604376c0107006
  | 6, 0, 9 => 0x409161a01206760901070014604090807440561f0908014a296043709161500604370901071161f090801070660437090728056040908160141604090107005f60c6b01070031604090107004f609081b160175609081b010029604090107577460c04460107206
  | 6, 0, 10 => 0x10040916012860c04090728056043016010031604090107284f604097d01074460807200531176090107203c17610040901077c6040901072834610090700051760409017b0034625090107004f604097a1601006080107007917604090816017860477090107006
  | 6, 0, 11 => 0x8209081601006040908168100637090107281760c04072005316040908164c0062f0f0801070e609086d1b017560409086d012a6250409070005610090107008060437092d07206040107203134604160201003160409161801006040901077f7e60c04090107116
  | 6, 0, 12 => 0x48509010029610250901070060c04092d0720610040901078460416010031346040908150029604370901480060409160100836040901390700609080107441761055090700056091601003c176096b01070034604092407004f604030816012060409080107416
  | 6, 0, 13 => 0x2509010700176045216010031609081b16012060c0409014800604090832012060489120107006090107201714609080a0100886870409010029604460801074460c0901072817609086d017517610860901070060c040901074462f0f08010720604120107004f6
  | 6, 0, 14 => 0x4093001202960c040916010e60c0401070035604098b0100296100409240700604090100293c6040907200534604370907005c6040951160120600090801070650c04096d017560c0107203117604091601008a6090816010e176090816014a4961004090107416
  | 6, 0, 15 => 0xc040907005c60c0901070090637090720051760409088f012a604098e010700610041201070060f080107008d60412090700056040816012a3160c16010031176040908013629625090107008c6040907000514610096b010700609160100171460409430107206
  | 6, 1, 0 => 0xc0409164b00608010029311760437092d072860916020100176090107005a17658040907570565309080a012060930160100176044608160120608161500311761009010700146040908010e2960c0409160192604096d1a010060408160100916100409070e056
  | 6, 1, 1 => 0x4095b0100296102f0f0107006580901075717604090700054f6100901070e1760c04092d072861f086b01073160c0401002931610092d070017604030816012a610040907200560c090720051760408010720796040908161520610040918010060409080194936
  | 6, 1, 2 => 0x4090107114f6043709160128604090801009a610040901076761f0901074a3460408160100996049809010720610090107201760b0409160100604092d07003c6040908169700604091601009661055092d0700604091601203c610040995070060409020100296
  | 6, 1, 3 => 0x1009160100176040801070079609010700174f604090801079e62504090107206090816012a1760409019d003460409089c010060908160a010e6091501070014604090816014460908167300176090801077c17604091601009b604370916012a60409010029346
  | 6, 1, 4 => 0xc096b010720687040916010060c040916012a65304090201006370901002917604474601072060c04091601286040952010029608160120311761055090107206048509160100604a008160100604090807410563709161500176040908169f0060004091801005
  | 6, 1, 5 => 0x4090148004f61f37096b0107610040901071161055091601006100409072805655090107004f6041e081d070060409081601a460c041601203160409010700a360c045001072060409080175a26250409160100604090801a10065309080a012a60409080107066
  | 7, 0, 0 => 0x908070020051771f0409080107a6704090107003c8c72f090801070e1771f09082e0107177043709010700a77041e09080700a6700049809010700604090881010700700100901070017604a5090107003c70409080107004971e09082e07001775d04080107203171f0801070031177090816010029177
  | 7, 0, 1 => 0x4080107ac003170409ab0107003c7040908010720aa7040908160120a970c04091601005770409010700203470455090107003c70c041e092e0700704a83709010720704090801070e1770c1f0401070031704090801074a4970c0409160100297000c04090107286000409086d01756000801072031176
  | 7, 0, 2 => 0x409080a01002970409010700171472f0908010720177000c040107203162f1f090816010078909080700051770c04090700053470c04090700200570004090816010e6040908010029937580c040901072070025040901070060c040901077f007046a370916010072f0c040901070e70c1f04092e01077
  | 7, 0, 3 => 0xc0901070017ae72f1f1e0801070071f04370907000570c0489090700057000c096b01070060472370901070070c04010700311776f04090801070070c1f040901075775304370916010071e0908010720177000816010031176ad09080107201770010550901070060489090107003470409080700058d7
  | 7, 0, 4 => 0x2f0408010700aa70c0409b201070072f09081601001771f09080700051771004370907000570c041e090107207000c0416010031604090107b1003c709080107ac20177040908b00107207580c040916010070004096007000561f09080107008d7530908160100177043709010700af72f0c04090107207
  | 7, 0, 5 => 0x2f1e080107001770437090700051772f0c040916010070c1f04090700057100409010700347b409086b010700700040930160100604086b0107003170009080720051760c09010700201770c530409160100704b3090801070071f04090107003470437090107203c70004370907200560409088f1601007
  | 7, 0, 6 => 0xb9090816010017704b809081601007000c040907200560c89090107001770009080107acae6081501070031177b71004090107007040908010700b67100c04090700057046c09080107007040908010720b571004090107004f70004080100293161fad09080107007000409010720346000409160201006
  | 7, 0, 7 => 0x409081601002a704370901070080704a5370907000570c04090107008d7102f040907000570c04094b0107007001004092d070062f0c041e01070070009600107001760409080100292b75304090801002975d04370901072070004090107001460437091601003c71f37090107001772c0409080100297
  | 7, 0, 8 => 0x102f1f0901070070010040901070e604086d27160100704ba370901070070c092e6b01070070c04b909160100704090107004a34700040916010034600370901072017604090815010720704092e0107003c75d09080107201770004120901070062f040908010029704086d160100317103709010700177
  | 7, 0, 9 => 0x90816010075177040908160100887100c09010700177040908160a012070409082e0107497250437090107007101f04090107007090816010017337bc09080107001770c5d040901072070c1f09010700177005804090107576bb10040901070070408010700314970437090107ac007043755090700057
  | 7, 0, 10 => 0x40908160120bf7bc0c040901070070010040901072060c040901070074710375509010700704b909080100297000c09010720176040908010700be70037091601001762f0409080107447001f0908074a056b40408010700317040908160120297048637090107007000409521601006bd0409081601007
  | 7, 0, 11 => 0x1f040816010031737550901070017704c2090801002970408010700a6317040930160100297100409010700177000409089d00056040908010741007090801072017497082e010700311771f09086b01070070c040916010075704c1090816010070437c0090107007a53709010700177102f09010700177
  | 7, 0, 12 => 0x9086d1b1601007c30c040107003172f041e082e0700700040816012031604a8090107003c70409080100752971004a50901070070908730107001770437096b01070072f04090816010e70c042e0107003170010040916010060004090107004f60408010720311770004090816012a6000c09160100176
  | 7, 0, 13 => 0x409081d01070070408160100311770c0409010720c471004550901070072f041e0801070e70476370901070070009080100291765304090816012073709150107001770409089f0107007530908160a010071f041e09082e077040908164e01007040908070005497000908161500176000437090100296
  | 7, 0, 14 => 0x437096d1601007040908070005ae7040908010700907090801070017c57100437092d07007040901077f00347000908019d00176040908010720af7000c1f0901074a62f04090816012071f0409080720057090816010017ae70437090107001470409081601009372f0908160a0100704090801070e8d7
  | 7, 0, 15 => 0x409080107208d70908160100201772f041e08010720704370901070049710bd04090107007000409080107416000c0409019d006040908160100bf7001f09086b010761f090801074a4972504090107003c70c040901072034709086d1601001770c0409160201007000c040901002962f1f09082e01077
  | 7, 1, 0 => 0x437c7090107007bc04090801070e7c30409010700347b404370901070070c041209010700704b9090816012070c04096d1601007b41f090801074a7090801070017497100c04092d070070409080720051770409080107ac4970004090700053c604c63709010700704092e010700347580c04010700317
  | 7, 1, 1 => 0x4ad09080107207080107ac0031177580c0409010757737092e0107001770409081601008d7001004090107286710c040916010070c04090107004970409010700573471f0908010720177b40908010700177100437090107207102f04092d070078909081601001770c04091601003470c0409160100207
  | 7, 1, 2 => 0x2f1f090807000570004082716010060409086d16017570c1f040901072070cb40409010700700040908070e0561f0437091601007000409088f010060c04890916010075d04090107003c70409086d0100297102f040901070e7043709010700a670409080720a9057000409161a010060c0409070057057
  | 7, 1, 3 => 0x1f0908160100177100437091601007041e080107008d7c8040908010700704ad080107008d70409080107ac2070437090107004f70004090801003860c0409010700c470409080100202970409080194002970908010700a61770437090107201770004096016010062c0409081601007bc0409080107207
  | 7, 1, 4 => 0x102f040901072070c0409010700a67000437092d07006040951010720a971004092e01070071f09082e6b010770004010700313460c092e01070017758040901070034704094b010700347000437091601206c90908010700177b7043709010700700080700053117600090107003c176100c04090107207
  | 7, 1, 5 => 0xc04090107004f70004030816010060c04c9090107007040908010700cb72f090807000517710c3040901070075d04090801070e70c0409010720177040908ca1601007043709160100177000c04070005316c30c090107001770c1f04091601007580c04090700057048909080100297000908160120176
  | 7, 1, 6 => 0x2f04090107004f7041e0901070034700090801070e17600090801074a496040815010700317bb0437090107007000c040916012065d08010700311772f0409010700347b70c040901070070437550901072075304090816012a70908010720a91770c0901070057177100c0409160100704cc37090107007
  | 7, 1, 7 => 0xc040901070e60409086b01072070c5d04010700317a83709010700177044608010720a971f09080107001770c0409010720a97bc04090801077c7000409510107206002f0f0801070061f0409080100297530409086d0100704a537091601007102f040916010072f0c04090700057000c04092d07006
  | 7, 1, 8 => 0x1004090107008d7040816010029317bb0c040901070072f09080107ac007102f041e0107007580c090107001770004090801202960009081b16010060437090700053c70408160a010031704c2090816010070437550916010070004090832010060908010700aa1772f0c1f090107007000901070017146
  | 7, 1, 9 => 0x100437090107287d004090816010070409088f019d007cf0409081601007001f090816014a6040908160100ce70409080100291770c0409010700aa70004090700053461f04082e01073170409081601003370908150107201770409080107418d7000c010700311760908010700cd177105804090107007
  | 7, 1, 10 => 0xbd04090807000570437090107008c7d204090816010070c1e090107001772f040908010741704090801004a2972f0c09010700177043709161a0100704b909086d01007000446080107206d10c040901070070004094301070061004a80901070070004093001002960409086d160120737090107ac00177
  | 7, 1, 11 => 0x2f09086b0107007b40409080107207005309080a01006043709ab01070070008010700d6176100c0409010728709082e010717ae710bc040901070075d04090107003475d04090801077c737090107003c1770c0409d5010700704d4090801070070c0409010700d37003709070005176040908010720497
  | 7, 1, 12 => 0x10040907000565d370901070017709082e010720177000c09070005176040801070031af70004090816150061f04080700053171f04090107003c7040908160100497040908322e01007040908160100a27000409510107006102f04090107287040908010700d8753040816010031704090816d701007
  | 7, 1, 13 => 0x43e090801070070409432e01070070c04092e01072070c04d90901070070437090107b1007040908160100ae7000408072005316bd09080107001770004090107203c60c04010700313470412090107003471f04090816012072f040908070e0571004090107003c70437091501070070409010700347e7
  | 7, 1, 14 => 0x2f09080107004972f0409080720057043709160100297090807000517ae7090801070017907000446080107006bd0c04090107007530403081601007040f09080107207c30c04090107207370901070017147043709160a0100704080700053117704090107003c1770409082e0700aa7763709010700177
  | 7, 1, 15 => 0x409081601201771f0437092e010770004090801074460004091601003c65d3755090107007040908160194007043709010700db7043709da0107007105d04090107007
  | 8, 0, 0 => 0xbc041e090801070080004090801072017700000408070005316000004090107003c6001f0409081601007bc2f040908010700800040908010700a670009082e0107001771f040908010700178000437092e01070070409082e6b0107008001f040908010720700b40409080107007000489090816010070004090801070049704890908010700178
  | 8, 0, 1 => 0xbd1f040908010700800000801070031176000409081601004a7b40409082e0107008002f1f09080107007000004090801070e6005d04080107003170004090816010017700040908010720a97000c0409010700577002f040908070005700040f0908010700700c30c0409010700700000409081601206000c04092e01070070004c909080107007
  | 8, 0, 2 => 0x437090700056000c041e0901070070009080107ac00177002f0c04090107007001e090801070017700ad090801070017704c909082e0107008bc5d0409080107008002f090801070017700000c04010700316001f04090801074a700580c040901070070409082e010700a6800040908010700aa72f5d04090801070080004a837090107007
  | 8, 0, 3 => 0x40908160a01007000c5d0409010700704c91e09080107008000037090107001760409082e0107001780004090815010700700bd0409080107007005d0908010700177005d0437090107007000409082e010720700000c04090700056000004090107003461f0409082e01070080000090807000517600040908010700a97000437090107003c7
  | 8, 0, 4 => 0x2f040908010720700090801070017ae700048909080700057000408010700311771f041e090801070082f1f0409080107008b45d04090801070080000040801072031600040908070020057002f04090801070e7001f0409082e010770000100409010700600041e09082e0700700000c09010700176001f040801070031700040908160100297
  | 8, 0, 5 => 0x40908072005600890908010700177000c0409010700347000c040901070020700040908010700af75d048909080107008002f0409081601007001f040908070005700090801070020177041e090801070017800040908dc0107007005304090816010072f0409080107001785d04090801070020800041e0908010720700000408160100316
  | 8, 0, 6 => 0x9080107201760004ad0908010700700000437090107206bd2f0409080107008005d0409080107207001f0908010700177001004370901070070004090807004a05700000409600107006001f04370901070070004b909081601007000c04890901070075d1f040908010700800040908070005177000409080107008d7002f041e080107007
  | 8, 0, 7 => 0xb41f04090801070080004082e010700317000c04090107001770009080107004a177000009081601001760004a53709010700700102f040901070071f04090801070049800000c04090107206000004370916010060004090816010075700100c04090107007000409080107ac0070004370901070017700bc0409080107007000c1f04090107007
  | 8, 0, 8 => 0x2f0409080107008d800040908160100207000409086d1601007040908010700201780000040908019d006000908150107001770000040908010029604090801070017ae8000409086b010700700001f090801074a62f0409082e0107008000c04090107004a700000c0409160100600043755090107007
  | 9, 0, 0 => 0xc040901070060009080107001760004370901070065d0409080107007000409080700056041e090801070072f04090801070070004080107003160409082e01070070409080107004a70004090816010060409080107001770004090801072061f0409080107007048909080107007040908010700207
  | 10, 0, 0 => 0x409080107006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff972cb978978f80dbb7fff2536e7fffff0a140d40ffffffc000010029fc000fffc001213fe5cbf80fefb7a00000f5ebf2bf000dbb4000dbc931
  | 0, 1 => 0xfc00000000000000dbb4000010021fff800000040003ffffff80fffb7bffffffffffffffffe5c8000000028fc000fffc0012138fe03f80fffb52
  | 0, 2 => 0xfffffbff5bfe5cbffffefffe00000fffffbff5800003ffffeffd60068d0000040007f0003fff000484036ed00036f24c7ffffffffffffff
  | 0, 3 => 0xfffff00036f24e7f0003ffffcafc4036edf5e80412840dbb407fdbcdb5fffff00000400a7fe403ffffeffd6ff97200000000a3fe5cbffffefffe
  | 0, 4 => 0xfc000fffc001210001ffffffefffffffff00000400a400003d7afcafc0fc000fffc0012100dbb40000100210306000036b24c3f244bfff2436ce
  | 0, 5 => 0xffffffffc0412b40dbb7d7affeff100000f5ebf2bf03ffffc0000100290068d00000400040dbb4000dbc9310068d00000400040dbb4000dbc931
  | 0, 6 => 0xfff80ffffffff5801a340000100010000001fc0012100000007f00048400000fffffbff5bfffff2e5e35e3f03fff0003ffedef8fe37f80fffb53
  | 0, 7 => 0xe3f80fe03ffed4bf0003fff2436c6fc07ffffc0012b4001fc000000029036ed00036f24c400003d7afcafc000000fffffbff5800000d1a1ca1c0
  | 0, 8 => 0xfff92ffffffff7bf244bfff00048cfff80ffffffff5bf244bfff00048ce3fedfe03ffedcffe5cbffffefffe036ed0003ffedcffffcbffffffffe
  | 0, 9 => 0x3fe5c8000dac938ffffffe03ffedec01a37d7afdafc100000f5fff2bf100dbb400001002100000fffc90db1bfe5cb2e5e25e3e
  | 0, 10 => 0x36ed00036f24c40dbb407f0104a5fff80000004000001a37d7afdafc1ffffffffffffffffffcbf80fffb7afff92fe03ffed6bf244bfff2436ce
  | 0, 11 => 0x6d01fc00129401a3407f010485ffffff5ebf6bfa7ffffc28503503fe3f8dfe03ffed4c0da03fffffffd6fc912fffc909b33ffffff80fffb7b
  | 0, 12 => 0xfc912fffc90db3bffffc00001002900000fffffbff5bffe03fffffffd6ff972fe03fbede80dbb4000dbc931e3f8dfe03ffed4f8ffb7f80fffb73
  | 0, 13 => 0xfffff0a140440bff0003fff000484ffffffffffffffff244bfff00148e036ed0000040087fffcbffffffffe0007f01fc0012b7fffcbffffffffe
  | 0, 14 => 0xfffedffffffffdfffe03fffffffd60306000036b24c00000007f00048400000f5ebfbbf43ffe00000010000ffffffffffffffff0003fff000484
  | 0, 15 => 0x36ed01ff6f36d400000000000000fff92ffffffff780dbb4000d98921ff972cb978978fb8fe03f80fffb52036ed0003ffedcff244bfff2436ce
  | 1, 0 => 0xffffffe03ffedeffffb4000010021fff8dffffffff5c0dbb4000dbc9310000d01fc001217ffffc00001002900000fffff2ff18001ffffffeffff
  | 1, 1 => 0xfffffffffffffff8ffb7ffafffff3000000003fbed48001fc000000029e3f8dfe03ffed4c0000007f000484ff6edffff6f36d400000000000000
  | 1, 2 => 0xf5ebf2bf00001c800000002800000f5ebf2bf000dbb4000dbc9310068d00000400040dbb4000dbc93103fff0003ffedec00003d7afeefd0
  | 1, 3 => 0xf5ebfbff480dbb4000dbd933fffffcb978d78ffffffffffe35ebf006ff00000400a40000000000000003fff0003ffedefffe03f80fffb52
  | 1, 4 => 0x7f00000000a7f244828500100efffedffffffffdff244bfff2436ce1c01201fc00123000000000000000036ed0000040087f0003fff000484
  | 1, 5 => 0xa1409405800000000dac910fc000fffffbff580dbb7ffffffff70007ff5ebf2bfa40fffc00003503bfc9120000000023ffe03fffffffd6
  | 1, 6 => 0xffffffffffffffc00000285001006fc912f5e8909b23fffffd7affeff9ff6ed00036f24c40dbb7d7affeff1036ff00036f24e7f244bd7afcafc8
  | 1, 7 => 0xfc912fffc90db3800000000243242fffffffff6f36f7fffffffffdafedffffffffffffffffffb7ffffffff7ff972fffffbfffbffffffffffffff
  | 1, 8 => 0xfff8000036f2443fffb4000dbc93100000fffff2bf13f244bf8024324afffffffebffffeff1a37fff010485ff972fffc0012b3ffe03d7afdafc0
  | 1, 9 => 0xffffffffffffffc01a340000100010000000036b2443ffe03d7afdafc000000000009404bffffc000dbc939ff6edffffffbfd7ffffffffffeffd
  | 1, 10 => 0xff972fffc0012b000003fff000484036edf403ffadc7fdbb7fff0104a5000000014000013ffffc000dbc939fffffffebffffefffffffffffffff
  | 1, 11 => 0xdbb7d7afdafe10001200000000200da03d7affefd0fc000fe03f2ad000244800000100a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb870c9938838f92d9b01839036ce6e5cb0e1c0fc0ffffffe850b40000fe448f9f12800036e9d3e50fe000091a34f1e3f03f012d9b162cdbc931
  | 0, 1 => 0xffe7ca142d000012d9b162cda0000fffc8a142d03fffffffffd0fff000ffffff9f3f800036e9d2850b40000fe448fffd2800038fe03f80fff000
  | 0, 2 => 0x5ebd2fffff6e9d3e7cfe0ffe91a34fffffffffc000017af4bf0002458b060c07fffff9123fff4a0fff4b66c58b36f3ffffffffffffff000
  | 0, 3 => 0xffffff9f3ff24c7ff9f3ffffe0fc0dbe7cf9f3f800012d9b1603dbc6cedbe7ca142d000036e903e7cfe0000dba74a74ed7c0076e9d3e7cfe0000
  | 0, 4 => 0xda448f9f1280000000dd7af4bf000fffffa142d03ffe468d3c78fc0ffffe448fff12800012d9b162cda0fff6f3e75ebf68e4c2d264e9d32436ce
  | 0, 5 => 0xffffffffff800036f9f3e7cffcff191a34f1e3f00003ffffe9d3b5f0012458b00000000012d9b162cda09302458b060c07c0052d9b162cdbc000
  | 0, 6 => 0xfffc8ffffffc0012912162c4bc0014a44858bd2800000000002f000fff0000058b1283ffb6f9f3a74f60e3e01bb70002d7ffff9fe2ff83fff001
  | 0, 7 => 0xe3f80fe0fffc007f9123fff4a36cefe47ffffd280000000dc000000fff4b66c58b36824c2468d3c7cfc0ff191a00ffffffc0009060cd9b0df1c1
  | 0, 8 => 0xfffdbffffffc003fb76ffff6e0000fffc8f9f3f80002d264e9d3240000fbffcff43ffc003ff9f3ffffe00004b66c58b36fffffffff3ffffff000
  | 0, 9 => 0x3fff6e9d3e7cfe0930dbe7cf943ff0002478f3c78fdcfc191a34f1fff03ffd2d9b000090000000000060c00db3b6e1c3264e20fff
  | 0, 10 => 0x4b66c58036f00012d9b002f900ffffffc8a142d00002d7effc78fc0fc0ffffff9f3f83ffbeffd3fd0fff000f7f93ff43ffc003fb76ffff6e3000
  | 0, 11 => 0x806c00bc003ffc9162c1af01ffffffffff1e3f03f01b972c38703f000e3f88fe03ffc0052d9217afdbf000b4993a74c901b03fffffffcfff931
  | 0, 12 => 0xb4993a74c90c003ffffe87cb409310000058b12f3fff6f923e7cffc000ffe7cff43f800012d9b17afdbf931e3f83fe03ffc007affb3f80fff000
  | 0, 13 => 0xfffffa74ed0c03bf972ffff4a3000dbe7cf9f3ff3ffff972ffff4a300edbe7ca142d00003ffff3ffffffffe0000300bc003fffeffd3ffcfff000
  | 0, 14 => 0xffffcffffffc003fff23fffffffff4b26458b36824c0000000030006ce91a34f9f3ff3fc7ffff2850b40000ffffffff3fffffbf9123fff4a0931
  | 0, 15 => 0x4b66c58bf6f3ffc0000002c000931f7f93ff4fffc0012d9b162cda0900db870c9b3883cff9fe0ff83fff00001224000247fffed264e8502406ce
  | 1, 0 => 0xfffffff4fffc007fffb2850b40000fffcbffffffc0052d9b162cdbc9000400b00bc003fffffffe9d3b4300091a34f7eff0ff38000dd7af4bffff
  | 1, 1 => 0xdbe7cf9f3f83ffbefff3ffcfff00000000000007fffc000dc000000000e7f8bfe03ffc0000000002c000ffeff66cffff6f24c40000018301f001
  | 1, 2 => 0xb5bb7f7eff0ff00000d0000000ffe91a34f1e3f02401bdfbd7afdbf9310040800000700052d9b162cdbc93001a340002d73ffc0000162c4bcff1
  | 1, 3 => 0x91a34f1e3f7fffd2d9b162cdbf93fdbe7cc993c838fb6f9f3e7cfe0e3e245bf060c07fffc9060c18301f00101bb70002d03ffbffff3fd0fff000
  | 1, 4 => 0x300000000fc9060c18300300efffecffffffe4c6d264e9d325f6cf0400300bc003ffc9060c1830030006f7ef060e47c007f9123fff4bf001
  | 1, 5 => 0xe1c0fc0fc0000162c4bc931fe448fffd2ffffd2d9b17afdbffff91a37f1e3f03ffc0060c00001f03fb4993a140900003ffff3fffffffc0
  | 1, 6 => 0xfffffffffffe4c40000018300300eb4993a140901b03fffffe7cffcff1ffe7cf9f3ff24c76f9f3e78ffcfc04b67f58b36f3ffed6edfc78fc0fc0
  | 1, 7 => 0x90810a140901b38000000000036cefffffffffff24c7fffffffffe0fc0fffffffffffff03ffff3ffffffff1ffe7cfffff83ffbff9f3fffffcfff
  | 1, 8 => 0xfffc8f9f3ff0003fffb3e7cffc931000005ebd283f02d264e9d0243000fffffffe3ffff03f972ffff4bf001ffe7cfffff80003fff23c78fc0000
  | 1, 9 => 0xffffff9f3ff3ffc0060c00001f0010122458b36f24c7ffff3c78fc0fc000000000007c0ff6f9f3e7cffc931ffe7cffffff3fc7ffffffffffcff1
  | 1, 10 => 0xdba74f9f3f80001291217af4a0000dbe7cf943ff0003ff9f3ffffe000000000001c0000fffffffe7cfe0930ffffffff3ffffc7fffffffffe0ffe
  | 1, 11 => 0x36f9f3c78fc0fc0000130000001b3b6f923e7cffc000ffe7cff43f800000060c00000300e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 221 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 221 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 221 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 221 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 33
  | 6 => 958
  | 7 => 2219
  | 8 => 662
  | 9 => 30
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x92214bd48137fb8d
  | 5, 0 => 0xfc2d008eee09b91be94e57d4e776916be067d8c0dd0bfeaccc55d458c976f6c3c4844331c404d439bd85599dbcb58028b250545dab787cfda51c8a499899621989e696db7c169b6a75976c6259a9da6457ae93aa534e64a4474705012f4efa642eeb167a2bed799b26430642190d9f63174ffa8214dd326f0ea365b209b7698906f786ca
  | 6, 0 => 0xf1c9d760ebe8f150e8729390e77b4da0e553c460d92e0db0d777a300d38faaa0d2893920c9485630c8b822d0c6daa770c3f40430c2867210c16afe00c11b6160bd88d5a0b9fc7430b7f70310afc86dc0a7a72560a5266410a153814095ae86009410b66090d346f08fab92708d7f62e0779eb5d075cd2de0744b23a073f44a907121df206b7ff0406a4af27063eeb81063eb569062d5cde05762efa055624e00530879805250efe0516ae7604ff004a04e917c104df6c7b04910e98045db28704537067036642ab035d30f70302d68702f6c97c02f011e202a503db02a0d5a2029724fd028e52670250646b01ddd3fa012f8dcf00eda6d0005988590010d2de
  | 6, 1 => 0x239fc7672333270e232f66fe22c4c475229ff8692290b61e21a3ed8120b566dc204cea70204c5cac20118f4a1f4e6da81f3225031edff6b61eb85ef21e4b9a5f1e393f041dfc96f11dac9b8d1d9f1c171d5b7cee1cd06c621cc850901cb5c0151c720b361c6f84eb1c2082ad1ba8bbfe1b5eb7141ae554351ab4cb981970af88193b908819040eea18be4b2618ac761a187ab9421855ee3b17fdcabe17da232417c67da717966e45178e2777172f574316ebe586168a94bb166915f11603466915e6266715b5bcbb15a1d77b15080a5f14478a1213baf3a212847e6911f4ed2a11bd647811abb01b113c0495113759f21113f00a10cfe1ff0fd165370f3074ae
  | 6, 2 => 0x3246e65f32303abd32271c4d3211a61531f64f9231f09651311ee48430c6f1bd30b3da1730af7f58304b9b6e303aa9452ff435a12fce92522ef07ab72ed7f5742eb1aa0b2e6b155c2d62554f2d5003d62d4dfe8f2d45595e2d0d48732cc74c9b2ca7cc942c560df42c0f63802bf12ccd2bedc5d12bd4afb82bb2d4a72b9241e92b3eaee92b3735802b323bb62b2c891c2aec2eb82ae796e72aca51292a5c0b032a35f0112a0c77e829b78ded29a7721529541abe285ebc002840a6b527f6426b27e7ac0d277ad32f277a71032771ba84276b1f892692cb87265b8178263975c9261e04cc25eeae9125e1dcf925c7179d24cbd5242494a75224744ccd246bb9af
  | 6, 3 => 0x41ae9b84417a81cf40f0c4a8409ce5e93fba1ba73fb9c1a73fb90f323fb1fa583f713e123f6fb3563f58f2253f4a75ca3f29678f3f25fd303f1aeb343ec1b1093ea19f2f3e43cda03d6089e83d3176853d30014b3bd2d7673aff33043ae63caf3a57a61e3a03437e39fd105739e4fa5d39bfb9bf39979f1c392c23e738ef9ad238e3a70c38c7a8c838996d93384c68063844f33338386c2338305f4637f871ec37c29c0437be3803375d1da53759ed0736e33a50367f4c4b364b8fa1362148a035d97b2135ab1a5b353b6ed5352a47743508361834d711b334bd92e33475e73c340c0ddf33c976c1339927ba3371cfdc3332faaf329bd44b3284b4c83246ec3c
  | 6, 4 => 0x521f330051f2b8f651c85939519676b15192f7f9516f019a51322bb550bd5796503d33c84fe770da4f2e78884f10d2e44ee701274ec9bbbf4ec04f324e41ed0e4dccf00f4dcce9ac4dc0d6114db646754d8e97e94d5384fe4cd391e84cd1cab54cbc9d3b4c2ca2424bad48144b93512f4b2f78054aca3f6d4a8c18c54a87be064a706e444a23da1c4a20ea4d49e1cb38496db9114941f293492cd15548facd01488fef02488ca01c486386bd480ebcf047bb02be47b9c61f479022524609e34745ade490459e51114566040b45355067450b2a40447c5815447bd52e4459c9ea440e2ebf4401e62b438fcc9b437965b542d5ea61424c63c74218dcbc420b1f0b
  | 6, 5 => 0x634f199a6338337c63028ebe62846166623d5107622c3904620226b861fcd1ea61eae90961dd38bd61d6bbb4611d86286071bfa96049937c603dab9c5f909fe45f80a0ba5f7bf6625f6918bc5efdc8035e9475345e91370b5e7fec005e26d6a45dda24d95d2d325d5c615f215c3ddb6f5c2909735b9ce1395b5a07325b10fb155a5471025a008bd759c5cdf6599b2f84591ef83258bcfd2358a1b0a4588e54645881e739580103ad57ce3c0157aaf68e577f2201577aa6305738c89657173217570eab7b56ef630456eac196569b3e8b5639aebb55f6fe05553e3938551ea569541c295e538b1ad853798ace533492f952a05ea85271ac41525487a7523e30b0
  | 6, 6 => 0x73dc1c6f73ce3f90736c3eab731c236572ef6dca71e3266f715df109710aa39d71096ba070c44dfb707bb2cf6fd531076f8fa0d76f8e5b206f8da6966f2ee2456ef797e06ef0fd586e9e94286e91dd146e7877f26e752a236e3bcfdf6e37d0896df818326debd47b6dba02206d89a1566d6359866d07897e6c8325366c52fb556bfcc7436be204266b58a2586b497c536aeeda3e6ae3c5906a89b354699dbb516996c60069904ec968febe1c68eed84668bf3fd5689c00a367e244ad676e9031668aaf0d66427f576602c2c765da02eb6522625264ff6e85648188f4644de839640a3df563c80c0b63c6577f63aaf1ac639931cf63914a2563786d5a636f1d96
  | 6, 7 => 0x837e2b938353cc7982ef686d827da4fd826c763b823172d88219c11381e7b93681d98f1981ba835b80bc0ef380ae111480a20c57807bacaa7fd254d77f5a79ec7f5955507f54172e7f1c24347ed7ad337ec064f27e9caff07e8691c77e5dc07f7e53ab337e1db8c97ddb170a7dcaccc77da04ab97d9a99c47d475c447cff908d7c2cfebf7bcc9cb17bc86e9a7b766e6e7b7174a47b3832d67ae5b4627abdc3087a3313d17a2048727a080c4d79e97fc779c6d54c79630981788f2c76787fdfa3786c2293781c640e77ba0c1d77aa587777267a8f76f1123b76d28d9276942499763924ab7606508b7587161375148990750a6a5874bcc1d6747af2d873e588ba
  | 6, 8 => 0x9240f62792355b6f91cbbbf4917dbe8f90ff855390aacc408fde8f398fd79eeb8fd237708f78b4628f449b128f31a4cf8e58a30f8e163e5e8dfeeeb88dda46668ce3934b8cd471758c56e1bc8c1768d88bac42a28b896d378b8912128b3e6bf28b26a2c48b0013cc8acad74c8abef1488abef05a8aa870178a044b3089f58a4389c90a80899c610389986ab38997f860898f7426898c5da88989cda689631e398923e693890720f388cfd68e88c93c06884953ed880c34e787d2037587c521fb87bcc9bf8791468f874461dc872760e887199b8186db31c78629057085ea534985e5906d85c5b8ca84fccbd184d9857284a459738443793783d0876a83a6829c
  | 6, 9 => 0xa5f0266aa5b9ed9ba59f049ca58245dea55aee00a4d32ef6a4b3125ca3cd7d04a2f2efd3a29cf83ba25e6beea1dd53c5a1d5af9fa1ca3707a1702371a14d63d6a11bd3dda102d059a0626df99fc291f79f765d069f2250449ee6fb499eb63d339eb0b08a9e2dbe589df9a76a9dda4af19d40c1aa9d33652f9cf11e359cc3e70b9bb6a3d39ac6f6f49ac1330c9a63130a9a5d80329a244dff99c1125b99822d4a997bfb1e990c11ef984cdeff9845da0c983d9590980edf5f97b6063397a784889776fbeb9765762b96e6579696988518968a661d96053d6d959bf4a1957489559556268594fe961c94c70bf294bb91039488adfa9479d442939f13fa92a96043
  | 6, 10 => 0xba6ff55dba39a0cfba088dd4ba04a7adb92f5ed1b8fe78c3b7b478b0b76afc9ab763bef4b73ab26fb68d3f41b67cbc80b670936ab5b7e848b56283d9b5400809b4c8bb29b4a9ad63b46bdeb1b3f7e97bb2ed8be0b2a00218b280a754b22deda0b1d27a5ab157049db0ee6d14b0d9a06ab0605fdeb02cebc4afe72911af96d8deaf8e61e0af74334faf494f7baefad447ae195dc7adfbbe60ade65322ada75d31ad77ae59ad0fc65dacaf19c5ac91ab9eab9aa691ab15420baa6cffdeaa43ff65a9e01b7ba9931689a951a733a950f310a8fc3611a8edc349a8baf836a85ae68ba7f2e21da7d06ec2a782a768a6e27e9ca6b86a63a6afc532a63c4ca1a5f1d210
  | 6, 11 => 0xcddf83a7cd8e344dcd869532cd1f9ae5cd0c1883cce5fd41cc8818c2cc877093cc75633acc304bfdcc09d104cbca4503cb497ce5cb0b0b02cb081656ca6ee783c8a0c49cc8a0b337c8845cafc87b8134c7fbdc39c74d6610c727575cc704fcc5c6e8050bc66811f5c6549628c61d7a4bc5ec8052c5df5936c5dcbe05c52d30fcc48b5772c47edfadc3ebe547c3a5fa49c39d61b8c3409c54c2d474bfc16d94c6c14f82cbc1089cd1c0b2d9e3c07014f6c068904abfb60e33bf7adb9cbea63a2bbe85ba02be83e5c7be76f384bda29274bd966638bd14e077bcbcc38bbc904481bc829db0bc7536e9bc6e4e24bc4c493fbc31e3a9bba6ae58bae3eb25badfc6b5
  | 6, 12 => 0xe058f6a8e0314de9e006af77dff5b8f9dfd4f29fdf3744d0df056faadef0a7a2de93ee92de6c83a0de167681de00b4a3ddfe52b6dd82b20add5c8c18dd48b4e0dd039da3dce7d8e9dca52eaedc992a8ddc50b285dbdf5cbbdbb1f3dfdb932532db8673bddb42bededaac24a9da40cef8d957ae55d94b064dd8b45af8d87ab351d833d92cd8288c25d7dee89dd7c4a83bd7b7097dd758d46fd6801194d5af75a3d555e35ed4d1b38dd4cf9990d4c70b5cd42c5604d411df7dd40a00fbd3e5bb8ad34c3243d31889afd2517d30d218c807d149b0fed0849920d04d4b2bd02fbe98cfa38ccbcf2f61a8cf16e621cef8200fce7b1d89ce5c1ebbce4369a5ce1a4ff8
  | 6, 13 => 0xf09e1a1af0978661f03cf966ef74b56def078096eee05a1eee7ef564ee6333d5ede4b761edbed1ffedb5bad5ed7ffa98ed5a92c8ed41a272ed2150faed070c6cecf0c85dec86f51cec854585ec4582deec040e13ebf106b5eb26c19ceaf4b274ea68fdc7ea296bdaea04b1c2e9fcca18e9949eebe919f592e8d05ebde8c36252e89c0381e88e7ac0e88cefb4e88c17ede87825bde86c4fe0e75f8da2e74a23bfe7156822e6641452e6527f1ce6501e5de5e20fb2e59ffcace50644e0e4cfb047e45511f3e43cc951e3ccd4f1e3cc4493e3b17936e33296eee2f3c1c1e26929f0e1aaee8de1804c43e176c4bae0ea052ee0dfec1ce083e388e074a129e0619616
  | 6, 14 => 0xfff32cb3ffdec6fbffb36c3dffa94659ff9cf290ff40398cff18b964ff0316fafe5f0e4dfe258c10fd8db721fd650777fd3eba19fd278a16fcbe384dfc9291c7fc5d5840fc1caa3ffbf30deefbe810d1fb6e0f26fb169b1dfaf0e79efa5536affa4a9d19fa47f3e1fa313556fa267ac7f9deee25f9c739eef9902bfef958a086f94acfaef8c4e5c0f8ab1084f870f272f867ff3ef844c24ef7f38535f7d3716df79424e6f7560a7bf6640356f5f92689f5c17eccf55eb26bf55b60c6f532abb8f51afd8cf389b1c8f35b5559f312c6bef2c1011df2a4040bf28b2a7bf2727f9cf20c17daf1fc4432f1ead1d2f1a35c9df147f2cff0fc9010
  | 7, 0 => 0x6dc1cba06d1977a06d133fa06c908980694c2350676c79b0674bcee06623baf065b88aa0620bd3c05f7aa9205d82c6c05c4941a05ab6a770581d4ac0560aa720533fba60518bc3304fa6d9d04f4504804d7cdfe04d064d104715e16044d600a0446c582042355ae0417672404142472040897420405c08203e863b503e0152903afd08103ad58cf03a7a7ad036cb9d00363f2ce0351d4200343cbc502feb48802fb54a102e42d5302d3c23002999ee9029724fd026a256f0265ec6202463e4702347cdb0229a82902150f8301c289d9014b1908011892180104396600983ee9008f03ab0079882c00489aef0031cff3001528ba001147780010041b00008309
  | 7, 1 => 0xcbb9b490cb2e1170c8bf6790c4d96010c2d1daa0c2855bc0c11c00d0bf1fbec0be15d200ba8a9e60b70e1e80b5d6d290b5c18b50b1543f80b0b71380b0603e90ad1cc270accf95f0aba57dc0ab1600e0ab126a70a9cd3050a51d1c70a4a18090a2632930a1e717b0a110a380a01adfb09f9e34e09f877ff09dbbd9309baeccb098f5d2a095537f909415386093db680093ca3440931d263091a04a808cb9ce108c7baaa08c04d1d08c012b308a8c36d088ec9d50883b66b087d456408732ff9086df8bb083591010814753607ef062507cb813407c6446507b641fb07aa647607a6f79407a1618d07983db60750f592074491b0073325e007316b7307288681
  | 7, 2 => 0x12805c6a127da1a7124e282d123727b51231c29f12187da211c9fc591194d57e1182c6e9114bc14c1149c0921138b0dd10e2c1d610dc488110c79138109959ad108dfb00107c41a7105d8aea1044956e102f57db101e59b5101cf31010185dbd0ff9a7000fe61c190fe4caca0fd8b3870fb89c5c0fb172a50fac8e100f8285440f7d8b7a0f5e8c8c0f52f7e70f32a2810f1f72940f1d523d0f1c9d760ef7fcbc0ee2931f0eac46d20e68f5ce0e61f0f40e61175a0e5a0b6a0e5684bd0e2779180e2706c50e25fc200e2540ef0ded8fec0dc46a8a0dc2251c0d6a41550d4b6ee40d2562560d1a20270d0c54ec0cf96de80cf85eba0ce4df140ce474970cd4b940
  | 7, 3 => 0x19eadabb19d99b6119d6e25419cf2ef519b3ae6b19a5d4da198da481196926bf1968ee0f195e4838195b0937195708111947f11a19264f94191c880718f4153718c028fe18be4b2618b26e2218ad96e318920ce9186b8f5c17b10efc178afa521783d36c1769b970174309b41740cf13172f5743172c0c58171bcf5d170706f516b0e23816a13f011682538b165aca591635ced615c56983158342ca155737d0151be2a11515e2611503f23a14d85306149a4ea1146907d9146145d5144ddb3d143ab5891407586c14025c6513fda56313fd8af913e371eb13cd1cc613ca687b138bc72e13525f601345c7c5133bd6551335d6de12ee61b212e7b17412854d6e
  | 7, 4 => 0x210d89bf20ffcf5a20e5768320cb0c8a20b45b6820b14afe209b8874206d00e3204cfb9c204499a92014b8841fcef5c61fbc4f8e1fb06b1a1facd7a31fac604c1fa0c5941f92fdb21edef9701edb94fd1ec8cee61e82e74f1e67d1a11e55f5b71e3de7a11e0b09831dca328c1db188931da3b7e81d7fe65b1d64beba1d3c317c1d2a12ce1d1a31a91cc877551cbc6c011c54452b1c3e9a191c0377111bf103b41beeb9a21bc62dfc1bbc3d0b1b9b06e31b88b0a01b85b9a91b82791d1b6a58dd1b67bfdb1b5aa7ce1b401b731b2f1de41adb9ef91acf13831ac426e21a939d131a76b50e1a6abccf1a51c6da1a28899f1a19db761a0a201f1a0397ba19ed6768
  | 7, 5 => 0x2a20277c29fa197129e0e44329d1e5ae29c950112980a02b2963dc9e293c0fd528ed953f28e9a04528e7667728e07b2128d7aa4728c7a7d928b7dffc2885da4d2871e97b2841347c283dfef1283206ce282ec36b282e0aca282ca34127fd7f9d27cb0c8127c9fb39276e8c742726dd4727183cec26bb68d425fd7cc625c5d19325b4bc8e255eaa50254920962543845224ce7c8c24974d61248902c724795acf246f838b2443f9d9242a74e0241068ab23efb98523c774a923bd899023b7bdfa23b15ea923aa13392357c9232353dcf522b0f35f228c773d226708832222da9321c8f19c21b9d61d21701c6821677a51214d3e85213b8299213473fe21293440
  | 7, 6 => 0x30eebde530da716d30d580f830cc38d730c9794130c2219f307c5741304644a5302c87ea302a0ae3301c9a442ffb41092fd90f922fca040d2f4bfe372f3351e22f2133342eee210f2e8624512e1f778a2e1d68462e1add622dd5e4112dbf2a542dba570b2d4ca52a2d3564552d20474d2d0e158c2cfd4cb22cfceecc2ce1c72b2cc1cb2b2cbfb75d2ca5acfa2c5a83292c48e7402c229cd72c13df762be503562bdb54b32bdaea362bcb8a6b2bb1ca9b2bb14cc92b7d88e72b6d142c2b667bdb2b351a482b3290202b1f21562b18b8892b180f542afbe5a92af828982af1bccb2ada82fe2ad101ba2aca669f2abf74ef2aa950482a71985b2a5af2ea2a35c998
  | 7, 7 => 0x36f0ecf736c9e02f36be0bec3679213036727dff3620a03036202af7361f349f358f846f35823129355a85df354c0f9d353ffe89353b91213532e67c353190af352e52033509393735075c923502d30834ea9d8534e22c1634b61f7934b3dda734aeaf2434a23264348ee9a33465f32b345c48993457b942344da3cb344c3214340c055d33df7b7b33c4485d33b8069c339bc0b8338c9ad23389510b338555d33382681d336fd09c335b2d88334f6f94333fecef3326806b32f354ef32efb38032e0e3de32dfb21b32b97fb332b83beb32ac8e81328aacd0327079fb322dfbd031f3ad76319ed4c2316e3c87313d76fc31297a58311656bb3107d3ae30f18c7d
  | 7, 8 => 0x3ecfc2983e6a270f3e51fe3b3e4323093e2a98cc3e24e9a83e098a5f3e066e433de6cc3b3dded5bf3d6b71c53d5db2783d4d12c53d3ccd433d2a6e283d1bf2473cfbb5063ced2cc43ceaa2313ce6d2723cae1e923c7bdb083c0e328d3c031b2b3bfcc4b43bfbc27a3bbeecf43b6fdf4c3b1c19073b02a7df3b01a1ac3aefec363adc2b563a9deb413a6372fa3a5731083a46f6ad3a446c543a3c7d603a2658b939f7320a39f4a00339a04182398636d13921e01d3910511538f7929f38e99df938df448338d197fd38c12eb938b5cabe3893beba38880484386f850c382bd02d3805db103801c6a537f2c06537f131a537c9d2bb37af0f3f378a135f36fc3faa
  | 7, 9 => 0x45a4de7d45a249ec459ded534599525b457ce1024566e4914561370c455cdf53455b926b4515936d450d58f644d2e44d44b798d944b0b53e4477af8f445383ff4452ac384433319843f9671443f8662a43d4b83643cb05f943c11da543bdd24743a4a4f9437f917b43546aa6434d0023433c1b4c43360ffd431d689a431861de42f9159c42c5d3ed42a5c7fd4285b8b54260b36e424c735b41ff453e411de7c540fd5c8940fbfef940e06b1a40db57a440d2c0a340babcb240ba3bd940b8263e4092dffa406c0b08405d280b40587af6401e39ef3fc6f07c3fbcee743fb97d053faa646c3f65fe1a3f6527fd3f633f803f18139e3f014f4d3ed3f7bd3ed3818e
  | 7, 10 => 0x4e2ff7f04e2b846c4e18fd684df9f4364deb64974dcf06ac4d678b1c4d4706d64d4015444d377cf14cfebf194cc68be54ca36c064c8b8f134c8b75b34c36b62c4c2e2dab4c2e206c4c2b61184bf3646b4bf1bf454bd9d9024b9779ef4b940b2a4b8ffe384b5a26174b550f714aee95694aac3dc34a7fb0504a1e47444a058ddf49fdcc6249af94dd4988887949820f24497fc68c48f9d24b48c2b9b3489e7dbe4899cd7c488bcd034860daab485e62ff4852601f481091ad480fd2eb47f2ecb647e015e447add579473a6d924730b72146fc4b6046d9577146cfadf846bb4d2346ade2ed4697f60b465237e94646e00c462ac211461a3f50460741f345f4fb83
  | 7, 11 => 0x5539a68b551ac638550f9dbf55073dee550243ad54bcf45354bc839b54acc0f05478803b54566bc65434a14a542a9fec53ed22fb53dc75bd5396465d535d66b7533492f952d2780a52bc8da352a9d6ab52a95e5d52996d67528577355271f78f5270ec6c526187ec5247c3ba5244b62c52368d01521771ed52084b2c5206046452040edb51db4f1a51da055351d54e5151ae9cdc5198072c512cff1f50fc017750f30d1c50bf5a62509e3e9750500dc650429db5502d53ea4fbfe4264fbf79694fadd4194f968dac4f7b2b5a4f5a6fd74f1c75a54f13fa594f0a1a614f09552f4ee5520b4ee201a54ec9bbbf4ec079ac4ebdb7684eb3f16f4e4273d64e31041e
  | 7, 12 => 0x5d23ad855d0ef6f05cf9e42d5cf927115c9580285c876ec45c4617e25be7e2d45b7342755b32862f5b1b4a615ae5a6b55aca5d735ab9da195a82f9265a6b1ea85a656b815a5583655a391c3c5a1effc55a0d40f45a06035559d7146f59ab291f599470e7596611e259166efa58d6963f58c2ef5958acce9758a6bc71588e54645874c9ef58612ef1584265bd580cf400580aba2258039e4a57db40a857b0df8c578b5759575114f5573f27d2572f7d5b57106ce856f5ae6e56e04e1e56d12dce56bdef5856abf8c1569f4fe156590b9556415b8a5618d38c560e5a5255eaa36555e7a0d655d9162255be587455ba4f7555a0b5dc5586c77d555e5e365547c2ff
  | 7, 13 => 0x646a7475644de83963fb2f4163b72ebb63b2961b639d7a81639ad29463965c28637bac9563087f966305ed4162c7ad3b62bc2e5c62b4f35b62adb27b628d611b622666ce61e8119961cb2b6461c7627361ac1b6261a651686188f980615f992e60e5b79460d48a0e6098d66d605c2bfe603fd0126013f45560072bb05fdafcb05fcd3a315fbb47935f8b63005f66e6445f6459b65f6310e05f6173f35f4a5e6d5f3975ba5f2aa0ae5f1e84675f0fe0325f0298eb5ed778485ed1d7c75eb51b235eb0206a5eac16655ea8c1a25e997e165e88f3ec5e714b3d5e6b98365e3abfd95e0f872a5e0ae56f5e0044cb5dda24d95dd275755d995c535d4b8dda5d241802
  | 7, 14 => 0x6aea83286ad963c86ac5e7666aafe6306a90ffc86a7f5aa46a6c21046a5914646a53430e6a167a296a161b426a14032a6a0e132669f143b269e273f269bdef5a69bc1caa69b46fdc69ad9a516991695b69904ec969821e2e69548d246944a172693e0e7b693c5b7b68ff83c268f6355068e7b9c468ddca6368c3f13e689eda76686e51d96852167867f8c41b67f1d26067c3a34567bd3c87679b211f67767087676e9031676e541967584919673f522166f8385566c5605c66c18c7966c0728d668dd8d9668549f7667cc29c667baab4666617376653f8896602e2d765af7ad465a313556584b432655c4e5a6555e603651d3f1b650c780064b22ab364a6aa8e
  | 7, 15 => 0x7313649972d87a3472cbaa7472bc21e472a64171729b2e077275c3b872428908722f6230720a698c71fe46de71faf6d871ece1b871ebea7c71e9a12d71bf1fae71afb55271541dde714ceead7127655871196b497116038170f3945670edda1170e8ab9670dc3be770b88ccc70a843f5709887087084376f704a65906ff5e9676fef05cc6fc2e2136ee652c66edf7c9c6eb7b6436e4f9af46e0a23226dc77a586daa670e6da0706f6d89a1566d72199c6d694bbc6d4fc38e6d4190ff6d1832df6d07b0436cfaaacb6c94e7136c8d3bdf6c7982e66c0ecbaf6bee9c076bce34d56bcc8d236bb38dc86bad69396babee2a6b9ca6a46b6c1e076b64eb456afb3f02
  | 7, 16 => 0x7bac4d1a7b594b057b103aa87afefb4f7ac3e1087abdc3087a7502867a5716df7a451b037a111e9c7a0e08397a080c4d79f805e879d53504799ec21179919d0f798631bd7928d9337928a430791a8997790b409d78db4aa878d8d13c78ba1d81789e7b0c7875cd7f7872cb1a786dfc597862d689785ddb1278101b4377fc92bc77f290d876eb98a276c0ec2276ac34e676883f0f767a08517665ae3b765fad72763e94ea761b510f761777c47600854875f001ec75aebed275a64150757cf46475603d34755c77a174f44fdf7480d24774730a657440dbf174391d8f743129e874289a0073ff5c9c73ce3f9073c24bca73b7125c7394462073722950736c3eab
  | 7, 17 => 0x82b0af5c828c74e782771924822c15b1822349e28218367881d98f19819b4b0881975c2381957b35818c116e81573a69813e6f72812cbdc38128f3f380ec66a580de33ee80d3e75480709cc7806943d18065b407805cf5f780458e7c80093cfb7fda735e7fb3d6507fa5a9827f8b37257f8349fe7f6cac797f69ef527f5a79ec7f4a638f7f3fea847f348d087f295a5c7f1dbf9e7eb814087e5f5e497e5eb0787e2c38957e151cff7df4c6537dcdede77dc7732a7daf3cfa7d6e9ad67d4d4e7a7d3c27ba7d0f3df37d0176117cf872db7cf70da37ce68f617ce6542d7c9e0aef7c85f1297c6b304c7c6398ea7c2e85b57c22c8557c1ebfe47bde17317bd8a212
  | 7, 18 => 0x8aa2abe88a3c18918a2dd9ba8a22a43e8a053d5f89fc41b189f20af789dea0d689dcda8889d2c5c289c7447a89a1c81a898e270d896a347b895d1ba78952d794893198eb88df1faa88d0977b88cd9d7788c3bb4f88b5cdd988a143d8888b0dc6888486d18869664f8820bb4987fd75db87e29fff87b9c0fc87b698fb8791e4ec874f8de9874a584a873c288b869037a4865fd91e864ebeb88623f74385ca9cb485c3ded68592c1908574e55285646c2b8549cd208544060d850561f585037efe84e442d8848ff2d184787428845d48c08453f5e784135e9583facee083f73f8a83cbd3c083b31a7d838cae8a8369a809833c7e948315c73283079e2782c9e5be
  | 7, 19 => 0x91ecb7d991ec9f6e91b813ea91b41eab919894d3918848ba9180cfe5917c5ce29148a6d391355c89911a90929118537990b04f6a90a0c47b909436919063d3a490514fdb902705c5900e35ef8ff3586c8fe691558facd3798f8b65ae8f333a9d8f2d48e08f04a80d8ef1cae28ec351418e7ef1ed8e7042ff8e6302838e5910f58e4b49138e3ecefd8e3d634f8e26e5f78db72a9c8d9ceb668d8425078d4289378d3aedf48d2939978d19f2068cd297818ccad26d8cca56eb8cbb13f68c823c608c479ba88c3afb688c2a30e88c1601b88befb9a88bd6858c8bac2b128b6254468b5e0f9f8b55b5f88b4eeeb38b29558b8af653848addff2e8adc53a48ab8da6e
  | 7, 20 => 0x9908146a9901f2a198fd698698f5fe4c98b9baf898a79c4a98a206619836ef26980f33cf980cace7980a205997d1cea797c2e25797bc23959781008d9773f4429747c874970f84cc96d72ef996d0132196816d65964c72dd9642223c96305e10961938649607d66b95dd264195d908dc95c7433b95c2472a957a442795780f70954d6df6954a07bc94fc3fe894ef27db94e8795694d4c4b194c57a9694c39df1949a118394701f069466b5f3942f6b3b9422348a93d647e993d56e6b93cc75b393a2254a9391cb82937b543a93702416934ff48a9340ec7093384e8a93050cdb92dc81ee92be588f92ace0bf92646ea39246ee2f923619c091fc78bd91f26bdb
  | 7, 21 => 0x9f7f2c7f9f6c35d39f5c29a69ef9a3b29ef32a5d9eb0b08a9e5445bd9e39f6b59e3660239e33d4ec9e2dbe589deb9d439dcf7e389d6f612f9d50ed189d3e8f329d19f3d79d168f169d14bd429cee05e09ce503cd9ce4fca09cda7b1d9ca61f269ca0aa3d9c926e6c9c6d66999c663f1e9c5cf55e9c4bfecd9c48f42b9c39b3159c31e4e49c0945a09c02ad709c029e899bfafb0d9bf290959ba3ae399b9703f59b4657049b2df4969b2a611f9b0132a19aeb76b19ac056629abae1599ab8455a9a997c5c9a35e86e9a23b0e59a1dcd2a9a1dc3629a05b94e99b6c88099b2b20c997a206d9973b2d999542108995097ba9937be1a992a2509990ffb6b990b3168
  | 7, 22 => 0xa6b0199ca6afc532a697cd48a6964205a6768364a669b834a654376aa617e03fa5c97b4ea5c39619a5c15860a5b35314a5a85f83a5779ea3a54714f0a4d35194a4cfed9da4c99a55a4c7102da4c25faea4b7b929a4b49252a4a09dafa46581c7a464d27fa4532fdca4426d47a3ef72f7a3cd7d04a3be3031a3b07871a3a12717a39c9fa5a375a935a3731f65a35426d4a333f748a3014940a2f85caba2e90f99a2e8a905a2b556fba26fa34ca251d24ba24ca910a241a4fda2193e41a214873fa1f43093a1ea4d8da1d908d0a1c22db6a1839106a1605fa0a144a119a120cac5a1146739a10eac17a0fe9350a0b8d9eda0979903a093d74aa0855b69a03eb38f
  | 7, 23 => 0xae554331ae448bcfae368c74ae288fb8ae023e44adec394fade70d20ad2a5befacf3c570acebc603acbb0078ac8550d0ac203c81abf9e0bdabee24d7abe218e6abe05ce5abc687acab185bc4aaf7e2b6aa96c495aa79c440aa524e68aa164d5daa0140bfa9fe6fc9a9f9e481a9d75593a9c34916a9c107f7a9baf1d3a9925c3da9851227a9744f92a947ea86a8ec1728a8e5f55fa8a72a10a89dd0c9a89dbdb6a8819eaba85bcdf6a84315e6a82ed5cca8255610a82101fba7f0afa5a7ee2317a7ec13cca7ca9047a7c6ddb5a7a02653a7752a14a76cd643a76b4f4da74ab554a7352dc1a73369e3a721479da716169ba70aed3fa7070867a6c478bfa6b4befc
  | 7, 24 => 0xb6f23285b6bae3a2b6b07254b6abb2b8b6a0b6fdb67cbc80b6465e6ab645a547b6358400b5e1844eb4989510b46b6fb3b46a988ab437329ab4267005b41a7aaab40e271cb3f91853b3686ebfb34d471eb320141eb3116d36b2fcdd82b27f0f80b23ccd8fb2274a87b2069b61b2040519b20383f1b1d723d4b1d467c3b1c0503ab1b4e3bcb1a60c98b18896bbb1838f47b16793c4b128a3d7b113c2fcb0d8a0a7b08e6291b086c2b3b07b9bc1b05f3adcb03b1c5fb00c731fafd5efccafd59b76afc14a1bafbb9781afa5906faf957413af81c9c5af7e5c2daf552038af470c66af16b136aee9412baede2913aedd696eaedbeef0aeacd1bbaea64bebae7c8ff5
  | 7, 25 => 0xbe76a2b3be69a579be4f2cdbbe45354bbe3945efbe1aabf5be1a8f32bd7ea937bd5c6ceabd559db2bd472875bd16353ebcfe4169bcf80b4bbcafebb1bc885194bc58e120bc4e049dbc1d1430bc025941bbecc5edbbe6e79bbbdbb2cabbb4f983bbad64cabb37a523bb2415dcbb1cdfc7baefed5ebae2b179bad3d682ba91bd88ba74eb27ba5b097fba4ca64bba0740abb9dd9279b9ca7d3ab9b0c887b9a8cac8b9a82248b99355ceb985498cb979adf7b96455b7b95fd050b93a9098b9238bb6b9060e27b8e5f47eb8d24840b8b4c543b8a7f7a4b8997bc3b8908438b86dbf0ab82ebfcdb7a8f6efb79e0a6cb7978207b78720a9b77a4e30b74b5560b72f4b60
  | 7, 26 => 0xc5d82793c5d622bcc5bbbdecc5b6146dc5a16398c59bd0c0c5825014c57fd30dc53eb494c53b428bc52281dac51c57a0c4f17c22c4bff0edc4aa4648c4a8964ac45b15b3c4009011c3fb7c9bc3b875f4c39b87c4c383c5d1c35bf766c3566e41c2e0e040c2df77a7c2a3c6b9c26e9b1ec255bebbc22b236ac1fd94bec1b1df49c1a452f8c18ac36bc1876cc3c1438dfbc0f7c5bac0e46e0dc0df4715c0c698e4c0c3705dc0b2d9e3c0a7fd53c0947713c091d8acc02871dec01666bdbffd43a3bff9e191bff6f749bff01eedbfc70d9dbfb0bb14bf8bb83bbf897b90bf851e63bf52f044bf209b15bf1f539ebf1361a9bf12365abef5b719bed1f422be994a1c
  | 7, 27 => 0xcd679aa3cd2a8075cd2585cccd1efd67cd14002dccffafb3ccc52a17ccafb531cca69450cc94d1b4cc930831cc3ce3decc32d0cfcc32a41fcc2a050dcc1d501fcb9f0c58cb916788cb86f89ccb7d8f0bcb6fcf27cb349801cb0f48bccb00e285cafc3a61cae7dc61cae77027cac188fccac0bd15cabe2c2bca9ce0aaca8da38eca7b84e0ca546425c9f3d846c9d17411c9c45eccc93668ffc900de10c8da031cc87c4895c86aea85c81824b5c80ecb22c7f1097ac7e93d08c7a338ecc79f559dc77fe4a4c77de6b2c75e4d5ec72a8082c7082f39c6e329f2c6d0b546c6af14d6c69ee660c66a9b2bc64f1131c62abf24c629ebaac609a241c6054782c5f87b2f
  | 7, 28 => 0xd57f7a4cd57be9eed54ef1afd538350fd51f7162d5068498d4f171c4d4e45749d4afca6ed4767f3fd43a869fd40806fed3c51035d3c18111d39eec29d37217a4d367c88fd2d4b27bd2b65212d260a3bed2576f66d24558f5d20a21c3d1e73f53d1d4b423d1cce4d6d1c97d5ad1b5c20ed1a82bdbd1967357d130e37ad10ff778d0b92cb0d0b4fa72d0b349a4d0aa9ba2d0a4ecf5d0941b5ed087aa70d04078ced037e5f0d011cc5bcfed907acfed8f17cf85f5e4cf7f2372cf73c5f6cf0d3626cf0226d4cef7f5b3cef74cf6ced624b3cea83e58ce965aa3ce90fb77ce6d09dece4da837ce43ae61ce2cf911cdfeaeb3cdefb0f9cdebb28ecdd100f8cd9cbc7c
  | 7, 29 => 0xdd2adc35dd23dae4dd06e3d7dcf65b6edcc5e0e2dc9c05d8dc8e32f7dc8da6cedc885626dc79da45dc46d9ccdc423288dc335610dc15be7adbff3966dbdb7338dba0175fdb94eee6db4ac3addb3dab48db27b5cbdb24685edae88338dae3d806dad3c4a1daa0213dda803c01da6a175ada61dd2cda5196cada05eb88d9e19eeed9e0ee8ed9c3afa4d9bffc62d984ba31d95bb36bd957ae55d8f5ced4d8e17f45d8c624d8d8c3bfbfd8ac4d0dd84a88e5d83e9696d8192466d7f2cde0d7899138d75e8d0fd73f0427d734ab98d6e7a459d6c72cb0d698d3ddd681672fd645b06fd61b5029d61a4d78d60dee68d5f29d01d5e8a824d5e6dcbdd58aca70d57fac65
  | 7, 30 => 0xe539a626e5325c74e529b284e525853ae51c37cde50cd6afe4b92357e4b4bbade4a63fcce4966ad9e46fd774e46f7636e40baea1e3e8d0d8e3c5b34de39da959e38f2d78e38d9811e37f5dabe3764d97e3501380e348efe9e32e8ce9e32d7cebe325e968e2dcb27ae2d5d295e2d452cfe2a94d28e2a3a791e27552aee26d9beee2295a12e1f74cd8e1f35799e1c1c407e199c4cce1340614e10162c6e0d36f7fe0addcd6e098fd30e08cffe9e06dc73be04d6edddfe7fdf1dfdaf464dfd191d5df99d6a4df7c72c1df6ad04adf43e0fbdf138139def0ce67deba2771de9849e3de786353de53bb01de510c9cde4dbcd2de49630fddde2f58dd659b15dd4c907e
  | 7, 31 => 0xed2d3eceecf958ccecf0c9eaec882d19ec6e369fec4cabf8ec41d777ec1d97a3ebf106b5ebc3e23debaed3bfeba52384eb9ae429eb7e1f2aeb584f55eb406b8feb222eefeb1daaa6eac36ef1ea5edef2ea51b237ea4bd33bea1a58a2e9eb6b25e9dee59de9d791d3e9c5a1ace9b170b7e98385d9e94503d4e93d90ece9378b9ce935373ae92abc3fe8e13f4fe8e0e302e8b1d14ce891f0a6e8904fcbe881f5cbe86c2434e843adcfe80b65fce7deeac6e7cb3a31e7bd6f55e7baf5ffe7ae652de75621b1e7311744e70699a9e6ed781be6d3c175e6cd002be6ac88bce67ed2fee6334511e62b425de626c786e5ff52e7e5f2c308e5918ca6e56ecd2ee542f83b
  | 7, 32 => 0xf4a4bab5f48e01d5f47712f4f43f2e9ef41c0488f3efb15ff3ee0630f388b712f3733036f33a2cc7f334163ef32da28df31ab1caf280ddebf25261f5f2091ed0f205c88bf1f25b1ff1de31ecf1ce1097f1745549f136cbbdf100029ef0f464fbf0e56584f0d31038f0c49457f0ba83bff0a4ef4bf07fb84ff0799319f071128bf04f03a7f04df3e5f0296f4df021a4a0f01def1df01745ffefbef722efaeb364ef57b8faef488b4cef2c4c96ef22e6deee91d2c2ee88cfecee803053ee792fa3ee4da33aee352a56ee2cc9b6ee12c54dee078a72ee04b134edfa9f19edf34286edf00c4cedebcf4cedde780dedc45974ed8dcc81ed7dc820ed7b3b92ed5fa32a
  | 7, 33 => 0xfb50f6a5fb3af9c0fb2bdc30fb2abd33fb2332fefb155584fb0427a5fadf8f30facfb439fac0c83efabd7400fab0dfb1fa4e962dfa2b1dc8fa25ad8bfa09d96df9d77abbf9b38880f9a9d083f9a5f583f96ef36bf958a086f91dd435f8f67d9bf8c4e5c0f8ba995df8b23fabf874971ff84c9415f848f742f82d5c05f821a1bdf7c661b8f7c46fa3f7813a1af75bf337f75ba0adf7577d9df6fb34a4f6f4ac3ff6f4507cf6d72280f6cfb816f6b5bc52f67e2edef670f9e1f66671a5f65a426bf657570af65743f7f65218f3f6142bc5f608b43cf5e05daef5b4f1e4f5afd511f59dd1eef5987a05f5758f64f50f864ff4f3cb40f4c930adf4b635d1f4b303e2
  | 7, 34 => 0xffff0634fff71a6fffe565dbffdfdb5bffbe385cff945926ff89b8c6ff86098aff837588ff5580edff46578cff3d1588ff240c18ff04bbedfedd3cb7fe971ab2fe8a82d1fe7e7e7afe7dee36fe24198cfdc10f86fdaefc54fda7dea2fd676c26fd571895fd3ce5b2fd380cd7fd28522efd00dc56fcf84403fcea0b93fcd0fea1fcaa473ffca656b4fc8bca0cfc6732fcfc457a4bfbf0f4d9fbe8ec30fbd00c98fb8ae63efb6e0f26fb68d46f
  | 8, 0 => 0x17c67da7179ba568178028051773f91517416487172f574316c885cc167ebc1d159b56a615303b88147be17a147387c8141f8fdd13b478a21387a9d5133606d9131d3b5412b53745128177ed122bc8a911c9fc5911b6e00f10eee49c10dfc44d10af5719109989db108a8de8106602d20f49ff2f0f1faec60ecd7e060e9187990de1f81f0db3a33c0d4c5b2b0d359d660d31a8270cda57470cd4669f0c5bdf350c11c00d0bedd9ed0b8bbf6b0af1fed60a9f6c030a82318909d69a7109c8d28f0907828d08cb2a3507f0d02407a3890607852a5a07540f0806d33f7406940e5505c078cc05a02dba0544cdf60402104d03e5727602c7e1c60132a60a00f26ece
  | 8, 1 => 0x2dbb214e2c8995d12b7a0cc62b5379482b3ed3972b384c952ad2a9b42a9cb8fe2a5066c52a339e292990644b292c0d972900b4f728a5bcb427a4a978268e2ccc259565192563fe1924f1d90e2492319723937e85236bac9322f2b3902238b79e2232fccd21f40ce021d460ea21a9023c214704ca2085ba6f204508b520321bce1fe30b431f505e561f2e01ed1f28e87e1eb180c41dbf2e791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541c91f0b51c8d2d2f1c3bd1d81c1160c61c02e4e51ad3e37a1a51558f1a3039c419b7803119b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae18b98c20189246be186b8f5c
  | 8, 2 => 0x48a30f48479295b94749554c46d95771467e6c0145d1eda14541e848452bb7f6440fed9243cb0728438c549e438a0115436b49e542ed440f42a809fe41a234a6417604ab414c6349409e34a43ff1a89f3fd89f2f3fd242ec3f7906173f643da43f521ef63eca17bc3eb72f933d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cc117773c8ae61d3c79d3023c5cd0913c05e1c63bcc4b8e3b6da8693a9cdd1a3a4a87f93a1aa6c2399835713889bf72376a4f6936aa1577369a694335db239335a8333933dbc03533ac494933833edf3354954532db8bcc3265f79931c32ec331b30d7c315f0dca3069bd2d30161e8c2f8bb0982ee5f83b2ea7d59d
  | 8, 3 => 0x64ede01564bb1a6863ff7f4763e020e4630363cc61fc5c7a61b0ce8d619f6a456131850560c081b760965ffb608a602b604bbc7e60364b426013f4555fecffb25ebd6c475c6c86d75c5597f65c0a89655bf8a09c5b7badac5b1760205a9a33625a910ab55a448281595bb8d457c46348567057c4563a363755fdc57d555e780a552f3dc75514da2a53fc1e265370575c5325690852d41b9452b2351452652dd551a2f1b5516466395123e01950ba5f8b509cfade4fed6a864fc5f4ae4f85907a4f1c75a54f01e97c4ed13bb34def43ed4cae6cf64c8d80f44be20cd84bba97004b8b4c2a4b0d46544a93910d4a258bc549c137dd497c382f4937a4af48be36e9
  | 8, 4 => 0x7af98ef17ac3e1087ac297f57a98c0657a5ac6337a080c4d7a076bf279fc07f67937382478e4f5a278d7caf178ba6f2e78a5dbaa787e65d27875cd7f76e1ad9c76b73a477663a7c6764d3db575b7bbb075a33707759045d874e1c74f749a204b743822d9742c1b037414985b73ca1d9173be14ec739f2b397278be2071e3fb2171cfa26f71801e447082196870227bd6700149d46ff5e9676fef2b266f36b6b86ea16f056e3ca8b56d42739e6d16df326ce0bd3b6cb455396bf5ec266bf2d3266be3cd786b9b78996aeac5db6ad542766a866f276a314b076a20792e69904ec9690b818468f8c50e67a3692b679b211f67416bb96722ad006716b4736640f86d
  | 8, 5 => 0x91ffdd07917f8e979150519690c13cd3903af60b8f95124e8f0950aa8ea1b5b78e3118c78dcbb1a98d29a2818cc74a0e8ca877188c0b847c8b9a7c8c8b3625d889941c6688c8f86088c3fb8588a3b6dc8889de68886268908861fe1387abe572872633628646d6de861a5c8185cf5b4385a3bc0f85823cea857f377785776cca84d2c17584013fe783b31a7d83490ab08319913682fc9636824f20f6824ebd768246921481a2fbbd816c4ed8814773118128f3f38124f5e781127705810644fc80d29a3980b185228077f719804dee4d80067e947f2d59fd7ed5e67c7e2a903d7de7aeeb7dd7bdf57dc3c7c37db0481d7d57e2b57b9abeb87b7c8fb07b436789
  | 8, 6 => 0xa6ea9da8a64e8b36a5ef21d7a5c5513da5b35314a54f6f2aa54e664ba549f6c7a52b97c7a4c92733a46729c1a451de4ea3d3d878a3bebdf8a3ac4ce7a37b0919a184c90da0bdc985a05927dd9ee8568d9df24a1a9de491ff9ddb52d89dd97e959dc6e8679cf9c3bc9cee05e09ca6bdbc9c4dfd449c26fc249bea8a5f9bca85189b87d20b9b4c7f429b2df4969b237b579b0132a19a8d182a98fd6fd798b9baf898a7fe4398a79c4a984600d19839f57d9790a9e0977c745d97181da995f9626495cf505695b97c50959764f2958aec45956af0e495546bd094dbd1b49492ddb2948431fc9406f9df93a06ffc93080b4c92e1305c92ace0bf928a0576923c7675
  | 8, 7 => 0xc3101f35c2157f87c18ac36bc169a7a0c1522335c11b76cfc0edcc81c08ae272c088584ac026c9e4bfeb7902bf75efa6beb9a4c8be769f18be435d69bdb79b24bc58e120bb553d6fba322c81b9a45e1db981579cb96ac126b9653685b940c30cb93140c9b8793e82b806c79fb800f691b7f96484b7794bf6b6b375dab5f481dbb5e0fc76b535655eb51da5ecb3ef6d88b3c7f7b0b399a266b19e29acb0bd8805b0b06ff8b084e60eb0316723afe37ca7af8e44b8af359018af0a244eae6ff2a8ae08364cacd99b96aba98afbaba7945fab478d89ab2b8525aac987b3aa6baa8ba99d0106a9536d8da92e1f67a906a98fa8fdcabba8dc75baa88b9f08a87a7848
  | 8, 8 => 0xda067d68da025fd3d99ad6ebd963f390d916e5cfd7c3a15ed7a6873cd753c3f4d749a837d69e5019d676da41d5e8a824d5be2d13d58f793dd5549debd5053b33d42445edd4034cd6d3f12e28d3bfef39d35f5289d358ca24d308e0d5d304bc80d271ba71d23eabb7d118e234cff609b7cf54f589cedaf033ce63f497ce276027ce16f6e3cdef810bcdc54d36cd819857cd578ecfcd52d7cdcc3ce3decad7f953ca965058ca93785dca5896e9ca317aebca1e5d15c9ad816cc972257ac92fe007c9123a57c90dcec6c7fd48dcc7abb727c77d5d96c6dc9e7ac66c1ee5c6579413c629c73fc5742e9cc5547d17c52d073fc440432fc3dbec7bc3753fb4c33bcbb0
  | 8, 9 => 0xf85d4df5f8037aa5f7a272fef779aaaaf75ba0adf6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4c886ecf4643038f42e45c1f3c7c4c5f36e4cfcf1dd36eef0715766f029aa86eecba126ee18b783edacebaced6973f8ed03ec8bece124ddec85e6b5ec663512ec361648ec01c0ebeb7d2b56eb406b8feacf38b1eac36ef1ea5d0618ea36d74ae78c552be72b167be6c3db03e6a45857e6918e0be62388c3e5685c65e5563db7e3a3bb46e3412cc1e337d007e2d5d295e286305de27df1c3e1f93430e183f5d5e042b81ddf1b03fddf0b1436ddf5fcc6ddce86eedd48b4e0dd44ebefdc52138adbe0235adb4ac3addae1e332dabcacbbdab6ff36da5501c4
  | 8, 10 => 0xff89d50dff652815ff257e59ff0a3806fee73185fe09dc14fdf7bd66fdf4a2a0fd95bff4fd1304b1fcd4c3e5fc4e4806fc453af5fbe33d83fb1f7172fabd7400fabb6945fab21684fa359d84f9d0f0ddf98cef47f8ec2452
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b749d50ab40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce73ba453601957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84a00400000010d40080400c021a091810010005901302000aa86a006020052540434c03b28002c80a017118943402402002826a10a6020042540414c000082a88849800010d45081301e2292a021a804006114d424c00008ca8864980001845250d3020000000000008000000000001788c4a1a09201001095010d30000230a090a6020061514204c06306c28242a01801582150d301eca000b202806000000003841c00ca21a42980801845250d300c2300a4a1a804000000000001a38a09a842a00f11495010d400
  | 1 => 0x808244020063509048c080000202051008000000000003000004281c406000000010441c0000014091008018121402303003088a992604000000e04880c0000000648838009945002302000000301c40400001150388040086a2862981000d805412303000004aa0040000000d4048804000002a091008000053509200000000000001000000c904880000001a8209000000000041106000000b21a402000010d2048040000212869000018453509302000002aa0040000000004244180000288809010005940012303
  | 2 => 0xb10a406000010004880c00002988290000006059093020000000000018000000e04880000002028010000000058c920000034428246060046485038c0c000021a03100000004000a2010000001024400004240e048c08000021a011008000000012106000000a81c4020000085048804000502c86981800c9018123020000086814402000010d4308040000000030838000032402200000320b21a60600650c9048c080000228649000000005909200002028a1026060042540434c080000000000048000041504202
  | 3 => 0x32a42a006060000000048400000021a86100000000081220200000000000140000109038800000010a86900801894340630200000a4a1a4000006941214c0c006a80409181801805250d30200212030246040036485048c0c000000c091010000045081203001b28a0046040006855400c040000000010838000042402200002b042a1a6060026514104c08000301c091810001a32412302000008690a40200000954108000000282429008000041006202000006480c4040000140434800000101c091818019521500301
  | 4 => 0x8a082404000011421480c00c0a9286981000000000610600000a421a402000000204880c000002c429008000043501201000004a80c404000000000001c0000202409008018c45485303000000100c404000280e048c0c00c022a4298180000450412000000005024406000000023441c006c02a09181000004350020000000a2a004000006855400c0c000021203101000004241220000000868044000000115214804004281c0918180000434122010002a070246060036141214c0c000100c07181001804340a303
  | 5 => 0x30a8a102606000014d420804008c992011810000041504200000008081c400000010140080c00000000000100000424062000021a8a192606000014043480c0000004071000009500812303000008a0044020006885038c0c00c021a09181800000004110400000428244060003816424c08008002c8098180000104c9206000040b192604002540e048c0c000a80409181800d505885303000320b10a60600000411008000000004071018008525412303000006a10a4060021402048c0c0042804071818000040012201
  | 6 => 0x301c4000000085008804006480403181001154508530300000a22124000036514008c0c000012a031000018d42402302000004081c402006014d424c08000022a07101800994000630200004070246040040485400c0c00c090a0718180002028123030000042a00402000010d00880c00002888690100000454c920000000000000020062514314c08008c90a0918180119514c9302003128682460400001404348040000000000058000041002202000040b10a6060046141214c0c0000218011000019443402302
  | 7 => 0xa038804000102c869818019421412303000008001c4000000000214420004a90a09181800004350420200000010244020000000008418000029286100000000080a201002120100c6040036485008c0c0000102091008011505885303000006a10a40200000550488080084a2820981001400590d3030022a8a19260400000d404880c000002c86900000000280e2030000403024604000008543480c006ca8242981800002040a2010000080a1a4000042402038c0800caa126298100119058c9302
  | 8 => 0xa4a1a40200000c901880000a0a808498100141500853030030242824606000000e048808000001c09100801495010d3020000084a024000032402048c0800ca10a011818000050105200001b20b212604000001632481800ca21a01181800991550030300132800246040021416434c0c00c022a64981000005050d201002028000c6040000101048800000a8280918100000215012010000064a024000000816424c08000000005083800004508120100034a4a1a604000080a038c0c000012a821010000035081203
  | 9 => 0x648244040040514104c0800000a8091010000000006104000006480c40c00000d504880c0080a128018100000510c9200000008201c4040000101424800002aa128018000006058c9302001aaa090a60600000003444180000192801000000005881201002820b10a6060005414048c0c00caa126098100115058c930200000a22124040046485008c0c00c4a1a01181000004040620000212010246040021540434c0c000028284900000005310120300000000242020000006048800008ca82649810000000091106
  | 10 => 0x1c2000000109414800000021a8090000119324123020000064a084040016500048c04000010a0710080119354853030000080024404000014943481800c6a120318100000008062000029a0b212604000010d02880c008aa824298180000404c9200000b2800146060061549434c08008ca8242981801090180e302002326480c6040000000038410000019209103001014000a303000000b2124040016500028c04000021a0710000000434122000000080804400000010103880400c021a03181000190590d302
  | 11 => 0x828044040000000038418000021260900000004041220200000000042000000000400400000020003101000000080a203000000020a2000000002038808000021a09101000004240220200000000042020000095400808000000064880000005010d202000000a02440600000002044040000000848800000030406202000008481c40400000c94048080000202801008000045485203000008a992404000000043440000000006088000000424c1202000000020020600000004344040000000050808000000100101
  | 12 => 0x84824406000010140080800002020510180000000c110100000a6a1240400000150488080000000200800000050509202000000010a202000009504880c000022a6290100000000061000000084a0240400000d5400804000028242901800004250d202000000001c202000001632480800001aa0910100000404812030000084824404000014943480800000280910100000324022020000000024206000005540080c0000000808800000032481203000000021820000000004244040000202071018000005412203
  | 13 => 0x19220c000008500880c0000102011018000042402201000000021a20c000001642480c000028a6490100000450852010000000192202000010940080800001aa091000000000012102000000001c206000011400880000002286490100000255002030000000082200000000042440c0000082071010000043412203000000021820200000c900880c00002280110100000454c1203000000020220200001413248080000000628800000000108101000008680440400000c1048808000012a80100800003040a203
  | 14 => 0xa02124040000055400804000018a09101000000590d20200000848044060000109414808000002c40901800004000a203000008081c404000005540080800000008008100000450c5202000006a90a406000011520480c000002a09100000000010110300000648244060000105048808000021207101800000590d2030000086992406000008530480c0000192829010000020402201000000b2024040000101008808000018209101800004001220000000a010a406000008104880c000022a649018000040412203
  | 15 => 0x8a19240600000d520480c000012a0910080000001041000000062804404000000043040c000010a8090180000059012030000080804406000000043440c000021a80901000000010410200000000802040000016314808000028a849010000042441202000008080c4040000016414808000002c20901000002040e20300000208244040000014048804000021a031010000032441202000008080440200001151048080000000030810000021500203000008498a40400000d5104808000020a071010000045002203
  | 16 => 0x8488100000000c9102000000020a204000000020440c00000004288180000000c11020000000082204000000002840c00000006288100000000c1103000000020220400000004344080000000648818000000002103000000000420400000c104880000000000708100000434c520200000a09924000000014048800000021a849008000042412201000008088240400000c5104808000002c649018000043501203000008a98240400001402148040000082011010000050109200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x400
  | 5, 0 => 0x1008064060201805c160541404c120441003c0e0340c02c0a010090200802007018050100400c02
  | 5, 1 => 0x1a
  | 6, 0 => 0xd4340cc320c4300bc020b82d0b02b03c2a078290a027098250902303c220840f0801f0781d0701b
  | 6, 1 => 0x13c4e0ac4d1304b1204a11c4912047118451104410c42104400fc2d0f83d0f03b0e8390e03709436
  | 6, 2 => 0x198651905418c621846017c3a0a05e1745c16c5a1645815c28158411545414c520e826124511403b
  | 6, 3 => 0x1f83f1f42d08c7c1ec7a1e4781dc411d8750e4741cc721c4701b06f1046e1b46c1ac6a104691a067
  | 6, 4 => 0x23c88220580188e2341f1248c22c8a0d889220872188510458210830a882018812004c1fc4117c62
  | 6, 5 => 0x2789d0dc270d00603c7f2704b12c9b26899260970742e2109612c2c254230e47b250932489124086
  | 6, 6 => 0x78940bc410ac972a07b29c780b84b03c1e298a5290731649828c061a47721c2e28893284612809f
  | 6, 7 => 0x2c85a1f80b2c45025cb02bcae09063188ad09cac0289a204622ac3715c5b140460e8aa104282a462
  | 6, 8 => 0x2f4840403a2f0bb2e85321c3a2e46f1042b2784e2cc3b2e05a2dc712d8b5018920acb40e8b321424
  | 6, 9 => 0x324c80e8c7318c52103a1047a22496104c403c2b30c582bc283088f0f4c13007a288bf2f85b14084
  | 6, 10 => 0x360d7104cf268693588d354792c4283504434cd209cd1264d033c3a088483384c0accd3302b32cca
  | 6, 11 => 0x280e438c2c1fc6508896388283842d32cb0264e02384a37cde374dc36cae0d85f0b427208da104d9
  | 6, 12 => 0x3bcee3b4dc10444160580c0b91dcec0acaf1249a3acb53a8de3a4410ac0f254e839c82398593945c
  | 6, 13 => 0xb0f80082b3dcf6260a229053194590881e0a0f53d0d4110083cc3a3c806104933c4021a0281ecf0
  | 6, 14 => 0x408534046c1b0e70ad0025c2a3fcb33f8d13f46c09835284513f0fb1e0fa250dd2e8770b4a61ecf9
  | 6, 15 => 0x308354209b1385326d0723c060682e41905411031644126c2b0ac82188502cc280a8060d86214848
  | 6, 16 => 0x440ef1dccc16c100ac3a0d42b3dd0f07d0e4341e1190c42c79428da0e8f33182734d090a0f70f45a
  | 6, 17 => 0x33d1845cd6194c7458351dce81e9151e914078771b113448771dccf444c3078c203c8e2703a2205b
  | 6, 18 => 0x48451480511d45726c970b11f138411111e35849414514751c0b0613a0b5268a446c933491a46450
  | 6, 19 => 0x9c413ac850ccaf1943c040494a8364a44109d282189726527499250810b49123270334881436c7d
  | 6, 20 => 0x4c0360892f18444248624b8443c4d74b483430791e40f09c3639c27370982e00e4b07912d2b138c2
  | 6, 21 => 0x454663e8d0330340d49a0b11b43c5f018ff2a82d428a94cc840b8502642f018f91e53240c362ed31
  | 6, 22 => 0x8230b52e4e93934d38104414dc99124b24d8261183a17d162141e4d4c632c063fc2a0d53416847
  | 6, 23 => 0x294974193f4f93d471140e4883a08b0e9050d80f33010248412d02d0d42f2bd080ad3c0a46523d3b
  | 6, 24 => 0x124c632cc65114318c690d4b50acc623c41470b514d34468d046142124a2504771bc49105401dc48
  | 6, 25 => 0x52c411514a0cc745243a1044b270631b1480eccb51d261502b2c4ef1c42d518490bc060d9452705d
  | 6, 26 => 0xf151540de53d4e3b806504890707f0d82d0e14d07c345106d0ac71214252443c0e9290b4411054c
  | 6, 27 => 0x50c655550323cc5094912250a169541e8901a40f1a0f91c4f426c9a105531e8495485925477018f5
  | 6, 28 => 0x2955b0183c3c536290842614c041230389c2855a0f0cc0182a5643703cfc2b9580180f1550455d56
  | 6, 29 => 0xb5382948e140f1170965790215d08088b203d44574354ac9b2bcfa32c6f105045700c280d9
  | 7, 0 => 0x1f16f3d16d125615b96d0e96c5ad6a3fc2a5a47e5a06259d665956458d62581610f03a24d6057c6c
  | 7, 1 => 0x5e83623c065e5075e17748d7617c9c278395b53a018415d4cb5d07e48d735c971259702582b164b9
  | 7, 2 => 0x1b07e60d835b4b9259825b58132c5f54839600415fc5a5f97d5f15f1116d59d7b0e5795c8360a058
  | 7, 3 => 0x164025b4026098a625662e50a1f8ff6202761d662797a618275889a3dd850fd055c09a4fc226111a
  | 7, 4 => 0x5b4ce32d6e6280e63d8a5c0b658574634020cc773318e584272d8026349a2596e62d8c5b58b2bd23
  | 7, 5 => 0x651932205032c9624d612942b2bd920e95f269781f16212d915cc624696212c0f0187e468cb6416d
  | 7, 6 => 0x48cb948d17669232e56666493144985d82b1dc0e5cd6d5ac336613f639971f1606599512d941e886
  | 7, 7 => 0x65d9767c410ec1f6587c6780661ccb104cb0d8020d5946759c588cb08d9b58578008ee61d9459985
  | 7, 8 => 0x48d6f2bda21f12348d6708da14e87c5c568259625e1a05d1615856b48d7b5cd6b48cff2bc362d47c
  | 7, 9 => 0x59c3b2e9a7104a50a157268af0089a698506019762835694e6691a357c0f5d02c32c3c678f733806
  | 7, 10 => 0xa17b1f83c0f1af6b99725822688356b58b69d714957b10427269676b1706ad976a91a6a5a858957
  | 7, 11 => 0x24c3c5ec845955f3a18218c7e588ff6c4b96c02b105235a0514680e5b92365d705917b17c3c1055f
  | 7, 12 => 0x48d9d165b958884271626d9866e1b72e45f48c411508f6d9b56d07c5c5b36c88f2e9736a49a10484
  | 7, 13 => 0x18cff6fdbe2e8ff0acff5987e258416f4af2bc355887c18c716f0ba469bb1c5ba6198721096138e6
  | 7, 14 => 0x678415ec715b5c251d9760da65ec0270441588415acff51d91605c066caf48c44168410f16c5d99b
  | 7, 15 => 0x729c95d05f7207103d6271d78259c626985714635bcee48c2b27d9932d235e165141c4258e817dc3
  | 7, 16 => 0x5b43c1c4413fd8665c41731625d14751d8672c022588924d716696b150490ac89258025c4791045f
  | 7, 17 => 0x378891f0283b8b923c960ac02678415a5d07088f1f8b62597b0adcf589be0adce619877345303ccb
  | 7, 18 => 0xd93f5949a4fd85754583fdd457c2a225d36fc4127171620cb5b4cb25962749627440207d236016d
  | 7, 19 => 0x32d621f97057c71761721608928182269780acff0e98d0f07c258ba761d7759cd0b4ba0d89e65022
  | 7, 20 => 0x17d8f0e97117d7b4fd835b57b5d93f0ac2d105612596d76c9918d1a0ad67769c05c9d95c85f6149c
  | 7, 21 => 0xd9712e4cb124b9621c56217b0ac4118cb96393a1c5df599de258282e42f0ad2357da2774ff4e9dc
  | 7, 22 => 0x197a62c7151d470cc960a0880896d3fc7e7781e259c732c9a5ed97609c70ad7a5ed862947e61957
  | 7, 23 => 0x68c625ec936018a74c02774502bde266de11f87e3fc772598b1207c5ec7c7809e2818b0cc967058e
  | 7, 24 => 0x2d43c62c02719e614c2b2bc7e51de55e0022240f70d9d66d7b3fcff790f46a4ba259b15916e78d8e
  | 7, 25 => 0x6f9e9078ff7a0895114303c3c1f8286b58a6fc5079d8a621854fccb0a9825ed6d2595f3d18562ccb
  | 7, 26 => 0x14197629ad169a70f0ff179e31043c5ecaf7a98a795c05e8ff2683b5c43b5b57a2e4360085e5d174
  | 7, 27 => 0x600960d56e03c7e6d449649af2d8027b0413a06c5c42b48deb2d9876f9b32e53f2597632d7651035
  | 7, 28 => 0x6397b0ad5f019ef0099e268cb1f90c095045cdee0ec3a5ed3f009925c168259b33a050088ff615ed
  | 7, 29 => 0x5c0ff789a75cc2227dbe3987a76c2a3798b421be6b049621a02e43c1f0b65ecff57c416515f2e833
  | 7, 30 => 0x5e0f76987c0f16d009cf10592009615cd3a63c446f8960d40f7c11a1f8cc3fc2b690020cd8e3fda7
  | 7, 31 => 0x594ba629d4338f70d5f123d6d0cd6032c5a1e85f3dc9663c025b59600835269de62c3c259c058587
  | 7, 32 => 0x194af5ac0f4e8b60ad8b57d80679a7679675800263d60615e9125e01f98d32d65599621c1f259802
  | 7, 33 => 0x5cc595e0415eccb145e16085165df42219e265745c57b2d83a17c0269d1f48df3629766a4e83fddf
  | 7, 34 => 0x84e0d8b93a07e6389374d766dd865843c01851379f50083a6582865c7a0d9705a8b3794021043c
  | 7, 35 => 0xd802468963984e23d735ed7c6519f5c04e0cd5d0f15f5e97b2bd7124dbe125c30adbe0ac2832df6
  | 7, 36 => 0xf1235e40f24c230a1702599b469855800f1f9b9644446143c1f893600936f433019c5584395f9f7
  | 7, 37 => 0x24d976f9230bc961e58d3fc63268961e56d580e81c16817c442e42758c0673c330d5977c99759425
  | 7, 38 => 0x18354697b1409c469235ed6b1059e48c796a9c964d7f2d8025c91a2d80f31923009976612318d81
  | 7, 39 => 0x635720d9ce5897257d7174db31219759844140ee2596b1c47e0ad837ad6d5a4715bd960d56e7e175
  | 7, 40 => 0x89a6f9ca26962105970d9972e9c33fc2b48c2a3c59f295e823d6929588018ee0f1dd7e43658802
  | 7, 41 => 0x65d8803c36621fa7ac7c57de80a87c17ccb32c3c57cb37ddd24c0536297e5a5625ed472d47e3fd47
  | 7, 42 => 0x5e8330d87e0a1b3755ba03d720f11a7ec893fd9a17d615b87c1419a2240674c996780232cb957d90
  | 7, 43 => 0x78163618285eccb0984e7787c48c7c1f18e5c5eb5e9e348d23468627f0b95b89624dda5b8992bc41
  | 7, 44 => 0x5eccb765f023d8e0ed745883b2e5627f51a5d0935c40248dec5c56d18c0255dde1b16e5c5c223d3a
  | 7, 45 => 0x23d6d3a0ff1c4027e5611f8775996b0a1f45495f5d0cf2bc2b7ed3f1dcaf0d5a418c410f16d221a9
  | 7, 46 => 0xac7169c795d16b51d745d19432c7e5849a7c088639be58884140cb3a16075c9a141981f89c2596d
  | 7, 47 => 0x589a7585a75803b5e9f15ac5a104872702b6080251db66449657d8e638481dd72258c6105660e9fe
  | 7, 48 => 0x801a77fc715b489620353fcee5b496468021c570220585c80248c7c1f9ed6f96e51c412580269d96
  | 7, 49 => 0x105882bd8a0d85f8087c23d1a62de92582b2250548c3c0e552585b1724021c422804cf615660b03a
  | 7, 50 => 0x57c931056d608595bd893b9710ad610ac960f1cd6284509e037088f5c499738412bd7b6282b639e0
  | 7, 51 => 0x5c0965c1be5893f12c62681e40099a1055f0bc2b18d76770ff1f1738119e6fcb65993f5c4ff64523
  | 7, 52 => 0x1047165c365d071141737dd5f58587105dd259e52e42b48dff48c020a0532715f6b002615e432c5f
  | 7, 53 => 0x5d82b27c225883c5987e3fcf45c56c7f823160fa4696e48c620ad23619807689658978644b548d9e
  | 7, 54 => 0x63c7e75df6169a76a5660ad7a3fd235dd606cdbe0e9e551c8f2693f00a055d19c5887e4fc0258850
  | 7, 55 => 0xe8966b0876287e29562225660b489008b9294022e8226455f5e9ef8198b595661056032c4959905
  | 7, 56 => 0x4e971720226f82b255f91ed8a009716acde2956b1f9705edbf3fd850ac480ad7581d8b008062ed68
  | 7, 57 => 0x584b363c961f96d731ab1f87a1c4500082814c3b0ad6e5d9ca3789c3fdf6718937157157ddb73c9a
  | 7, 58 => 0x1c59e639803fc36640705edaa32c0f5802b21173270067147e62c7e7bc6303ccb62d627547e4fd66
  | 7, 59 => 0xe83c1f82f2d9665b03c009d82683b0ad7673441581730091a3fc3c264cb0088f48c2b5cd6058973
  | 7, 60 => 0x32ca55fc025b42f32c0269d6d2bda524c3c5a96d709bf678933dc3b089a3580ff1b1890ce0858d9e
  | 7, 61 => 0x6b1620a1a70ad7c755ec3a00608c8f121fc7e4965e0966142b18c3a701f1728967d20561dfb295e0
  | 7, 62 => 0x295718053f5999b824715b40258d731c4963fdcc6557a65d7b799e50ad8b3c40e5840f7b82a62c8f
  | 7, 63 => 0x3dce8125be5ed475ec50268af5ec7c6e55f3fd767a5851f841009a717dd665c93144e96f9cf14ccb
  | 7, 64 => 0x1f83d5e0634fd8e64cb948c35625792e9857b8de7956d1611a0e9b0645ef0ad475c9471de0114d62
  | 7, 65 => 0x6f8ba259a948c6c5e9715e196224445c57657c0e4e83b038960ec507e022099bd5e123829973d0ee
  | 7, 66 => 0x5c55f6a1975ea0b67d7b48dd50889316199689cc51d741798e5ec337b18e5c596220af6207e77d81
  | 7, 67 => 0x80d475eddc0ad6e259971f85f8340257e0c1f16258093105620e9710f09651c7e0ed961f8331b11a
  | 7, 68 => 0x1c55f088533fc7e0d988784415ee0f2688f838964fd3f1f96e65c4e5b833791856d422179a72bd6e
  | 7, 69 => 0x1231957074cb65ed721258641450
  | 8, 0 => 0x855b3851b32e60f848ff008ff79613845e58480261402845d061e0d32df6008cb8403c7d8cb7560d
  | 8, 1 => 0x866183fc028558732e0d2e4961f9b385e0f5c61232ccb83cff5edae84e1585cff84e105c56e85a11
  | 8, 2 => 0x866175b61785a0d8461b86041846152e4026d21a858cb1f80265e0f7da0f61e0f7d9872e47e32ccb
  | 8, 3 => 0x6ba130ade55b5873fc025997b755d584d8784215259b4794ff7556d009b43fde56d17a3fdae58e1c
  | 8, 4 => 0x795b33fd6e009876d0cb7d9b485e1c61e0f86e1c61d7386e1b6d1658421483e16835ae874cb58613
  | 8, 5 => 0x7d9b4755b4874ff57db45edd032c7e6b9ae859d500a15609b48357b32c025b9b485e1a850cb84a1b
  | 8, 6 => 0x3fd878416261618850ff69cff59a0f3fe15854025edd05943c8461084a1261d87594962e61d0ad23
  | 8, 7 => 0x85d7b796103fe1d32e1a842168421361d8525a168516325a196161886a115ce0f32e1058cb932de5
  | 8, 8 => 0x58c7e83dd02598732db4852111f8cb84c0225a1432e1c85ccb85df683cb932d7b58c028660f86cff
  | 8, 9 => 0x3fc0232d873fcff741b36ba105e8ff8721c3fe1032e103fe1b83e1b8617a3fc025ccff1060d6ba18
  | 8, 10 => 0x3fd6157e131fa176ce1625a1461dd55861486a1800802848ff7420f32db45c5b43fdb47400e32e18
  | 8, 11 => 0x32e1261c0e69d6683d877d96d7da1984e0f8360d86e1058e178761d8656e3fe13840cb32dd58421c
  | 8, 12 => 0x8561000a1548e0f5cc9658ccb864b96d2128496332d828661583dae259b45e9ae3fdd06083c74211
  | 8, 13 => 0x32e168402b58962861d5580963fd8761ccb834cb48c966d1d56d03c259238682b48dd58498775610
  | 8, 14 => 0x7961284218862157943c850cb32cff849e50f17b740cb58cff865638660f7960d83e0f8696058997
  | 8, 15 => 0x6d1d01f80286cff86ccb61d8700a0f6cdb3871635c61b3fc96850ff3fe15594ff6b9d08461b84cff
  | 8, 16 => 0x83e0f58096875e55b610614417d8ff869b36d17384db46d1e584217861732e60f84e138721c6d041
  | 8, 17 => 0x8421a8461b0f0ff25a1a259b46d002609f65c61a8740232e1d61d7b8661261e1432e15754ff8461d
  | 8, 18 => 0x83d6e835b459a173fcff009a7740965e8ff599a7871b485cff86dd5754cb85e1c1f80257db458e19
  | 8, 19 => 0x599b359615009f648e1448d8783e0f6b92384a1d7d89683d738595f8697b86a108743c841733fc7e
  | 8, 20 => 0x861ae860960f0025820d65cb90f18758e1958197845b33fc0286096
  | 9, 0 => 0x3fcb92e43c2e43c0f0cb2e4b92e43c0f03c2e4ff3fc3c0f0b92e4b92e4b92e4ff0f0cb0f0cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 7 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 8 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 9 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 10 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 11 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 12 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 352 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 505 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 505 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 142 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 128 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 142 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18157372342943810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128445__k11_aux

theorem PEqualNP.Outside.V_meta_128445__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157372342943810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157372342943810559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128445__k11_aux.upper, PEqualNP.Outside.V_meta_128445__k11_aux.lower⟩
