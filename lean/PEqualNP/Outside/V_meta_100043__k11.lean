import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100043__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xff00ff00f0000000f000000000000000ff00ff00f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffa0ffa0f0000000f000000000000000ffa0ffa0f0000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffccff00fccc0000f000000000000000ffccff00fccc0000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffecffa0fccc0000f000000000000000ffecffa0fccc0000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (40, 104), (44, 60), (44, 108), (52, 60), (56, 60), (56, 120), (72, 104), (76, 92), (76, 108), (84, 92), (88, 92), (88, 120), (96, 104), (100, 108), (112, 120), (116, 124)]
def r1sG : List Nat := [28, 28, 40, 44, 44, 52, 56, 56, 72, 76, 76, 84, 88, 88, 96, 100, 112, 116]
def r2sG : List Nat := [60, 92, 104, 60, 108, 60, 60, 120, 104, 92, 108, 92, 92, 120, 104, 108, 120, 124]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [83752338078824]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd45ddc10
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001010101010101010101010101010101088888888000000008888888800000004400440044004400440044004400440202000002020000020200000202000011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce38e8e3bf03f037df8208fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcebae9e7bf97f7ffff869afff96
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (52, 60), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (84, 92), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (97, 101), (97, 105), (100, 101), (100, 108), (112, 120), (113, 117), (113, 121), (116, 117), (116, 124)]
def r1sG : List Nat := [28, 28, 29, 29, 37, 40, 41, 44, 44, 45, 45, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 76, 76, 77, 77, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 100, 112, 113, 113, 116, 116]
def r2sG : List Nat := [60, 92, 61, 93, 101, 104, 105, 60, 108, 61, 109, 60, 61, 117, 60, 120, 61, 121, 101, 104, 105, 92, 108, 93, 109, 92, 93, 117, 92, 120, 93, 121, 104, 101, 105, 101, 108, 120, 117, 121, 117, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [84787708323932, 62798216063036, 124576959126632, 62901698521148, 83752354921832, 124439047727205, 49603875789884, 124438983294056, 62798619306044, 93584944883804, 58400103029820, 83752354856040, 49603875203132, 58400572794940, 97982991394908]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 53
  | 6 => 116
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x77a5b4
  | 4, 0 => 0xccb3f65698cf155a92fec0f845db370b35f735b800f05aee
  | 5, 0 => 0xfe345c7cf543824bea4017bbe04b2a15d8f3d389d862524fd74b73fbca114328c200e281c16e00a0bf9902f4b9b4af34adafd494ab8cf6b5ab5564249c006d329b5cf0148983ed818589a3bb81e3472a812b41267f73c3867d999eb47b3198196b67b74762ebd7145cbb96405851d2e657964bba552e451f54199e145319f99e50c54d6f46e939d64666bb4d4653ec454564644d4036fb163dbf49c132eac2472d16a6a42aa4b7752589ac662311b82120636853121787ad0ce76f4d0bc63bec0a8bb3970705c0b202e280ca0232d8b5020dc463
  | 6, 0 => 0x6fc6b7e66e8678806b67b7476accefa6668cf68366624956663b838f610608325dfe14075b719aa55b088ec55a72ab8556afb06e4f7f41d24ebe5c544dbfe047488d192b47966a0c458b199e4564644d44bcb20b4406d36a43caf2a13c4285ed3b5f75ca3b42634e3753951935d51faa34ca3c1f345f24ad3312b0313178ef1d30aaa9962efe4ddc2ed027302c4490ab2c07dfb329605de028894ab42501f3f023d79c1322abcf352289c6312253daa820e0c8c41b4021d01a3d0cf51835ab3a17f7c4d00e3ddf2e0d89cea40c33af110a89ffb008930b1b06f0b1cb062260c704bc618504b6b3e704958a0f040579be03c590ed03ba8b1f026af8bf00cc62f9
  | 6, 1 => 0xff52d293fbdfcccafa0dd59ef7c3b9bff56a379ceaeeef9eeab8ccf5e863d3c4e5b43da8e269e89cd61221bdd3aa1b22d0bfe6c2cc8fa5d9cb8884bec812d1f5bdc46414bcc574f4b67c685db5cae217b59ad30ab4767facb3e63dffb3e497bcae2f43c7ab927ca7ab643628a8f12e09a58da79fa418ba4da3b6c3a29edf3e569ed4e4ef9d952cbd9c79d08195fb9d5b9245cfde8b634550869180ad85f13fbb8592918d7f8a54a57d9a8d127d33b5df7451403e73bf584e731587a772b00a0c72169887715ed5e27151dd38706a28d4
  | 7, 0 => 0xfe062aa8f2c48082d61221bdcdd223a0cccb0285c3e03a50bdf27411ab927ca7aa938d87a3933c6a9edf3e5690b8d5e98b6345508b1f343282fe925773bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d328aca9e3012a4f72b929a8120e0c8c41a9e14f319fc30e913fcf838040579be
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000cccc00033223322000000003300330000000000cc00cc00cc00cc0000000000000000033000000330000003300000033000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000c0000000c0000000c0000000c00000033203320332033200000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc3130313031303130313031303130313c000c000c000c000c000c000c000c0030203020302030203000300030003000cc00cc00cc00cc00cc00cc00cc00cc030300000303000003030000030300000cc80cc80cc80cc80cc80cc80cc80cc833333333333333330000000000000000
  | 0, 2 => 0xcccccccccccccccf3223322000000003322332200000000cccc000000000000cccc0000000000033333333333300000000000000000000cc00cc0000000000cc00cc000000000303030303000300030303030300030008888888888888888888888888888888a0202020202020202020202020202020
  | 0, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0000000022202220222022202220222022202220cccccccc0000000000000000000000003033333030333330303333303033333c080c080c000c000c080c080c000c0030203020302030203020302030203020cc88cc88cc88cc88cc00cc00cc00cc033303330333033300000000000000000
  | 0, 4 => 0xccc0ccc000000000ccc0ccc0000000030202020302020203020202030202020cc00cc00cc00cc00c000c000c000c00303030303030303000000000000000008888888800000000888888880000000333333330000000033003300000000000000cccc0000cccc0000cccc0000cccf3220000332200003322000033220000
  | 0, 5 => 0xc0c0c0c0c0c00000c0c00000c0c000030303030000000003030303000000000ccccccccc0c0c0c000000000000000033223322332233220000000000000000888880808888808088888080888880800110011001100113333333333333333c0c000c0c0c000c0c0c000c0c0c000c33003300330033003300330000000000
  | 0, 6 => 0xc0c0c0c0c0c00000c0c0c0c0c0c000033333333303030303333333330303030cccc00cccccc00cccccc00cccccc00cd1111111000000001111111100000000cc00cc00cc000000cc000000cc0000003030303030303030303030303030303c0800000c0800000c0800000c08000033330000333300003333000000000000
  | 0, 7 => 0x4444444444444444444444444444444622222222222222200000000000000008888888888888888cccccccccccccccf3223322332233223322332233223322c8c80000c8c80000c8c80000c8c80002222222233333333222222223333333300000000cccccccc00000000cccccccf3223322330033003322332233003300
  | 0, 8 => 0xcc00cc00cc00cc00cc000000cc0000033333030333330303333303033333030ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc3333333333333333333333330000000000cccccc00cccccc00cccccc00cccccf3003300300030003300330030003000cccccccccccccccccc00cc00cc00cc033333333333300003333000033330000
  | 0, 9 => 0xc888c888c888c888c888c888c888c88b33300003300000033330000330000000088008800880088008800880088008b0302020303020203030202030302020cccccccccccc0000cccccccccccc000333300003030000033330000303000008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f3330303333303033333030333330303
  | 0, 10 => 0xcccccc00cccccc00cccccc00cccccc033223322332233222222222222222222404040404040404040404040404040433300000333000003330000033300000004400440044004400440044004400440003030000030300000303000003030c0c0c0c0c0c0c0c0c000c000c000c0033222222332222223322222233222222
  | 0, 11 => 0xcccc8888cccc8888cccc8888cccc888b3333333222222223333333322222222cccc0000cccc000000000000000000032323232323232323232323232323232cccccccccc00cc00cccccccccc00cc000003300000033000000330000003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x41c6804041c6054042c5004042408840e18185404101804
  | 5, 0, 0 => 0x8590382140020e2cd885000839a1e2140170e5858350008399061540020e348985005c10b14414016160c508500083891a2140072c0c788500545832251400726488885001c5860621400214407885000838b060140020e2c7085
  | 5, 0, 1 => 0x838b4c21400216690885000900b342140020e2cd08500083a522914013080d1885001d10322154016160d0885005900b06214007167c89d5005c107166940021628f0850e4c1913a1580021628d0850008484062140072c2c1885
  | 5, 0, 2 => 0x848b14214030160c89d5001cb0b3421400216a488850e2d7113a9180021611308500085af2221400716b88ad50008584342140072c2c1ac5000858a5621402a041c583500094911e21401616101885001d4032275402716288885
  | 5, 0, 3 => 0x2660c8885001cb0b6421400216048085042c5101075800216698885
  | 6, 0, 0 => 0xe2c9832220eb80161019172218002160c53f10c0010716c843e600f4107160c43002e083bc160d800216ec19110c0038b06e9c88600083b8160c4300041c5b7222180360e2d71110c0010b080c88860009a83223c4300041c583682180020e5858310c00130160c8886
  | 6, 0, 1 => 0x9e20160c43020e2c1913a91c002261019110c0010b14444246011038b0644eb000e2d103222180020e2c19128c0010b0646188600083831e21f300041e103222180072c2c19110c00107820c885600083bc160c4300041c58322b58017041c5837ec00140160c8886
  | 6, 0, 2 => 0x838b34444300041c48b062180020e2c1c910c000072c2c188500085837e8443002e0838b06f9810b06288883ae00135160c8886000010b14404280041c8b21e218002160c5087cc00148160c888600083c706444300051858a22218002782c1a110c001078a348886
  | 6, 0, 3 => 0x83831f344300042c1a110f98000041c59a10a0010717308886001c5837221f300040c5111e21804b2a2c19110c0013c16101886001c593068c43002e0838b22c980020e2c19130c0010716419086000a50b064443020e2c1901075c00216288b210c0010b06048886
  | 6, 0, 4 => 0x5c107160c8300041c1911e218017042c18a22c0010b22c908860008583144043000ef0b0b062180020e2cf9110c001071744888600083d0160c4300041c59164218017041c1911ec0010b080df8860008383203c4300041c5cf062180029c2c19110c0839306444057
  | 6, 0, 5 => 0x838b066843000540584062180020e2c1d610c0010b08459086000838b075443002e0838b064580020ea019110c08584064441d700083bc16684300055058322218002160c89c10c0010b06288886000838b074c4300040c88f4221800216101887cc0010b06469086
  | 6, 0, 6 => 0x838b92c843020e2d7111091c002161019010c00107780c7886000a40b22c84300041c5bf64218002160c8a110c00120160c888600083bc16c84300055c20322218002080c88f10c0010716288086005c10b06450b00042c190422180020e2c69010c00b87160c8b96
  | 6, 0, 7 => 0x85832360430004f0583142180020e0df8f10c0014516288886
  | 7, 0, 0 => 0x41c5832220eb820f145832221c107160c8a110e0838b06b88887000838b0621f344041c5832221ee020e2c19110e0838b064445b7000838b06fc43020e2c9832221c107160c51110e00107782c1886041c5da064443820e2c18d2221ec820e2c19110e0010b080c8886
  | 7, 0, 1 => 0x57438b06444380042c191422181570e2c19110e0838b06447887000838b064443020e2c1916421c017041c58322c00107160c8086051838b06444380042c18a22218107161019110e0010706447886041c58322e443cb041c5832221c0020e2c8b210cd8107160c8887
  | 7, 0, 2 => 0x83bc160c8887
  | 8, 0, 0 => 0x107160c8886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83f80fe03cc60003c7e0003c7e0000000f003c00fc603f90fe7fff0003fff00000000003c00fdfc0000
  | 0, 1 => 0xffc3810e043fff21bc86000007801e3c000de4078f003c7ef1fbf000e00380f003f7ffdffffffffc0000
  | 0, 2 => 0xffffcc60003f7f0f80000fe003fffe000000000000f1f831801e03f9f31b365cd970000d84361c
  | 0, 3 => 0xc603f90fe4000cd97365cffc00000000fff1ffc7f00000780de7c000de4379f31bf7ff1fbf18fffc0000
  | 0, 4 => 0xc60000fffc0000d84361f003c7e01e3f180fe40000318000cd943ff0003c7e007c07f01fc0c0fc03f00f
  | 0, 5 => 0xc603800e03f1800003f90ffc3f900000c6fdfc0000303361cd873390203ffffc603810e07c00f1fbc7e0
  | 0, 6 => 0xc603800fe7fff0fe7ffffffff81fe07f390000c9a0003c00f003ce7f01bc0600003000c03fe0fe03f800
  | 0, 7 => 0xce4c9a3268cc6cd94000031b365ffffcc6fdfff7fff03380ce03cc6ffff365f003fff0003cc6f1fbf7ff
  | 0, 8 => 0x3c7ef003ff8ffe7ff9fc63fffffffffffffffff0ffc3ff0ffc00001e3c7effffffff1fbffffe03f80f
  | 0, 9 => 0x31b37dcdf7fe0f003f80f3183010c043000f843e1fffff80fffffe00e03f80f39ff67fd9f3e7fe1bf86f
  | 0, 10 => 0xf83ffefffbcc6fdff365cc600980260f00fe03f80fce4080020001801e40790c603f901e3cc6fd97f65f
  | 0, 11 => 0xf9bfe5ff97fffcd97fffcf83f8000003decff73fdffffc7effffc0001f807e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8fea3fffa95ffff5ad7dfea15aaa0f6a3da8fd697f95fe7fffa95ffff58015a856a3ffffffea57a
  | 0, 1 => 0x52820108040a5a01a80608415f857e3f5a5fe57f9fad7dfef7fbf405ea17a8fffffffffffffffffea57a
  | 0, 2 => 0x56a17ffa95ffff5f82a00fea17fffffea57aad6856f7f975a5fe57f9f73b365cd9714a4d85361c
  | 0, 3 => 0xd697f95fe7dcecd97365cffea57a95c0bfa15e8570d697f95fe7f5a5fe57f9fffffffffffffffffea57a
  | 0, 4 => 0xffea57fffd74a5fa57e9fad7dfef7fbf5a5fe4251a73a245cd953ffa95ffff507c057015c3e0fea3fa8f
  | 0, 5 => 0xd697f95fe7f5a09457f95ffffffa95ebfffffea57a72b361cd8700000015a85d297a95ea7eb5f7fbdfef
  | 0, 6 => 0xd697f95fe7ffffffffffffabfa9fea7e312048c9a1ad7dfef7fbca5a01a8060d017a85ea3fe0fea3fa8f
  | 0, 7 => 0x8c4c9a3268dcecd96245873b365dfb77fffffffffff037a8dea3dcedfb7365e0015a80002bffffffffff
  | 0, 8 => 0xad7dfef7fbffaffe7ff9ffffffffffffffffffffff57c257095c2b5f7fbdfeffffffffffffffffffffff
  | 0, 9 => 0xf7b7fddff7fe0fea3fa8f528201080434a5fa57e9ffffffffffffe0fea3fa8f7bfb67ed9f3e5febbfaef
  | 0, 10 => 0xfd7ffefffbfffffffb77e8404981260fe0fea3fa8f000000000001a01440510d697f95fe7feeffb7fedf
  | 0, 11 => 0xfbbfedffb7fffeddffffdf83fa8a802bdedff77fdfffffffffffc1501580560
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 94 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 94 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 94 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 21
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb4c956afa370e93f3b5f75ca314b685d0eb01f00
  | 6, 0 => 0xf13fcd1bc3e03a50bff9652cb71e4c67abdaa921aa938d87a843ace6a07f801a96a7afdc954d41445c54911346e10234328aca9e23fd6e6c2034d4b71c6130921884d7ae12a98a230b3484ef083565f40656eec8
  | 7, 0 => 0xd19c27b99041d7e287b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8010080100801008010080100
  | 6, 0 => 0x8010000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (50, 114), (52, 60), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (70, 86), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (84, 86), (84, 92), (88, 90), (88, 92), (88, 120), (96, 104), (98, 106), (98, 114), (100, 108), (102, 110), (102, 118), (112, 114), (112, 120), (116, 118), (116, 124)]
def r1sG : List Nat := [18, 22, 26, 28, 28, 30, 30, 40, 42, 44, 44, 46, 46, 50, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 76, 78, 78, 80, 84, 84, 88, 88, 88, 96, 98, 98, 100, 102, 102, 112, 112, 116, 116]
def r2sG : List Nat := [82, 86, 90, 60, 92, 62, 94, 104, 106, 60, 108, 62, 110, 114, 60, 62, 118, 60, 120, 62, 122, 82, 86, 104, 90, 106, 92, 108, 94, 110, 82, 86, 92, 90, 92, 120, 104, 106, 114, 108, 110, 118, 114, 120, 118, 124]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [85959984823400, 63902005880892, 112382889977938, 96886849294940, 127880074383964, 112348664451688, 50707699356220, 85891531696220, 83752369672808, 81613747403858, 127673107763804]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 38
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf66142ee5d4e0c7c
  | 4, 0 => 0xbfcc4e149cac38417e1d35464d995fe33b42f5ac17306bb8
  | 5, 0 => 0xf7cdf377ef1957f4e199d510dbb2263ad804597fc7f8facbc694a9dcc675e249c0092e8fb48cf011b017a17bae029481a5215dae989420c097af37298f07b1148cf78ba88ccd79858c3cc4e681839c2f80e3a0307bbadaf174da5fb6704f6b2b6e6888ad5dc38a5d59587bb949b0a42c3c36012f3595599133558371319e726f2b8e4913281ae7861dc9172f1311f551064b8773017503ea
  | 6, 0 => 0x72d8795172c6fc95721a0e6b71ceef96712ef3976fb17db66be170976806fd8b66e4770a6554d610638ee182609abe925de930955a52e0c7576f6dfb572f81a65672e95054a75818545b1f935204903b4e0eddc44b190a204900c2cb47d0e34d46c0ecab449e8a5c4074a3713c94abfa37c11af0373cb332365b98903352d37d3238b51c321fc6b131349e7b30b00ba02f2285752cc3c1982c81549627eec374262e042b25e0acf824ddc689233de51b20b6c2f51f376cbd1e7f40b419c44d03175643131640bcab150713f510878fbf0e146a960bd32a630b71c0cb0b71a2b90b6f3cfd0794ed7006d7971f055a1b15045555b7017a20cc017503ea0114de3f
  | 6, 1 => 0xfb022fcef8bc6304f696dadaf1c05751f14685faef1d8f74ed920626e630d416e405967ae399ed5fe13aaa4cdf64ab5bda2dd32dd7e219fbd6936ff5d53f521ed2f2f7e6d10fe7d7cf097fc5cdd96a53ccbbaca8cbfd79a1c9dcc0d1c0e5ddb8bd6a906fbba866b2b9965a73b8444e32b69011aeb6213bcdb4ef6a46b07a5041b05481f6affe837bae5a0ed7adb1ba19ac59e2bfabe7c392a7c69533a4d84378a44baa91a419e321a1ca295c9fe2d8ea995690ca989b5701941b813090e8d0e190c14e078d5c9d228a933ef789e759d38894dcf88870eb76885368d78329b9df8091dd527f53047b7ebd19ab7d18ccec7cb03c9e7af34eaa7829dace77c76deb
  | 6, 2 => 0xfdfd1678fba11f5bfb8257c8
  | 7, 0 => 0xffa47019fb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e989b57019629d1cc91edaff88ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed15672e9504900c2cb45cf79b544996c48407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000888800008888000155540001555400015554000155540002a222a222a222a22280028002800280055555555000000005555555500000000aa00aa00aa00aa00000000000000000154015400000000015401540000000002a2200002a220000280000002800000055555555555555550000000000000000
  | 0, 1 => 0xaaaaaa00aaaaaa00000000000000000015541554155415541554155415541556222222222222222222222222222222250505050505050505050505050505050a8880000a8880000a8880000a888000140014001400140014001400140014002a802a802a802a802a802a802a802a8050000000500000005000000050000000
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00ab551000015510000155100001551000000000000000000002aaaaaaaaaaaaaaad5445544444444445544554444444444aa00aa00a000a000aa00aa00a000a00141414140000000014141414000000002222222222222222000000000000000055000000550000005500000055000000
  | 0, 3 => 0xaaa0aaa000000000aaa0aaa00000000001540155555555540154015555555556aaa80002aaa80002a8000002a80000044444040444440404444404044444040a888a888a888a888a888a888a888a88955540000000000015554000000000002aaaaaaaaaaa8000000000000000000050500000505000005050000050500000
  | 0, 4 => 0xaaaaaaaa00000000000000000000000141014101410141014101410141014100282aaaa8282aaaa8282aaaa8282aaaa800000005555555500000000555555552222222222222222222222222222222355115511551155100000000000000002a802a802a802a802a8000002a80000055550000555500000000000000000000
  | 0, 5 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555400000000015555540000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055005500500050005000500050005000a0a0a0a0a000a000a0a0a0a0a000a001555555540000000155540000000000000002aaa80002aaa80002aaa80002aaad5550000555500005555000000000000
  | 0, 6 => 0xaa00aa00aa00aa00aa00aa000000000155115511551155115511551155115512aaaaaaaaaaaaaaaaaaa80002aaa8000555055505550555055505550555055508888aaaa8888aaaa8888aaaa8888aaaa00000001540154000000000154015402aaa80002aaa8000282800002828000050505555505055555050555550505555
  | 0, 7 => 0xaa88aa8800000000aa88aa880000000141414141414141414141414000000002828282828280000282828282828000011111111111111110000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa01555555540154015555555554015401562222222222222222aaaaaaaaaaaaaaad0504040505040405050404050504040
  | 0, 8 => 0xaaaaaaaa00000000a0a0a0a00000000044440000444400004444000044440002aaaaaaaa82828282828282828282828505050505050505050500000505000000a000a000a000a000a000a000a000a0155555555414141415555555541414142aaaa8282aaaa8282aaaa8282aaaa82855555500555555005555550055555500
  | 0, 9 => 0xa8a80000a8a80000a8a80000a8a8000155555555555400015555555555540002a802a802a8000002a802a802a80000055555555550055005555555555005500aa00aa00aa00aa00a000a000a000a00014140000141400001414000014140002828280028282800282828002828280050555055505550555055505550555055
  | 0, 10 => 0xaaaaaaaaaaaaaaaa888888888888888955551111555511115555111155551112a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444a0a0a0a0a0a0a0a0a000a000a000a00155555555555555554141414141414142828282828282828000000000000000055555555000000005500550000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x42c6004042c50040c082804082408040420380408182834
  | 5, 0, 0 => 0x824c1c00a181081a01420612140286046c5005342460d32a10c072e014b02183402950c0850d50c5010a00a189921a014209101c02840c2819150c0850700a1080c1a3d43021a38028604286805
  | 5, 0, 1 => 0x8243a500a24c0748014302148c028604306a25082458c00a1108c1a814482301c02863e2868052a104980ea1810a0045420916280286043019150c2869e00a0880c0e014302363002843a306835
  | 5, 0, 2 => 0x2065834028604ac6805542460d40a0850d5201540918353a8604986805
  | 6, 0, 0 => 0x1030c0e5c0300081850d000d8006120862300c0020918c468060010309141c030008a048c1a01800412c06a900c00209181d480600184821abc03002a10309188d8209186068040e0030918900116001030918347b005c1848c1a0180000c0850d00a0168612306a76
  | 6, 0, 1 => 0x10309703403000819b8c1a0180040c2580d00c004821835480600542061834bb000c246af480180042c2460d00c0033604306806001030930008b002a1030914358006542460d00c00a8412306a960011a89183503000819a0a1a0180040c2463300c0030918359006
  | 6, 0, 2 => 0x18482183403000c2450d480180040c0850d00c0048c1aa52006001030936280300081848c00f18015081848c1ac0020676306836001031412300300081898c1a01803a0c3069700c003021834b80600e4206123003000c0860a1a01800612311a400c0030904286806
  | 6, 0, 3 => 0x104981aa403000c2410c0e018004804060d00c00209203038060010309363003000cfc48c1a0180392a1030918c0020612f8680600103097a3403002a10309181d80000824c0700a0020612206806001860d2e900300741848c1a0180040c2578022c0020612611806
  | 6, 0, 4 => 0x103098a34030008184c41a0180150c2410c1ac0020612361806001030c2e008b0008184a35e018006282410c00c021061248680600103091834cb00081848a004580040c6069700c0020612301916001048c52008b000c0860d000d80048224c0d00c0030918352006
  | 6, 0, 5 => 0x10309148c030008186af2e01804c0c0860d00c00209188d4806001030c963403002a1848c1a9180040c246ca00c0020612306a2600103099234030008246af520180040d2069700c00309191c6806001048c301c030008184981a01800612303a400c0020612323006
  | 6, 0, 6 => 0x1049d183403000824c0d008180040c2690da2c1030218340037005420612606b00082450d520180040c246af00c00309a030680600104cf1834030008184c81a0180040c3119700c00206129868060018110183403009c6848c1a0180040c24c0700c002069a306806
  | 6, 0, 7 => 0x1030c1a5c03000824633520180040c2468e00c0020612286806001032118340300082460d520180063e2460d00c00206121d7806001848218008b0008184d31a018006123069e00c0020612ac6806001848230340300081850d2e018015081848c22c0020c1a5d4806
  | 6, 0, 8 => 0x2a103091abd80040c246a500c0030930352006
  | 7, 0, 0 => 0x81848c1a001b846a1848c1a01c2400c2460d00e0030904306806005420612306b04821848c1a01c206135460d00e1030918354807a810309183403ad081848c1a01c0040c2460700c103091834b807081848c143403840cd848c1a01c206134860d00e0020612306806
  | 7, 0, 1 => 0x2a10309183403840c2460d009dc206120860d00e1030920306807001030918008b040cec48c1a01c206123068040f3020612306807001030930340342081848c1a01c206342460d00e12b0612306807081848c243403840c2460d0145c00612306a400c1033412306807
  | 7, 0, 2 => 0x20612306af00e002061834b806001030914340300082460d5201a7040c2460d00e0020612311806081848c303403840c246571a01c20612306a400e0020612357806
  | 8, 0, 0 => 0x20612306806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x66819fc0fc01fe07f0d80fd8079e3ff0001fff800038fe000000000001e1f800000000001e3fffffe00000
  | 0, 1 => 0xf03ffe000003fffc3ffe1870d80cde6e59f381bc41de7a0000006681fc0003c001e780038fe787ff000000000078
  | 0, 2 => 0xffc70187800c00e001fa07f0000007ffffc360337fbfe70000f0787fe33800001de000d80cd80000000e001e007c
  | 0, 3 => 0xce00007f7e03fffffe1e07ff03f007801f03003059b8670d80fde6fdffc00001fe000ffff000000030018001c07a
  | 0, 4 => 0xffc0000000003003c419e7a3ff9fff8fe1400fffe0007ff27f32191a6036e3fe000000038fe7801f3c0fc0000000
  | 0, 5 => 0x31f90ef88617c00001fff80fffffffffe000003c001e78ce00f00779e3ff0001fe0000fc0ff807e03c0fc01fe000
  | 0, 6 => 0x38fe787e0036e3fffbfffffffffff81ff38fbfdfdffe0fc0ffe6ff9c00e3f80007cf03f000701eb3f1bfe1dffa
  | 0, 7 => 0xd80007efe03381bc41de00ce06000779ebc9fcc800000fffffff87ff3ff1c07fff830d80cdffffff301b041d87a
  | 0, 8 => 0xffc000077803c0fc0064018ffc6f10779eb381bc41c07a00380e780613ff1bc5ffffafe3ff17ff9ffc0fff9fffff
  | 0, 9 => 0xc006006781fffffc01fffff003800787ff3ffe3f9ffffc0038fe0079e0c0e401e2005c006f00779ebff1fc61fe7b
  | 0, 10 => 0xffffffe6e59ff6ff37ff97fcf86fde7fdffff0337fffe7ce06f10079e3fffffe1de7ace06f1000003ff0001e1f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x590b45e6a19fe4fd57fea7fdf9ffdeffdffff82a9fffa8a6fcfe5057529b82a9edfa8d91f55efa9ffffffff535d7
  | 0, 1 => 0xffffffd4d75de7ac3f521875d8bcde6e59f385bc4bde7ad91f55efa9fe1853c0ade78a6fcfe7b7ff2005140aca78
  | 0, 2 => 0x59030184800fe4fd57fea7f0000002b28a3ffafbffffefa6f4fa7b7fe3380280bde285d8bcdc4c51e80f151eca7c
  | 0, 3 => 0xeee0aa7f7ea1647d5612057f93f55ffa9fd742f179b867df9ffdeffdffe48001fea28ffffffd4d75f205944bca7a
  | 0, 4 => 0xffe0aa54d603385bc4bde7a37e9aed0d614007d5600057a27432191a63ffffff535d7a6fcfe7b7ff3e4fd5752057
  | 0, 5 => 0x31e90ed08617ff82a9fffa8fffffffffffe9bd3e9edff8ce14f02f79e3ff82a9fffa806c0aa005603e4fd57fea7f
  | 0, 6 => 0xa6fcfe7b7ff3fffffffffffffffffffffffbbfbfdfdffe5fcbefe6f79c00715000054f93f55ffa9ff3b5becbdffa
  | 0, 7 => 0xffe0aa7ffea3385bc4bde7ace16f12f79ea89d0c840490ffffffffffffff8eaffffab5d8bcdefedbf305b44bda7a
  | 0, 8 => 0xffe0aa7ffea280d04064218fff6fb7fffeb385bc4bde7a20e80e500613ffdbedffffaff3ff5fff9fffffffffffff
  | 0, 9 => 0xd91f55efa9fffffffffffffa6fcfe7b7ff3fff3f9ffffca6fcfe7b7ff0c4a41342005ce16f12f79eb7c5fc6bfe7b
  | 0, 10 => 0xfffffff6f7dff6ff77ffb7fdf9ffdeffdffffafbffffefce16f12f79ebfffffffffffce16f104514bff82a9fffa8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 5 => 5
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd2c3f9daf1e36b2638ee18244cb320d18be7e1d
  | 6, 0 => 0xf0caa90fe6641d04e0379701d3864eabd37497c9cce14829cbfa0de6a2731a4e97485f958eac80a87cc3d59978a8109f74da41bc59c88df7556cd20e4b8d8662427ffe9d3134806928dd5a3c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8010080100801008010080100
  | 6, 0 => 0x801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (22, 86), (23, 87), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 114), (51, 115), (52, 60), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 82), (67, 83), (69, 101), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (81, 83), (84, 86), (84, 92), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 104), (97, 101), (97, 105), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (102, 103), (102, 110), (102, 118), (112, 114), (112, 120), (113, 115), (113, 117), (113, 121), (116, 117), (116, 118), (116, 124)]
def r1sG : List Nat := [18, 19, 22, 23, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 37, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 50, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 98, 99, 99, 99, 100, 100, 102, 102, 102, 112, 112, 113, 113, 113, 116, 116, 116]
def r2sG : List Nat := [82, 83, 86, 87, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 101, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 114, 115, 60, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 82, 83, 101, 86, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 83, 86, 92, 87, 93, 117, 90, 92, 120, 91, 93, 121, 104, 101, 105, 106, 114, 103, 107, 115, 101, 108, 103, 110, 118, 114, 120, 115, 117, 121, 117, 118, 124]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [86995355068508, 65109076830268, 109192386272360, 65005829253180, 112382909430866, 84907732652648, 97990672667228, 58469057712700, 112348681299304, 63970910491452, 93592559047260, 109054508427365, 51811522728508, 87063806104165, 86995355200082, 86011539182440, 82717301292136, 109054508421733, 51811858076220, 51811858272828, 124439016980072, 87063808195688, 109105980920424, 86995357875794, 86995355134034]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 14
  | 6 => 241
  | 7 => 797
  | 8 => 474
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf23700ead16528aec2e8e953bda3fee2697d0bd4671206f75a2cd2404ddf4b8f4440b52d40af0663189af56c0d32aa72075074dc00aae8fb
  | 6, 0 => 0x45664dd74549d73644952a5243f1338b43be2ce4424e3b3540f402933e2d48e83cd6709f3c83480e3c028b343952d1053887385d386e5ce637e1ea7f379eaeb63752948a3701c37136ab060235d6724134ac8e7534825031330ce5a8324bf9a6311fd28031194ce02fc7ee0c29f2476b294293472766f06f26f39953245df2de243729161f7bf4f11f37bcbc1cdcd0971ca379b117f6bf5a16ca8a2f1605d95d147b0723133958aa12f62ab612e4eed3122175d2112c2e2f0ec930df0e1b980e0db140450b2b52fe0aa78ee60a69d57e0a2f024c09a901a90984466e09110bf506b895a5068109280453b61d02fa7e2301c6b55201c349c601b1e652003fdc58
  | 6, 1 => 0x7fdf80ef7f83abaa7ef33d4d7bc612d07acf62367a90706e7950d1e779061c9e78aad96f77a35949769b4f5c7690d27376211db0756cf26374979d617494156a7419b07c74167a01719bc2c2714fc05670151aeb7009635a6ffc3df36edc7f0c6dd554266d6e146b6add634369594348692da23367d056d06786c2d56771090c64ab1fbd638b36cd638b147662ffa7c0628b6c5f626b58f8622227486204193d61a1a2ab6083d9e0600c96b25ffc8eae5f7368155def481a5d3febd55c036351594311d45912f1fe591270ca58211948554f45745397152b522f3092510b7c4c4ffb02534f1223674e1b07cb4d9827f34a722e714a219f00476c866245a1811e
  | 6, 2 => 0xc11ed75ac01f2e6dbf5f408abf446e33bf191d62be76efa3be20813cbcf39a71bc9598ebbc926b5bbbdce0baba80ddd3ba1a5619b96108cfb6f4ad39b630b77bb5769492b40772c7b3bcd150b37d4853b36cc8c7b30d9c4db21a17efaf16e2a5aebf6d90ae205209ad60febaad4b1556ac5c5be0a9f35832a7b8f5eba47cb37ba3010580a1cecdb89dfe6c889dc7dfd69da491449d4553c19d0218489c37ba849b4e0d169ac1b0b2999ef50c994051c798387c4e980b42eb97fc14d29715f71295adbfdb9377359991db589390cdbf568ebae8008dd656998cf978fa8cdb9e198c8664118a5d387b890e09fe881bd40187def62a8666e3e184a21a2681505bf8
  | 6, 3 => 0xff61deebff2d3c8efe89edd1fbc45c8efb4e9a77f5d78a13f490ecd5f4616d0cf14b9f78f138be0dee71ee2cede46e1de97ee45be7ac0757e74f12ace704dad0e5229816e508611de3ecf5b4e307f2fee2744099e01d0005df4548b4de986f54dcd1d533dbe5a667daac459cda83c4bfda258844d9d60712d9c44134d26ab654d12d4ba0d0e3481bcf5cfcfccb98b5cdcaa6490ac98b56cbc971c97bc94a02d3c9439cb4c7edb194c61cc5c6c5cf0c20c5ac1577c4e6aa82c3e5ed23c320a166c18e893e
  | 7, 0 => 0x12456c1d122f385d11fd0d5211949130118e29a2115b71501129b4bb10c2f5051092fa6510820ec20ff44ca10f4dab8f0f00e9b30f00e8f20e977a600e150fb00e0377c80dcbec5d0d69f8b30cd142340ca0f5270c05f0c70ba052fb0b802fe30b37ca880b1c73410a16031a0a15f3e709e8b8d709e815d909a901a909928d3a0975d7d2093d95ef08cc92b4089a90f10891d3ec085d631f07dca6b807b3f6a50752c67506eb86ba06e6a5af06da9beb06cb4f9006a7373d062261d50562d82e05566afd04c8ed3704c274a2045ad5920453a71603dde23e03d1490502d6b59702c3a51a02225ac901db182601c0a2e700bd337000a76d2600957acb0086b00b
  | 7, 1 => 0x251ff9a0246cacb82457c97323e7ab3f23daaaca233bb58923283cb8231f235d231151c22304fb0d220acf9e21af3d4421aef5ac217942e72174f9112100b33520e6a09b20c57e8d2095c4822014f6c6200418631f0ebbb21e22fe391e142fe71df8bd821db2dd391d62e04e1c71e4881c5bf2c51bf5e1041b4594e01b10e6f41abfa9ea1a8af6b419f69888196d72f6195744361931313f19011df9188ddd571815c0da16db87d516a5f85a163d2d17162398e1160f47b915e7beba15e1007b15c963171596b807158ea45c157ca56d152a4a5f14e9bf2214c0bcb2146ac20b13f3707213cdcef513cca60e13870ab2129659da127f79cf124f981e1248e20b
  | 7, 2 => 0x35544d14352a871634fd8f94347eac8a347ab70e34480bfe33acb2ed33a2557d3315346132bdc416328d461d328181fc327dfa0532385ea931db9e16318250eb316cfbee30c18748300cc5472ffe65202fa1bc442f8d19062f4f3ae72f1cdf502effaede2ee83a8a2e5488252e44bd4a2e1c74ad2dfeff862de1a7bd2db971cc2d8fa4172d4018832cd3970b2cd197e92cc663a72bbf38c12bb31bf82b895bc02b57f9062ae907422adb17f52a71b0ff2a5c92ff29e34875297e2b1529018c1128ccdb7c28c747de289969d027c5edf32799272d274327e3267858ab26668a4326653d7e265d7657260300c025fe02b425b8ea7e25b64e9e2561558025579f7a
  | 7, 3 => 0x4ae764b14ae021dc4a71a14949dd75b7498c6bec48a0f85a48471d16472ee203472c79c24699836645b5c21a4598f8e74567e38b45553f88454df6fc452fd3f84405252043ed5e4243c39038434e2aa44345d1d14345535f42eea78f42e5da05428bfec1427afdc5420d370441dca50e41ba6c90413e9ec740d865e540cbc70d40be4842407c8821406732c93ff14a793fd82b493f66c3a93f1870c53df1af803dbcd7213da2b6373d6d90453d6696e63d0b30453c763adf3b0d46bc3af7f12a3a69aa0c3a6769953a4bc6ec39f0b0df39c4b5a939866fdb395d73d2390150a338b37c9b38697423386169bc37235dc336c2c610361b784d356e6ab7355f2be7
  | 7, 4 => 0x5f57bf115f4173ee5ee1b02f5e7a70745e21f32a5d81b6995d378f395cbea7345c7f2fd35c1a795b5be9bf4c5b72c7095b3fd6e45b2f385c5a9e3d925a8967dd5a3bcf3b5a0910cb59cac03a59b96e7759b0721d593f69f9593190ac585f81d557e3f66c572a366256fee7b256522feb56515fdf563011c755eca32755e5f96d556ef3b354ff352254f1538154d16d1a5497707f5476faa353fe502253b74a9a5397152b532dee8452bede4352b0354c5258715f522f72ed5143c95d511534a5510e3f3a5025c54b4fdc9dd44e91e46c4e04f6154deb8f024d9827f34ca055284c83a5fa4c37c6724c35c23b4c30b8a94be803844b5bdbda4b1ddb444af6c603
  | 7, 5 => 0x7bf2df207be6b32d7bc612d07bbd82d77b87862a7a33cbf279945916796ca7a0792ce10d78c7fc7178865aee786ac26e7814fb14758df98c7522dad3746f70fc73ec8ea5737288607318b35072b15712721a85c3714fc056710571fe70509656703e3a6a703d20ac6f61bd9c6f0d31046ed9ebf36e93a4626e6c0d696e3170506d1c5fc06cf638bd6cf2899a6c8a5b1b6bc734426b9178b06b7f01cc6b34f9f16b12ba756a5d6d8d68f7627768e894946884795d67f8662167f50e07679e9220679d2e7c67626fc166e9484065f834e665a071736566451d64e4a61b62f2ad8e629bae856236c44d6227006461125dfa60d4b518606b45c56062af3f5fe2f203
  | 7, 6 => 0x9162ab09914695639110fd6590faa9728f5a87fa8f156fc48ebddac68e51afca8dc931fe8d93fd858d2739828d1a424e8c0fcc978adaba358ad410d789fc15418973e9a488de689b88dc4f8288856b3a884a06e7880cee8687ef607b87e2d2c087bd0df2875bae1686cc72ee86c4cffe8698f6258687d5498645f25585c8c0fd857a9b80852758b68496dc3b848f9194847892e484677fe98395fa128317595482c48793828b4d8e8266625e82649a2082483f6781a40185816145a28142ead8813bbc6e81123de1806297bd7fefb15a7f70bf077f6a15a97ebd748f7e36f1407e0913087dd0fff87d7f39fa7d746d6d7d2177ed7cf9946c7cc503b47cb06cc9
  | 7, 7 => 0xab53afa1ab392a54ab2b35fea9cf8fa6a9be5ca7a92d13a9a8d2b317a8c8c70fa82e5aaba825fb50a7beda6da736751fa699e0a7a638dc61a616e4bfa5f12649a58c3994a4d55030a454e127a40160d4a359989fa23c6f93a20951b7a1d567b1a1cecdb8a1bba7cca0801229a03607f4a00816c69f473ef19f3825b49f2dd7079e9a6f8f9e5a14da9e57715f9e4b06549e1e2fe69e0b91d79cf785229cbc98229ca0039b9c8b4a339c8253ef9b69b2ca9a74c3bf9a71029c9a5d01ff9a552cae994f053598df513a98c5d5839886f9ef97457b0a96ec295d960b92989575994b95738f3a93ce2a86937bc7e492cbdb9a929de29c928f37499248a43491d10b01
  | 7, 8 => 0xbe9910eebdb254bebd7c0a4ebd4bc386bd339cbebcf52ed7bc6486b8bc53f60abbc3745abba7e2a8bb83fe2cbb45ae94bb3418a8bb016d98bae4bf4cbace1b3bba1a5619b9775bf1b94cd0e8b9375b9fb8f1c043b84bc6d0b8326cf4b819a5a7b78e6097b710088cb7071ed1b6c626e1b6a0808bb5d52153b5a4d64fb54488cab5422f97b50de9bfb50cda0bb50a61c8b4b86120b4098ec8b2789a5bb2115aa0b1ea7882b08b6749b032b5edb01a02feafbdde2cafbc9eafaf52cb6aaf1f112caeb1f0d4ae4ba084ae0d60c3ade460c9adbefb81ad5428b2ad49e388ad3a037dacc4bd5cac9d4b7eac65e7a8ac5bd2c7ac564c50ac2d1129ac2c6002ab8d39dc
  | 7, 9 => 0xcfa4cb5dcf407144cf007eb0cefcf6b9ceb75b5dceb2c227ce2a00c4cdf7db18cd88a925cd30a384cd2dcdf1ccb0237dcc9c318dcc8bc1fbcc731cd4cc057ca9cbc5e90bcb761153cad384d9c9f7080bc952a32ec945605bc8c84686c87f4718c863d337c83e3575c825cba5c7d6f5bac7adb006c7a849aac785e859c72cc71fc681d85ec66b68c6c65cab4dc59b4121c55a2346c5464492c537b917c5186684c4a55fa2c4a27a40c465a25dc4552337c43be9b6c42598aac403ad38c25b691bc25696b2c24e5a2fc1ef4465c1c6a856c17e92afc1609695c13f4979c1322c55c0c99b53c05b6139bff9f808bf83f7c1bf5f408abf127549beedb58fbebb03bd
  | 7, 10 => 0xe1e899f6e1d46842e13de105e0e9f8b1e02fe6a6dfc005fcdf358e02df12aa53dedfcd84de6f68a2de50faa1ddf1c139dde397fcddbba01fdd6ea5dadd5f9754dd455094dcae06e2dc9f5b07dc3103e0dc16dd87dbbbd8b2dba99926db57c61adafe5c63daa84752da9b2f8cda706628d9ec8cf9d9c529f5d9baf25ad9b69e25d969bdaed9616ea0d8d6f9bbd8726130d78c4370d739dc77d72631afd6dac6d3d6cee20ad670a0d3d600ba5dd5fe0f03d486754ad43ee6d4d3e51f19d3bf3db6d39c51fed3628168d34c6c91d2efe387d2bf91f9d275bea4d240b5b8d1ebd38cd16d7dc2d140a754d0f9b3c2d0d19668d0c708b2d0942b99d045cd86d02cc86a
  | 7, 11 => 0xf4e2068bf4dc82a0f4b52652f48dc47df4216b0bf3e65ab9f3d57e77f3a93316f3730772f3667e36f2967310f264f621f234ecb7f1ee5b8bf1e83668f0ca90eaf008d9a9efd50b66ef2bee39ee9f484bee587d50ee0badebedd6913fedc161b4edbd4aadedb1d2a7ed565736ed10be9eecdf4bdaec8630b2ec1a5c24eb477ce2eae63e18eab89a10ea5ac554ea4dbb54e9deb414e984d8d0e8d49d57e8a85c02e82947f4e7bf7392e7911db5e6e9c486e668c321e619fd63e603d098e5d3c32de5abbc3ae58bbf71e55f3bdfe52a800ee4a4eb30e485ba91e440f4e9e43165f4e329c42fe31ab5a9e2f63e9ee2e37376e2d72b5fe2a5312be26e299fe2534f7f
  | 7, 12 => 0xffe836c7ffe7ba53ff3a73d5ff27f417ff0e5f39fdffbc67fdac0e7dfd9c6aa0fd0886c5fc792c06fc699d43fc5978d2fbaa49f4fb70a0bdfaf72a31fa6d2ca9f9dc8960f9573119f905cab7f873e710f85763bff8494708f83ca36cf7c7322ff7ae3510f7481018f55b6da7f53d71f8f523895d
  | 8, 0 => 0x2e1d54c32de250752d8fa4172c54b4db2b6edaf12b61d0852a23fcd82a134ad9299e18fb2946da2728e43b1e263c19f42603f20d25b8ea7e24b7414724582c84242898c823c8f7f121973671211ed87820d53b2f20d44a151f233dd11f1de2f31dedaf2f1d6cc1251d29cf891ca7503e1bcad3701b5837d81b5611741a69146e19cec221194af0fa191da05117beeb92179e9253168f19c1165c071915ecdf7b14e4c638143b447a13e03d4013d5d67113525e1412621fea1203cd3d10fb98ac10cf47f70e6e27760e0815b50c3965cf0b0609310a1fa6d609c00ece09362f25090539cd07db97c807a8ecb806e1b52405dedabf039fa6b501203cb500274461
  | 8, 1 => 0x51b693ab5169f3c24fd860234ef8d9b44d654bd94d625a1e4c976bcf4bb054c54b7de2204a46c81348c49ed048812873485d335648262bfc4750e8494747e7a8462e36a14553225e455186bb454ab35b451c491b44542e9c431145a443007ac441dca50e41bedf3841579f7d4129e34b411db98440c24e1740bb73743ff68f7c3fb6052e3f6bf1183f3c68383ea9d6383e95daab3e8e344a3e70b6583c82caf53c1a0eb13b7a38d33b6409d339fd1359394fb8b4392c4c5d38bf936638b598033878e26b379bce513758d8c136703f89362d840b360b263134fd8f9434f2412834ee810e3380ffa7326090e23157935130f8a768304d10ac30290db42e33970b
  | 8, 2 => 0x6ba28d866b6945db69f4777369a020e9698745fb694327da68cac957686b79bd6810f87c679d2e7c676a836c6722695266a00faf6633c4bb661c891c65b7cff065a3f96a65a071736589e6d0657e3cb1655ad617648b31c7632f3cb56256236e61ef8f45619d587e6176ff93615cecf961437d3a612176f45ffebdc45fe8db155ee1b02f5ed814615e7a70745e46c38d5e2929975e10b92b5dfdfb1f5d220a4f5cd9d4965ccd19515be9bf4c5bbbe13e5b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f5159e3bf5458d9d41758afec9556f6dacc56e4d51856bc14ea5628883b5627727b555817c954acda405497707f536d36bc52f4ce405259d3f6
  | 8, 3 => 0x8a80765f8a59084f8a4cadd08a31c075890870db887fc31787eccaff873abcfc873a7812862c0e7885618e7785096e7584554d618379858d8335bccb8245fc6c814eb243813494a08028538a7f4e6f717e29b6107e29734e7e1902957dbe67387caee35a7be224367b71e4607b6994847b4f81ea7adff66a7a73dcc579fcbc397999b958796de2c778684b4e781bbe887761408c775fe21d76ce82737656ba3b7610422375ae762f757c98e97432ac4a73effae773d6544573c806ee72d47e9a71ed8a3971e3484c712eded371246430709007b36ffb47d66fe334a96e9f6f316e2fbe2a6ddf391b6dc9ac696d7021b16ce1db266c9dac1a6c7230226be59fe4
  | 8, 4 => 0xb1835a13b12b8a76b0ba412eadeac070adb40031acd12ef0aba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaa997de53a9167427a8d2b317a787170ba7451c10a69ea38aa6132c8fa2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639ed6f20d9e7fde839e6b37349e57715f9d7dd3be9d74f3089d5b548d9cf57c319c702a6a9b2729919af4a6149ac5a49b9a74c3bf9a24df759a1ae87b99563c299953801d980b9786973ed5bb971b78fa96c7ac3d95f617029422854893ef512a92251e76913ca0a890f3b9b090bb5efa9016997d8fd5b8278e51afca8dc667328cf5db518cac0e998ca08ee28bd5dd3d8b313f37
  | 8, 5 => 0xccaea0ebcb56f0a8cb510693cb4a5d35caea6e3dcaa8a944ca247a61c95ae30ec954b4f9c93813c2c8056c20c78ef939c74fc98cc749d4ecc5d12534c5c05a0ac50d2899c4c3a943c4852277c3db673fc3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377be9151c1bd29a123bceb6dddbca76cc7bc61b383bc493651bbec2fc5bb73ec4ebb3c7291baf6b536bac7e909ba84f501ba7e2584ba6412eab91526ddb8fca74cb8a6039ab873dd03b7f3667ab7304f88b6e81122b6b87180b6ad522db4c678f3b3a73663b38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1c7f7b8b1b9b89c
  | 8, 6 => 0xf0cb414af06e3af4efced22eef56e089ee9ef714ee43f5cfeb6e52dfea5ac554e9b49d18e98d012ee7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee4a76f22e48b24f7e3db6be9e1b418c1e02ff8c6dff6d8e6dfdc66f4dfdbee33dfae7212df7e4a35df632782df333469deea97d0ded08536dd836026dcdb46dbdb9cc1d4da67937eda3bba91d92f797bd909a4cbd8bf007fd8a058a1d7575791d7202886d64c5e49d5785759d4f48d21d4289873d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d170931fd134612bd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf7e006ace88a557cdfdc547
  | 8, 7 => 0xff27f417ff1600c5fea82cddfe9888c1fe1aa226fc1715cdfbfa4a8afbb7c077fba678c4fb8c9ad2faea3f8cfa551912f9eda84ff8213c27f7c4f1aef7705476f6ba45b7f65a6128f6028035f5fca222f5d284e5f589f083f43ab31cf412b20ef2d80fa1f2301733
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8ac905a35aa83b7fa904481bd7be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffff0000ffff00000000000000000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00fccc0000fccc0000fccc0000fccc0000f0e0a0a0f0e0a0a0f0e0a0a0f0e0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffaa000000000000ffaaffaa000000000000000000000000ffaa000000000000ffaa000000000000ffffffaaffff00000000000000000000ffff000000000000ffff000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffffff00000000000000000000ffaaffaa00000000ffaa000000000000
  | 0, 2 => 0xf0a0f0a000000000f0a0f0a000000000ff00ff0000000000ff00ff0000000000f0a0f0a0f000f000f0a0f0a0f000f000ffff0000ffff0000ffff0000ffff0000ffa0ffa000000000ffa0ffa000000000fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffffffffffffffffffffffcc0000fccc0000ffcc0000fccc0000f0f0f0f000000000f0f0f0f000000000ffffffff00000000ffff000000000000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000ffaaffaa00000000ffaaffaa00000000ff00ff00f000f000ff00ff00f000f000
  | 0, 4 => 0xf0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f0000000ffff0000ffff0000ffff0000ffffff00ff00ff000000ff00ff00ff000000
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000ffffffff0000ffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffaaffffffaa0000000000000000ccccccccccccccccffffffffffffffff
  | 0, 6 => 0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f000f000f000f000f000f000ffafffaf00000000ffafffaf000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0fffffffff0f0f0f0ffffffffff0000000f0000000f0000000f0000000ffff0000ffff0000f0a00000f0a00000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0a0f0a00000000000550055ffffffff00550055ffffffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffaaffaa00000000faaafaaa00000000ff00ff00ff00ff00f000f000f000f00000ff00ffffffffff00ff00ffffffffffffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 0, 8 => 0xf0f0f0f0f0f0f0f000000000000000000f0f0f0f0fff0fff0f0f0f0f0fff0fffffff0000ffff00000000ffff0000fffffff0fff000000000ff00ff0000000000ffffffffffff0000ffffffffffff0000fffffffff0f0f0f0fffffffff0f0f0f0ffaaffaa00000000ffaaaaaa0000000000000000ffffffff00000000ffffffff
  | 0, 9 => 0xff00ff00f000f000f000f000f000f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0ccccffffccccffffccccffffccccffffffaa0000ffaa0000ffaa0000ffaa00000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffffffff00000000f0f0f0f000000000ffff0000ffff0000f0f00000f0f00000
  | 0, 10 => 0xffff0000ffff0000ff00000000000000faaafaaafaaafaaafaaafaaafaaafaaa00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffcecfcecccccccccfcecfcecccccccccffffffff00000000ff00ff0000000000f0a0f0a0f0a0f0a0f0a00000f0a00000ffaaffaafaaafaaaffaaffaafaaafaaa
  | 0, 11 => 0xfffff0a0fffff0a0fffff0a0fffff0a0f0a00000f0a00000f0a00000f0a00000f0a0f0a0f0a0f0a0f0a0f0a0a0a0a0a0ffffffffffffffffffaaffaa00000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 12 => 0xfffafffa00000000fffafffa000000000000ffffffff00000000ffffffff0000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffaaffaa00000000ffffffff00000000ff00ff00f000f000ff00ff0000000000f0a0f0a0f0a0f0a0f0a0f0a000000000ffff0000ffff0000ff000000ff000000ff00ff00f0000000ff00ff00f0000000
  | 0, 13 => 0xf0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0feeeaaaafeeeaaaafeeeaaaafeeeaaaafffffffffffffffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f5f5f5f0f5f5f5f0f5f5f5f0f5f5f5ff0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 14 => 0xffffffffff00ff00ffffffffff00ff00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffa0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0fcccfcccfcccfcccfcccfcccfcccfcccffff0000ffff0000f0f0000000000000f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 0, 15 => 0xffaaffaaffaaffaa0000000000000000f0f0f0f0f000f000f0f0f0f000000000fff0fff000000000f0f0f0f000000000fffffffff0a0f0a0fffffffff0a0f0a0fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0000000f0f0f0f0f0000000ffff0000ffff0000ffaa0000ffaa0000
  | 1, 0 => 0xffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffffff00000000f0a0f0a000000000ffffffff00000000f0f0000000000000fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffafffaf0f0f0f0fffafffaf0f0f0f0
  | 1, 1 => 0xffffffffffff0000ffffffffffffffaaffaaffaaffaaffaa0000ffaa000000ff00ff0fff0fff00ff00ff0fff0fff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffccffccccccccccffccffcccccccccc00000000ffaaffaa00000000ffaaffaaf0a0f0a0f0a0f0a0f000f000f000f000
  | 1, 2 => 0xf0a0f0a0f0a00000f0a0f0a0f0a0000000ffff0000ffff0000ffff0000ffff00000f000fffffffff000f000fffffffffffffffaa00000000ffffffaa00000000ffffffff00000000ff00000000000000ffffffff00000000ffaaffaa00000000fffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff
  | 1, 3 => 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0ffffffffffffffffffff0000ffff0000f0f0f0a0f0f00000f0f0f0a0f0f00000ffffffff0000000000000000ffffffff0333ffff0333ffff0333ffff0333ffffffffffffffffffffffffffff00000000ffffffaaffff0000ffffffaaffff0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 4 => 0xff000000ff000000ff000000ff0000ffccffccfcccfcccffccffccfcccfccc0000ffff0000ffffffff0000ffff00000fff0fff0fff0fff0fff0fff0fff0fffffaaffaa00000000f0a0f0a000000000ffffffff00550055ffffffff0055005500ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 1, 5 => 0xaaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffafaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafafa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff
  | 1, 6 => 0xf0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000
  | 1, 7 => 0xcccc0000cccc0000ffff0000ffff0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffccccffffccccffff0000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 1, 8 => 0xfffffffff0f00000fffffffff0f00000ccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000
  | 1, 9 => 0xfffff0f0fffff0f00000000000000000fffffffffffffffff0f00000f0f00000ffffffff00000000ffffff0000000000fffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000
  | 1, 10 => 0xaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffaaffaaffffffffffaaffaaffffffff
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffff
  | 1, 12 => 0xff00ff00ff00ffffffffaaffffffaaffffffaaffffffaaf0f0f0f0f0f0f0f0f000f0000000000000550055005500550055005500550055faaafaaafaaafaaa000000000000000000ff00ff00ffffff00ff00ff00fffffffcccccccfcccccccfcccccccfcccccccaaaaaaaa00000000ffffffff00000000
  | 1, 13 => 0x550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfcffaafaaaffaafaaaffaafaaaffaafaaafffff0f0fffff0f0ffff0000ffff0000faaaaaaafaaaaaaafaaaaaaafaaaaaaaffafffafffafffafffafffafffafffafffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc
  | 1, 14 => 0xfff0fff0fff0fff00000000000000000ffccffccccccccccccccccccccccccccffffffff00000000f000f0000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa0f0f0f0f0f0f00000f0f0f0f0f0f0000ccccccccccccccccccccffffccccffff
  | 1, 15 => 0xffff000000000000ffff00000000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000ccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 0 => 0xff00ff00ff00ff00f000f00000000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffffffff0000ffffffffffff0000ffff
  | 2, 1 => 0xccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaffff0fff0fff0fff0f0f0f0f0f0f0f0f0ffaaffaaffaaffaafaaafaaafaaafaaaccccffffccccccccccccffffcccccccc00555555005555550055555500555555
  | 2, 2 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafffffffffafafafaffffffffff0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0f0f0f0f0f0f00000f0f00000f0f00000faaafaaafaaafaaaaaaaaaaaaaaaaaaaffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000
  | 2, 3 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaafffffffffffffffff000f000f000f000
  | 2, 4 => 0xfffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0fffffffffffffffff0f0f0f000000000
  | 2, 5 => 0xffaaffaaaaaaaaaa0000000000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffaaffaaffaaffaaffaaaaaaffaaaaaaffffffffffffffffffaaffaaffaaffaa00330033333333330033003333333333ffffffffff000000ffffffffff00000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0f
  | 2, 6 => 0xffff0000ffff0000f0000000f0000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000ffffffffffaaffaaffffffffffaaffaaafafafafafafafaffffffffffffffffffcccfcccccccccccfcccfcccccccccccafafafaf00000000afafafaf00000000ff00ff00ff00ff00f0000000f0000000
  | 2, 7 => 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00ff00000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 2, 8 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 9 => 0xffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00ffccffcccccccccc00000000000000000f0f0f0f0f0f0f0f0f0fffff0f0fffff005500550055005500000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 2, 10 => 0xff00ff00ff000000ff00ff0000000000ffffff00ffffff00ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff0000
  | 2, 11 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffffffffff00ff000000000000000000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffff
  | 2, 12 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaaaafafafafaaaaaaaaafafafafa
  | 2, 13 => 0xff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f00000f0f0f0f000000000ffffff00ffffff00000000000000000000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffff
  | 2, 14 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffccccccccccccccffccccccccccccccffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 15 => 0xf000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f00550055555555550055005555555555ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fcccfcccfcccfccc0000000000000000ffffffff00000000fff0fff000000000
  | 3, 0 => 0xffaaaaaa00000000ffaaaaaa00000000ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f
  | 3, 1 => 0xf0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000
  | 3, 2 => 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa0000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00005000500050005000500050005000500000ffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffcc0000cccc0000ffcc0000cccc0000
  | 3, 3 => 0xfffafffafffafffafffafffafffafffa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0f0000000f00000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffaaffaaffaaaaaaffaaffaaffaaaaaa
  | 3, 4 => 0xfcccfcccfcccfcccccccccccccccccccff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000ffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 3, 5 => 0xffffffff00000000000000000000ffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00faaafaaa00000000faaafaaa00000000
  | 3, 6 => 0xffff0000ff000000ffff0000ff000000ff000000ff0000000000000000000000fffff000fffff000fffff000fffff000f0f0000000000000f0f000000000000000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 3, 7 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f0000000000000000000fffffffffff0fff0fffffffffff0fff0f000f00000000000f000f00000000000
  | 3, 8 => 0xfffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ff00f000ff00f000ff00f000ff00f000
  | 3, 9 => 0xfff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00000000000000000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000f0f0f0f0000000000000000000000000
  | 3, 10 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2c020e84000a1e0c074200050e00c140602a86c060a03069432030101c00a140c05c0c0050a0582a06002850261103001424020884000a0f0181c0c0e50680c0e0606282c060a0302541003038180aa040180802005
  | 6, 0, 0 => 0x6c0e06080bc34c0017050301d03041800140c80c5a060030002819018b00c0060000c0e06080ac0ac000580c0e06080258001b1500c0e060d30000814018280c296000a028190181c00c000205006270300180004130940c1002b000080301040480060006c46070304034c000b0880c10108018000b1001c0c1004b0003e1b0181c0c106
  | 6, 0, 1 => 0x500606120f800c000200c0c3d10801800141e01c7606003000282203040740060001072381b81800c000a0d80e0608001800140b0d40c1000300028340181c0c0060005032030381852c00020500c10198018001c03818202f02b000281803040640060a0583a310304000e000200c1430030018001c1500c0e0602b0002819018880c006
  | 6, 0, 2 => 0x502c060811800c000200c0e060811580014018280c3e003000284408818200060005032180381800c002182c060a03001800420a00c2e0600300028080181c0c0060005082260381800c00020504c0a030018002e0a0640e0617b0000607030f8420060001028180501800c00018080e1020001800140c80c7e060030005c040a0280c2f6
  | 6, 0, 3 => 0x5006520501800c000205006510300180014280603a060030002819038ec0c006000503a4f0304000c000a064064e0300180014019340c400030002803030f4800060005032030381818c000a0644c070300180004018289821003000084b0181c0c29600010280a1d81800c000a00c0c102500180003249200c1023b0002819018187a006
  | 6, 0, 4 => 0x16428030381820c00058a8060703025800040a1600c100030000814018280c096000103c180384000c000a058440608001800032b81c0c100d300028190194c0e006000603a060808400c000a048ac110300180014018f00e06003000281208818200060001028550381820c000a00ca80608001800190181c982100300008140194c14006
  | 6, 0, 5 => 0xa05c040a00c14c00020506e0617801800140c80c0e0604b00028630e818200060006c06060809034c000200c900a03001800040a00cc4060030000803308280c00600050c01d0304000c000217c065e03001800040a00cba06003000285c0181c0c0e60001028200501800c0002050b60a031698000b03818202f04b0000803011580e006
  | 6, 0, 6 => 0x1072380501800c0002050064d03001800143380c14060030000814018187a006000a05c140c80c0ec000181c0c1033001800143280c3a060030002819030905e0060006406072401800c000c80cc20703001800140c8800e0600300028192d81c0c5a60001014061788400c000e00c0c1012015800640a00c0e0600300028410181c0c006
  | 6, 0, 7 => 0x1028263881800c001c8647007030018002e0200c140610b0002803038187c0060005032033801800c0002050066f030018002e0205006370330000803370080e00600010280336818d8c000a064060635801800040a00c0c6a0030002819019a40c006000102c020384000c000580cd0060802580019038185e210030002819018940c006
  | 6, 0, 8 => 0x502c790304000c0002078060708001800040d80c14060030000878018280c006001dc28160501800c0002050060a2600180004019d80c10003000ea0303818200060001028033a01800c00170640607030858001c1301c0c1002b000281639874200060005014061790000c000181ce406080698002e0a06406061230002819050185e006
  | 6, 0, 9 => 0x5054161101800c000a0603a06080018001401924140600300008030107420006000b828030501880c000d86406070300180014090a8220600300032780181c0c0060005100030b81800c000200cc207031fd800140b1f80c1000300028190181c9800600050fa110304000c003e0500617030018007b0c80cf4060030005c140c80c14066
  | 6, 0, 10 => 0x5114161104000c000a00c140644801800040a00d10060030010e1c0181c0c1060001028034301820c000a00c1485030018000b01818202404b0000814118280c0060000c0e84030400ac00020080e101780180004418082210003000281901a080c0060005024030501800c00020a8060203801800040a08cba0600300028810b0880c006
  | 6, 0, 11 => 0x700625030400ac000a06406910311d8001c0181c0c1002b000060703041201a60000c0e060823c12c000a0d006061200180004018dc0c210030005c140b0880c106000111c03038180ac000a0740c10468018008c0580c0e0608300028191181c0c0060006c06070304034c00020500e060822d8002e0a04822060830000814019c40c006
  | 6, 0, 12 => 0xb8c8140181c0cc000a01c0c2f1f001800190780c0e06003000081401a5c0c00600010f00303818fec000c80c0c2410801800040a228060a0030000807030412c0060005022060825400c004a050060a03001800034981c0c1002b00028830c8440c0060001028061e8bc00c0017010060203841800144900c1406003000a46103818205a6
  | 6, 0, 13 => 0x1006060827c00c0017010280337819800044f00c140602b000060a03084800060005032034e81800c000a00c0e0608271800140c80cd00600300028031b8188000600064060a0308400c00170102803030f5800040181c209b003000281239844200060026828030501834c004c83406070300180004240ec0c1023b00008140181820986
  | 6, 0, 14 => 0x514c180e84000c00020504027030018001208818202100300050040a00c14006000114a030381820c000d80d040608069800140901820a4003000280303a8c0c0060005054180e81800c004f064060703015800140e00c14060030014414018280c006000500e060828400c0002184d20608169800045001c0c100030005c140181c0c3e6
  | 6, 0, 15 => 0x2819019cc0e006
  | 7, 0, 0 => 0xc0e4c08084800070001028030381956007000102891030405e4770001028200304048007000100607032a8420070005032030381842007000b82803039240c10700010285b03040485a70001006070304042097000b808140181d52067000500e3b0304080007000115007030414e00700268360303818201a70010828190181c0c00700010282a01a440c4770001006730101c20007
  | 7, 0, 1 => 0x1028035801820007000503203038187c0070001028030b0280c007000102803038195e00700010b60703040425a7000102881038185e0070001006075704042007000b8081401a080c10700010064803040480070001006610304048007002b42803038182000700050320303818800070023008140181c0c1070001028500181c0c007000102883150440c0070001028030304158007
  | 7, 0, 2 => 0x113c14018280c0070001028032b01848007002dc081401a440c107002d828030e818200070001028030385c0c0070001028163981c2000700010280303090007f70001028b5038182000700010280303ad0200070005166160381820007002c808140181c200070001040070304042007000500607032c48000700010540303090420070000016030381820096000a05c040a00c20247
  | 7, 0, 3 => 0x500607032f480007000b828120181c0c10700250282a0181c0c00700010285b0181c0c7f7000102803038187a00700010060703084007f70001028030381820bc700268280341018201a7000a1762e0205006077000102803032e848007000000814018dc0c006000a05c040181c202170001006070808400b970005054920181c0c0070001006b80304042007000100c10120bc42007
  | 7, 0, 4 => 0x100669030404200700000080305018420060001006070330c42007000102883018280c00700010288a1500c0e007000b808141181c0c10700010281208818200070001028c203041820070001028030381800c0700010280303818006c7000100625030404200700010065603818420070001028bf0181c200070200c0e31030400005800010285b038197c5a7000102803488280c007
  | 7, 0, 5 => 0x10281611018200070001028030381820cc700010720703041960070027828190181c0c00700010288a038405e00700010280365018200070001072380304048007000519203038188000700011900303818200570031c28030e8182000700010288a4080c0e007000100607032e8420070031808140181c200070001028031c0280c007000102807030418a0070001028030304188007
  | 7, 0, 6 => 0x5106190181c0c00700010067a0304000cf70001028036701820477000b80814418440c107003342803038182000700010282a019a00c007000b808144080c0e06700010280305018007f700268282303818201a70005032034881c0c00700010280305018001a70007d34140181c0c107000105403050184200700108061d03040420070000028190181848006000102803038180a7f7
  | 7, 0, 7 => 0x2ec5c040a00c0c2470035808140181c0c007000102803033544800700010280303841a8007000b808030304048217000102868030405e007000500607030412a0070001006d33d018200070001006d203041a2007000500607032a88000700050541901818480070010c1603038182009700051a00303818800070005032031c01c0c00700050060703040800970000032030381842006
  | 7, 0, 8 => 0x50320303818001a700050400703040800070005054030309080007000a8320303818420070005006180e8182000700050b60703040805a7001dc2816110182000700010065703818200070036c08140181c0c00700368081401b640c1070001028033d0280c0070036008140181c0c007000102818038182000700268282a0181c0c1a70001028036b81c0c0070001006020384420007
  | 7, 0, 9 => 0x10282603818200070001028030381800e3700010280703041c40070001028037081c20007000500c10120bc800070000c0e480304080007000b808e00a00c0e06700010280303041be0070000cc207030408000700011bc030381820007002ec5c040181c0c2170001028dd030405e0070001006dc0381820057002682807030405e1a700050320303818007f70010c16200381820007
  | 7, 0, 10 => 0x503203039e80c00700010280703041ce5a700050060703100007f7000100e481d818200070010828180e81820007000102803368280c0070001028261281820007000b808144500c0e10700011cc14018280c007000113c2a0181c0c057000a8060703084800070001028037281820007000107214018280c007000a05c140181c20407000b808140181c0ce47000002819018280c006
  | 7, 0, 11 => 0x10280305018005a700050060703040560070001028071d81820007000505419018280c007000500669030408000700000280305018800060001028033987420007001dc28160304048007000113c07030405e05700010280326040480070001028ea0181c0c0070001c0c1017884800070005006250304080007000500656038188000700011d2030381820007000b808e80a00c0e107
  | 7, 0, 12 => 0x39828190181c0c00700010280303819de007001dc0814018280c007000b8081401bb80e10700050382a0181c0c007000e428190181c0c007001dc2c070304042007000b80814019a00c1070001028ed0181c0c00700050320303818000e700050b65203818205a700011d8033d0182000700010360303040480070001028037581c0c00700010284b018280c00700288282a0181c0c007
  | 7, 0, 13 => 0x50320303818005a7000102807030411a00700050060703041e80070a00c2c1d3d0182000800010282a019cc0e0070001028f303818200070001028f20181c0c007000503807030405e00700010280303041e2007000503203038440c007000e4700703040800070001028030101c2000700010280303819620070000ca4610381820007000505403050188000700010280303bc020007
  | 7, 0, 14 => 0x102873038405e0070001028fa0181c2000700010280703041f200700010280303819f000700010288339844200070001028110304000f77000102803038187c0070005006490304048007000b82803030404840700010280303bd8200070005030070e8182000700050065203818200070005006077a818200070001028033c8182000700050324b0181c0c007000102803050185e007
  | 7, 0, 15 => 0x1028030e8280c00700010282a018b00c0070a05870070e8182000800400060703041fe007002ec5c140181c0c4070000c0e490304042007000b806070304042407000a008141500c0e00700010280303bf82000700288280303819c8007001dc28190181c0c0070005006523481820007000102803038197a007003f4060703041f800700050061d0304000fb70001028033f01820007
  | 7, 1, 0 => 0x10280303c24200070001028030381a10007000102807838182000700010282a018880c007000120c03038182000700010290503818200070000028120881820006000102820038182009700010068203040420070001006078204042007000503203038185e0070040c280303818200070001029020181c0c007000a00814038405e00700010282a018b40c0070001028030381a02007
  | 7, 1, 1 => 0x1028030381a1800700010b66103818205a700010282a0181c0c2970001028d00181c0c0070001028030381820097001dc280703040740070001028230304048007000b8281c0181c0c10700000281611018200060001006076701820057000102822030405e00700010290b088182000700010290a038ec0c007000102806550905e007000502403030404800700010f614018280c007
  | 7, 1, 2 => 0x1f00814018280c0070001028030381a26007000b80814019cc0e107000104607030404200700010280303ab8200070044828030381820007000b809110a00c0e0670001072c91c01c0c0070001028030381a20007000500607260408000700048060703040420070001006078784042007000503203038740c007000102803034384800700434280303818201a7001ec067a0304080007
  | 7, 1, 3 => 0x100691030404247700011cc4b0181c0c0070001006072401820007000100661038182000700010285b34818205a7000102883030414800700010288101818480070001028038a01820007001ec28190181c0c00700010280316019c800700010282003818200070001028b30881820007000102807050185e0070006c0607030408000700010060739018200070000008030101c20006
  | 7, 1, 4 => 0x10280334818200070001028030381986007002ec0814038185e007002783803038182005700010280312818200070001028030346448007000110611030404200700011020303818420070001028078c018205a700010066134818200070001028030381a2e0070001028030381a2c0070001028030384000b970001028035c0182000700010be14018280c00700010280303c540c007
  | 7, 1, 5 => 0x102803050180047700010280303091c800700050060703042441a700050060703042420070001028039001820477000500e491d81820007000123e030381820007000500682030408000700010280303c7820007000123a0703042380070001028180e818200070005100190181c0c007000b80814018880c10700010291b0181c0c007000b8081401819542470001028038d01820007
  | 7, 1, 6 => 0x1114030384042007000b964040a00c0e10700010067a0304250007000100607033904200700010280303818000e7000000814018187a006000b808140181c140670049c28030e81820007000b808141501c0c2f7000102803030424c007000102807032f85e007000100607030424a00700051900303818201a70001028030381a4800700010280303c8c2000700010288a0184048007
  | 7, 1, 7 => 0xb808145f80c0e10700010280303819aa007000002803038187c006000102803034c448007000102807980182000700010280303818012f7000102803970182000700010292d1301c0c00700010292c018280c00700010280303842560070005032030381800477000504607030408000700010282a018187a007004a82816038182000700010282a0c01c0c0070001028070304252007
  | 7, 1, 8 => 0x1028038501c0c0070001006079b818200070010c162a0181c0c0070001028038c018204770010c0814018280c00700010280305019c800700268280303040481a70001028039b018200070005006910304080477000100668030404200700050073503818201a7004d00814018280c0070006c060703040001a700010282a1301c0c007004cc08140181c0c0070001028039901c20007
  | 7, 1, 9 => 0x10293b0381820007000b808140181c0cbe70005258190181c0c0070010c1607030405e00700268060703040421a700010282a038ec0c00700051061103040800070001028a60c01c2000700010282a019380c007000505403038187c0070007006070304000057004e809390181c0c1070001028911d818204770005102030381880007000127038038182000700010360303818201a7
  | 7, 1, 10 => 0x1286030381820007004d028190181c0c0070001284030381820007000500e065d0bc800070001028030381a82007000102803a001820007000113c03030404805700010540303930420070001028030381a7e0070000c0c1012084800070002c060703040340570001028f21181c0c007004f808142d81c0c1070001038030381820057004f4160303818200070005006070304278007
  | 7, 1, 11 => 0x50060703390800070005054032901c0c007000500644038182000700050061d030428a007003605c040a00c0e067000b808140c01c0c107000b8081401b5c0e0670001036030381820007000b9ac040a00c0e067000102819038185e00700050068203040001a70001028030304288007000100e4c080bc420070010c28190181c0c00700050320303819c800700050a40703040005a7
  | 7, 1, 12 => 0x10280303818014a7000102803398404800700010280303aa40c00700070060703040420070001028030304292007000b808141301c0c107020502c0718818200080000c0e49240182000700050a407030405e007000b80814018280c0070001006070304120007000503803030404800700051140303840800070001028030304290007000102803a381820007000128c030381820007
  | 7, 1, 13 => 0x1006730384042007000b80814038ec0c1070001028034101820007000b828030381974407000500607035388000700010280303c102000700050360303818201a70010c16033401820007000500607030429a00700010280303840014c700050066803040800070001028030304296007000500607248182000700010283b030400047700050460703040001a7000b8860b0181c0c107
  | 7, 1, 14 => 0x102803051780c00700012ac38038182000700012aa0303042a800700010282a0181c0c097000b808140c80c0e067000503803038182005700010f60303042a6007000b8080303930202170000028180e81820006005482803038182000700010280703042a2007000a00814018404800700012a0033d018200070001028c9038185e007000b828190181c0c007000500607030429e007
  | 7, 1, 15 => 0x10282a1001c0c007000b828032901c0c107000502c0703040015a700010282a2d81c0c5a7000102807032a85e007000113c26038182005700050240303818200070001029590181c0c007000102807030405e09700010280303c3c200070056008140181c0c007000a176040a00c0e00700010c20703040005a7000127a0303818200570001029570381820007000a008030384042007
  | 7, 2, 0 => 0x5006070358080007000105403039200c007002680814018280c0070001054033081c0c0070001028030381a1c0070001006220304042007000b808147d00c0e107000102803032ac48007000100606550904200700010700703042be00700050060703042bd5d7002780607030408005700010060703042b800700010280303d6c0c00700010069124018204770001028230381820007
  | 7, 2, 1 => 0x52c2030e81820007000105407030bc42007000b808146480c0e06700010282a018940c007000a05c040a01c202f70005038260381820007000100e48030405e00700010c207030405e00700010292c0181c0c7f7000a05c040a0a806077000102803038dc0c007000102803050184800700010292d0181c0c00700010286903040005a700010282a030905e0070001028c9018dc0c007
  | 7, 2, 2 => 0x360303818201a60026828190181c0c0070001029680381820007000102825030405e007000102856038185e0070059c280303818200070001028832b0440c00700010282a01818d60070001029660381820007000102803038182165700010282a019a40c007000102807030bc007f700010280303d9020007000100607050184200700010280703042c7627000b808148100c0e067
  | 7, 2, 3 => 0x1028031c0dc0c00702050061d188182000800050ce2a0181c0c007000500673038408000700108282a018740c0070001028030381a320070001028030309000c0700010700703040016c7002ec08140181848007000102807032e85e007000503203038184800700010282a019c00c007000102869030405e007000000814050185e0060001028030381ad6007005a80814b481c0c107
  | 7, 2, 4 => 0x11c0140181c0c007005c82816038182000700010281103042e200700010282a050185e007002ec0803038184200700108281d030405e0070001028a60181c200070005007700e8182000700010296f0381820007000102803340182009700010722a1c01c0c007000b808140181c0caa7000003803038182005600050060703100016e700050320d0181c0c007000102803b681820007
  | 7, 2, 5 => 0x10280b018280c007000002819038185e006000502c1d0881820007000104c07030400005700052f0030381820007000b808141001c0c1070001028030381aee007000b808141500c0c2470001029760181c20007000a0280303840800070001029750181c0c0070001006480304000477000102803032f848007000500607035d0800070001028030381ae60070001028031a81820007
  | 7, 2, 6 => 0x1028030381af80070005006065509080007000b8082a0181c0c217000100607032f842007005ec280303042f4007000b8081403040482f700010360341018200070001028500c01c0c0070001028030384001797000b80803039200c10700011d0140181c20007000b808033081c0c107000102820340182000700010280727818200070001028030505c0c0070005024033d01820007
  | 7, 2, 7 => 0x10280334018200070060428030381820007000b80807030405e217000b80814018940c107000b80814019580e06700010280305018006c70001028180304048007000503203038280c00700010298003042fe007000505419038185e007000102803bf018200070002c0607030400009700010297d0381820007000b808140181c0c7f7000102803050187a0070005006220304080007
  | 7, 2, 8 => 0x21c089e0181c0c10700050240308818200070001028030381a620070005032030385c0c0070001029850181c0c007000102807030430800700010280303e0c200070005016190181c0c007000b808140181c0cba70001028030381a9c007000b80814019a40c1070001016030381820097000005c040a00c140660001028037701c20007002ec5c040a01c0c2f7000102803c101820007
  | 7, 2, 9 => 0x10c16030304048007000500616110182000700010285b018280c00700010f62a019e80c007000b808141500c140670001310380381820007000b88414018740c1070001028036e8182000700010293503818205a70001029870181c0c00700010282603040480070001036230381820007000500607050188000700010280303818218670001030070304042007000505407030bc80007
  | 7, 2, 10 => 0x102803c6818200070001054780181c0c00700010f67a030405e007000005c140c80c0e066001dc28810b01c0c007000104c070304042007000531816038182000700010298b03818200070001028ea01818480070001028070304314007001dc282a0b01c0c0070001028dc03818205a7000b808391c01c0c1070001028030304312477000500607420182000700010282a0181c98007
  | 7, 2, 11 => 0x103607030405e0070001028030381ac0007000113c03128182005700010064c0809042007002ec28030381880007000500792030432200700434160303818200070001029900181c200070010828030304064007000102803c7818200070001028030381b1c0070001029610881820007000102807260405e00700010362a0181c0c00700010283b03040480070005006065d09080007
  | 7, 2, 12 => 0x1028030381b3200700010286003818200070001029981001c0c007002d828160381820007000102803cb81c0c007000502c07030432c00700050325b0181c0c0070001029950881820007000100e3b03040420070000c0e065d08480007000b8282a0c80c0e067000102803030408c0070001028030381b28007000100607030432600700010281901818480070001028030501800057
  | 7, 2, 13 => 0x50b8190181c0c007000102807030433a00700050380303818200070005006520304048007000505403039240c007000b8282a0181c0c407000102803ce01820007000500607032f8800070001032030381842007000500691248182047700010288e0181c0c00700010286303818200070010c0607030411e007000100607030433600700010282341018200070001006070304334057
  | 7, 2, 14 => 0xca40703040420070001222140181c0c0070001028030381801a370001029a203818200070068428070304340007000500e49030405e007000502407088182000700010282a01a080c0070005032030381800057000b82807030405e4070001029980181c0c007001dc288a0b01c2000700010299f018280c00700050160303818200970005038031281820007000100607030433c007
  | 7, 2, 15 => 0x102819018280c0070001029a60381820007000500607030434a007000b8ee140b01c0c1070001028c901818480070001028650181c0c007000502c071101820007000b808140181c981070005006073e818200070069008140181c0c1070005030070304080007000b8087b019e80c10700010280303818016e7000102882030405e007000102803399580e0070005006930381820007
  | 7, 3, 0 => 0x102803050188000700010282a1181c0c007000504c07030408000700011920303818420070001028030381b5a0070001028030304359ab700010280305018420070005354070304352007000533e190181c0c00700050242a0181c0c007000102803d401c0c007000b8081b0181c0c1070001028030381ae800700010280303e9c20007001080814018280c00700050060790018201a7
  | 7, 3, 1 => 0x500649030400047700050540303819120070001006078484042007000102803110182000700010280703043660070026428190181c0c00700010062503040000570001006070304365b170001028030304048097006c35e140181c0c107000502407030405e0070002c0607030435c0070005106120881820007
  | 8, 0, 0 => 0x10280303818219a00400008141500c0e0a03002000420a00c0e1d030400100002278280312818200080001006070304042ff004000280303818202f200020000401a440e48030400100002050060703043400080001028032901c0c1000400008140181cd20608002000000205006070501800e0000010282a038185e007000102803038940c10004000ee140181c0c1020002000040a00c0e060857801000020500e06080905e008
  | 8, 0, 1 => 0x1006d2038182021004000081401b080e0608002000040a00c0e06086c8010000200c0e06080840047800010280303818200004c00008140581c0c1017802000040a00c0fb4030400100017010280303818202480001028030381821450040002803038740c10200020002e4d0102803038182100021850160303818200080000176040a00c0e060038000814058a8060703002000040a00c0c10120008f0003b85006160381820008
  | 8, 0, 2 => 0xa05c040a00c0e1000400008140181c0c10b180200014018580e1d030400100095010280303818200080036808140181c0c10004000002e020500e06080bdc00040a00ed207030400100002050060703042f4008005ec081401818202400400008142d81c0c100016a000040a00c0e06085c401000000b808141500c0e0670000008140181c0cbe0038000814c000c0e0608002000040a00c0e4c08084010003d85006070304080008
  | 8, 0, 3 => 0x1028161c01c0c1000400360040a00c0e060800200000020504c070304000e0017010280b0181c0c108000102803038182000db4002742e020500607030420010d02050060703040010002181006070304042008000123a03038182021004000087b0181cf40608002000040a16c0e06080bc01000026d428030381820008000b809af0a00c0e0608400000040a0600e0608001c00040a0a8b60303818010002181028030304048008
  | 8, 0, 4 => 0x80303930202100380008140181c0c1094002000040a00c0e0608624010000a00c0e0608100004780005006070e81820000d40005c040a00c0ed90304200000020500e3b0304000e002101028030e818200080000028030381974400038005c040a4e4060703042000040a01c0c10178000b000020500623038182000800000860b0181c0c1000380008144180cf40608002000040a00cac0708818010000205054030381800058
  | 8, 0, 5 => 0x2ec5c040a00c0e060040000814ca80c0e0608002000040a6dc0607030400100017010285b0181c0c10800010280303a080c1000400008140181c0c100058a0002e0200c0e060808401000020510603088182000800010280303818217f00400008140181c0c10a9802000049c050060703040010000001028190181c0c0070005006070304080fc0040000814b080c0e0608002000040a67c540303818010001701028030304048008
  | 8, 0, 6 => 0x1029bc0181c0c1000400028034881c920608002000040a00c0fbb0304001000210102807030405e008000102803b801c0c1000400008141500c0e0610802000040a320060703040010000205006070304001ba80000028032901c0c1000380008140181c900608002000040a00cc207030400100002050060703042440080010808141500c0e06004000081415064060703002001b90205006070304001000020500607dc01820008
  | 8, 0, 7 => 0x1028039a81c0c10004000081401a440e060811e001bf0205006070304001000df01028030381820008000102803de81c0c1000400008140b01c0c100016a000040181c0c1010b44010000001028c90181c0c007000102807030405e4000400008140b01c220608002000430a00c0e060810001000020500e06080bc42008005a808140181c0c100040005c040a00c0e0608016000040a0a806070310001000020500607030435c008
  | 8, 0, 8 => 0x1028380381820002d400000040a16c0e0608169c00044f05054030381801000020502c07030405e00800268080303818202100400008144181c22060800200014418480607030400100002050060703040015a8000102881018580e0600400000040a00c0e0655001c00040a00db80703040010000205054030b01c0c0080000008140181c0c1004b80008390a0e00e06080020009a02050060608090010003b81028160381820008
  | 8, 0, 9 => 0x803039200c100038000814ab00c0e0608002000000200cc2070304000e00170102803038182021800010282a01a440e06004000089e0a01c0c10178020013e020500607030400100017050060703040800080001028030381820ff004000081403818202fd0002000000205040070304000e0000010282a0181848007000b884040a00c0e06084000080b0181c0c1000016000040181c0c1012084010000205007c00381820008
  | 8, 0, 10 => 0x807030405e2100380000040a00c4a0608001c00040a20c0e06080bc01000022a028030381820008000000814019580e0600380009500a00c0e06080020000002050060703000fee00020512207030405e00800010282a018e00e0600400008140181c92060800200000020a806070308400e0002051062a0181c0c008000b808140181c0c10204000002817010280303841c001f0205006070304001000000102806080905e007
  | 8, 0, 11 => 0x1028036901c0c1000400008140580c0c1012002000040a0a8060703000ff0000200c0e060808638008000102803030404800d5c00008141500c0e060006a000040a00c0e060829c0100002554280303040480080000008140181c0cba00380000040a00cd20608001c00000001028030501800c000205114030b01c2000800010280303818215f004000280303818204000576000040a0e00e06080bc0100002050061d3d01820008
  | 8, 0, 12 => 0x1028030e8440c1000400008141500c0e7a03002000040a06c060703040010000202c060703040420080000008391c01c0c1000380008140900c0e0608002000040a00c0e6803040010001701028030b01c0c1080000008141500c1406003802e4040a00c0e06080020000021050061d0304000e00020500e06080bc001a80001028c203818202f00400086040a00c0e0608026000040a00c0e06083f001000021ec28033d01820008
  | 8, 0, 13 => 0x282a0c80c0e06003800280303818202420002000040a00c0e060823c010001701028034881c0c108002682803038182040004000081403818216317802000040a01c220608000b500002050060703040016c80001028073d018202f004000002e02050060608091c017b020500607030400100002050069103040004780010c08141001c0c100040005c044f050060703042000040a00c0c1012550010000000028190181c0c006
  | 8, 0, 14 => 0x10282a2580c0e0600400008141500c0e060016a000000a0a806070310000e000a6a80607030408000800010721403818202f00400008140181d9c0608002000040a0a80607088180100002050b603030404800800001762e0205006070338005c040a00c700703042000040a47406070304001000000b808030381820217000b808144180c0e0608400008e60a0a8060703002000040a00c0e310304001000020e4282a0181c0c008
  | 8, 0, 15 => 0x1029c10181c0c10004000ee040a01c0c1017802000000205006072604000e006d0b808140181c0c10800000087b019e80c100038005c040a00ed20703042000040a00cf406080008f000020500606080900005800010298c0181c0c10004000ee040a0a8060703002000040a01c0c1017800b50000205006070304182008000002807030405e40003800085b0181c0c10108020002e0205006070304035000020500e11030405e008
  | 8, 1, 0 => 0x68408140181c0c100040000814018440c100011e0002e020e428030381821000020500e06080bc016280001310140181c0c100040013c140e00c0e0608002000b60205006070304001000020500607030432c00800050160303818204000400000040d80c0e0608001c08140580c0e1103040012000200c0e06080840005800010282a0181c0c2f00400009c20a00c0e06080020002e0205006073d01821000001dc28160381820007
  | 8, 1, 1 => 0x26808140181c0c100d4000081401818202410802000043d850540303818010000200c0e060808401b18000b808140181c0c102d40000814038740c1017802000c702050060703040010000005006072481820007001080814018182024004000002e0a00c0e0608101c00040a00c0e0608002bb0004d050060703040001a8000b808140181c2206084003602e02050060703042001c30205006070304001000020505403038740c008
  | 8, 1, 2 => 0x5007920381820400040005c040a00c0e06080be000040181c0c1010900010000271028030381820008000113c0303818200002c000285b0181c0c1020002000043d8500e06080bc010000205006060809080008000b8ee040a00c0e0608400084040181c0c1010802000040a00c0e220304001000020500607032a8480080001028030381820007bc00008140181c0c1068802000000205006820304000e000a00c0e060810322008
  | 8, 1, 3 => 0x10281c0181c0c1000400000040a00d22060811dc002e0205006070e8182100002050070b03818200080001028030b01820240040000814018740c100011e000040a00c0e060839c010000a00c0e0608100000580000008141181c0c100038000814018600e060800200004018e00e06080000b0000205006070304001c5802050060708818200002c80200040181c0c1010802000000a04806070304000e00020500606086b048008
  | 8, 1, 4 => 0x138e140181c0c10004000081401a440c10120020002e021ec2803038182100000010288308818200070001028b30181c0c1000400000040a204060703001c00fd0a00c0e06081000100021010281803818200080001006160381820210040000814018980e0608002000142d80ca40703040010000271828030381820008000113c140181820240040000814d500c0e0608002000140580c0e060800035000b50b808140181c0c108
  | 8, 1, 5 => 0x10069103818202100400009af0a00c0e0608002000040a01c0c1017a9c010000205006070304001c880001028030381820cb00400008140181c0c108e002000040a00ce60708840010000205006380304048008000102803038ec0c100040000803039e80c1000016000000200c0c101208400e00020510603030404800800011501403818202f00400008141500c0e060011e000044f00c0e0608084010000205006070304064008
  | 8, 1, 6 => 0x10292c1500c0e0600400392040a00c0e0608002000000205006070339000e040a00c2c073d018200090001029800181820240040002803038182040d4802000044f0500607030400b00002050060608090001a8004e808140181c0c10004000280303818202120002000040a00c0e0608003570000200c7007030404200800011060303818202100400009550a00c0e0608002000420a00c0e060810001000020500e06080bc00478
  | 8, 1, 7 => 0x10280303b640c1000400008140181c0c10aa00200043020505403038180100002050540303819c80080001028033d01820240040000814e580c0e0608002000040a4e4060703040010000205006079001820008004d008141500c0e0600400008140181c0c10003ee000040181c0c10108003500002050060608092f40080001394140181c0c1000400008030381821b210802000b7020500607030400100000010288a0181c20007
  | 8, 1, 8 => 0x113c141301c0c1000400008390a00c0c10120020002e020500607030408f0004381028030381820008000500616038182040004000ee040a00c440608002000040a00c0e06080680b0000205398030381820008000127a140181c0c100040000803039e80c1010802000040a00c0e0608644010000216c06610381820008000000814019a00c1000380086040a01c0c1017802000040a00c0e06080e8010000a00c0e060857880008
  | 8, 1, 9 => 0x60703040424000380028830181c0c1020002000040a00c0f1803040010000200c0e110304042008000500691038182040004000081401e480e0608002000040a00c0c1012000b5000000500606080908000700010285b019a40c1000400008390181c0c1010802000040a01c0c1017b04010004f05006070304080008000102803088182024004000009a0a00c0e0608069c00040a00c0e0608290010004d01036030381820008
  | 8, 1, 10 => 0x10280303818200067c0005c43020500607030420009a02050068203040010003b810060703040420080205006070881820000d48000814018182024bf8020002e020500e06080bc01000020500620038182000800010285b0181c0c102d400008030381820210016a000040a00c0e06080039b0000205122071d81820008000b808141500c0e0600400000044f00c0e0608015c0014018e00e0608100010003b81028030304048008
  | 8, 1, 11 => 0x102803038182000e8400000040a00ce60708001c00040a00c3a0608090010000a00c0e7a03040800080001029cf0181c0c1000400008140181c0c10006c6000040181c0c1017884010000005038030381820007000102803038197c002d400342040a01c0c10178020004302050066803040010000205006d3038182000800011fa140181c0c1000400028030381820400006a00004e705006070304001000020500606080905e008
  | 8, 1, 12 => 0x40008140181c0c1000400008146480c7007030020009a020505403038180100021810160303818200080000050040a00c0e1000380072140181c0c1020002000040a00c0e06086a401000020e406380381820008020500638038740c10004800087b0a00c0c101200200004e9050060703040010000200c0e1d03040420080049c08140181c0c1000400028030b01c0c100006a001d102050060703040010004d01028230381820008
  | 8, 1, 13 => 0x205006220304000e0002050060703043580080005006070304080002d400000040a00c0caa12001c009a020500e06080bc01000020500607032e88000800010282a0181c0c24004000087b0181c0c10108020000476050060703040010000a00c0e110304080008
  | 9, 0, 0 => 0x205006070e81820008020500607030405e0083b8102803038182000802050060703040005a800050060703040800070205006070881820008020e4280303818200080205006073d0182000802050060703040001a80205006380381820008000100607030404200702051060303818200080205006910381820008000102803030404800702278280303818200080205006160381820008
  | 9, 0, 1 => 0x20500607030408000802050060703040420082101028030381820008020500607030400005802050b6030381820008000b808140181c0c1070205016030381820008000102807030405e00700010282a0181c0c00702050060703040480084d01028030381820008170102803038182000821810280303818200080205006070304000478021ec28030381820008
  | 10, 0, 0 => 0x1028030381820007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f8001f3fc0f003f9fe1ff9801cf80007879df878fc32f0fffc001fff00000000000000007ffffc00000001fffffffc000000007e03fff03fc01ffe7fe000000000000007878c000fffc00000070cc03400fc6607fe67ffffffffffffe00000000000
  | 0, 1 => 0xff0007ffc00003ff340000000380e6000000000000000000007000000000000ffcd00000007f839bffe0000000000000000ff000000000003fffe0000000000000387f81a00663fc3ff23ffffffff00000000000000000e039800000001ff9a0000000
  | 0, 2 => 0x331fe1800000000000000007f803ffc000000000000ff00000cc7f87fe07f8003ffe00001ffff0003fff00000000000003ff31fff8001c1f00000000007fff3fff000000000000ff00000007f81fe00e039b8e59996d999accaf32a
  | 0, 3 => 0x7ffffffffffffffffffe00000000000007ff8c000ffff83e000000000000fe7f860007ffffc00000001ffff0000000ff0007ffc00003fffe0000001fffff00000000000000000000701cc00000000ffcd7ffe000000000001fe001fe00fff3fc0
  | 0, 4 => 0x1c3300d00331fe1ff9000000fc07ffe07f800000ffc383e0007cff03c00fe0001fe60f83fff0601f87fe0300f0033000007e03fff03fc01ffe0001c1f000007f800007f3fc3ff0003ffe000fffff00007ffe000000003f0000001fe00fff3ff0
  | 0, 5 => 0xfffff81fc000fc03fe001801e00000000000007fffffffffff83e0007cff03c00cc7f87fe471fc640fbfe07a01fdff0ffcd000007fffffffc0001ffffffe380e6ff97fffb7fe6bfffffebfc1cdfffffff6000000000000073e0001e1e77fffffffffff
  | 0, 6 => 0x1c3300d00331981ff900000003f8001fff803ffc003f83e00000ff00000007f81fe00f83fc00000001ff9bfffc000e0f807ff003ff3fff801f80783e0ffffffffffff80c03cfffc000000000000000000001fe07f8003ffe0000001980003fc8
  | 0, 7 => 0xe0f8001f3fc0f00331fe18001c7f19ffffffff80194000ffffffffff8f00fcbff33807801b8e039800000001999affac000000007e03fff000001fe07f81fffffffffffff807fc003fffffc001ffffffc0fffffff9fff800003f0000001fe000003ff0
  | 0, 8 => 0xe0f8001f3fc0f0000000000003e0fffff807ffff80c03c00fffc001fff0000000007ffe000707c0000000001fe00fff0000ffffffffc00003ffffffffffffffff03e7f81e7fffffffff30701cc00000000ffcd6656000000003fffffffe00000003fff
  | 0, 9 => 0x3fc0000001fe07f81c000003e7f81a007f3fc3ff300000007cff03c00cc7f87fe6007ffc001fffffe1e3ffffc3f1c0007fc800003ff340007ff43e0ff03e7f81e7f80c03cff33ffffe0000000000fe7f860007f8003ffe0000001fc0003fcc
  | 0, 10 => 0xff0007ffc00003fc000000000380e6e397fe5b6666bfebffabffffe07f0003fff007ff9ff8707c03f0601f8601fcff0c03300e7c0003c3cefc3f7ff9f87ffffff000000007f803ffc000000000070ff03400cc0001fe40e039b8e5ff96dff9afffffea
  | 0, 11 => 0xff0007ffffc0d3fffffe1fffe000000380000000660000ff2000000070ff03400cc7f879847fffffffffffffff9afffc000fffffffffffffffc01ffe7fe000000fc07ffe000000000000000001fffffffffffffffe0000f83fc007fe0060003ff03fc3
  | 0, 12 => 0xfcff3000000003fffdfff800001ffffff8000000003ffffffc701cc070ff034ffcd7ffffe40e039800000001fffffffc000000000003fc003fc01ffe0000000000387f81a00663fc30003fc001fff00000ff000001ff800000000000001fe00fff3fc0
  | 0, 13 => 0x1c3fc0d003f9fe1ff98380e6e396665b7e7ef32bfffffffffffffffff00cc7f87fe40000000e1fe068000000000001c0737e0803f0bfc0401e0065ffffffc799fe5ff99ccfc00df83e0007cff03c00007f81fe0707c000f80000001fcff0ffcc
  | 0, 14 => 0xffffffe03fff03fffffffffe1c00ff03e007e1807f003cff33fc000000fffffffff80000000000000f9fe07801fcff0ffcc00e7c0003ffcefc3c7ff97ffffe000fff80000007f0000000000000070ff03400cc6607fe4707c000e1fe06801fcff0ffc8
  | 0, 15 => 0x1c0737fcbfffd800000000001c1f000007f800007f3fc3000383e000000000000fe7f860007ffffc0e1fe069fffffffffc8fff807ffffc0f3fffffe1ffffc000003e00000007f0000ff3383e000000000000fe7f87fe07f8003ffe00001ff9a0003ffa
  | 1, 0 => 0xfff8003fffffffffffffffe3e0fffc1807e1807f3fc3ff33ffffe0000000000cc7f860007ffffc0000000001fc0000000e0f807ff3ffff3fff9ffffff9c1f0003e7f81e007f3fc30000701cdc72cccb6ffcd7fff9957e7f980f9fe079fffefffffcc
  | 1, 1 => 0xfffffffffffc0001ffffffe380e6ff97fffb7fe68000ffebffffffff00fff00ff800601f800000001ffffffffffffffff000007e03fff0003fe001801e01cf80007879dfff8fffef0fc00001ff2ffff600000001ffd0000000e1fe0680000ff03fc0
  | 1, 2 => 0x1c0000000331fe1ff91fe00003ffffe0007ffffc003c7c1ffffffffff00018001fffff839800000001fffffffc000fffff800000003fc000000001fffff000000007fe6bfff0003fffffffffffff00fe7f87fe6007ffc001ffffe0000fffffff
  | 1, 3 => 0x1ff807e0ffc0f3fc07fe18067fffffffffffffffffc000ffff8000007c0000000fe7f87fe67ffffc0000000000000003ffffffffffffffffc3c39fff8001fffffffffffffffffffff0003fc1cdfff00000ffffffffffff07c000f9fe079fe0300f0033
  | 1, 4 => 0xff00001fc0000003fe000001e01cf80007ff9dfff8fffefffc03ffe000fffffffff8001fffffffffffe01fffffff00fc03f1c0730000000000331fe18001fffff00680004ffffffff0017ffffff80fffc000ff8007ff8007ffff000007ffe00000fff0
  | 1, 5 => 0x1c0737fcf33fdf3335995e67601cf80007fffdf878fffef0ffffffe00000000fffffffe0000f83fff07ffffffe0300f00331c0737fcb33fdbff3599fe6743e0ffff9e67fbffe6f33fccec00000070cc03400fe7f87fe67fffffffe0007fffff000ffff
  | 1, 6 => 0x1f07ffe0c03f0fffffffffffffffff0007f8007fffffffff0000001f8000000ff000001ff80073e0001e1e77e1e3f0cbfffe0f807e03fff03fff9fffffe001cf80007879dfffffffff0fc701cdff2ffff6cccd6657ffd707c000f9fe00001fcff0ffcc
  | 1, 7 => 0x3fffe0007ffe380e6ff97fffb6666b32bcca80000007cff03c00cc6607fe67ffffffffffffe000000000001c07371cb332dbffffffffffe380e6ffffffffe666b32bfffc03ffe000fffff00000000000707c000f9ffff801fcfffffcc
  | 1, 8 => 0xfffff81f000003fffffffff9801fff0007ffffffffffffffffffffe07f0003f00fffffe0078f83fff0601f87fe0300f00001c07371cbfffdb3335fffe655fffff03fff81f807fffc3ff3f83e0007c0003c00fe00060060f83fffe799fee00000000000
  | 1, 9 => 0xfff807ffffc0f000000000001fffffffffffff807f0000ff33ffffe00000000fffffff80007fffffffffe07800000000000fffff81ffffffc03fffff801fc1f0003e7f81e007f3fc3ff30701cdff2cccb6ffcd6657ffd7fffffffffffffffff0000000
  | 1, 10 => 0x1c07371cb332db33fdff5ffdc380e6e396665b7fffffffcca87c1cdff3cccb6ffcde65799dff8c1fffe001881e1c0034000fff807ffffc0f003f9fe1ff99c1fff03e7ffff807f3fffff3003e00000ff03c00007f860000e039bffffffffff9afffffff
  | 1, 11 => 0x1f07ffe0c03f0ffc060000067fe000fff800007fff0000fff383e0007c0003c00fe0007fe67ffffffffffffffe000003ff01c0737fffffffffffffffffffc1f0003e7f81e7ffffffffffc000000000000000fe7f87fe60e039bfe5fffedfffffffffff
  | 1, 12 => 0x3fe001801ffe0e6fffffffb7fffffffffff83e0007cff03c00007f8000071fc6401a00012006500000051c07371cbff2d800000000001fffff03ffffff807fc003003c039f0000f0f3bf0f1f865fff8e039800000001fffffffc000
  | 1, 13 => 0xe3f8c803400024ccca66a19aa01cf80007879df87ffff3fffc701cdff2ffcb6ffcd7fd7ffd7ffc03ffffe079ffff0003fff1c07371cb332db3335995ffd43e0ffff9ffffbffe6ffffffeffc001fff00000ffff8001fff8073e0001e1e77fffff0cbfff
  | 1, 14 => 0xe0f807ff3ffff00000000000001cf80007879df878fc32f0ffffffe0000000000007f80000000003fffffffe00000003fff000007e03ffffffc01ffe7fe0380e6ff97fffb7fe6bfffcca87c1fff8300000ff0180780198073e0001e1e77e1e3ffffc3f
  | 1, 15 => 0xfff8000000000001fff800001cff000787fdf878fc3ef0fffc001ffffffffffff8001fff800003ffe0000000000003ffffffff81f3fc0f00000000000001cf80007879dfff8fffeffffffffe07f0003fffff807e01f8e039b8e59996d99ffccaf32f
  | 2, 0 => 0x7e03fff000001fe00001fe000fff800007fffc000ff3000001f80ff000ff007ff9ff8007ffc001fffffe1e3f0cbc3ffff80000000003fffffff8000380e6e396665b7fe6bfffffe800000070ff03400cc66079847ffffc001ffffffffffffc000
  | 2, 1 => 0xffc0003ffcffc3c7ff9f87e3e0ffff9e67fbe666b32bccabffffffff00000fffffffe0000e03ff8e599fef999accff32ae0f807ff3ffff003f9fe1ff98380e6ff97fffb6666bfebffa803ffe000f0f3bf0f1ffffe1ff1fc6401a6669200653350005
  | 2, 2 => 0x1c07371cb332db3335995e6543e0ffffffffffffe6f33ffffc00000070cc03400cc7f87984707c000f80000001fc0003fcc1c07371cbff2db3335995e655fffff00180001ffffffff000c701cdc72cccb6ffffe657fff8e039800000001999accac000
  | 2, 3 => 0xff0007ffc00003fffe0007fe001cf80007879df87ffc33f0fc03ffff80fffffff007fffff8000000001fff800000fff00001c0737fc800003ff35ffffff5c1f0003e7f81e007f3fc0ff307c1ffc72cccb6ffcde67f9957ffffffffffffe0000ff03fc0
  | 2, 4 => 0xfffff81f3fc0f3fffffff80003e0fffc1807e1ff80003c00c003ffe000fffff00007ff80000e039b8e59996d999affff32a00fff8003c3cffc3c7e19f87e000000000000000000000fffc00001ffcffffc00000001ffe7ffffffffffffe01fcff0c000
  | 2, 5 => 0x1c07371cb332d800000000001c1f0003fff81f807f3fc3ff3c701cdff2ffff6ffcd6657ffd7fffffffffffffff9affffffaff183fffc3c31000380008781ffffffc0000007fffffffffc3ffffe07f0003f00ff8007fff8003fc00001f86000000f0000
  | 2, 6 => 0xff0007ffc0000000000007f81c1f0003e7f81e007f3fc3ff03fffffffffffffff007ff80007ffffffe5fffedffffffffffa1f07fffcf33fdfffffffffffe01cf80007879df878fff2f0fc7c1fe00000000ffcde67e000000003f01fff8000000003fc0
  | 2, 7 => 0x1c0737fcb332db3335995e655fffff03f8001fffffffffffffffffffff00000ffff8001fff800003fffffffffe0300f3fff000007e03fff03fc000000001fe000fff800007ffffffffffc0000000000000ffff8001fffff8003ffe00001fffffff3fff
  | 2, 8 => 0xe0f8001f3ffffc03f9fe1ff99fe000fff800007fffc000fffc00001f8300fc3000000000198f83fff0001f81fe0300f0030ff0007ffc00003fffe01e7ffffe000fff800007fffc003fffc7c1ffc73cccb7cccde657995f07c000f9fe07801ffff0ffcf
  | 2, 9 => 0x7fffffffc00000007f98380e6fffe665b6666b32bfffc00001ffffffff00000001ff80073e0001e1e76000000000001f07ffe0c03f0ffc07fff8067c7f19006800048000000000007c1fff8300fc3ffff807e01f8f83fff0601f87fe0300f3fff
  | 2, 10 => 0x7e0000003fc01ffe0001fe000ffffffe07f803ffcffc3fc1fffff00fc3ffff8079fff8f8003f0600001fe0300000331fffffe0fffffffc07fff8067fffff000000007fffffc30003ffffe07c0003c00ff80060067ffc03ffe00001ffffff0ffff
  | 2, 11 => 0xfff8000000fc00000018001fffffffffffff80000000fffc00001ffffffff00000000000007ffc001ffffe0000ff0c0001c0737fcbfffd80331fe1ff91ffffffc07ffe000000000000070001ff2ff034ffcd7f87ffd71fc6401a00013fffffffffff
  | 2, 12 => 0xfffff800000003fffffff801e00000fc07ffe07f803fc0ffc3ffe01fffffffc000000000000073e0001e1e77ffe3f0fbc3ffffffffffffffc03fe001801ffffff03f8001f80000000000383e0007cff03cfffe7ffffe60e039b8fdff97d999accaffee
  | 2, 13 => 0x7e03fff03fc01ffe7ffe380e6ffffffff80000000000383e0007c0000000fe7f860007f8003ffffff8000000000000e3f8c80000000000ca000000000000fc07ffe07ffffffffffc0000000000000ff007ff9ff8000003f01fff81fe00ffffff0
  | 2, 14 => 0x1c07371cbfffff3335995e65401cf80007879dfff8fc32f0fc701cdff2ffff6ffcd7ffe0000e039bffffffff999accaf32ae3f8c8e3400d24ccca00a002bffffffc07ffe07fffffff00007c1fe0030000300018000001fffffc0f9fe07801fcff0ffcc
  | 2, 15 => 0x7e0003f03fc0001e0061c1f0003e7f81e007f3fc3fffc00001f80fffc0ff01fff9ff9f1fc6471a6669200650000cd5ffffffe0c03f0ffffffff80663e0ff000000007f80c03c0000039f0000fff3b000000000007ffffc00000001fffcfffc000
  | 3, 0 => 0x1c073000000003ff359958001fffffffffffe0000000000000701cdc72cccb6ffcd66579957ffffc0fe0007e01ff000000f00e7c0003fffffc3c7e19787fc1f0003e7f81e007f3fc3ff33ffffe00000000fffffffe0198f83fff07fff87fe03fff3ff3
  | 3, 1 => 0xe0f8001f3fc0f003f80000000380e6e396665b6666b32bffff83e0007cff03c00fe7ffffe67ffffff01fff81fe00fff3ff0000007e03fff03fc01ffe7fe1fffff03f80000007fc003003c0000000000000ff018078019ff8003ffffff81ffff0003fff
  | 3, 2 => 0x1c07371cb332db3335ff5e6540000003f8001f80000000003f83e01ffcffffcff007ff9ff8707c00018000100064000000400fff8003ffffc03fffff801fc1f00ffffffff807f3fc3fffc0000007cff03c00000001fe600000000000001ffe30003c3f
  | 3, 3 => 0xfcff37ffbffffbfffdffffffc01fff0007ffff80003fff0003ffffe07f0003f00ff8006000707c000f9fe07800000003fc000fff8003ffffffc07fff8066000000000000000003fff0000701cdc72cccb6ffcde67f99d8e039bfe59996dff9affffffa
  | 3, 4 => 0xe7c0003ffcefc3c7e19787e00000fc1fffe1ff803ffcffcc00001ffffffff00ff8007fff80000000000001fffffffffff1c0737fcb332d80000000000000000fc07ffe07f803ffcff03ffffe07f0003ffffffffe007fffffc0000000001ff000c000
  | 3, 5 => 0x3fffffff8000000000007ffff800000000000701cdc7fcccbfcccd6657997fffffffffffffffe0300f00331f07ffe0c03f0c0000000000000000ffffffffff803ffcfffc00001f80fffc000000001ff80e039800000001999affac000
  | 3, 6 => 0xff0007e0000003fffe0007fe000000fc000000000000000003fc001fffff000ffffff81ffff000000000000001fc0000000fffff81fc000fc03f80018019fffffffffffff80003fff000003ffe000fffff000000000007ffffc00000001fffffffffff
  | 3, 7 => 0xfffffffffffffffffffffff99fffffffffffffffffffffffc00000000000000ff000000000707c03ff9fe079fffcff0fffce000001f3fc00003f9fe07f98000000007f800000000000003fffffffcffffcffffffffffe000000000000000000ff00000
  | 3, 8 => 0xfffffffffffffffffffe1fffffe000fc07ffe07ffffffcffc3fc00000000000000000000007ffc03fffffff9fffffffffffffffffffffff03ffffffffffffff00000000007fffffc3000380001ffc00000fffe0001ffe000003f01fe001fe00ff03ff0
  | 3, 9 => 0xe00007ff3fff03fff9ffe7ff9fff0003e7f81e7fffffc3ff300000000000000000000000007f80000f800001ffff0003fccfffffffffffffffff9ffffff9fe000000000007ffffffc0003fffffffffffffffffffffffff07c000000000000000000000
  | 3, 10 => 0x1ffffffffffffffffffffcffffffffffffff03cffffffffffff000000f80000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f9125f3fc0f157f9fe1ff988bcf824bf879df878fc32f0fffe121fff5551baaa9800155ffffffe481555c9fffffffd54092526fea3fff03fd59ffe7fe18b0906dfaaa8dfafbd540ffffa2a4497cdd03c55fe6e87fe67fffffffffffff5553aafeabf
  | 0, 1 => 0xff8487ffd5546ffffeaa07fff7cfef920555725544aabf0002f810124000000ffdf2a80aa07fffffffffffff5553aafeabfff848490000003fffeaa02a8150f224bc7f81a2aef3fc3ff23fffffffffffffaaa9d57f55fdf3fbe481555c9ffbefffd540
  | 0, 2 => 0xa87910102a80915779fe1aa8124a4d900555607fab3ffc5502a1e44968ff02455de7f87fe07fc243ffeaaa37ffff5503fffba7b7c902aab93ff79fffaa81f5f6f920555727fff3fff550201400928ff00055567f81fe01e179b8e59996d999accaf32a
  | 0, 3 => 0x36fd5546d5558aa07fffaf090fdfaaa8dfffbd540ffffa3e44040aa02455fe7f86aa07ffffe481555c9fffffffd540ff8487ffd5546ffffeaa07ffffffff920555725554eabf0002f9fdf240aaae4ffdf7ffeaa0492937651ff581feacfff3fc0
  | 0, 4 => 0xa879125e3fc0d15779fe1ff9124a4dfd47ffe07fab3ffcffc3a3e4497cff03c55fe7f87fe60b8376d0601f87540300f003392526fea3fff03fd59ffe7fe1d1f224b47f8122aff3fc3ff0001ede000aaae40000557e000492937f51fff81feacfff3ff0
  | 0, 5 => 0x6dad9015c000fc02a6001801e00000000000002aab15405503a3e4497cff03c55fe7f87fe674fcc92fbfe07aabfdff0ffcd0000036fd5546c0000000557f7cfefffd7fffb7fefbfffffebfffffffffffffaaa9d57f55fa2f3e092fe1e77ebeff5cbd7f
  | 0, 6 => 0xa829125e3740d15779ba1ff9124a4d90bd556dffab3ffc553fa3e44968ff02455fe7f87fe05fbffe481555c9ffbffffd5407aab7db5003ff2aaa001f80782e0ddfdfaafedd500c03caafe000009285500055562a81fe07fc243ffeaaa37ffff5503fff
  | 0, 7 => 0xe8f9125f3fc0f157f9fe1ff98830106dfaaa8d80104000aafd5e1bb68700fcbaa21807801bdf3fbe481555c9ffbefffd54092526fea3fff03fd59ffe7fe0db5b26ffaaa9f8054c003aaffff5bbffffffdbfffffff9fffc90003f50aaa01feac5503ff0
  | 0, 8 => 0xe8f9125f3fc0f002a1541d5182e0ddb4b807edd500c03c00fffe121fff5551baaa9800155ffd7dbe481555c9fffcfffd540ffffffffffffffffffffffffffffffdbe7fd7e7fffffffff32f9fdf240aaae4ffdf7ffeaa0000001b7eaaa3600000002abf
  | 0, 9 => 0x92526eca3feb03fd59ffe7f81d1f224be7f81e2aff3fc3ff32a1e4497cff03c55de7f87fe622fffc92ff5fffe1e3faffc3fbe0407fe95544bff7caa07ff42e0ddd9e2ad6c5500c03caa33fffff240aaae4fffffffeaa07fc243ffeaaa37ffff5503fff
  | 0, 10 => 0xff8487ffd5546ffffeaa07fff78fe6ebd7fe5b6eefbfebffa9b6b640570003f55ffaa86aa7f47c8898754a4eabfcff0d573edffd135febcffd7ffff9fafffffff920555727fffffff5502a1e44978ff03455de7f87fe45f3fbfef5ffdedffbefffffea
  | 0, 11 => 0xfffd97ffffd4fffffffe1ffff500004bc2a8082aef1540ff22a1e44978ff03455de7f87fe47fffffffffffffffffffffffffffffffffffffffffffffffff24a4dfd47ffe055002abcaac000000dbf5551b55562a81fffc2aa41257fe006aaafff03fc3
  | 0, 12 => 0xfeff7c902aab93fffdfffaa8000f6f6dffffff80002abfaafef9fdfb78ffaf4ffdf7ffffe45f3fbe481555c9ffbefffd54092526eca3feb03fd59ffe7f8150f224bc7f81a2aef3fc3ff23fe121fff5551bffffaa81fffc92937651ff581feacfff3fc0
  | 0, 13 => 0xa879125e3fc0d15779fe1ff91fb5f6effeeedffefff76bffffffffffffffffffffffffffffd43c892f1fe0680110aa0ea8816066da0803f0aa80401e0064afaddb43917e5d510c8bc00dfa3e4497cff03c55fe7f87fe6747c892f9fe078abfcff0ffcc
  | 0, 14 => 0xfffffffa3fff93fffffffffe1d104d4be2ad6c2aff157cff33fe12124000000ffffaa80aa01414892f9ba078abbcdd0ffccc5f7c36ffffcefd7dfff97fffff090fffaaa8dffffd540fffea1e44978ff03455de7f87fe4747c892f1fe068abfcff0ffc8
  | 0, 15 => 0xbe7f7ffebfffdaaa2555fd575d1f224b47f8122aff3fc3ff03ebedf240aaae4fffe7ffeaa07fffff6f1ff5e9fffffffffc8fffd97ffffd4fffffffe1ffffd10004be2a80c2aff1540ff33a3e44968ff02455fe7f87fe07fc243ffeaaa37ffff5503fff
  | 1, 0 => 0x7b78002aab915559fffaa802e0ddb41807e1ffabd57c55cffffff240aaae4fffffffeaa07ffffe481555c9fffffffd540fafb7fff3ffff3fff9ffffff9d1f224be7f81e2aff3fc3ff32f9fdfe72eeef6ffdf7fffbb57f7fbf6f9ff5f9fffefffffcc
  | 1, 1 => 0x7b7b6ffffffc000155fd57f7cfefffd7fffb7fefbfffffe9b6b644d70053f00a9800601f80000000000000aaac550154092526fea3fff02a80155e5561afefdb4bfd7fdfffbfffef5fc00000dba555120000000155d543c892f1fe068abbcff0ffc8
  | 1, 2 => 0xa879125e3fc0d15779fe1ff90dbadd02bd556d8054eabc003c14120dbf5551b0001800155ffffffe481555c9fffffffd540fffffc902aab93fffffffaa81fffff920555727fffffff5503ffffffffffffffffffffffff803dbc001555c80000aafc000
  | 1, 3 => 0x177d95a0ea949ea8075418067fffffffffffffffffffffffffa3e4497cff03c55fe7f87fe67ffffe481555c95553aafc0003a7b7c902aab90282155f8001ffffffffffffffffffffffffffffffffffffffffffffffffff47c892f9fe0780150aa0ea8c
  | 1, 4 => 0x6d848015c0006c02a6000001fafefdfdfffffdfffbfffefffc01ede000aaae455567ffeaa03fd7fedae01fff555300fc03fbe7f7c902aab93ff7dfffaa81fffff922d5576ffffffff5515b6b64de85552400a9800755849148bf50aaa49feac550fff0
  | 1, 5 => 0x3c2f373cf336df3335995e6768befd24bfd7fdf878febef0fffffff240aaae4fffffffeaa00b8376d0601f87540300f00333e2f7fbcb33fdbbb3599fe6747e5fff79e67fbf766f33fcceca0a44870cc03455de6e87ba47fd6cbffeaaa7fffff550ffff
  | 1, 6 => 0x1706eda0c03f0ffd5eabe2ae7fffffdb47fd727fffffffff024949bfa8fffc0ff567ff9ff822f3e092fe1e77e1e3f0cbc3ffafb7ffa3fff93fff9fffffe08bcf824bf879dfafbfd72f5fcf0bcddfadddb6cccd6657ddd747c892f9fe078abfcff0ffcc
  | 1, 7 => 0x45848125d4146fd7deaa07aff7cfefffd7fffb7766bbbfeee8a0a4497cdd03c44cc6607dc67fffffffffffff5553aafeabf3c2f371cb332db777dbb5eed4785e6effeeedfe666b32beefd17ffe497fafffa0a1d57f41ff47dbd2f9ff5f8abfcfffffcc
  | 1, 8 => 0xfffffedf3febf3fffffffff988bfff24bfd7fffafbfffff5fdb6b640570003f00a980060078b8376d0601f87540300f00333c7f7f1cbbbbdb3335ddfe655dbfb24bfff81faaffffc3ff3da2a440540003c00a800060061f97ffde799fef551388fe23b
  | 1, 9 => 0xfffd97ffffd4feaaa7541d57fffffffffffffffffffffffffffffff240aaae4fffffffeaa07fffffffffffff5553aafeabf6dfff815eaabfc02a755f801fd1f224be7f81e2aff3fc3ff32f8bcdffadddb6ffdf6ed7ffd7ffffffffffffffffffffffff
  | 1, 10 => 0x3c2f371cb332db777dbb5eed4785e6e396665b6eefb76bdda8fcbedef3ccdb7eecde65799d9d041e4800018814100034000fffd97ffffd4fffffffe1ffffd1f6f4be7fd7e2aff3fffff3001e44000aa024000055060005f3fbfffffffffffbefffffff
  | 1, 11 => 0x1706eda0c03f0ea80601e0067ff090fffaaa8dffffd540ffffa2a4497c5503c55fe2a87fe67ffffffffffffffffffffffff3c2f377ff776ff777dbb5ffffd1f224be7f81e2aff3fc3ff30000000000000055562a80aa05f3fbfff5fffedffbeffffffa
  | 1, 12 => 0x1fffffffffffffffffffffffffa3e4497cff03c55fe7f87fe620c04000a0001200410000005bc7f375ebff2da2225555d554db5b202b8001f8054c003003f179f0dbff5f3bf5f7fae5fff9e179a08111149bbbeddad540
  | 1, 13 => 0x4180800140002444ca220088a8bcf824bf879dfafbfd72f5fef9fcdffaffdb6ffdf7fd7ffd7ffecbffffea7fffffff0ffffbc2f375eb772db777dbb5ffd57efffffdffffbffefffffffefff5bbffffffdbfffffff9fffa2f3e092fe1e77ebeff5cbd7f
  | 1, 14 => 0xfafb7fff3ffff2aaa155fd579afefdb4bfd7fdfd78febef0fffffff240aaae4fffffffeaa0000001b7eaaa3600000002abf92526fea3fff03fd59ffe7fe17cfefffd7fffb7fefbfffffe85c1bb68300fc3aa018078019a2f3e092fe1e77e1e3f0cbc3f
  | 1, 15 => 0x7b78002aab90000155f80008bcfd24bf87fdf878fc3ef0fffe121fff5551bffffaa81fff800001b7eaaa3600000002abffffffedf3febf2aaa755fd5188bcf824bf879dfafbfd72f5fdb6b640570003f00a980060079e179b8e59996d999accaf32a
  | 2, 0 => 0x92526fea3fff03fd59ffe7fe1ff090fffaaa8dffffd540fffe4949bfa8fffc0ff567ff9ff822fffc92ff5fffe1e3faffc3ffffffc902aab93fffffffaa80785e6e396665b6eefb76bddaaa1e44978ff03444cc7707dc47ffffe481555c9fffffffd540
  | 2, 1 => 0x45ffd125febcffc3c7f59f87e7e5fff79e67fbf766f33fccefffffffffffffffffffffffff9e17bf8e599ded999accff32afafb7fff3ffff3fff9ffffff97cfefffd7fffb7fefbfffffe917ffe497faffff0f1fd7fe1fa0e86400a4449200412250005
  | 2, 2 => 0xbe7f7f9cbbbbdbbb35ddfe6547e5fffffeeffff766f33feefea1e44870ee03455de7f87ba4747c892f9fe078abfcff0ffccbc7f375ebff2db3335dd5f755fffff921d5573ffffffff550cf0bcdc72cccb6dddf6ed7bb55f3fbe481555c9dd9aeefd100
  | 2, 3 => 0xff8487ffd5546ffffeaa07ffe8bcf824bf879df878fc32f0fe49edffa8fffe4ff567fffff8002934001555800000aaf0000be7f7ffebfffdbff7dffffff5d1f224be7f81e2aff3fc3ff30fcbffe72ccef6eecde67f9957ffffffffffffffffffffffff
  | 2, 4 => 0xfffffedf3febf3fffffffff982e0ddb41807e1d500c03c00cc01ede000aaae40000557e0001e179b8e59996d999accaf32a45efd125fc3cffc3c7e19f87e000000000000000000000000000000dbc555180000000155e7ffffffffffffffffffffffff
  | 2, 5 => 0xbe7f7f9cbbbbdaaa2555fc455d1f224bfff81faaff3fc3ff3ef9fdfffaffff6ffdf7fffffd7ffffffffffffffffffffffff2808125a01401000200008501fffffff47fff27fffffffffc1b6b640570003f00a9800600780013400001580000000f0000
  | 2, 6 => 0xff8487ffd5546ffffeaa07fffd1f224be7f81e2aff3fc3ff33ffffffffffffffffffffffffffffffff5fffedffffffffffa3f2fffbcf33fdfff7fbbfeef78bef824bfd79dfafbfff2f5fcfcbff24088ae4eecde67e880492937f51fff81feacfff3ff0
  | 2, 7 => 0xbe2f37feb776dbbb35995f774db5b202b8001faaffd543553fffffffffffffffffffffffff800001b7eaaa3600000002abf92526fea3fff03fd59ffe7fe1ff090fffaaa8dffffd540fffc000000000000055562a80aa07feb77ffffffb7fffffff3fff
  | 2, 8 => 0xe8f9125f3fc0f157f9fe1ff99ff090fffaaa8dffffd540fffc0000048300503000000000198b8376d0001f81540300f0030ff8487ffd5546ffffeaa07fffff090fffaaa8dffffd540fffcf4bedc73cccb7cccde657995f47c892f9fe078abfcff0ffcc
  | 2, 9 => 0x36fd5546c0000000557e785e6effeeedfe666b32beefc00000dbf5551b0000000155febfbf6d2ff5ff75543aafa83f1706eda0c03f0ea80601e006683010002800048010400000145c1bb68300fc3aa0180780198b8376d0601f87540300f0033
  | 2, 10 => 0x92526fea3fff03fd59ffe7fe1ffaddffffffedfffffffcfffffe1bbfff55fdbffffaaf9fff8b8242d0600a0754030000033177ffda0eabf9ea80755f8067fffff920555727fffffff5501b6b640540003c00a980060067ffecbffffea7fffffff0ffff
  | 2, 11 => 0x29100000009000000018001fffffffffffffd554eabfaafc00000dbf5551b0000000155f803dbc001555c80000aafc000be7f7ffebfffdbff7dffffff5fffffff47fff25554eabfaac2f9f45ffaff536ffdf7f87ffd20c04000a00012aaed5501545
  | 2, 12 => 0xfffffc902aab93fffffffaa8124a4dfd47ffe07fab3ffcffc3fffffffffffffaaa9d57f55fa2f3e092fe1e77e1e3f0cbc3ffffffffffffffeaaa755fd57edb5b202b8001f8054c003003febedfb7cffafcfffe7ffffe61e179bafdbb97d999accafbae
  | 2, 13 => 0x92526fea3fff03fd59ffe7fe0785e6effeeedfc444a22baaffa3e4497cff03c55fe7f87fe67feb77ffffffb75553aaf2abf418080000000000082000000124a4dfd47ffe07fab3ffcffc0000000000000055562a80aa0492937f51fff81feacfff3ff0
  | 2, 14 => 0x3c2f371cb332db3335995e655afcf8b4bf879dfffbfd72f5fef9fdfffaffff6ffdf7fffffd1e179bbffbbb7f999accafbbf4380c8a1400d24888200a002bfffffff47fff27fffffffffc0141200030000300018000001ffffff6f9ff5f9fffffffffcc
  | 2, 15 => 0x12026da0003f02a80001e0061d1f224be7f81e2aff3fc3ff324949bfa8fffc0ff567ff9ff820c04031a2221200410000895fffffdb0eabf9ffffffffaae62e0dd900005605500c03c000317df0dbffff3ba0a1d56555ffffffe481555c9fffffffd540
  | 3, 0 => 0xbe2f3490222293ff7dbb5aa81fffffffffffffd554eabfaafef8bcde72cccb6ffdf6ed7bb536d6c80ae0007e0153000c00f45e7c125fc3cefc3c7e19787ff5f6fdbe7fd7e7fff3fffff33fffff240aaae4fffffffeaa04bab77f57fff87feaffff3ff3
  | 3, 1 => 0xe8f9125f3fc0f157f9fe1ff98785e6e396665b6666b32bccaba3e4497cff03c55fe7f87fe67ffffffd1fffc9ffffffffff092526fea3fff03fd59ffe7fe0db5b202b8001f8054c003003c0000000000000000000000007feb77ffffffb7fffffff3fff
  | 3, 2 => 0xbc7f371cbbb2db777dff5eed40000000b8000d80000000003febedfffcffffcfffe7fffffe2040000080001000400000004007b78002aab90000155f8001d1f226ffffa9faaff3fc3fffc0000093c55018000000015466bc242d2ea0a37ffef5503d7f
  | 3, 3 => 0xfeff7fffbffffbfffdffffffc00f6f0005557200002abf0001b6b640570003f00a98006007f47c892f9fe078abfcff0ffcc007b78002aab90000155f80000000000000000000000000000f0bcdc72cccb6cccd66579955f3fbfff5fffedffbeffffffa
  | 3, 4 => 0xc5f7c36ffffcefc3c7f597d7f24a4dfd5fffe1ffab3ffcffcc00000dbf5551b0000000155f80000000000000aaac5501540be2f37feb776daaa25115d57524a4dfd47ffe07fab3ffcffc3fffff257aaafffffffffeaa7b6d6c8080000480153000c000
  | 3, 5 => 0x15558aa02a800000000000000000000000000f0bcdc77cccbfcccd6657997ffffffffffffff5553aafeabf1706eda0c03f0ea80601e006724a4dfdffffedffab3ffcfffc00000da855500000000015585e3f9a08155149bbbeffad540
  | 3, 6 => 0xff8487fa155403fffeaa07fe124000fd42aa8055000000aac3ff521fffff51bffffff81ffff4400008000000abfc55015406dad9015c000fc02a6001801ffffffffffffffd554eabfaafc01ede000aaae40000557e0007ffffe481555c9fffffffd540
  | 3, 7 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffe4800120000000ff562a80aa07d7c8bff9fea79fffcff0fffce8d0025f3fc06157f9fe07f9900a004947f80000002a80aa03fffffffcffffcffffffffffe40280000154000aaacff01540
  | 3, 8 => 0xfffffffffffffffffffffffffffaddff47ffe07ffffffcffc3fe12124000000aaa980000007ffffffffffffffffffffffffffffffffffffffffffffffffffffb2920550127fffffc35503ea001ffc55518fffe2a81ffe492803f51fea01feacff03ff0
  | 3, 9 => 0xfad26fff3fff63fff9ffe7ff9fffb2dbe7f81e7fffffc3ff324949b200aaac0aa0055780007fc2436f8aa031ffff5503fccfffffffffffffffffffffffffffadd920555607ffffffc5503fffffffffffffffffffffffff47c88081540480150aa0c000
  | 3, 10 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffff440012f8aa03001500002a8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 467 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 467 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 467 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 467 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 190
  | 7 => 858
  | 8 => 527
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5e1310a60f5175da
  | 6, 0 => 0x5960bc745569d5d35302f55b52c2809e4f97e1c44dc7882e4bd02dec480c69d946d9b8fa45d140b4442f1a9044169499425d8d00420df0fc415d665b3d95d2413cbb219a3782901f366fd6a2364602ee34480bfe331f7fc732ca0ff83101187d2ed562e42c14dabd2be8beab296bc30b2846c8b2276014ca232f8d6f222640b221fe232b21b7d7222100b33520c46cc3207ec37d1fb82d731d6242041cdccd841b9ba1ba1b4594e01a73430218b5901c162323911596b8071566d49c14820ea5137e030611166d0f10240eed0ff44ca10f67e7640f16fb550ab928630a68f09809d210e408f7d8d90882b6de075a15f805bdb12c047c4d100227baa101e21a6a
  | 6, 1 => 0xa919d6b3a88ce7c9a6a84d24a687780aa53648f1a4628d7aa34ecff6a169a27d9e50a2c29e16954f9e00c3519d588c439d4fe2be9a07e6799939a03999259f9c97ba1f2e9296c82391b1746290c7cc7c8c9852738befd71f8bc08cd08b29a01c8ac8df448ac20bd588c4b2de883b28378647793483ffc6c9812efffb808fc40d805dea247fbfa4ee7f5810a77f54d1e87d712c977cd12d097bea158a7b56a1de7a5efcec745b56ef72d47e9a724ec12770b86e006feca6b06c15f5f26b62e8d76afd4fab6a01ee9269efa3fe676a836c654e72d263f4c9f3639e8d29610ee0f760abfac45ff8eda95fac076c5e6cf0895be667b05bbe0abb5a8967dd5a8046c5
  | 6, 2 => 0xffb3482efeb0d464fd8dddabfc8ff7dbfc1fae5cfbfff892facd380efa5ce252f74b0d6af67193cff646d690f617cb6ff4d2a46bf3f7e3bdf3323dbff1868883f185ecf7f00ea5bdef89313def75df84eef2e724ed064c9fec261583ea49b1ace968a93de8dffbfae7c84291e6e12b12e4a4aa8fe34217c4e2d072a6deff8509dd155451dc3103e0dbcbd794d7667778d6ef4466d4b3fe01d1c40c12d1702a41d0c708b2ce95a2b1cb7dcd9bcb78c11aca7dd78fc66b68c6c47eea57c14d4ac5c1077b21bd367591bb016d98bae254c6b798594bb58ec47eb3f00214b2536edab1cc7a63afcc88a8af559125ae853c4cadf114dca9f3d39b
  | 7, 0 => 0x13db80c413b00445137d159a13525e1412c267c91268610c12344f22122291eb120d0f3e1184775f115b86231101aadf1090d4930ffd77280fd0eae90efe9d130d8014360cd582ae0c51f0e90c451f2e0c1a8ae60be626c50bb16cc90b4e86960ae507220ac65b250aa420360a91bd830a5779500a3ba75e0a35e04f0a05ad6409e40967092ba00008ff05a5087bc6d507cfc75b07a8ecb8076ca8b5072b8fbc06931115067b72fa06702c4b05f64e7405d5d5b505936841055d923e0538722e04e05b2604b784ae047e33be0469870f03ac647f039d8bc80313334202fecccd02f1115b02af43b60285c8da0218019b01d9bbc60133703400e345410052c17c
  | 7, 1 => 0x28124cda278b7ca5278a8ea8278a5c502773b8db277030e427658a05272a958826cf67d3261946f32604191425c8bcd825b09a1425a9658c259602d124fefc2624a7126b238c1e282346bf042273fc4021e0260021b89a8621aab8b821811b9d20ef212b20b16fa020ae5540208cfc25205b4efb204a2fe5203fc9491fb9757b1f5c86281df2033f1db97ebd1d8ba0af1caf01861c355ec21c1b4f211bf9dfd31bc4a2331b5a390f1b1e071b1ad7126d1aa030a61a82b8fc1a7d1fc8190d62d618780cfb1874ded0181c0ca317f731ec179f56e017219a4d17115e6916672ff016658c1a166030cc153e33c314d4142d14a27132143cdd4214368de213ef030c
  | 7, 2 => 0x3878e26b37c70983377e35a03757743e36e9b4de36a54b323652973f35d2ac593582d5673548f0c93547af6834f5a8ff34ee810e34b1ebf234a43e0b346fc1b133e5cd2933a88a1d3283eaf032607e9c325fc7243238bb093229cf8a3164e7e830ea050630cc821c30be633530b1fb2c3084f21b30166e862fff7d9b2ffdb8462fab20bf2f996bda2f3605002f266f2c2ea2529b2e51cea52e30869a2e2d98992dc2b55f2d9f33e42d9ef2452d457aa52d3c4e342d36a8552c76e7bc2beec9102b5f5dba2b46e2812b2ee6b12a6230c029ffda8d29e0b7ed29d8b8d1296ceded294ccd72293d672c293a42dd2931c02928e9e73f28e7344628727a44283e1289
  | 7, 3 => 0x4d3320ad4d00fea84cdeec904cd089404cb89b3b4c9f76b04bf6ce9c4bf172314b4b224f4b0b215c4ad8304c4ad4bf8d4ab3b23d4a77870c4a1cc89e49fab5e949b5e44b49880388496e2537494dc8ea491384b74891a869471f10cd46e4585b46b293ca468b8dc146250cd245cebaee459003fa443ebf0243c02be1438a343e433104b142aa2aba424ae69e42281bed41f812fb4019330d3fd7371e3f61959f3f4384b93f0ca2f23f0028873ed3e4373e7ea2cb3e4be91d3dede61e3d3953f53ca71c6e3c58ab683b8dcaae3b6978c93ad32eb03ac8ab9f3a15bdcf3a1361173a12801f39fd1359399a680e398866643975eaa0394086793927368d39170b0e
  | 7, 4 => 0x602730d05fd6473d5fc444005f80e1005f4ccf1d5e0501665dfd2e695ddd122b5dd98a345dbf7c615d448e255c8581a55c6f06355c4483305c19f3645beaa7ec5bd7019d5ae670115ae63bb05a5679105a3f1ea55991b0c8595a8fb558ff5b2158ee55845821f3d6581dde9757896fd05760a783575a3980571ac8f057105f8756b3e7e056b3893556996fef56650c995627727b55d15a345584b2875564b11754c5c3a15422d80d53f4d42853da855c52f5349d529eb812527fbf77521c8ef852112df6517586c7512a4ed8511c35dd50ffbcde50c727dd50216f3b50163bdf4f9b58fd4f3b85ba4f29e0d14edfaee24e50438c4e1425e84d9b1f0e4d76db8b
  | 7, 5 => 0x743ee0ce73a2ad4573405c5672fb49e772d47e9a722e46e5718fe5f470f0696570abd6ca708c04e06eb3f09e6eabb4126ea37a076e295eb96de78ef06d5cf94d6d25bd346d0f56f16cec92016ce793366cd6c8606c5f0b096c0ef7276bfb4b7e6b828e3b6ac05b686aa272886a9dabb86a77f3216a73980169fc764669d17f0b69944ca768c9207468bd15106889e0736810f87c67bc2ba967ba188f67b8fd816770f194676a836c6754fd5866c3e85266afd555668d86cd6602c52a65cee4de63e0daa3632f3cb5630a18df62e9a1cf62d1bbfe62ccf2c4627e365561f7da5261c4648d61b55607617c7006614187b8612176f46105ed1760f4b700608021b6
  | 7, 6 => 0x8b41456d8afb01f28abe55c88a6c67b38a4cadd089b4ce2489a81592898c180c8973637789260e2888b094458882b637882df267872c744a868ac88b8654e1e88611d7678563dec38561294c8550838c84b54a5f84a63bd98422344c83bdb7d7836a57f883420aeb8338b34d82ee477482bd59588285c691815e45788141899c812d36fe8114bdd580b062337f34ac6f7f16c98d7f0d5c5f7dfe23147dcbe3de7dbea5f77d475ee27cd451587caee35a7c8e66227c4de4f57bf5e21c7b67c22f7b2246947b205a2c7b1567537a9af9cf7a36b69c78975718788830f1787729be7806fab3776d562d76963864768628ac760eb67b75a999bc7570a5497567283f
  | 7, 7 => 0x9d1992669cbee8b19cb6c4159c9face29c1267809bab27c59b680f909aff38ec9af693239a9081629a847f429a3a2cdd99d39a8b999572f6991a769d98d1cf54981c1dba97bb0c79979656a296908a2095567c7d94dd5ea594d7cd759464037594315865940b350f93da54a192bd1b4392addc80926ace639267466c9254013c9221ab1091e4cba991c827d0919a97cf91945fd991748ace91519451912d4e199117501e9110daea90c20f4b90a7af9c90892e689085ce4d8ff611ae8fea9de18faa386b8f9cdb348f4736618f212ce38f0d1f5a8e5016ba8e3dd48c8e1b7a948de891008d4c72af8d32f1478cd699228cafb00e8ba885288b5a150b8b420552
  | 7, 8 => 0xafc067caafa175e0afa095e0af67e2a1af5fa4cfaef18a41ae996afaae322b3fadf88a58adc0bf04ada14042acef2883ac8c4250ac2a84c5ac20b071abe451f8abd93535aba17a17ab88b128ab739c09aafa63baaa5056b2aa1d5a1ca9a9145ba975b853a964a337a9430d46a93de178a830697da7df69cca7d3d57ba74de5aaa6d67604a6608e51a654f32ba5df2d46a4cde5cda48eb513a476667ba44f2b4aa3c6529da3120dc9a2d4b0bba2d128c4a2754b28a23591f7a1ff49c0a14e09a6a10bcbd8a0ba5741a0b572eaa00a0aa49fa9bde39f9b53939f73db939ee8402f9ee33ce79e522e459db3b2ca9d735a129d693aad9d56dcac9d487c209d1eedb4
  | 7, 9 => 0xc177af10c155e733c11c134cc0f7b388c0684832c047c27ec041c7fec03691f8bff9e813bf9f569dbf3a9d18bf16cc31bed35d5dbe0edd4dbdf972cbbde778f5bd816734bd67066dbd0f724abc42ac35bbccee3cbb8b5491bb1884c3babe8c3aba28122bb98de3f4b951b987b9113bbdb90b3b70b9012b50b8c36772b89f86c5b89c9b0fb89a4bd5b846c6edb7f81430b7c8b347b7abe818b777c4cfb754e947b7223e37b720f2d4b6223002b5cf45d4b57b861fb55bb435b5582c3eb51290e2b4f05d68b3a760c3b3839ff3b34acaf8b2e6f780b2e488ceb2df2d80b2bc8906b2b73e45b2ab3aa7b2551fadb1a695b8b12eba5eb11c225ab0b93c27b0062f0c
  | 7, 10 => 0xd2b03036d234f3ead227c0c0d202a09cd1d670efd168923cd14c61b5d0e8f49cd0922614d008803ecfe00e55cfcce651ce85770ace229952cdd59e19cd3d5fe9cc669e25cc63f5ddcc493475cc478247cb9fec7acb82671bcb7e32e3cb385833cb214f4fcb1e4658ca82e4d1c978ac29c9517423c946e21fc8f82e7bc8b17495c86f33eac861f688c800b15fc7f61b65c7dde41ec77d6521c74dacedc73b98b8c7248ca6c719b769c6ebced0c6e1bd74c67ed741c65511a7c639282cc5ff39a1c5fce653c5f95e5cc5cbca26c5c6048cc57678aac56630fac53386e3c506b13dc45d82b5c439c78cc28c3965c26c7280c19a4ebfc18604b2c1816788c17a63dd
  | 7, 11 => 0xe3d1af63e37f4679e377203de3136f0be30f56ece2a40986e293de15e24d3f82e2269ec9e18d4dece157204de0f8803fe05786c3df5e8ecfde83f0e0de770fafde096a95ddf25f6fdd9a92e1dc8abbcedc8733d7dc3ecb7bdc1e7956dc185a64dbfc2142dbc2816ddbb49797db8b9fa6db8828b0db640746db126aabdae8fa02dac79d07d8c02ba6d8b3a6c1d8540ed5d8083958d7c9d0fdd7b762f6d7a57b10d79fc674d786c149d74b9fccd7244ef1d723b091d6ddb4c2d6cf9d79d682427ad654ba97d6076318d5c87293d5bf832dd5998810d56132d8d5221d85d4fca1f7d4f9c91cd4eae177d46a1c4fd46229a9d42cda16d40d082cd3984e2ad2d081b0
  | 7, 12 => 0xf7aedcd5f766e720f7610cd8f6cd4f05f6be407ff6be1b59f5ef30d3f4628877f3e928d1f2c866d9f25056e8f20a2c41f1f919cef14bf770f0b3f493f0771b39f042d506effe0a6feff34a12ef5f6388eeaa9cb3ee5ea42fee5c41c7ee0f2c2aeda63b9ded853575ed0ec2bcecc11b7bec95637bec953893ec581153ec48cf8fec3446d8ec1a55b1eba62559eb8a2c20eb5b6847eab87239eaa59ab9ea993233ea2c7e8ae9d2a346e9615dc4e95de944e8bdf12de8b96856e8a753b5e875cb50e854dd24e7f9ecdfe7e1bd1ee788a9efe776ca17e744fa7de6e25abfe6d02b6de692b248e6036a68e5eb0704e592816be4d7559fe4b06ecde4ae3a4ae42b15fc
  | 7, 13 => 0xffef333fffdf9f6affa51c9eff6babe3ff5e4a71ff3a2508feb05e48fe9888c1fdde9c9bfdacc1effd9364acfd11cba7fc6ba056fbccd2cafba17b77fb762a92fb48ea22fb44f4a7fb3c0fc5fb28c0b0facdb0a8fa73d564f906bdb1f88a6de2f7c4f1aef7b43823
  | 8, 0 => 0x1bfa5e071aea0a4d1ab270b819056fde18d249fc17d0b1b81795e89714d876071398ef5013741cbf13172ba712afea60127e08431212504612034bf411aa665d1134d98b11337061100673930f5b4b4d0f3fa5900f3ad1d20f0eb80d0d82bce40ce9471e0c96cc030c773f860c5d09e50c0d30c80bfe0a830b907baf0adca4e30abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c156509de22d1092d7b59089092cb074f5184072f7f9a072b442106f85203069910f8068a022605576b5804d9263804c06354048b09aa030b9f2e030285c302b2e7c002364b0c021425eb0207384501dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x378e462f37839df3375cae673740a3f8367490733665029135a63ddb357b370535758c3a351f28e73517af453415ef49340a2dc333fa8a6f321af5983209bee431cd2cc2316461b02efb36e42ee480802ecb0af82e8161812e5e87332e5ad0f42d9c2f0a2d964cd22d3767d92c07c3d52b7606152b6276682adb030f2a709c152a03bd0c29cf964b29c14690298a64c9292cd5a028f77bf628d33cda2770017726e82b012629e4ba254a64ef25050bbd24adcced2406283b23d66c0123d4433c23771c9923511c7e22e9472922cbe4a521b11340216a7a5e209f67772073dbac20413c611f6c42e51f598dcd1e7a9e281cf51ab41cb620801c726da01c4f9d40
  | 8, 2 => 0x5759a0dd5709eed655ce8c7e55b0691a55802c5955432b3054faa4b6547a381d53af9a6d52d9dbb352c743405288adbf528778155214412e520cb61851e8ca485146eedb4fb656414f47666b4f402cf04f3dc68f4f23b3f54d1f0d0a4c3413564beff0934b8bd0864b1a6c94498803884982a83a48f2133348729a8747aa8650479eb2bf4729fcca4719203d46a00c7e460f732745c4a49d44bce07c44a1f9124424224d4273a13c4210a9cf416b83fa40fbaa51404f1c0b3f96d4a93f4c73e93f22939f3ef803273ed3e4373eb9d19d3db6d5af3d79f0be3d4653de3d421e443cecc7523ceb48163bef7fd43b860e3b3a93fdb639def1f939b588833918c5e2
  | 8, 3 => 0x7265fc27724be98d723112c2722f1a606ff842d26fdeeb236f18262b6efb5b9c6ecdba586e6019a66def1a866ddf9bf86caaddd26c6fb5386c62fde76c53776b6c3fb0cc6c21c35c6bdfc9916bd100ab6ad2bbe86aad1ab56a08f33d6990f250696c7d4d689a8b93687be4eb67c383356718f764670c27f9668492776673a3f3659bd6d4650d018564fe0ced63e0daa36388f31c62e4a824623d59bb61cbcfb861c4ca0961aab76f611f4c9560e2837260de9ed760c7cc875faa0f485f42f66a5f0070025ec4e5225ec0a0d45e9179445e76f40d5d9313835d85382e5d2251fb5c99a7b05c6f44e05c09abb45b75e7395b642e405a3189ca5843cc14583fe4dd
  | 8, 4 => 0x8abc432d8a2c30a9896c6154891d8b7388f3d1a288d9bf08887d9a7e87d44ae6878f7c00878bfb77869920c38679d8ee863e8dca85d2e5c485a5fba684cb225e84c7ef06848e733984515c6283a7510f8338b34d82d244e082bdd06b82912c5381825f168160916380f8674380bf2f2980761e00800163fe7fd0a08c7f3218677f19460a7e66cd0b7e64327c7e439ce07cd1c3137c35fc257c29ac4f7b34b1e67b0410d47a915ed17a72d5957a5260d57a4a86af7a32246e79eed83c79eac4a479478440789c2ad67703944876f5200b769239d875df2cbd75a338447583527675799391751a8a697433b9e7742490e174202eff73f2d574739aba4d72de8bd9
  | 8, 5 => 0xac857047ac03c689aaab0016a9dcb0daa8b166afa8adeb37a87d0737a854886da7b6a8d1a7b45779a7a52599a7325707a6c36e48a641cd3da595d4a4a4c972f6a4219285a3bc95ada2bcd0bba1f93924a1798e48a09966279f7083209ea809f79e7342159ddc40279d9b0b2d9d99e6009d4346a79d1eedb49c2db8489c0081ff99f3538199e605dd99601a5b98a02c33988a940b9856c76d971d1063971b0b0c971576b396bfd52d96598bf095dafd7595a5e4029575775e943c37c0936e5d7d92b76c1d9292db56924c0e4492239134916cbbed9117501e90bff9e9904481bd8f0d1f5a8f07ff298e8a72468d6196138cf9d90f8bf9ac1f8af104c38aebb8cd
  | 8, 6 => 0xd553ab03d513ef94d4555e61d4029aa7d3dcceafd3c2bc15d3261dd9d2cc32a8d12c9509d08ef8b3cf2bfc21cee4c0d7ce21b05acd8669b3cd75390eccf611f9cc498e70cb9ed109cb0bf4d2caada87dca6f605dc9eba3e0c92832a7c88e04d1c7b2b977c712a95cc6961c3bc665ab70c5abd254c57678aac4724e40c401c7bcc28895cfc1c961a3c1a17268bf932072beaa9bedbe46a967be447e4cbe3cff8dbd0b56b6bcb2b5c1bbe65413bb314856ba193071b9b6b765b94a71c2b917cd8fb8d96746b883a0bab6b9fdb8b5f3d32ab428e0a8b38388a0b1209a82b07cfb78afe6373aafb0dd90af18598aaec60e88ae42d19aade478c5ada8e087ac905a35
  | 8, 7 => 0xf891dd94f7e6f7f4f6b1a46cf4ea3e47f4e5aef1f4d53b27f4a87c20f39a63bcf2cdd8a2f28e22a6f16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf09d6ea6f07ed1b1f02010b5efbf048eef463ff4ed4cb68ced235708ec628b55ec49cb77ec02065ceb9a0147eb693e5be9ece1f0e9c11186e955a311e90c618ae7b46f4be7919837e646e807e5df0074e5b9d19ce4f1973be4491768e43e99c8e2b31bb3e2699555e11b01c6e079795be052c65fe0119ff1dffc3c88df3041e7dd4e61d9dd2676c2dcae7700dc400327dba8f6f6db22e5a3da3e4308d9ce1a0cd980a4dad9572f2ed8a178c2d85ec19bd76b586dd74a8cf3d744e4e4d702bf77d56e1b5d
  | 8, 8 => 0xff4ee851ff42f187ff11ddb5fe02d276fdae81a5fd7c02acfcfd74c7fc481500fbd7cab9fb7f6cb6fa8ae9a3fa3b72c5fa0434e2f98187cef921b10f
  | 9, 0 => 0xfbb07c3ff98822deddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cbe137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422725b09a1415d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6e30242180420dc60484400
  | 6, 0 => 0x3a886a186020072115450c04000001c84100001c43640a301003080b10260200460d4354c0000ea1024a9808018465081301003aac21026020000108018800008a3188a9800018841105300000148c102602000000e21080000e2212841808011461115301001bac21026020031118214c0400ca01c4098080000610c8200001088c10a60200460d4354c0400e210205180800066508130100228c622a6020005918204c0400e23026418080114631153000000042212400004518c454c0400c4208829800010c6510d300
  | 6, 1 => 0x3a886a1860200720d9450c0400c232a40980800dc604843000000084a104000047081038c0400e2212841800000646081301003a886a186000021118214c00008c1284a9808019441105301003884081c6020075085210c04008c1a86a9808001e4608130100388c09906020042104210c0000ea21a8618080118350d530000000091084000007984204c04006aa3040980801146311530000024ca1026020035188354c00000b23040980801086110930000230ca1026020071081354c04008a3188a980000d465081301
  | 6, 2 => 0x38884a106020043584204c04006c3084098080118350d530100230c21026020071081028c0400e622a8a1808011831081301001088c10a60200710d9028c04000001484100000004209520000230071026020031184204c040064a3040980800c8460813010000c8c102602007510d430c0000c21284a980800002100a20000308071026020037518204c0400c420882980801840488130100192c21026020071081320c0400e2302641808011865481301001088c10a6000046054154c040000308641008011861081301
  | 6, 3 => 0x8410a4000007918204c0400e21b28a1808001e6508130100210c09086000036584204c0400e221284180801d44350c301001382ca286000007984204c04000b230409808011463115301001088c10a6020062104414c00002a1302a980801c845514301001b8c09086000071081058c04002aa3040980801c442508300003a886a186000071115450c0400ca32a409808010d46081301001088c10a60000460d8204c04008c1284a9808000a46081301000aac21026020061012204c04006a2306a980801d44350c300
  | 6, 4 => 0x230071026020062104414c000003230409808000005908200001b04a12a600006100e204c04000010842900000006050820000388c09906020037181210c00000002c4210000188411053010003c8c1026020043194434c04008430884980000004200a200001088c10a60000460d4354c00000f30840980801154608130100000420144000037181210c00006a2306a9800000a650813010038884a106000073115450c0000c222a40980800d9460813010038884a106000061094254c04008e10a42180001d442508301
  | 6, 5 => 0x4a1b04a9800005446055301003080b10260200460d4354c00004223042980000dc60484300001a8c41aa60000460c5204c04008a3188a9800018841105300001302a0aa6020061012204c04006a230409808000060484200000148c1026020062104414c0400ea192641800011c2049530100230c21026020037184204c040062b08409808018841105300001a88c1aa6020075518204c0400e21026a18080118350d53000038840814602004518c454c0400e21024a980801d44350c300
  | 7, 0 => 0x6c80c402000011821480000001a86a9000000046081201000000b210400000000021040000003088a900000001640e2000000009212400000000a058800000010a421008000004806201000000d190402000000632480400001300710080000631152000000003190402000000a4508000000302841008000000000000000008c12a4020000000000004000022a8a100800003640a20100000c0a10400000000a4148000000000000008000042508200000008a814402000001903880000000a82a9008000060508200
  | 7, 1 => 0x8c1aa4000000000000000000022a8a1000000000016100000004c00c400000000000000000000000000000000068c4200000000700c400000005415480000002302a900000000581220000000629884020000000058404000000000000000004640620000000c09904020000184434800000001c0310000000350d52010000005208400000018845480000000240710080000038c920100000000000020000000000004000023040900800004350c200000000921a40000000d8154800000001c031008000000000000
  | 7, 2 => 0xc221a40200001884148000000310869008000020406201000006a1aa4000000094254804000001c0910000000610c9200000002ca28400000018c41480400001b28a1008000003806200000004280c40000000d902880400002280b1000000002816200000000000000000000164148000000000050800000006406201000008a82c4020000118354804000010a42100000006510d2010000009014400000001201880000003088a900000003100620100000c422a400000001a2048040000000840800000042508200
  | 7, 3 => 0x2a0aa4000000118354800000000000000000001500620000000070144020000184354804000000000000000006048420100000000000000000181420800000022a8a10080000620d5200000000000000200000c531080000003086a9008000065081201000008680c4020000115450800000001c409008000062115200000000b208400000000a0188040000000000000000000000000000008410840000000d8154804000022a8a100800004540a200000000710a40000000d82548040000000420800000046085200
  | 7, 4 => 0x10441480400001a86a900800004640a20000000070244020000000000000000032886900000000389520000000000000000000085210800000030242100000000385420000000000000020000098154800000018a621000000061109201000000c80c4020000184254800000000c2a900800004340e20100000091924020000019048804000000000000800006109520100000091904020000000000000000030840900800004350c20000000649904020000012018804000000c4a9000000000000000
  | 7, 5 => 0xc81c4000000184204804000000c0b100800000000000000000000000000000115450800000022a0b10000000018d520000000c421a400000008135080400001b203100800006041620000000000242000000095028804000023040900800006108120100000000000000000081028804000030840900800000000000100000649904020000000210400000000000000000000380620000000070aa4020000000000004000001c09100000000640e200000004092a4020000000000004000030840900800006110d200
  | 7, 6 => 0x8c102402000018420480400000b20710000000000000000000009102402000018105880400001a86a9000000045514200000000901c4000000012214800000001462900800000000e10100000c082c4020000184204804000023040900800000381620100000c0a104000000184424800000001c6a90000000460812010000062902402000000000000400002304a9000000000000000000008c1aa4020000000420400000000000000000000480620000000051a840200000c4048804000032a0710000000610d5200
  | 7, 7 => 0x8aa28400000010942080400000244a900000006510d2000000005188400000000e42080000000a809100000000000000100000070144000000118254800000018a62100800000000a100000008c1aa40000000950588040000000000000000061081201000008c1024020000000000000000002c40900800004350c201000000921a4020000019250804000000000000800004200620000000c210240200001844348000000014091008000046055200000000500c4000000181320804000000000000800001640a200
  | 7, 8 => 0x8a80c40200000d825480000001020510080000350d5200000000000c200000000e0488000000328849008000046081201000006282c4020000188434800000000000000000002605520100000ca01440000000942548000000310829008000046081201000008c102402000011802880000001b20510000000610c8200000002c824400000018121080000003188a900800000480620000000090aa40200000d40588040000000000008000061109201000000c80c402000011820480400000140b1008000021094200
  | 7, 9 => 0xc222a402000018425480000000000000000000611092000000007228400000000a05880000002304a900000000380a20000000c21aa400000010d430804000001c829000000015055200000000722a402000011815480400000000000000000048162010000000000002000018442480000000146290000000620d520100000091aa400000000645080000003020b10000000000000000000042014400000000a01880000003020b100000000190520000000c2102402000011821480000001b02a90000000620d5200
  | 7, 10 => 0x6c82440200000c932080000003284090080000000000000000000024200000000000000000002320710000000069082000000000000002000000021040000003024210000000460812010000007208400000000000000000002088290000000000000000000000000000000000025040000003020b100800006210520000000050aa4000000000000000000002c621000000065081201000004c0aa402000001904880400001a86a90080000460d520000000c082c400000010942080000002080310000000460c9200
  | 7, 11 => 0xc421a402000000e05880000001026a90080000150552010000000210200000009815480000003188a9008000062105200000006282c400000000a058804000002c421000000060416200000008c12a402000010d430800000000c0b100000006211520100000000000020000000000000000032886900800006541220100000000000000000016204804000032a051000000000000001000000c928402000018835480000002304290080000000000000000000000002000000000000400000140910000000324c8201
  | 7, 12 => 0x502c4000000000000000000021a8610080000000000010000000000002000011825480000000248a1000000000000000000006c0aa402000018835480400000b00510000000000161000000005024400000000e0188040000024829000000065081201000000722a40000000124548040000000840800000036095200000006210a4020000055058800000010a4210080000604c82010000084190402000000a354804000030284100800002509520000000c221240000000190388000000310829008000045406200
  | 7, 13 => 0x6c12a40200000000000000000000030800000000000000000000c81c4000000118204804000000000000000000189520100000c2102402000018c42480400003108690080000204062010000000000000000009425480400003188a900000000688120100000c420a400000001a310804000002482100000000000e101000004c0aa402000001904880400000000000000000610952000000084a1040000001190288000000000030800000006406201000008c814400000001903880000003288690080000314c4200
  | 7, 14 => 0xc090840200001812108000000328869000000000016100000008c12a4020000184434804000021a8610000000310d42000000000024200000010d028800000030a0b1000000000000001000006210a4000000000000000000032840900800002601220000000000000000000000000004000001c4a90080000610d5200000000002c2020000006350804000010207100800000000000100000c41aa4000000109028800000002c6a9008000000000001000000500c40200000d815480400002108a1000000000000000
  | 7, 15 => 0x500c40000000852108000000000000008000062105200000006c0aa40000000d8254800000030264100800000480620100000c210240200001044148040000308409008000000000000000000922a40000000c5038804000031086900000000640e200000008aa28402000000a05880000001284a9000000061115200000004c0aa4000000118204804000003209100800006109520100000c2102402000000e350804000018a031008000042104200000008c0aa400000000a03880400003086a9008000004816200
  | 7, 16 => 0x8682c4000000118204804000030840900800000640620100000c212a400000009432080400003106a900000006510d20100000c422a4000000109058800000001c0510000000610d5200000000b00c402000011825480000001b00310000000350d5201000008c10a400000000e048804000000000000000000000000100000c221a400000011820480400001a86a900800000000000000000ca902402000018105880000000b20510000000150c4200000000000000000000c9320804000032842900800000000a100
  | 7, 17 => 0x6280c40000000c4410804000001403100800003640a201000000c81c400000008521080000001b02a9008000036095201000000912a40200000c93208000000308409008000004881201000004099240200001183548040000034421000000026055200000004099040200001884348040000328649000000020406201000008220a400000011835480400001284a900800001508420000000c082c4020000054154800000000000000800006110d200000000b01c402000010d430800000000000000800003100e200
  | 7, 18 => 0x24200000000e058800000018a091008000042508201000000c824402000000615480000000140b100000006109520100000c2102402000011821480000000000000080000314c4201000006281c400000000e02880400003086a900800006048420100000ca21a4000000000000000000001c42100000000000000000000ca1024020000016028800000002c0310000000048d4201000000700c400000000000000400001b20310080000350c82010000007102402000000a04880400000146490080000028c8201
  | 7, 19 => 0x21020000000d81548040000000000008000061109201000000c80c40200000c932080400000140310000000000000000000005188402000000000000000001b02a9000000046095201000006c12a40000001950288040000302841000000061081201000008220a402000000e154800000000000000000006210d2000000062102402000018445480000003188a90080000250952000000000000000000000000000000002302a900800006540e201000008c102402000010441480000002304a9000000000000000
  | 7, 20 => 0x6c12a4020000109420800000032882900800006109520000000c221a40000000190388000000210641000000046055201000006298840200001181548000000000000008000005812201000000b1924020000000000004000018a62100000003101220000000070144000000184354800000002c64100800002140a200000000002c200000001601880400000000b080800002148420000000c21904020000000000000000023040900800004110520000000621a8402000000a0488000000000000000000060416200
  | 7, 21 => 0x2a014400000001221080000001022a90080000038d5201000002a188402000001201880000001284a90000000324c820000000c21024020000054154804000002440900800004340a201000008aa284000000104414800000000000000800000281620000000c082c402000005415480000000000908000000018d52010000086902402000018c4548000000328869000000036081201000000702c40200001844548040000000000000000061081201000008c1024020000000000004000030840900800002040a201
  | 7, 22 => 0xc531080400003188a900800006211520100000c082c400000000000000000001a86a9000000046055200000004a12a4020000194434800000002c091000000000000001000000702440000000c4410800000001403100000006341620100000050aa402000001601880000001b02a90000000058c4201000008c10a40200000d825480000003020b10080000611092000000000000000000011820480400001b04290080000460812010000062824400000000a048804000012a05100000006210d200
  | 7, 23 => 0x8521080400002104210000000410842000000000000002000000a05880400002306a9000000000000000000008480c400000018142080400003084090080000028d5200000004c0aa400000000000000400003084a900000002041620100000c622a402000005415480400000324a100800000380a20000000c21aa40000000000000000000000000000000004855200000008c102402000000e05880000001b04a900800000588520000000c222a40000000000000000000000000000000042508201
  | 7, 24 => 0x55058804000021a071000000042508200000000000000000000000000040000032071000000065406200000008c0aa4020000016048804000018a62100000002541620000000c422a40000001844548040000302421000000015016200000002c01c4020000184434804000001c84900000006210520100000649904000000006038804000000000000000000000000000000841284000000118214800000021a03100000004341620100000c212a40200001044148000000024051000000000006100
  | 7, 25 => 0x700c400000018c4548000000308849000000026055201000000c824402000001635480000003108a90080000654062010000042908400000010d430804000001c0b100000004200a2000000003014400000001a20480400000246a900800001640e200000006c902402000018105880000000b20510000000620d520100000c622a400000019504880000000a82a9000000061115201000000001c202000018835480400000004208000000460812010000000000002000001601880000003288690080000460d5200
  | 7, 26 => 0x18a62100000000001610000000000000000000000000000000000000000000006108120100000c222a400000000001840000000000000000000454812010000000000000000018420480400003088690080000460812010000000000002000000000000000000000000000000621152010000005024400000000000000000002302a900000000481620000000c882c400000011821480400003020b100000000380a200
  | 8, 0 => 0x19020000000000484000000000070800000000016100000000001c2000000000214400000000042080800000010410100000000000020000000000000000000005080800000001610000000000aa200000000003840000000000508000000000841000000000000002000000001840000000000308000000000c810000000001022020000000354400000000000000800000009510100000000242020000000038400000000082080000000001210100000000000000000000000000000000003080000000010c100
  | 8, 1 => 0x1a82000000000000000000000062080000000000a101000000001c20000000000284000000000000008000000081101000000022a2000000000058404000000003080000000010c101000000012a2000000000450400000000064880800000000a100000000002c202000000000000400000000908080000000c5101000000000000200000000000000000000070800000000006100000000000c200000000042440000000000b08000000000851010000000000002000000004840400000006a0808000000115100
  | 8, 2 => 0x128200000000043040400000000708000000000000000000000024200000000004840000000006a08080000000161000000000108200000000002840000000000908000000000951010000000024202000000001840000000000000080000000c9101000000000c200000000043040000000000508000000000c9100000000001c20200000004544000000000050808000000114101000000010a20000000000484000000000050800000000105101000000002c20200000002104000000000408808000000016100
  | 8, 3 => 0x2000000004840000000000000000000000d51010000000000000000000005840400000004a880000000000a10000000000000000000000058400000000009080000000000e101000000002c20000000003544000000000070800000000108101000000000000000000000284040000000848800000000105100000000002c2020000000350404000000005080000000000610100000000aa202000000005840000000004088080000000c81010000000192200000000015040400000006a8800000000012100
  | 8, 4 => 0x242020000000058404000000003080800000011410100000000aa2000000000314400000000000000000000000e101000000002c20000000004204000000000848808000000105101000000000c202000000003840000000008208000000000c810100000001a820000000000000000000000070808000000085101000000021a2020000000000000000000000000800000000a1000000000000002000000041440000000000b0800000000055101000000000c20000000004304000000000000000000000006101
  | 8, 5 => 0x192202000000045040000000008408000000000d4100000000021a2000000000038400000000084080800000000a100000000001c20000000000284040000000090808000000006101000000012a2020000000058404000000082880000000000e101000000001c200000000032040000000000508080000000c4101000000001c2000000000214400000000005080800000009510000000000aa20000000000184000000000408808000000000000000000000c200000000020440400000000908000000000d5100
  | 8, 6 => 0x21020000000000584040000000000000000000000000000000021220200000000584040000000640808000000054100000000001c20200000002144040000000070800000000000000000000021a2020000000350404000000062080000000010410100000000242000000000434400000000084080800000009410100000000aa20200000000000000000000090808000000000001000000021820000000003204040000000030808000000084101000000000c20000000003544040000000070808000000012100
  | 8, 7 => 0x1c200000000021440000000006208080000000000000000000024200000000000000000000002a8800000000094100000000002420000000000184040000000090800000000006101000000000c20000000003104040000000620808000000115101000000001c2000000000420400000000042080000000000e10000000001aa200000000031440400000000508080000001141010000000014200000000041440000000000000000000000c9100000000022820000000000284000000000030800000000000000
  | 8, 8 => 0x2104040000000408808000000055101000000002c2000000000000004000000084080000000000e101000000000c200000000005840400000000508000000000c51010000000192202000000045040000000000708000000001091000000000014202000000005840400000008288000000000121010000000000002000000032040400000004a8800000000000000000000000c20200000002044040000000030800000000104101000000021a200000000042440000000000708080000000c8100
  | 8, 9 => 0x18a200000000020440400000006408000000000c5100000000001c200000000021440000000000b080000000000a101000000022a200000000000000400000006a8808000000109101000000000c202000000031040400000002a8800000000054100000000021820200000004104000000000000000000000081101000000000c2000000000310400000000000000800000000a10100000001282020000000354400000000007080800000000e100000000002420200000000000000000000090800000000016100
  | 8, 10 => 0x12a20200000000484040000000620800000000012100000000000c202000000005840400000004a88080000001091000000000208202000000002840400000002a08080000000811010000000000002000000002840000000008688080000000941010000000014202000000020440400000000908080000000941000000000014200000000004840000000008a0800000000016100000000002c202000000021040000000004088080000000000000000000014202000000003840400000000908000000000c9100
  | 8, 11 => 0x2c2020000000028400000000009080800000000e1010000000128200000000043440400000000b080800000001610000000002082000000000038404000000009080000000001610000000000a820000000001504000000000420800000000006100000000000c202000000003840400000008a8800000000006101000000019220000000003504040000000090800000000000001000000021020000000001504040000000050800000000016101000000018a20200000000284000000000000008000000104100
  | 8, 12 => 0x20000000058400000000007080000000000000100000000000000000000018400000000082080000000000a100000000002c2020000000210400000000003080000000010c10000000000aa200000000004840400000002a080800000010d1000000000000002000000000000000000000708080000000061000000000014200000000041440400000000000000000000c4100000000001420000000000284000000000000000000000000000000000000000200000003144000000000848800000000006100
  | 8, 13 => 0x10220200000003144040000000640808000000016100000000001c202000000021440400000004a0800000000000001000000000000200000001544040000000050800000000012101000000000c202000000025440000000000b080000000000000000000001aa202000000043440400000008a080000000001610000000001aa20200000001504000000000820808000000012101000000000000200000004204040000000000000000000012101000000002c2000000000058400000000062880000000000e100
  | 8, 14 => 0xc2020000000018400000000000000800000000a100000000002c20000000003104040000000050808000000012100000000001c202000000000000400000002a0800000000012100000000010220200000000584040000000840808000000000001000000001c2020000000018404000000086880000000011410100000000142020000000018400000000000000000000000a101000000000c20200000000000000000000000008000000006101000000022a202000000041440400000006a0800000000012101
  | 8, 15 => 0x2122020000000048400000000005080000000000e100000000022a20200000000000000000000050800000000094101000000021a200000000004840400000004a880000000000e101000000000000000000003104000000000628800000000016100000000010820200000000484000000000860808000000016101000000001c20200000000384000000000648808000000012100000000001c20000000000184040000000000008000000105100000000000c20000000002144000000000050800000000115100
  | 8, 16 => 0x4000000005080800000000a10100000001a820000000000284040000000840800000000115101000000000c202000000004840400000000b0800000000000001000000022a202000000005840400000004088080000000c4100
  | 9, 0 => 0x200000000000040000000000008000000000000000000000000000000000000040000000000000000000000001000000000000000000000000000000000000008000000000000000000000000200000000000000000000000000000000000000000000000000200000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000040000000000000000000000001000000000000200000000000040000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 241 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 241 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 797 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 784 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 797 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))))))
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
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 474 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 474 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340183705752959543728530283260681388032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_100043__k11_aux

theorem PEqualNP.Outside.V_meta_100043__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183705752959543728530283260681388032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340183705752959543728530283260681388032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100043__k11_aux.upper, PEqualNP.Outside.V_meta_100043__k11_aux.lower⟩
