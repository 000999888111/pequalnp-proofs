import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95932__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x537557707777777053755770777777705375577077777770537557707777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757575707575757077777770777777707575757075757570777777707777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x707575757575757373777777777777707075757575757573737777777777777
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x50f555f0f5f5f5f05ff55ff0fffffff050f555f0f5f5f5f05ff55ff0fffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x507555707575757053755770777777705075557075757570537557707777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (41, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (23, 22), (30, 22), (54, 22), (28, 24), (27, 25), (29, 25), (57, 25), (27, 26), (30, 26), (35, 33), (41, 33), (35, 34), (39, 37), (45, 37), (39, 38), (54, 38), (41, 40), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (54, 50), (54, 52), (60, 52), (55, 53), (61, 53), (57, 56), (60, 56), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 41, 11, 28, 15, 29, 45, 15, 30, 19, 19, 28, 23, 29, 23, 30, 54, 28, 27, 29, 57, 27, 30, 35, 41, 35, 39, 45, 39, 54, 41, 43, 45, 60, 47, 62, 51, 57, 51, 54, 54, 60, 55, 61, 57, 60, 59, 62]
def r2sG : List Nat := [1, 2, 5, 6, 9, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 22, 22, 22, 24, 25, 25, 25, 26, 26, 33, 33, 34, 37, 37, 38, 38, 40, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 53, 53, 56, 56, 58, 58]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 6
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe8991850c0e804f095a9b4624d6e0008456a7b740ea18b31
  | 6, 0 => 0xf61649e1ee12c54dc0e804f0b749d50ab03b1c5f69904ec93e51fe3b272ba4ae
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ffcccccccccccccccc00000000ffffffffffffffff00000000ff00ff00ff00ff00f0f00000f0f00000aaaaaaaaaaaaaaaa3333333333333333
  | 0, 1 => 0xffff0000fffff0f0f0f0f0f0f0f0ffff0000ffff00000f0fffff0f0fffff5555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436195432615432685426175326155432105
  | 6, 0, 0 => 0x4ab6176a3b615604326154a3b10643b61c64a3b6164a3b6864a32616
  | 7, 0, 0 => 0x4a3b616
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5d036815600fc5dcb6e5d795f0000006effbdfffffff9100420fa2fc97ea9ff0af8a204bf92805c75dfbc76f7f3a23491a286a0
  | 0, 1 => 0x5df8000d7faf8f3c4bf9f8cfffa207fff2805075dfb406d7fa38a204389080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff03f81fe00fc0ccb261c584a0000007ffffffffffff8000000f00fc07e01ff00f000001f80000c300d9c327353f334d9e3a7b5
  | 0, 1 => 0xfff8001fff0f0f3c01f9f8cfff0007ffe000f0fffffe07ffff3cff263cd8ca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (69, 5), (7, 6), (11, 9), (11, 10), (28, 12), (15, 13), (29, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (28, 24), (27, 25), (29, 25), (27, 26), (30, 26), (67, 65), (69, 65), (67, 66), (69, 68), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 69, 7, 11, 11, 28, 15, 29, 77, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 28, 27, 29, 27, 30, 67, 69, 67, 69, 71, 75, 77, 75, 77, 92, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 24, 25, 25, 26, 26, 65, 65, 66, 68, 70, 73, 73, 74, 76, 76, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6f46e7f1
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00ff00000000000000ff000000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe803fff280fd0fe0fca7f83f42803f29280afaf5aafe7e735972d759797772f5ff73dbdfffffffc040408
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc003ffe000f80fe0f807f83e00003e00000078f1807e7e7319325318585230306331c9cb7fffffc000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (69, 5), (7, 6), (19, 17), (19, 18), (23, 21), (85, 21), (23, 22), (54, 22), (35, 33), (35, 34), (39, 37), (101, 37), (39, 38), (54, 38), (51, 49), (51, 50), (54, 50), (54, 52), (116, 52), (55, 53), (117, 53), (67, 65), (69, 65), (67, 66), (69, 68), (71, 70), (83, 81), (85, 81), (83, 82), (85, 84), (116, 84), (87, 86), (118, 86), (99, 97), (101, 97), (99, 98), (101, 100), (116, 100), (103, 102), (118, 102), (116, 112), (115, 113), (117, 113), (115, 114), (118, 114)]
def r1sG : List Nat := [3, 3, 7, 69, 7, 19, 19, 23, 85, 23, 54, 35, 35, 39, 101, 39, 54, 51, 51, 54, 54, 116, 55, 117, 67, 69, 67, 69, 71, 83, 85, 83, 85, 116, 87, 118, 99, 101, 99, 101, 116, 103, 118, 116, 115, 117, 115, 118]
def r2sG : List Nat := [1, 2, 5, 5, 6, 17, 18, 21, 21, 22, 22, 33, 34, 37, 37, 38, 38, 49, 50, 50, 52, 52, 53, 53, 65, 65, 66, 68, 70, 81, 81, 82, 84, 84, 86, 86, 97, 97, 98, 100, 100, 102, 102, 112, 113, 113, 114, 114]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd575bfd2
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000ff00000000000000ff000000000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa00fffc00fd0fe0ff07e0fd0a00ff0400afaf5af9e79cd65cb55fbef772f5ffc6fbffffffffa04108
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800f80fe0fe07e0f80000fe0000078f18f1e79cc64c940d9652303063c269adffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(69, 5), (41, 9), (28, 12), (29, 13), (45, 13), (77, 13), (28, 20), (29, 21), (85, 21), (28, 24), (29, 25), (57, 25), (41, 33), (45, 37), (101, 37), (41, 40), (45, 44), (60, 44), (57, 49), (60, 52), (116, 52), (61, 53), (117, 53), (57, 56), (60, 56), (69, 65), (69, 68), (77, 73), (105, 73), (77, 76), (92, 76), (85, 81), (85, 84), (92, 84), (116, 84), (92, 88), (93, 89), (121, 89), (101, 97), (105, 97), (101, 100), (116, 100), (105, 104), (109, 108), (124, 108), (116, 112), (117, 113), (121, 113), (121, 120), (124, 120)]
def r1sG : List Nat := [69, 41, 28, 29, 45, 77, 28, 29, 85, 28, 29, 57, 41, 45, 101, 41, 45, 60, 57, 60, 116, 61, 117, 57, 60, 69, 69, 77, 105, 77, 92, 85, 85, 92, 116, 92, 93, 121, 101, 105, 101, 116, 105, 109, 124, 116, 117, 121, 121, 124]
def r2sG : List Nat := [5, 9, 12, 13, 13, 13, 20, 21, 21, 24, 25, 25, 33, 37, 37, 40, 44, 44, 49, 52, 52, 53, 53, 56, 56, 65, 68, 73, 73, 76, 76, 81, 84, 84, 84, 88, 89, 89, 97, 97, 100, 100, 104, 108, 108, 112, 113, 113, 120, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1ade81d4
  | 6, 0 => 0xce189fc0c3e03a50ab927ca78a12999173bf584e328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111111111111111111111111111111cccccccccccccccc00000000000000033333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc0303000003030000030300000303000008888888888888888888888888888888b0303030303030300000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc00000000000000033333333333333330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x8371b564837156a483716483710648319564837656
  | 7, 0, 0 => 0x4837156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9ed7fbded9ff6320e411a0244ffffff9410487ffe411fff812e72e9e6befbfa721fc17a07cc737c6fb97f6ee7b5fee504121
  | 0, 1 => 0x6fb8001fb4000001afbede612804212600bf23fc1fe0fcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c1d91ed87f73f0f659b8244ffffff8000003ffc001fff000c70e1e60e38f80007007801c0303c26991f6ec1b0764000000
  | 0, 1 => 0xfff8003ffc000001fffffff93e26e12780be03f81fc0fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (69, 5), (7, 6), (11, 9), (41, 9), (11, 10), (28, 12), (15, 13), (29, 13), (45, 13), (77, 13), (15, 14), (30, 14), (19, 17), (19, 18), (28, 20), (23, 21), (29, 21), (85, 21), (23, 22), (30, 22), (54, 22), (28, 24), (27, 25), (29, 25), (57, 25), (27, 26), (30, 26), (35, 33), (41, 33), (35, 34), (39, 37), (45, 37), (101, 37), (39, 38), (54, 38), (41, 40), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (57, 49), (51, 50), (54, 50), (54, 52), (60, 52), (116, 52), (55, 53), (61, 53), (117, 53), (57, 56), (60, 56), (59, 58), (62, 58), (67, 65), (69, 65), (67, 66), (69, 68), (71, 70), (75, 73), (77, 73), (105, 73), (75, 74), (77, 76), (92, 76), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (116, 84), (87, 86), (94, 86), (118, 86), (92, 88), (91, 89), (93, 89), (121, 89), (91, 90), (94, 90), (99, 97), (101, 97), (105, 97), (99, 98), (101, 100), (116, 100), (103, 102), (118, 102), (105, 104), (107, 106), (109, 108), (124, 108), (111, 110), (126, 110), (116, 112), (115, 113), (117, 113), (121, 113), (115, 114), (118, 114), (121, 120), (124, 120), (123, 122), (126, 122)]
def r1sG : List Nat := [3, 3, 7, 69, 7, 11, 41, 11, 28, 15, 29, 45, 77, 15, 30, 19, 19, 28, 23, 29, 85, 23, 30, 54, 28, 27, 29, 57, 27, 30, 35, 41, 35, 39, 45, 101, 39, 54, 41, 43, 45, 60, 47, 62, 51, 57, 51, 54, 54, 60, 116, 55, 61, 117, 57, 60, 59, 62, 67, 69, 67, 69, 71, 75, 77, 105, 75, 77, 92, 79, 94, 83, 85, 83, 85, 92, 116, 87, 94, 118, 92, 91, 93, 121, 91, 94, 99, 101, 105, 99, 101, 116, 103, 118, 105, 107, 109, 124, 111, 126, 116, 115, 117, 121, 115, 118, 121, 124, 123, 126]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 9, 10, 12, 13, 13, 13, 13, 14, 14, 17, 18, 20, 21, 21, 21, 22, 22, 22, 24, 25, 25, 25, 26, 26, 33, 33, 34, 37, 37, 37, 38, 38, 40, 42, 44, 44, 46, 46, 49, 49, 50, 50, 52, 52, 52, 53, 53, 53, 56, 56, 58, 58, 65, 65, 66, 68, 70, 73, 73, 73, 74, 76, 76, 78, 78, 81, 81, 82, 84, 84, 84, 86, 86, 86, 88, 89, 89, 89, 90, 90, 97, 97, 97, 98, 100, 100, 102, 102, 104, 106, 108, 108, 110, 110, 112, 113, 113, 113, 114, 114, 120, 120, 122, 122]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [122524394389761]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 107
  | 6 => 335
  | 7 => 967
  | 8 => 733
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc1c50c8a99deff615797654c3b2e409e
  | 4, 0 => 0xf7d9352fdf642eb1c28ce255ac5d1b28ab471aa6a200851e8648278b7db149c06b9641ae527b3dbc4a6537153cbdc3f93c9b73c92d84619b113a107a0fb762bb0cd14a760734dd54
  | 5, 0 => 0xa3a8cc6f9a93a50a9a5172c59928759f964ff01a94e052a7906d79538f6a09bc8da9bcf2870ffd567e8d00437dead152795e10127909802078766ad37800376c714bca6270e99f8970e0362970076abd6ecdbf466e7fac496e7be38c6e43eb486979e67d68cd92fc67712d9c669dfdd66080ffd05bad92915a9cc37959dec85859d0633f56bf3fca54c0a7075313b3a250bca05b507905a144bcf986423464c141d3f3e940a4931e3c2e43463ade9df13a12d2c63545a3e43504b1fb33b6382a2faeea0924536cc924328009214137bb20c7a2ab1d568e3319bce0a81727209a16fe58bd15e2fc511528279b12aac0480f2bae180ee852160e52b61606f05b58
  | 5, 1 => 0xff5c871dff53298bfce21b75f8a10afaf88e88dff4ff7ef2f4eb001ef4ddc168f38ada35f1f7a923ee2a8f36ec5b3c01eb6c910ae785b46ee6ae6d24e4ae8a40e480f196e410806ae3da1087e2c084e3e272a629daa84fa8d7c45c5bd21349a5cf1cb91fcd320af2cc8ce870c9d64ed5c9bfa407c77833d8c06e9b25beba2b50bc5c5030ba79116db5a43fd9b3f684e2b39485e6b3660f1bb11b70feafe5074dae7c81b3ab1c83c6a636c102
  | 6, 0 => 0x2f3c52362d50adfd2d2927302c9464832c0753bf2bf4489d2b2428422b2118d72a9be54b28e8800d278116e72769fda126fa529625caf1cb25438a142004fc9e1f1fde7a1eeafb801ee700131cf001cf1ce191ec1a2b10a81a2adf8919e85819191263fe190d9626185ce7ed1802815717f6bf5a15e2fc511593062d14fc20a214e85710149b550c149652c7143ccd5313751d9713521a8a12aae6d40f0fdbc30d42f4a60b1fe2b00958deb60930f69e08c88f610824584a0787d651066a1ae406570eea0570f60a0527ae1f0527a32905172ff603a75633039fe7ac0394bdda02d2952d02977942027cece00188c9ce0164f5ad00c4deff0086150e00245ce8
  | 6, 1 => 0x5c71ad655bf970675b5823815964b16859636da8593f7089591270ca5714bd03552dc96a5428f96b5405f87853ed24bd53c0f50653a60af653a242395382baa352d5463652717034522cd7f350ec6142507905a14f8b57ef4ea0452a4e36b64c4e2c07c74d31716d4c44747e4c1c6d3f4c17bfe94b3a8af64ac115c94a219f0049eeeacd48a6d03c46f8e9c145fb21ad45a75e7d45919b07442d0de2441ee50343e7f98942912947426dec5340d3f13e3f0527053ef6c1ec3cf985d43c83526d3c6ef3a33c1bfb123ad20e563aa190413a12d2c639bb0de2383a124f36d21e8b36b3d54e348a85be33c6e56d335634aa3347c4c732123d9230d6b87e2f52e42e
  | 6, 2 => 0x90e838c6907c01f99042e2739005fd878e7d033b8e5969d68e42bf088deb7f198ddd0f368cf978fa8cdb9e198bfb4ed98b5d1faf8abbb23f8ab50a018a3b86d889febd0e88df66a788cf2b1c889ce32f8812573687a037e685571f1984f1b626835527ed833d465181b916867fb0b94a7e4ed44c7d70d4137ce686127b764ec77a57d5bc7a06b15477e92a1c76ceb85676bf3d95762b92247468224e7338c80b72d01b9f714bca62703e6f146f916b116ef0ec3e69fe0d5369e8ed7e69d64cbc66576e01660bb0636506fb4a64c3e47363b35ef063a542be60b30b415f90d3e05f5a1bbd5eefe7755e6fc6845e0cd01e5dab90a05d9cc9805cf4b59a5cac4fea
  | 6, 3 => 0xc69ed514c636d525c53009ffc4b1f574c3dfa21ec3940cb6c328553dc1bc0c39bf0d0e01bd6d36e8bd2425fbbb6c28e6b9e39502b96e1b1fb96c66bcb8e09ff3b7ba3451b739a852b70912bfb621659db50b349cb452ee96b44317ccb4038ce7b2b15729b2adaa37b15546e5afefac0baf80f5e2af5d47ebaed6d3f3ae504f27ad761784acc22262ac9cd310ac8e632dab86dfc2aaf93768aaf43d76a9040c97a85d2b88a707040da5032ab0a4b42faca3e089fda3706814a1f22370a18cc1bea0b72a80a0a1b9b39e442abd9d32e5709d2084c19c47775c9aef140a9aa0f1cd9a9d509b9a93a50a988c6dc8969686719641cfab95dc2b6791b525f391100371
  | 6, 4 => 0xf682c3caf6487ddff5508de0f432050af41fc59cf37914c3f16e1d2ff0b76eedf003e809ee9586e2ee01281fedff1194ed39b4d1ec16ba05e8b59b0ae852f219e7d29980e704dad0e68cccaee5c452bce54abdace508611de4798838e32f8be4e312a687e200acf8e1e52835e1d9a934e05efcbadfee2d55dfbf4a7ede07e72addb4e78cdceae3e1dc2a2bd3da513c12da115ecbd9888cc2d96a81b3d8ad778cd714b4a8d6d71293d6435f16d4ae6e2dd48f0a8ed47b79a5d3aec919d35eae5fd218b7f9d0c54823cfc7053ecfc35ef5ce48659fce146386cbd41194cb737659cb4e083cca19d86fc9d4e8edc9bfa407c909de5cc7fb82f9c7e6e390c7b05312
  | 6, 5 => 0xff61b8f2fed3f6a6feb651bdfe9dbd7ffe95edc7fdff4dbffdd7f2ecfce21b75fc4d7f47fb095afefaa12afffa4e8648f9dae3f1f9c8bee5f8c02b5a
  | 7, 0 => 0x13cca60e12e2719812cb213812c994d312663008124f85dd122f385d1224450011d6c69811b48c6e116fd0db1135037f1102a2d110ffd79210ffcc9c10fb5076104a86ef1019c3b40fbda5f70f24f2570eb2f4710e150fb00e0edeba0d4d055b0d1cb5990d0c48db0cd661dd0c79b1800c51f0e90c50b1400b7c04c20b45c2f60b39e2650b30cb8d0af3449f0ad083c00a69e8c10a43a2c80a35e04f0a15f3e70a14b60808ec678308c240fe08b20ca8088ce634086b148a08397a7d0752c67506702c4b05bbb0bd04efe59204d04f75045ad59204115a2d0403415803f1578502f6ee5302f1115b0220a7520216607c01a196cd017438c9010e2010009f1613
  | 7, 1 => 0x23dd36be23daaaca23981680231151c222f2e18522b84d1c22b6e41b227713f9221fe48121b0ac882195525021833ea1214259bf2136b69b20f4c86620a9d5a3207c8b68206a95232014f6c61fc7eeee1fc761ff1f3b29621f3931731ed7b4ba1ec9a6f71ebb6f221e99ebb21d57873a1d3c2d0e1d2f111f1cfd2ec71c8e841f1c1b4f211bf5e1041bea0e941bda33fb1b97d8041b56186d1a8e98cb1a4debbf1a48036e19b0e46b195bc1fb193520121931313f19011df918ed441a18a97400187c93571805d5a417ca2d3c1776e90c17558fea166030cc16520352164c7bca156f7c4314fd89d914fc20a214cd571e149d63f6148bf7301405c5ee13fc81bd
  | 7, 2 => 0x36fc51b536cd6156366f70bd36412658359f644e35001e8d349c32e3347febe23437b00233a2557d3374073f335a973e32f7a626328181fc327dfa0531c034ed313e1e96311bb38730b41e9a30773b9f2fe7fe902fa1bc442f89bf642f2ce4cc2f1cdf502f0fa6db2ea2529b2e6c087f2e50538c2dcb302e2cd4ef392cc663a72c08a0492bc41b672bbf38c12bb7946e2b895bc02b30777a2ae907422ac324f32ab7f9b42a9d14172a994cca29cea10f2946ff74293cc1c129019fa529018c1128e7344628c747de276897b92763609f2757fe6826fcf1a226c7c58d26bde4b625828054257a925c254d36b0253df685252bac0a24ea8d71241bded52413eee1
  | 7, 3 => 0x4982a83a48d1af4748471d16483e998a481e3e9847690df246d836684679b9b4463c31874624709c455371ce4537fad1446036eb4433d44b441e1f68439625314361a93f43587cc742d1ef4d428bfec142632043424d1e51422a4e42420d3704420c42fc41d2ae974169a11341353852411fcf14409b8bc2407d2a9040785277406ff8b64062af3140383abf3f9c28ee3f66c3a93f349b523e89cc553e4b1ee13da1925e3d6d90453d57ec1e3cdba6723cc098e13c3b1bb03c0edef13ba429603b51d3573b4896583b09ebd63ac20c3b39db9451398c0966395d73d2390fc926390aed1838660cc7383c32cb3816df6337c4f9ff37a50d97375336a03720881d
  | 7, 4 => 0x59e12e1359c7dc1a59b50b9859b2f5d3595f39e2593f69f9589d09ca57efe95c57e235145795859a57500c3f56fee7b256974a1f55e8acb955e5f96d55cf86e7556b53c7549072755489188853e84be753be1ef9536ed50f53119a04531112bd52eae2e9526e9a1a526bd34651e31cba5194edea5169c47a5143c95d5138b716512e1e7d504766cc5014689250145d9c500991ba4fdeef984fd735c54f4815b24f3dc68f4f3825024f246c004ebea1d94e6690584e3b135b4e1cfbd54e04f6154de5543d4d706c1e4d0acf874cbe08404ca853ad4c9572374bd606374baeaf564b96cca04ac5b9a74a4e736549ea432049dd75b749da3a1a49aa68d14984fab4
  | 7, 5 => 0x6bb2e8026b86e9bc6b7f01cc6b47c2456a6ac0226a5d6d8d6a1c891469d64cbc69a23d036983ba136939579a6863a4fe67fb20c567daed8f679e92206769073666f3f5df66ec8d8266cf928f660fdcbf65a3f96a65a1aa9e653b971b653a458165397e876524d4b4651e973364e4a61b64b2fce364717edf63ff1e7163fc04fc62e9a1cf62c745be62822e5960d8fb8960af4f7a60109bac5fe8db155fbd65735f8d480d5f722f0b5f2e7e875f16c00b5ece9c195e2745f25e0501665dbe5cb95dbc4f025db72cd25da43b845d3e69435d2738d75d18d9145d0f88c95c5f392f5c316c4b5bf517035bcfa0de5b73dee65b12130b5b0829275a25d20559ff99ab
  | 7, 6 => 0x795538f8793f96427911f3f07907e91678d64f7c78c9a32478c7fc7178a24d637886a7e87802883377bebf747791103577322ee876e5fd0376c3870176ba1dcf760e97737601603675eb62dc75dbf21975da528c75d861e675d636c675ad584875a260a6758401bd7570a549756cea1c74e82d5474e708f174a9315c7480cfe873ec8ea573a361e87359eef47318b3507311ddc673101f5471f9328570c409cc70b7bdea708c04e07009fac37001187e6fdb68ae6fc74e8e6f916b116f7758776f251bbb6f13af926e3170506e295eb96e0c44406def1a866dc341dc6db63f1a6db2b7236da4f2636d4a11c16cd8ee756cc696936c8a5b1b6be95e2c6bdbbe3f
  | 7, 7 => 0x8e44283f8e42bf088e40b9f28df3f5888da15e9c8da090648c6793118c336e138c2d62ba8bc699bc8b7af3948b21f01589da4aa789a4f14a8973e9a4890870db890152ee8896c6c1886b90bd881727b787e6404787a8d570875bae1687501d51868e905285a3ed95858e4ab485325e8684df25ef848f9194848e0162846045eb84554d6183e9d2f583d55b4e83c1538f83af9dc38395fa12836a896a835ea09783463499831cc39282f22bd482af60f181f6410c81ab1ba080fed93180b062338077ac63805cd3f87ffdb3ca7fef43e77f7740317e738c597e36f1407dec983c7d98ab6a7d65569f7d5f779a7d4c2e8a7ccce03f7b3f20127a12bfaa7959983a
  | 7, 8 => 0x9e67a00a9e36c5729d30928d9d2084c19d1992669cbca1149c98d5d19c8a70b89c542b6c9c1267809bfd82819b69b2ca9b5a2d949b47c44a9b4558ca9ac67a179a7d55019a552cae99f07409998ff0809982f66d996ff963993a63059931892e991a769d9912258f98c4220c98825a8997ed280797e1c96097b68f5e97332a1497047a5c96c5a9eb95fee26795cdc11b95b05fc1949cb6d39483a698944679f693fd32a093c5aa7593c53f1393ab894c9386c385934384e79333131a92e62c8992ac29d29273bfcb920424a691e8810f91c331bd913362cd911ab68b90faa97290e9361a90e37b6190ad3e6f901a9c238fe67b148fa5c91d8f9568fc8f156fc4
  | 7, 9 => 0xaee602b4aec08c48aea20834ae996afaae536968ae46bcf3ae1cc239adc0bf04aceadbc2acd6b1bfacd60d1aac9d4b7eac564c50ac52b293ac33f3f6ac16f3faaba17a17ab0fe7afaafa63baaadb483aaaca421faa7ec95eaa0b4670a9fabd00a9efa2cfa9b01c0ba999d69aa961c74fa960d11da8e39f53a8ce39c2a8ba6b63a8984b13a8564541a854c495a84eb3eaa7b2a6e5a7a34756a629ffb4a4e217bba46f8489a454e127a450281ba37a7c8ca361239fa33b0d49a2d4b0bba2d128c4a2b7fc6fa2939595a28b022ba20951b7a1e61a0aa17ba855a12ecd69a11191f4a0d667bca0ad46d4a08012299f09f3af9ef5815a9eb96a409eb466349e9479cc
  | 7, 10 => 0xbd2482acbc3b1355bbfd7140bb8e082bbb70eca8bb69bdc3bb30784cbb05decbba879447ba7e2584b9ff00ceb9d3a8e1b9a1d852b99cdd83b9375b9fb91b8eaeb89a4bd5b840ab8db7d3b3b2b7599c14b73af671b7340afab6906c9eb678c9cab5f13830b5eba6d0b5dcf018b55bb435b5582c3eb54b38bcb4eac7c6b4e9bda2b487030ab45d2689b36ec44cb3540f91b33ac233b2df2d80b2de4f3db2d330b8b2c17836b2b24227b2789a5bb218955db1bccfd2b15d7dc9b135f105b11cd10cb0e4f8c7b0ce5a43b099d506b07fffe4b07466e9b06b73f1b0121dedb008fd80aff6235bafb597fcafb58d06afa095e0af5c0aa0af489187af16551daf153b88
  | 7, 11 => 0xcd88a925ccbc21a0cc849b0acc6544b9cbe02928cbb32b5bcb214f4fcaed35e5cab28e00c9c08c47c952a32ec945605bc91bed65c8d006c4c8bc9a67c89102e4c87f1780c861f688c8390534c82a7134c82302adc80901c9c7bf2e41c7a5d554c70007e1c6d4cfb4c639282cc60be4cfc5bbbe75c5855b67c56630fac547fa00c5464492c5148c02c4a777e9c45af3f8c3e25d53c3a04ddbc320d880c2d5e48fc2bf0205c2b87af0c2906b34c27e8ab3c1f98f10c1ef4465c18604b2c1609695c1508a80c1470dbcc07bc497c047c27ec03b4382c000232dbfba1f23bf779abfbf6be1c4bf5a0d45bf2e94b3becab730be8e421abe642babbda6d551bd816734
  | 7, 12 => 0xde672ca2dde68a07ddac52dcdd455094dd1d346edc9f5b07dc8699b5dbe28318db6edc8cdb6756b3db5596eadae8fa02daa84752da76ec8dda678089da208f12d9ec8cf9d9e81c33d96b7211d969bdaed92f797bd92534e0d9196dc8d909fd93d8c02ba6d88cbc69d79a6020d74b9fccd72631afd722c14ed7224e60d6e6c563d6985167d6947bdcd68507a9d63069a2d60f97a1d5f4d95dd5ddcd9ad5b2121fd546057fd4f474f5d4a25d6ad40d082cd407790ad3e51f19d30e7a80d1fe9e39d1d9204fd1154594d06dac55d063ca6bcfd173f1cf81ad46cf1008b0cf007eb0cec118a2ceb9b6ddce860bb7ce2a00c4ce0d0bd6cddbf9b7cdd29fbacd9fcc6f
  | 7, 13 => 0xee936416ee5d2287ee5af4e4edd6913fedb1d2a7ed88f429ed4b5bdbed4ab6f7ed4938d3ec951fcaec5b0c38ec470c6eebcdba36eb7d6d97eaa50b68ea9754b7ea4e0cccea4e01d6ea3b138cea2a57a9e9d2a346e9930e60e97b99cce8f0ce7be8cdb4e0e89fd68fe87bdcd7e80d3f34e7d0b3c8e7bdd7efe7876fb1e74256dbe6fcdd80e6a0ad4be6296585e619fd63e6036a68e5f51f3ae58d19fbe575d4bfe562cd62e53bde67e52f7a1ee4d4099de4d3fea7e488179fe485ba91e47ff537e3cd5a8ae36e1681e325ac6ce2eacde5e208b0c0e1ec4039e141bf2be123dac1e0ee5941dfc789acdfbf4a7edfb0da9bdf186f9bdf0e1470deea97d0de6b731a
  | 7, 14 => 0xfdfcc605fd28e004fce83ad3fce21b75fcbac1d0fc8f9860fc699d43fc5978d2fbaa49f4fb774876fb3a3c78fb3a3182fb095afefa811c20fa7ade33fa57b742fa2780ecfa0eb5bdf9ff19d6f9bcb174f9b09446f9882daaf9632c00f92f325bf926833ff8bebf7cf8b068fff89b7c44f88a6de2f88080a4f87c35dcf7aedcd5f771dbe4f75b0d17f75b0221f6c44f7ff6a5a9c6f6955893f6819ca5f6201c94f5e18264f574474bf4dc82a0f4a87c20f48dc47df3e928d1f3d87f7ff3d57e77f3991c26f33ec79ef2e8fd0ff2967310f2840f3ff264f621f19517eaf17aa4aaf0efa983f0af8180f0a2ede2f01f84e4efa74343ef1f004cef005496eeeacffa
  | 7, 15 => 0xffd52eb8ffcfb59ffe9756fefe95edc7fe93e255fe38c2abfe36e6a3
  | 8, 0 => 0x128c14af127e0843127d6c6e120d0f3e12034bf411f2fca411aa665d10cf47f7100673930fd78a7a0fc3b1df0f0eb80d0e6d5e210e0815b50d82bce40d552f9b0d4abfac0d3268a60c79b1800c773f860c5d09e50c51f0e90c3965cf0bec28f30b0609310ab590720ab35a530a7c280e0a7b81a90a6e173a0a6a608b0a1fa6d609de22d109d68ccf09c00ece09bf261d09a77f1708f35af20819403207db97c8078c2302072f7f9a069910f8064e1a2f05dedabf05a2ea15053879fc050fba7704c0635403b7b653039fa6b5030b9f2e02c61e3b029f3d0301dbcf08012c952500ebb03300e34df100ddf2a300cfb35b00be36b10028e6e600274461002734cd
  | 8, 1 => 0x29c14690299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a281f543527700177263c19f42629e4ba25ccb40025b8ea7e254a64ef25050bbd24ebbc0224582c842406283b23190a3322a83ace227957f7224ab559211ed87820d44a15207832041f598dcd1ee4394c1dedaf2f1de7d8d11d29cf891cf51ab41cb620801b7a5e6c1b5837d81b23c1681afe2ed51a97e4a01a69146e1a64ce491a23b7671a1f54ee1a05425419cec22119adf7131991200c191da05119056fde18fd6c8f18d249fc180f4c4a1735871e16d17ef2168f19c1166637bb15ecdf7b14e4c6381464369913d5d67113b9b299137f559c13172ba712d340b412afea60128e6dbe
  | 8, 2 => 0x40fbaa5140c7e70740bb737440b95b38404f1c0b3f9c28ee3f3c68383ed463d33e95daab3dd5d1c13d5b38783c0edef13b7a38d33b6409d33ac240543a93fdb63a91b2743a5d6d8d394fb8b4392c4c5d38d0a8e5380a9b59379bce513794f8c737933a5537839df3375cae673758d8c136c21e2336c157f035758c3a353ad8eb351f28e73517af45345e83af34282aa83415ef493396ca9332f7a62632a511943255c9aa321af59831e4c1ee31cd2cc2316461b030f8a76830be63352fa0f73f2f407caf2ee480802ecb0af82e5ad0f42dbc729b2c54b4db2c07c3d52b7606152b1fd4852adb030f2a92cbe42a8b9da72a709c152a4383fa2a134ad929cf964b
  | 8, 3 => 0x55eec6f455b56957559dd18c555817c95530597054faa4b654b7c9be549db724547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052c7434051e8ca4851b693ab5146eedb4fd860234fb656414f7001984f3dc68f4f23b3f54efcab694ef8d9b44ea4dd984d8b8bdc4c976bcf4c197ce34beff0934b8bd0864b7de2204999d4f84982a83a48c49ed048812873482b038347eda46b47ae6e9e47aa8650479eb2bf4747e7a84729fcca466ebc01466163ac462e36a1460f732745ec0c4145e81771455463f4455186bb454ab35b44fac76444bce07c44a1f912431145a44273a13c426fb33d426ce2424210a9cf41bedf38416b83fa41579f7d4129e34b
  | 8, 4 => 0x6aa6156169a020e968cac957686b79bd67fd978d67f4ec4c67c3833566a00faf668492776673a3f365a3f96a65a07173658d4dec6589e6d065241277650b718164fe0ced648b31c7646192be63c0dad362d211796256236e623d59bb61c4ca0961aab76f61a508f961437d3a60e2837260de9ed7607f220d5fe8db155faa0f485f42f66a5f0070025ee1b02f5ec4e5225e76f40d5e46c38d5e10b92b5df314645d9313835d5d45e55cf92bd15ccd19515c99a7b05c5f392f5c4f4d0e5c09abb45be9bf4c5b104e755abc8ed05a3189ca59e4c19958e90c7558afec95589d09ca58804da1586cdc5d57a264895750604056f6dacc56e4d51856cab362562f2b10
  | 8, 5 => 0x7df89e587dbe67387ccce03f7c6652a27be7163e7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0689127b0410d47a72d5957a4a86af79eed83c79eac4a4796de2c7796cd8a37761408c77564bb9770394487680f2e67610422375ae762f75a33844757c98e9748f851c748c18817433b9e773f2d57473effae773c806ee739aba4d73691db572b85b11723112c27159ccc0712eded37124643070c409cc709007b36ffad12e6ff842d26fe334a96e9f6f316def1a866ddf9bf86dde35bb6dc9ac696dbc2b046d3d86646ccba2d86c7230226c6fb5386c3fb0cc6c2af9786c21c35c6c0355d96be59fe46bdfc9916ba28d866b6945db6aad1ab5
  | 8, 6 => 0x903fd50c9036465c9016997d8f7e85b78f7e68f48f53e3b98ebfc4d98eaf71d78eab66738e6174548d8d8c8c8d7d2b808cf9d90f8c564a1f8bfe1f158bf9ac1f8bd5dd3d8b46ae338b313f378af104c38abc432d8a80765f8a59084f8a087668898adeb0891d8b73890870db884ba880882cc929878f7c00874dc0b686ca8c49869920c38679d8ee8655e290863f0645863e8dca85d3a581858e4ab48552cf1785096e7584be5e83848e733984833e2e847d64f584554d6184515c6283f95bee83a757a58379858d82912c538246e36e80ce378f80bf2f2980808c4180761e008059a2527fecd8c47f3218677ed6088b7e66cd0b7e439ce07e29b6107e29734e
  | 8, 7 => 0xa8d2b317a850758ba8249728a7d6ccb2a7a3524ca7a34756a787170ba77df1eca7325707a707e295a69ea38aa6132c8fa5b90342a443ceb6a3bc95ada31aba40a2dc573ea22ad984a2059931a1dd5d1fa129d3fda1227608a11191f4a0580e3aa01ea369a011c4b79fdffdca9f7083209f665d639efa078e9eb37de09e6b37349d7dd3be9d5b548d9d4346a79b1796dd9af4a6149ac5a49b9a352d209a24df759a1ae87b99f3538199f209fd99ceca7c99a889eb9980045f98c4220c98a02c33988a940b980b9786978a38e5971b78fa971576b396d0746a96bfd52d9403e07a93ef512a9333131a9250f5f5924c0e449222e770916cbbed9132947790bb5efa
  | 8, 8 => 0xc1653676c0b1d38bc01f313fbffa6377bf8a0a7fbf043721beaa9bedbe91d0bebe9151c1be46a967be3fcc75be3cff8dbe33af47bceb6dddbc61b383bb8e082bbaf6b536ba7e2584ba6412eaba5dd02cb988c5cfb917cd8fb8df237ab8c5c946b8a6039ab7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5f3d32ab54ee1f2b5416367b4a29fe5b38bd90ab36f1e86b3294770b2eae545b295fdaab2840b19b1c03c6db1089f3db0ba412eb07cfb78afe6373aafb0ccd5aedf1bd4ae4e48d9adb40031ad50cfe1ad3efc7bad2b887fac905a35ac857047ac0707d9ac03c689aba938e9ab2cfff0aaab0016aa9ffc77a923d7a4a9167427a8f8ae34
  | 8, 9 => 0xdad51e53daa5403eda3e4308d9d7a6ccd980a4dad92f797bd8bf007fd8a058a1d83ae811d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd4cda1f0d4029aa7d3d4e951d3a2463fd3360f72d303e22ad2ef6187d170931fd1273473d0cad57cd0a58c92d0a04b2ccf7e006acf539ec1cf2bfc21cd9fcc6fcd6f177accb8ca87cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0a7545caea6e3dcaa8a944ca5a455fc95ae30ec894752ec7bf2e41c78ef939c78e6c5ac749d4ecc6d9260ec6961c3bc5c05a0ac5abd254c4e5a92bc4c3a943c423cc4ac401c7bcc3c94e1ec397ce49c35c2706c31a71ffc2838668c267a10bc1c961a3c1c7c6d9c1669fad
  | 8, 10 => 0xf2d2750bf2721ab8f2175564f1b3c92ff190e16cf1551f9cf110d2ecf0fd7c3cf0c94cbff08bbb4aefced22eef56e089ef463ff4ef3b14b5ee9ef714ee936416ee40ed3bedae4aefec02065ceb9a0147eb6e52dfea7a878dea52f08fe9c11186e9b0e5b2e98519f3e955a311e93f53c7e815afe5e80d3f34e7b46f4be646e807e6351d4ae60659a2e5c574c0e5b9d19ce5b3348ae5439b84e4f1973be4ee52bee48b24f7e47ff537e3bc4c74e2b31bb3e2087a22e1daa23be1c2d238e145aa89e0fe3836e04b7191df752a01df632782df333469df3041e7deea97d0ded08536de19c3cddd836026dd5f96a2dd2676c2dd1d346edcdb46dbdb9cc1d4db1f1e4f
  | 8, 11 => 0xfff93da4ff1600c5fe1aa226fcfd74c7fcfc83f7fc959272fc481500fbdf11d5fbd7cab9fbb7c077fb8c9ad2fb7f6cb6fb443382faea3f8cfa3b72c5fa227f4ff9c60edff886cad6f7705476f6b1a46cf6434feef5fca222f5d284e5f589f083f4ea3e47f4d53b27f4a87c20f3f7ad9df2d80fa1
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faa68b9523a31aba40a11191f49222e77085e9baae7be7163e7b9511f56bf320536aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f9c28ee3dd5d1c13d421e4436c21e2330be63352efa42272eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0000000f0f00000f0000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00f0000000ff00ff00f0000000fafaaaaaaaaaaaaafafaaaaaaaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff00fafaaaaaf0f00000fafaaaaaf0f00000fcfcfcfca8a8a8a8cccccccc88888888
  | 0, 1 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafffffffff0f00000fffffffff0f00000fff0ff0000000000fff0ff0000000000f0000000f0000000f0000000f0000000fffcfffcff00ff00ffccffccff00ff00f0f00000f0f00000f0f00000f0f00000aaaaaaaaa8a8a8a8aaaaaaaa88888888fffcfffcfcfcfcfcffccffcccccccccc
  | 0, 2 => 0xa8a8a8a8a8a8a8a88888888888888888ccccccccccccccccccccccccccccccccffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaffffffffaaaaaaaaffccffccccccccccffccffccccccccccf0f0f0f0f0f0f0f00000000000000000ffffffffa0a00000ffffffffa0a00000
  | 0, 3 => 0xfffcfffcfffcfffcffccffccffccffccf0f0000000000000f0f0000000000000fff0fff0f0f0f0f0ff00ff0000000000ffff0000ffff0000ffff0000ffff0000aaaaaaaa00000000aaaaaaaa00000000ff00ff0000000000ff00ff0000000000ffffffffff00ff00ffffffffff00ff00fefefefe00000000eeeeeeee00000000
  | 0, 4 => 0xffffffff00000000ffffffff00000000ffa8ffa8ffa8ffa8ff88ff88ff88ff885555555555555555555555555555555500000000ffffffff00000000fffffffffffffffffcfcfcfcffffffffccccccccf0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfc00000000cccccccc00000000fffffffffc00fc00ffffffffcc00cc00
  | 0, 5 => 0x330033333333330033003333333333fdfdfdfdfdfdfdfdccccccccccccccccfcfca8a8fcfca8a8cccc8888cccc888800ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff00000000000000000f0fffff0f0fffff0f0fffff0f0fffffa0a00000a0a00000a0a00000a0a00000
  | 0, 6 => 0xf0f00000f0f00000f0c00000f0c00000fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000f8f80000f8f80000f8f80000f8f80000ffffaaaa00000000ffffaaaa00000000fcfcfcfcfcfcfcfcfcccfccccccccccc0000ffff00ffffff0000ffff00fffffffcfcfcfcfcfcfcfcfcccccccfccccccc
  | 0, 7 => 0xff00ff00ff000000ff00ff00ff000000fafa0000f0f00000fafa0000f0f00000ffffffffffffffffffccffccccccccccfcfcfcfcf8f8f8f8cccccccc8888888803030303030303033333333333333333fc00fc00fc00fc00cc00cc00cc00cc00fafaaaaa00000000fafaaaaa00000000fff0ff00fff0ff00fff0ff00fff0ff00
  | 0, 8 => 0xaaa8aaa8aaa8aaa8aa88aa88aa88aa88ffffffffffffffffccccccccccccccccfffcfffcfcfcfcfcccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffa8a8a8a8ffffffff88888888f8f8a8a8f8f8a8a8f8f88888f8f88888ffff000000000000ffff000000000000
  | 0, 9 => 0xfefefefefefefefeeeeeeeeeeeeeeeeef000f000f000f000f000f000f000f000fffffffff0000000fffffffff0000000ff000000ff000000ff000000ff000000ffffff0000000000ffffff0000000000f0f0a0a0f0f00000f0f0a0a0f0f00000ff00aa00ff00aa00ff00aa00ff00aa00fcfcf8f8fcfcf8f8cccc8888cccc8888
  | 0, 10 => 0xfcfcfcfcececececcccccccccccccccc0000000000000000fffffffffffffffffaaaaaaafaaaaaaafaaaaaaafaaaaaaaf8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8ff00ff00f000f000ff00ff00f000f000f0f0a0a0f0f0a0a0f0f08080f0f08080f8f8a8a8f8f8a8a8c8c88888c8c88888fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 11 => 0x33333333333333333333333333333333f0f0f0f000000000f0f0f0f000000000f8f8f8f8f8f8f8f8c8c88888c8c88888fcfcfcfcfcfcfcfcfcfcccccfcfcccccf0f00000f0f00000c0c00000c0c00000fcfcececfcfcececccccccccccccccccfa00aa00fa00aa00fa00aa00fa00aa00fffcfffc00000000ffccffcc00000000
  | 0, 12 => 0xfafafafafafafafac8c8c8c8c8c8c8c8fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffc0000fffc0000ffcc0000ffcc0000ffffffffaaaaaaaacccccccc88888888f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0000000f0000000f0f0a0a0f0f0a0a0f0f0a0a0f0f00000fcfc0000fcfc0000cccc0000cccc0000
  | 0, 13 => 0xffff0000ffff0000ffff0000ffff000000ffffffffff000000fffffffffffafa0000fafa0000fafa0000fafa0000ffffa8a8ffffa8a8ffff8888ffff8888ffffaaaaffff0000ffffaaaaffff0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fcfcccccfcfcccccfcfcccccfcfcccccfff00000fff00000fff00000fff00000
  | 0, 14 => 0xff00ff0000ff00ffff00ff0000ff00fffffffcfcfffffcfcccccccccccccccccffffffffffff0000ffffffffffff0000fafaf0f0fafaf0f00000000000000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffff000000ff000000fff0fff0f0f0f0f00000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 15 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffff0f0fffff0f00000000000000000f0f0fffff0f0fffff0f0fffff0f0ffffffccffcc00000000ffccffcc00000000fcfcfcfcfcfcfcfc00000000000000000000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0c00000f0c00000
  | 1, 0 => 0xfffffcfcfffffcfc0000000000000000ffffffffccccccccffffffffccccccccffccffccffccffccffccffccffccffcc0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3faa55aa55aa55aa55aa55aa55aa55aa55ffffa0a0ffffa0a00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 1, 1 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f000f00000000000ff00ff00cc00cc00ff00ff00cc00cc00fffffffff0f0f0f00000000000000000cccccccc88888888cccccccc88888888ffffffffaaaaaaaa0000000000000000aaaa0000aaaa0000aaaa0000aaaa0000ffff0f0fffff0f0fffff0f0fffff0f0f
  | 1, 2 => 0xf0f0f0f0a0a0a0a00000000000000000f00ff00ff00ff00ff00ff00ff00ff00feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f5f5f5f5f5f5f5f50000000000000000fffffcfcfffffcfcffffccccffffccccc8c88888c8c88888c8c88888c8c88888ffff0000f0f00000ffff0000f0f00000
  | 1, 3 => 0xffff0000ffff0000cccc0000cccc0000ffffaaaaffffaaaaffffaaaaffffaaaafcccfcccfcccfcccfcccfcccfcccfcccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaa55555555aaaaaaaa55555555fff0f0f0fff0f0f0ff000000ff000000f0f0f0f0f0f0f0f0f0c0c0c0f0c0c0c0
  | 1, 4 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffffffffff0f0f0f0fffffffff0f0f0f00f0f00000f0f00000f0f00000f0f000003030303030303030303030303030303ffffccccffffccccffffccccffffccccf0f0a0a0f0f0a0a0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 5 => 0xfcccccccfcccccccfcccccccfccccccc0000000000ff00ff0000000000ff00fffffff0f0f0f0f0f00000000000000000fcfc0000fcfc0000fcfc0000fcfc0000ffff0000ffff0000ff000000ff0000005555aaaa5555aaaa5555aaaa5555aaaaffffffffffffffffff00ff00ff000000fafafafafafafafafafafafafafafafa
  | 1, 6 => 0xcccc8888cccc8888cccc8888cccc8888ffff0000ffff0000f0f00000f0f00000fafafafaf0f0f0f0fafafafaf0f0f0f0fffff0f0fffff0f0ccccc0c0ccccc0c0fff0fff0fff0fff00000000000000000ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000fcfc0000fcfc00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 1, 7 => 0xfffff0f0fffff0f0fffff0f0fffff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f000ff00ff00ffffff00ff00ff00fffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000000000003333333333333333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffff00000000eeeeeeee00000000aaaaaaaaaaaaaaaa8888888888888888
  | 1, 8 => 0xffffffffffffffff5500550055005500aaaa5555aaaa5555aaaa5555aaaa5555fff0f0f0fff0f0f00000000000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ececececececececececececececececffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ff0000ffff0000ffff0000ffff0000ff
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffff0000f0000000ffff0000f0000000ffffffffffffffffffccccccffccccccf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffffffffffff0000ffff0000ffffffffffffffff0f0f00000f0f0000ffffffffffffffff0f0f0f0f0f0f0f0ffafafafafafafafa0000000000000000
  | 1, 10 => 0xffff0f0fffff0000ffff0f0fffff0000ffff0000ffff00ffffff0000ffff00ffffff0505ffff0505ffff0505ffff0505ffffaaaaffffaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffffffffffffffff00ff00ff00ff00ddccddccddccddccddccddccddccddccaaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 1, 11 => 0xccccccccddddddddccccccccdddddddd0000ffff0000ff000000ffff0000ff00ccccccccccccccccfcfcfcfcfcfcfcfc050505050505050505050505050505055555ffff5555ffff5555ffff5555fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0
  | 1, 12 => 0x5555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00000000000000000fcfcfcfcfcfcfcfcf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffff5555ffff5555ffff5555ffff5555555500005555000055550000555500000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 1, 13 => 0xffff0000ffaa0000ffff0000ffaa0000ff00ff00ff00ffffff00ff00ff00fffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff55ff5500000000ff55ff5500000000ffffffff00aa00aaffffffff00aa00aaffffaaaaffffaaaaffff8888ffff8888ddddddddddddddddddddddddddddddddffffffffffffffffff00ff0000000000
  | 1, 14 => 0xffff000000000000ffff00000000ffff0000fff00000ffff0000fff000000000000000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e00000fcfc0000fcfc0000fcfc0000fcfcffff0f00ffff0f00ffff0f00ffff0f00f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0f0fffff0000ffff0f0f
  | 1, 15 => 0x30303030303030300000fafa0000fafa0000fafa0000fafaaa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff0000ffff0000f0f00000fcfcfcfcccccccccfcfcfcfcccccccccffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff000f000f000f000fffffffff0000ffffffffffff0000ffff
  | 2, 0 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f000ffffc0000fffc0000fffc0000fffc0000000055550000ffff000055550000ffffffffffffffffffffffccffccffccffccff00ff00ff00ff00cc00cc00cc00cc005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 1 => 0xfffffffffffffffff0000000f0000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0303ffff0303ffff0303ffff0303ffff0000000000000000ffffaaaaffffaaaa000000000000000000ff00ffffffffffaaaa8888aaaa8888aaaa8888aaaa8888ffffffff55555555ffffffff5555555555555555000000005555555500000000
  | 2, 2 => 0xffffaaaaffff8888ffffaaaaffff8888ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0f0f0f000f0f0f000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500
  | 2, 3 => 0xfa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000ffffffffaaaaaaaa00000000fff0fff000000000fff0fff0ffffffff00000000ffccffcc00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff550000ff550000ff550000ff550000
  | 2, 4 => 0xffffffffffffffffffcc0000ffcc0000ffffffffffffffff0a0a0a0a0a0a0a0affffffffffffffff0f0f0f0f00000000f0f0fffff0f0ffff0000000000000000ffff00aaffff00aaffff00aaffff00aaffffffff55005500ffffffff55005500fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 2, 5 => 0xffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ffff0303ffff0303ffff0303ffff0303f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0
  | 2, 6 => 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaffffffffff0f0f0f0ccccccccc0c0c0c0fffffffffffffffff0f0f0f0f0f0f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00aa00ff000000ff00aa00ff000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaaaaaaa88888888aaaaaaaa88888888
  | 2, 7 => 0xffff0a0affff0a0affff0a0affff0a0affff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0ffff00000f0f00000fff00000f0f00000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffff0000ffff0000ffff0f0fffff0f0fffffffffffffffffffffffffccccccccffffffffffffffffffffccccffffcccc
  | 2, 8 => 0xfff0fff0fff0fff0ccc0ccc0ccc0ccc0fffffcfcfffffcfcfffffcfcfffffcfc3232323232323232323232323232323200ff00ff00f000f000ff00ff00f000f000000000fafafafa00000000fafafafa0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffa0000fffa0000fffa0000fffa0000ffffffffffffffff000000000f0f0f0f
  | 2, 9 => 0xffffffff00005555ffffffff00005555ccccddddccccddddccccddddccccddddf5f50000f5f50000f5f50000f5f500000000000000000000fff0fff0fff0fff0000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0faf00000faf00000faf00000faf00000ffff000fffff000fffff000fffff000f
  | 2, 10 => 0xffffffff05050505ffffffff05050505aaaaffff0000ffffaaaaffff0000ffffffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaaaa88aa88aa88aa88aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaa0000000055555555000000005555555500000000ffffff0000000000ffffff00
  | 2, 11 => 0xf0f0f0f000000000f0f0f0f000000000505ffff0505ffff0505ffff0505ffff000000000000000000ffffff00ffffff0000000000000000fafafafafafafafaaaaaaaaaaaaa0000aaaaaaaaaaaa0000000f000f000f000f000f000f000f000ffafaf0f0fafaf0f0fafaf0f0fafaf0f0fefe0000fefe0000fefe0000fefe0000
  | 2, 12 => 0x50505050505050505050505050505050ffff0000ffff0000ffcc0000ffcc0000ffffffffffffffff0000555500005555ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffffffffff00000f0f00000f0ff0f0a0a0f0f0a0a00000000000000000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 2, 13 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffffffff000000005555555500000000ffffaaaa00000000ffffaaaa00ff00ff00ff000000ff00ff00ff000033333333222222223333333322222222ffffffffff000000ffffffffff000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff0000ffcc0000ffff0000ffcc0000
  | 2, 14 => 0xffffffffffffffff0303030303030303ffff0000ffff0000fafa0000fafa00000000ffff0f0fffff0000ffff0f0fffff0000ffff0000ffff0f0fffff0f0ffffffafaaaaafafaaaaa0000000000000000000fffff000fffff000fffff000fffffffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffaaaaffffaaaaffffaaaaffff0000
  | 2, 15 => 0xfffff0f0fffff0f0ff00ff00ff0fff0fff00ff00ff0fff0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0afffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a800550055005500550055005500550055ffffffffffffffff0f000f000f000f00fff00000ff000000fff00000ff000000
  | 3, 0 => 0xffffaa00ffffaa00ffffaa00ffffaa00ff05ff05ff05ff05ff05ff05ff05ff05000000000000ffff000000000000fffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffffaaaaaaaaaaaaaaaaffffff00ff00ff00ffffff00ff00ff00
  | 3, 1 => 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceecceecceecceecceecceecceecceeccffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa
  | 3, 2 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffff000fffff000fffff000fffff000faaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffff0000ffff0000ffff00000000000000005555555555555555ffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffff
  | 3, 3 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffaa0000ffaa0000ffaa0000ffaa0000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaaffffccccccccccccffffcccccccccccc
  | 3, 4 => 0xffffffffffffffffffffffff5555555555555555fffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0f
  | 3, 5 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc
  | 3, 6 => 0xffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffff0f00000f0f00000ffff0000cccc0000ffff0000cccc0000ffffffffffffffffffffffff00000000ccccffffccccffffccccffffccccffff
  | 3, 7 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffff0000ffff0000ffff00000000000000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00ff000000ff000000ff000000ff0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fffff0f0ffff0000fffff0f0ffff0000
  | 3, 8 => 0xffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaa00f000f000f000f000f000f000f000f0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffaaffaaffffffffffaaffaa
  | 3, 9 => 0xffaaffaaff00ff00ffaaffaaff00ff0011111111111111111111111111111111eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00000000000000000000ff00ff00ff00ffffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0
  | 3, 10 => 0xfffffffffffffffff0f0f0f000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000
  | 3, 11 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff00fffffffffcfcfcfcfffffffffcfcfcfcfaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0
  | 3, 12 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x58281260803818c0a0401980802003
  | 4, 0, 0 => 0x1028420941007c1406402878060640e81c2c0640e02c2809401028001b40d01c060640c820140640102830174028102c1140a8202806409808020340901c0c114080081e03407008080340683006064
  | 4, 0, 1 => 0x1182c140640e02044064
  | 5, 0, 0 => 0x13808600a0328542806178a94321a0500c0ca27010285c25513808142d03282806061609142a12030ac54a270101c060650c870101403289c0403030a544e020780c50a13010042c11513898140303287004140c05d42a1a0a00c0ca020500c4a245
  | 5, 0, 1 => 0x138e0180303287024220304544e021b80c0ca270100c4a2950d01c2c0608a89c1403030b142a1d0a0580ca1c01050001b51b00814030328086a0a0181944e021a00c0ca33010280606513808140312a89c04320501941a020500c0ca120a018622a5
  | 5, 0, 2 => 0xa848280615289c0441018194401c0f8500ca1301028061b5090500e061529007e140181944e021f00c0ca151e848280651380c0c2916289c040a1e0194040a030ec48a270f82874065070083c0303289c04040500d4321d050580ca021c82806065
  | 5, 0, 3 => 0x25930280303289c040a030ed40a040a05854a4b010280606513808940303289c920a0181940a1e0b01822a27010289006513828062516287004141082544e050500c0ca2701028064750a848284603289c040a2281944e440500c86a420102806065
  | 5, 0, 4 => 0xc848140608a808140303091440020500c0ca2701028060951394c140303288c380b0a01944e022900c0ca2701028a20650a848280608a89c04061d8a544e500500c0ca1c0d0880606513808144f0ba8542414128a9438362700c0ca4d0102806065
  | 5, 0, 5 => 0x68302c0608a8081418018194381d110580ca2701028b406513964140303289c040a0001944e02050b80ca5801028060650100c0c2912289c040a2b8194ac15090500ca27010284a3b513808020303289c04550500d44e02051500ca270400814065
  | 5, 0, 6 => 0x9c160a01819438532f00c0ca270102806065118081421032840040a0181944e02051740ca271f82806065080081e1608a89c045c2d81941c020205822a2705018762c5
  | 6, 0, 0 => 0xe0d804140181984e0234828060660e0086a140181984e6801050060661387004663381984e440102806066139981446030b184e6501050060660e00828163206d84e1c0118c06066050580c2c1204584e02051882c06613808c216030a984e020500cc00660a86828062f8a984e020500c42066
  | 6, 0, 1 => 0x3a89c040a0181984e02050580c7461380814030306d84e1c399380606613808140c0181984e02391c02c066138081416031c584e1c011c0b40661380828061d9bd898140b018dc2a60c86814160304584e02331b48c066139b004140181984e6b01050060661387004061d8ad84e0a0b1a80c2c6
  | 6, 0, 2 => 0xc8703a140b01984e02330280606613808b80a0181984e1c01028062561387004663509581a02050580c1162b05434140b0198040a0b018487a6138082803031e58803f0a1182c0661387004780b01984e0201818566f60e1dc2816030a9800270100c0c2951380814760b01984e1c0a00c0c2c6
  | 6, 0, 3 => 0x1380814160320984e1c01050780661387004810181984e1c01200060661387004163f8a9838020a01876246138081403031f984e1c0f85074066010282c06121f584e1c011f0060660a9ec2816030a9832120a0280c2a61b00814160304580435050580c1161387004700181986602050580c116
  | 6, 0, 4 => 0x105006063789184e020500c0c89613808280a030ed84e8801050060660009c040a0189544e02050580c876138082c251484590c15428500c2a60e0080606158918261c01050061b60709c040a0181984e1c0500c0c2c613870cc6a030b184e02050580c846138702816418a984e02018580c296
  | 6, 0, 5 => 0x68501816030a98321c1e8482806613808148e0b01982a8d0a0580c2a6070083c160304584e020500c0c2b60c8542414030a9838532f0580c8c613848040a03045838020a22c368a61387004140191d84e02020282c116010e414160304584e38060580c1161387088140190d8841c0105006066
  | 6, 0, 6 => 0x1380814160324d82002078502c2a6138702803128b184e020513c060660009c1403030b141c02020502c2a6138580c29160458964c0a1182c066200fc2816128a984e020500c0c17613a4804143001984e02052440c11613a4004140181984e020522c0c116138080c5f1484583802478580c2a6
  | 6, 0, 7 => 0x13809320a0b01984e4001028060661387004980b01984e02050580c9761387092140181982a1a0b018562a6138712c16030a984e0205254060660980814160d84583815090500c2a61387004940181984e1c01050900660c8702414230198803f0a0580c116138087c160304584e020500c2c256
  | 6, 0, 8 => 0x1380940164f81984e020b018527a613808a4460b01984e9e01028060661381414160304584e1c01274d4066200fc28062f8a984e02052700c1161380814460326d84e1c011980c8464309c040a01819838020a059342a62587004140181984e44050588611613808a416030a984e1c0108806066
  | 6, 0, 9 => 0x2b1007e140b01984e49050580c11613870a0140181984ea20102806066138082c06149f584e02508580c2a61387004142785d834140b018622a6138282c251604580015090500c2a50980802140b0a984e020a00c0c6f61380814252f845804140500c0c246138280616030b184e1c0100c0c2b6
  | 6, 0, 10 => 0x138081e0a018198321c090504a2a62593028160304584e1c0100c0ca461380814460328d84e380102806066138280c5f1604584e1c0105006096259302816128a984e1c29850060661380814031d0198040a0b1a80c2462580814160304584e1c010280c3b60119814460309184e02250580c116
  | 6, 0, 11 => 0x1380814030309184e1c012a0067e60e0d89c160304584e02050584a9363a9000414018198321c090500c1160e00828030309184e020500c0c6f613808cc6a031bd84e02538580c2a6530082816030a98401c01050060662680814160304582a120a0580c2a65289c040a0181984e02050584a7a6
  | 6, 0, 12 => 0x13a48040a0181984e0a0b018587a613808340a0181984e0255a802c06613808280a0181984e1c010504a3b6138081416129f584e020a059542a6200142816030a980027010280c3b513940141603045880a91f8502c0660e0684416030458964c0a018be2a61387004142a01984e1c0400828066
  | 6, 0, 13 => 0x1380814062f9f584e020a00c4a6f60e00814030309183802331a80c24613808980a0181984e02578280c116139cc040a0181984e1c01050000660e16004140181984e1c0100c4a2b60e0482806570a984e02050580cad61394c14160304584e02560500606613808d20a3501984e1f0102806066
  | 6, 0, 14 => 0x13870046a0328d84e02008580c116198fc2816030a984e020a00c0c2962b06438120a019838120a0880c2a613808aa0a0b04584e02050580c3b6138700416580a984e1c0a018762c6138282c06161f5838020a060060662b12c98140b01984e0205078060661380814030310d83414038580c2a6
  | 6, 0, 15 => 0x1380814165a01984e1c011a4d40660e0d89c16032cd84e1c012a08c9b61387016140181984eb20102806066138500606161bd84e02332b0d40661380962163501984e1c01818562c61187004141081984e0233028d40661385404140181984e1c1f85006066200fc2c06158a982a1a0a1182c066
  | 6, 1, 0 => 0x138096c163501984e1c012d4060661380900164f81983227010280606613a78041401a2584eb22605006066138082c6a030a5838020a00c4a24652870045e0181984e020500cb606613964141603045800020500c0c24513808cc46030a584e020511806066010580c291204584e020513806066
  | 6, 1, 1 => 0x800814160304584e3f380580c2a613a14040a0181984e020a02806256138fc14160304584e1c012e8060660e00828b90b2e184e02052dc0c11613808f803031bd826270102806066138081403030b184e020e8282c066138081403030ed84e020500c0c296138704c140181984e020500cd4066
  | 6, 1, 2 => 0xe00828166130584ec00a0580c2a613afc040a0181984e1c010505c2561387004141681984e020b0197c2a60e14cbc16030458040a018580c24613a200403030ad81a4c0a0580c2a6200502c065e8a983814018185824613808bc0a0181984e1c012f00606613870040a0181984e02330280cbb6
  | 6, 1, 3 => 0x1189c040a0181984e02368500606613809500a0181984e1c010c0280660c8702406158a982a1a0a0580c1161380814030309584e140500c0c2c6138081416350958964c0b018562a6028503c16030a982a1a0a0584a2a613808cc0a230958040a0b094481160c87034140181984e020530c8c066
  | 6, 1, 4 => 0x661c0105006066138082816630a98321c0a0185e2a6010280c5f1204584e1c0105006256138081403030a184e02050580cc560009c040a0181944e02038580c116138082c061484584e1c0131006066138081e1614045832120a018de2a61387004320a01984e1c0100c0c296
  | 7, 0, 0 => 0x13870e64e0317c54e330e008e016030a9c4e1c011c02c2515389c2a020b018562a7138707e16030ac54e2701198141603045c4e02368502c0664389c38490a1182c0671387004b7030ac54e270e0480414128a9cac27011b4281603389c3802050584a1171387004140b0958ee27298501416030a9c4e020b018522b15389c38020a00c0c897
  | 7, 0, 1 => 0x2b0cc38020a0580ce276580828164f819c4e1c010580c2b65389c040a0b1f84a2a71387004700b01822e270e008288b128a9c4e020317c566f15389c7e140b018de2a71387004140181856e1c010502c0664891c4e9e248502c8915389c04145b818de2a7138095e140501854e270e048041403045c961c010508c1603389c04b60b018562a7
  | 7, 0, 2 => 0x138081416031f822ea50e008bc1603231c4e1c01051160608b89c2816030b0f22a713809500a0b1f854e270b018562c378a9c4e1c011f02c0608b89c964c0a0580c2a71387004cc0b01854e1c010502c0612229d644b260502c06153808280a0b018482a7138700416030ac54e270e008281612b21c4e1c010511c1603389c04140317cf22a7
  | 7, 0, 3 => 0x138094016031bc54e1c010d4281603321c4e1c01051a22515380958140b018482a713a7804140b34054e270e009021603045cac1c1b008281603389c3802678580c2a713808aa140505854e270e00828030305dc4ece010502c061538650c1c428500c2a7138719a020a0580ce560e0086a140b019cac27340082816033800803f0a0580c2a6
  | 7, 0, 4 => 0x138701416030b022e270e00828030b095c4e020a0282c0664b89c380238018be2a713a7804720a0580ce1c010584a2b120a9c002701028061603309c046d0a2700c2a71387004142780c0ce27330282c06160a9c00270e050060616309c04010a0580c2a713870040a0317c22e020a0288c1603091c4e1c6900940160339584e6b010502c067
  | 7, 0, 5 => 0x10502c253789054ea5011782c06378a9c4e020a0282c064538700416030ac481171387004144a80c0ce270e1c02c06160a9c4e02331b42c0615389d10020a0584a2a713b5404140b01854e130e00828160d845c4e1c248502c066a389d3c020b224562a71387004d30b01854e27591302c06158a9c1c27010282c0608b89c38020a0584ab37
  | 7, 0, 6 => 0x1387080020a00c0ce1c1b0082816032cdcac270e1cc9c1603389d10020a0580c1171387004163501856e27340082816032cdc0027010282c2508b09c38020a018bec87138082816030c454e276c8082816030a9c4e1c01051382515389c040a031f8be2a76c09c38020a0580ce276b8082c06158a9c4e1c011988c0615b89dac020a0580c2a7
  | 7, 0, 7 => 0x1387004142301936e56138082c06159bdc4e9e010502cdb15389c047c0b018f22a74309c38020a00c0ce27011982846031bdc4e1c0a0580c2c64389c38500a1182c0671387088140b10c22e270e0082c25648adc04140b018de2408b89db402050580c2a71380814160322422e27050580c7e160a9c4e1c01264281603389c381445818582a7
  | 7, 0, 8 => 0xe0080c5f1589054e1c1f8502c06120a9c4e590a0282c0615387004145b818482a71380828160337854e270e009ba140b019c4e02368580c7e15384c38020a06cbe2a713808281635018dee020a0580c29120a9c4e1c01058fcdc15389c040a0b094562a70e0086a144e01854e56138082816031e5c4e02380580c8915389c38020a2700c117
  | 7, 0, 9 => 0x13809c80a0b01854e27480082816128a9c04145b0580c2415389dc6020a059c42a71387004160338454e270e00828062facdc4ee0010502c061539584e02330282c067138081416030ac22e130e0502c1b160a9c4e1c01051be0615389c38020b01856d4713a7838020a00c0ce15010502c06120a9c961c260502c061539d4803f0a0580c2a7
  | 7, 0, 10 => 0x13a4004140b01822e561387004700b019c4e880a0580c2c15389c3802728502c06713870040a0b018f4ea50e14cbc16030a9c4e020a0580c6f6a389c38440a10cbe2a72b09c3812010500ce270e0502c06162cdc04140317cde2415389c3814018580c2c713870e64e0b01966e270e14c28460b019c4e88010500c5f1538702c06158b0482a7
  | 7, 0, 11 => 0x2b09c040a0b018fce27011a4280a23019cac270e008288b03389c0414052dc0c2a70009c1416030b022c270e0513806160a9c4e38260502c0615389c04140b225ce2a71387004062fb2456e190e0682c06158a9c4e1c010504a5f08b89c3802730580c2a71387004a80b1f854e140b018586f120a9c3802500580c241538004e0205018be116
  | 7, 0, 12 => 0x13a8838020a00c0ce10010501416030a9c4e1c012a08c163f389c3802390580c2b71987092140b01854eeb0e0502c06160a9c321a0a0580c6f15389c38490a0584a2a73a9000414230580ce27750082816030a9c4e1c01051d24603389c381603324562c71380814062f8ac54e271f8501416030a9c4e1c0a0584a2c08b89c3802740580c2b7
  | 7, 0, 13 => 0x13bbc04140b01854e560987004140b06dc261c01051161b15389c0414050580c2a713871dc140b01854e27013b41416030a9c4e1c248502c0608b89d20020a018be2a74f00828164489054eb2260502c06120a9c961c010502c2515389c04e80a0580c6f70e3b004140b09454e27010292a1603045c4e1c010502c0664b89c1416030ac582a7
  | 7, 0, 14 => 0x1387004140b09518e2701029e216030a9c961c010502c0608b95838020b01856247138700416032ec56e27780082816030a9c4e900a0580c2c153870a6142f0580c2a713b2c04ab0a0580ce270e008441603045c3802330508c0612389c046d0b018562a713900040a0b01822e270e0081416031f5c4e02390502c0637b89dd4020a1182c067
  | 7, 0, 15 => 0x138700416128ac54e561387088140b10dcac020a0580c6f12389dec020a0580c2a7138082816032ecdee275f8081416031f5c4e1c01051ea1612b9584e88010502c067138700414018e80ce00259302816030a984e02053d02c0615389c04140b019e62a71387028252f8b054e1c010502c6a03091c4ef2010580c2b153a184e02050580c117
  | 7, 1, 0 => 0x1387004fb0a1180ce270e00828fa0b019c0027010282c063d309c38020a0580cf971387004144e01990e270e00828460328dc4e02588502c06153800321c090500c2a61387092140317c54e561387004144e019c661c010580c2b15389d3c02050580c1177c0082816033dc54e270e0500c5f16045c0414050584a24153a94045e050580c2a7
  | 7, 1, 1 => 0x1387004140b019fee2701198280a23019c38021a8580c2b15389cd0020b018562a7198082816031bc54e4b0e00828062f8a9c1c40010502c0615389cda500a0580c2a7138082816129bc54ea513870041401819c0414050580c2408b89c38020a0584a7a7138082816033f854e1c010502c0612351c4e1c220502cfd15389df8020a0580c2a7
  | 7, 1, 2 => 0x1387004140181848e27828082816030a9c4e1c010502c2549b89c04b10a1182c067258702816030b054e27010502c06820a9c4e020a0282c6a03389cd6020b018562a71387206140b4080ce270e0082803031bdd10020b018562415389c040a0b01a022a71387004460b09456e56138081416030adc3836010580c2b15389c38020a4002cb87
  | 7, 1, 3 => 0x1380828070b01854e270e0502c0616231e121c010502d0815389c38020b01a0e2a71387004147a818bef060e0082816030a9c4e020a0580c291539584e90010502c067138081e140b0a054e270e1402816128a9c4e020a1182c2537b8d804140b018de2a713808ccac0a1180ce270e00828062fa31d7e02050580c241538086a140b018de2a7
  | 7, 1, 4 => 0x13a2004160332456e2701050150f0b019c4e1c010521c0615389c38147a8580c2c71387004140b30454e2701050141603351c4e1c280502c0608b89c2a020a0580c2a70105014062f89054e2751008141603045c4e020a0580d0d15389e181c010502c0671387004690a1180ce270e00828160342dcac270e00828252fb89d3c020a05a142a7
  | 7, 1, 5 => 0x13870a6140b09454e270e008341401819c4e1c010502c0665389c383d010502c0671380828460b01852e14050580c2c120a9c4e1c0b018562c15389c3849380580c2a70807004140b01854e270e0082816129f5c3802390502c061238004e1c010500c3b613a8804700b01854e1c1a9402816030a9cac270e0502c251638004e02050580c7d6
  | 7, 1, 6 => 0x1380828b6230580ce190d0501416030a9c38020a0580cbb12389c381f0105006067138502c06161bc54e02368502c06120a9cac270e124281603389d241c01050060671387004142305982e270e0502c06161e9c321c090502c0615389ce64e0b018de2a71387222140b44054e270a80828460b019c4e020b018567915389c383f0a1182c067
  | 7, 1, 7 => 0x13c6004140b01854e278b8082816030a9c4f16010502c0615389c39150a0580c2a713809d014050580ce278a0502c06898a9c4e1c280500c5f1538004e1c0100c0c2b61387004140b1900ce562587004140b019c4e02720282c2515389c38530a0580c117138708c16030ac58e27012a0da163f0a9c4e1c014482c0615389d3c020a2dd122a7
  | 7, 1, 8 => 0x138081e0a0b01822e27011981416031e9c4e1c090080c2b1539d480020a0584a2a713808e414050580ce1c010502c25120a9c4e1c010580ca408b89c28460b018586f71387004a0230580ce33011302816030a9c4e02050580d1d153c704e1c010502c067138e0040a0b01822e1c010502c068d8a9c391a010508c1603389c38028c8580c2a7
  | 7, 1, 9 => 0x138480414031bc54e7520008281603045c4e1c01050060621b89c040a0b01a402a7138081416031bc22e27011981446030a9c4e1c010500c5f3eb89d3c020a059122a71380814160326c54e561387028062f8b1c4e1c01130280303389c38140b01a3e2a75289c040a0b01822e270e0502c068f0a9c002701050060637b09c38730105006067
  | 7, 1, 10 => 0x1380814160309022e1c010508c1612891c4e02380580c6f153a9438022f1182c0671380814163501854e270e0502c06161f5cac020a0282c0612389c0414050580cbb71387004a80b1f822e270e0091606158a9c4e1c298500c5f15389c38020a3a48c25713c8c04140b01854f220e0082816128a9c4f21010282c061539a004140b018482a7
  | 7, 1, 11 => 0x138700414034a854e270e008281612b25c4e020a0580d2915389c04140b01a502a713a7804142305912e270e49c04140b019c4e1c010500c2f15389d644c0a1182c0671387004140b01876e270e00828b703351c1a020a0282c0615389c38020b01856c87138700416030ae4ce270e0082c0615c95c4e020a0580c6f92387004a81a858fc2a7
  | 7, 1, 12 => 0x138081416034c454e130e0082816980a9c4e1c01050140303389c380233050d40670987004160d8ac54f2f0e0082816030a9c4e1c014b82c0615389c040a23058d406719808280a0b01854e27968082816030a9c4e1c010502c2545389c04140b018dec8713808280a0b09454e27010511606378a9c4e02960282c0615389c38020a0580d2b7
  | 7, 1, 13 => 0xe0502c061609054e270e0082c0615acdc4e1c0105a6d1d1539584e1c280502c0670c85434140b01854e1c399382c06120a9c4e020d0282c0608b8086a14050580c2a71387004030b01856e27012b02816128a9c4e1c010502d3503389c3802541f8be2a71387005340b1a80ce27998081416030a9c4e6b990502c061539d480020a018be2a7
  | 7, 1, 14 => 0x1380828030b018dee27012b0281603045c04140b018f22415389d641c0105006067138708816218ac54f390e008281661019c0416030acde2415389e70020a0593e0671387150163f0b054e270e140281603321c4e88010580c2b15384c04140b06cde2a713808280a230584ae75200502c06160a9c6c020a0282c0615389c38020a05a6e2a7
  | 7, 1, 15 => 0x119814160309054e000e00828030309184e9e010502c896a389c38029d8580c2a7139102816219bc54e27440088c16030adc3814230580c2c12389c38020a13806067138700416128ac22e270e00828062fb25c4ecb011c02c0615389c38020a0596806713870049c030ac54e27010502c0637acdc4f3a010502c0615389d7e02050580c2a7
  | 7, 2, 0 => 0x138082c06648acdee27398289c16030a9c4f3f010580c2b15389c04140b094de1170e00814160309022e279f0082816030a9c4ebf010288c16033870045e0b01a7a2a713cf004140b01854e2748008281603231c4e02260282c0608b89ce602050580c1171387004140317d14e270e0502c06648b1c4e020a2700c6f1539584e1c298502c067
  | 7, 2, 1 => 0x13a400416030ac54e40010fc2816030a9c4e02078502c8915389c04140b094522a713870040a0b1a80ce1c011c02c06120a9c4e02050782c0608b8644e1c01050060671380814160310c22e270e0502c0616229c4e1c010502c06a038702a1a0a0580c2a71380898700b01854e190e06828460b019c4e14050580c2c15389c3802330288c067
  | 7, 2, 2 => 0x10282c063f09054e563a90004140b019c38020a22c0c2415389c2a020a0584a2a713ab02816030b054e27010282c06518a9c4e1c01094be2b15389c38020e8502c067138707e140b09454e270e0082803030edc4e02368502c061538cc38020a2dc0c2a713870a0144e01854e270e008280335019c4e1c010516e2515389e82020a0580c2a7
  | 7, 2, 3 => 0x1380808140505854e270e00950163f321c4e1c010516e0608b8004e020a02806066138702c25158b054e270e008281633819c04390a0282c0615389c7014060580c2a72b09c380254058fce27010516c16128a9c38020a0580c2464389c38020b01a842a70989c38020a00c0ce27010502c0614845c4e14051182c0616389c38020a00c0c2c7
  | 7, 2, 4 => 0x1387004663501854e270e0580c2b16045c4e1c0119828065db89d7e020b018522a713870044e0b1a80ce2709008280a030a9c4e1c010500d4515389c38020a0584a2a713808da14230580ce270e214041401819c4e1c0a0580d4415389c2a020a0580c1171380828252f9bc54e1c010502c06a18a9c4e1c01018be2b08b89c383f0a0580c117
  | 7, 2, 5 => 0x258700416030ac54e1c010502c06122cdc4e020a018be2915389c2816030b0de1170e00828030b01848e27340082816030a9c4f46010282c0615389c38020a178060671380828062f9bc22e27440082c06520a9c4e1c248580c2b15389c0470050580c2a7138081e0a0b1f854e0e010503c16030a9c4e140b094586f15389c3802500584a2a7
  | 7, 2, 6 => 0x138707e140317c54e275f870041401819d4a1c011782c2515389c0414050580cc87138700466231a80ce27015242816030a9c4e490a0580c6f153a2004140b018482a7198700414230580ce27010501491030a9c4f48010502c0615389c38020a05a8e0671387004144581914e278c0082816128a9c4e020a029160615389d6402050580c117
  | 7, 2, 7 => 0x814160309022c9e198082816448a9c4e1c010580c2b46389c04145b018be2a7258082816031bc54e1c010513806120a9c4e1c0a2dc0c2c15389d644c0a0584a2a70a80828160306c54e27010289c1603045c4e1c01051864603389c98140b01a962a71380828160352854e1c220502c43120a9c4e140b018522c15389c2a020a018be2a7
  | 7, 2, 8 => 0xe0d80414230580ce000a8682816030a9838020a0584a2408b89c380254270fc2a752870045e0b01822e274814c2816030a9e9e1c010502c061538004e02330288c066138542816030b054e1c010d428460b019c4e68010508c1603389c38062f8ac582a7138700414a701854e561380958140b019c4e02a68502c0615389c394c010502c067
  | 7, 2, 9 => 0x1387004140b1a84ae27010502c0637a31c4e9e010502c8908b84c38020a058368a713ac898140b01822e56138700416128adc38020a05837511538004e0205058d406609808280a0b06c54e273580828460b019c4e145b0580c2c15389c38027a8580c2b71387004660a1184ae1c010580cc915891c4e021f0502c0615387004140b01aa02a7
  | 7, 2, 10 => 0x2b09c04140b094dee270e0082816aa819c4e020a3d42c0637b89c38020a05aa82a71387004a80b40454e27010501416032cdc4e020a028061603389c04140b54ea42a7138700414018184ae270e0096a1603045c4e15428502c0615389c28062f8b0de2a71387004a00317c54e2744008281603325c040a0b01856241538644e02050580c117
  | 7, 2, 11 => 0x13808280a4e01854e27011f02c0637845c2627010282c0608b89c04140b018f22a74800828160309054e27010282c0616045c4e440a0282c4315388c4e1c01050060670e00828b9230580ce27010580c2b378a9c4e1c010580c2b3d389c38025405006067138081416030a422f570e0082816030a9c4e1c500580c2c15389c04140b5580c2a7
  | 7, 2, 12 => 0x13a14040a0b01822e27028501416030a9c4e9e01051125f15389d644c0a018be2a71380814160332456e27015641416030a9c4e020a0580c6f3d389c0414050584a1171387004142305aa8e330e008281603351c4e02ac0502c0615389c3873271182c0671387004140b095a8e270e008e0b7030a9c38020a094be24153a9438022f018be2a7
  | 7, 2, 13 => 0x2b09c383f0a0580ce270e009781603045c4e1c01050062103389d3c140b224582a72b09c38020a2dc0ce27010508c16031e5c38020a018be2408b89c38500b018562a713a200416128ac54e270e0f424020a019c4e02230580c2b37b89d3c020a05ab62a72b09c04140b01852e270e1382c06ad0a9c38140b0945824153a94385e0b018582a7
  | 7, 2, 14 => 0x13c8c2816030b054e190e0682816128a9c4e88010580c2b08b89c3844010500606713870cc142301858e270e14c281603231c4e1c011c02c0615389c380207858fc2a70e0502c061609022e270e00ab8140b019c4ebf010282c2515389c38020a1882c0672b09c2a020a0580ce2701178141603045cac270e0080c5f15b89c38020a00cc0067
  | 7, 2, 15 => 0x13872c8160358c54e270e008cca823019c4e020a0284a5f15389c38020a0580d6271387004e80a0584ae275f808141603045cac27010500c5f37b89c38140b1a80c2c7138700416030acfae270e008e01603585ec01c010580d5f1539584e1c0b018562c71380828160357854e270e008281603575c38490a0580c2415389ca0140b018de2a7
  | 7, 3, 0 => 0x13da004140b01854e270e00828062fb51c4e020a0580c6f3eb89c280a0b094582a7138700470230580ce270e008e4140b095c4e1c012002c061539584e140b018586f71387004140b01a4ce270e009c816b38a9c4f66010502c0615389c38530b018562a71387004140b01acae190e068281603045c4e1c09008284603389c040a0b018fc2a7
  | 7, 3, 1 => 0x13d980414230580ce27010282c0612845c38020a3d42c06123da880020a0580c2a71387004a80b26c54e27011b42816128a9c4e14050580c2c08b89c040a230580c7e713a2004062f8ac54e270e0502c0616351c4e9e011c02c8915387028062f8b0482a71380815690b01854e27298502c06378a9c38020a0580c2446389c041405018be117
  | 7, 3, 2 => 0x2b09d644c0a0580ce27010282c063c8a9cea270e00828030339d480020b018562a70e0082c061589054e27440580c2b160a9c4e1c0105006060db89c0414250580c2a713afc040a0317c54e130e0480414030a9c4e490a0282c0615395838020a0584a2472b29438022f0580ce270e008281612aedc4e1c012008c1603389c38020a01ad62a7
  | 7, 3, 3 => 0x1387004e80a018bee270e0082c0614845c4f70010502c0615389c3802b78580c2a713a2004140b01854e275f8282c06160a9c0435368502c0615392c0414050580c2a713808da140b01822e270e0082816035b9c38020a0580d6d153864381a0a018be2a7138702816035b054e27012a0141603045c4e02330580c291539584e9e010502c897
  | 7, 3, 4 => 0x13dc4040a0b01854e270e008cc1401819c4e02050580c2808b89c280a0317c582a71387004720a018bee2701050141603231c3802230580c2b12389c04a80b1f8de2a713a787e140b01854e270e009881603045c00270e00814030330004e1c01198d40660987004142305836e330e0082816128a9c04140b018de2415387004140b018487a7
  | 7, 3, 5 => 0x10508c16031bc48e27010580c7e148a9cac2701050141612b89c04140b01ae82a70e0d804140b09454eeb0e0082816030a9c4e020a0282c06b9b89c04140b01ae42a71380828f5050580ce270e008e01603351c4e88010508c1603387004350a0584a2a7139a004140b09454e330e008281603045c381a0a0580cae15389c38020b019922b7
  | 7, 3, 6 => 0xe0086a140b01822e2734008281603045c4e020a0580cc937b89c04140b01aea2a72b07004140317c48e279f8082816030a9c4e1c541402c7e1539340414050580c2a713910040a0b01822e270e0082c0615a29c4e02368500c5f15389c040a0b018562a7139ac04140b09454e270e008c61603045c4e1c220508c1621b870a0140b018482a7
  | 7, 3, 7 => 0x13a4004140b01854e27012b02c06158a9c4e020a0580c6f4538706c14270580c2a72b0702816030b048e270e0502c065d8b1c4e1c010502c06bbb89cd6020a0580c11713808280a0b018f4e36340082816030a9c4e6d0a0580c2c15389c054d0a0584a2a71380aec140b01854e1c1b008281603045c4e9e012802c0615389c0469050580c117
  | 7, 3, 8 => 0x1380958140b018f4e270e0082c06be8a9c4e020b0185279153870a6140b018482a71387092145b81854e5613afc040a0b019c661c010500c5f15389c3802be058d40671387004140b5ec54e270e0502c43bd0a9c4e1c010580c2bbcb89c040a230580c2b713870041401818fce1c010502c06121f5c4f78010502c061539584e88010580c2b7
  | 7, 3, 9 => 0x13dfc38020a0580ce1c010d428062f8a9c4e68010500c5f153a182a020a0580c2a713a400414230580ce270e008281603211c4e1c012502c0615389ca014050580c2a71387004fa0b01856e330e0502c06160a9c4e1cbf0502c0615389c38140b094582a72b064381a0a0580ce270e1cc9c16128a9c38401f8502c061538703414110580c2a7
  | 7, 3, 10 => 0x1380814160360c54e7513808141603045c4e1c016082c0615389c040a0b018361171380814c30b01854e270e0082816c0ae1c4e1c399382c0608b89c38020500c2c06713e0098140b01854e27010502c253c8a9cac270105014062fb89c040a060580c1170e0d804140317c54e270e0093a1423019d4a90011782c0615389c0416128acde2a7
  | 7, 3, 11 => 0x13808280a0b018fae27010580c2b37845cea27011c02c06153800002701028060651387028460b09458e56138501416030b1c38360a0580c2c15390004140b01b0a2a70e1cc6c4e0b01854e27440081416030a9c38350a0580c2c15389cd0140b018582a70009c0416030a422c270102b0816030a9c4e73341382c0615389cd6020a018be2a7
  | 7, 3, 12 => 0x1c012a02c7e120a9c4e1cc30502c0615389c0466050584a2a70009c38020a00c4ac270e00928460b019c4e020a0580c7908b89cd6140b018582a7
  | 8, 0, 0 => 0x1387004a80b018562a8138700414768580c2a80c87004140b018482a81387316020a0580c2a81387004140b01b142a84309c38020a0584a2a8138082816a9818de2a81387005890a0580c2a83a89d3c020a0580c2a81387004140b01b102a813870041603094562a813e1c38020a0580c2a81387004144a8580c1181387080020a0584a2a8138702816030ac582a80012c38020a0580c2a7
  | 8, 0, 1 => 0x13870049d0a0580c2a81387004147a0580c2a81380a68145b0580c2a84f0cc38020a0580c2a80009c38020a3d42c06713a7838020a0584a2a84309c38020a0580c118138700414788580c2a8138700414c60580c2a80009c38140317c582a713808281603094de2a813ac80414050580c2a8138700414500580c2a81387080020a0580c1181387004140b019702a89c89c38020a1182c068
  | 8, 0, 2 => 0x138700414230580cb88138700414c70580c2a800008280a0b018482a72b09c38020a0580c898138731a020a0580c2a80009c38020b018562a713b2c3802500580c2a813afc38020a0580c7d8138082816031bdee2a813808280a230580c2a80987004140b018482a81387004140b27c0c2a81380950140b018de2a8001584e1c010502c25713808280a270580c2a80e0082816030b0482a8
  | 8, 0, 3 => 0x13b2c38020a1182c06813871a4020a0584a2a80c89c0414050580c2a80009c04140b018de2a713e4438020a0580c2a813870e6020a0580c2a81387028950b018582a81387004140b01b202a80e21404140b018482a8c789c38020a0580c2a81387004140b6044a2a8138082816031bea42a813a7838020a0580c1185287004142f0580c2a81387004140b4d80c2a813870041a0a1182c068
  | 8, 0, 4 => 0x1391004140b018de2a809870041a0a0580c2a813808280a0b018522a81387005340a1182c0681387080140b018582a81387004140b01a022a82b09c38020a0580c2b81387004140b01a7a2a80009c3802230580c2b73a87080020a0580c2a81387004140b01b242a81387004b50a0580c2a81387088020b018562a81387150500a0580c2a81387080020a018be2a8138700414230593e068
  | 8, 0, 5 => 0x13a7838020a018be2a813872c8020a0580c2a8138700414ca0580c2a813a8838020a0584a2a813870044c0a1182c0685f87004140b018482a80009c38500a0580c2a70989c38020a0580c8a80009c0414230580c6f713870e6020a1182c06813808f8140b018de2a81387004140b01aa22a80989c0414050580c2a81387004140b01b262a84309c38140b018582a813808280a0b018582a8
  | 8, 0, 6 => 0x3a89c38020b018562a81387004160306c562a813808285e050580c2a81387004145e0580c2a8138700414050580c2a8138700414c0818be2a8b509c38020a0580c2a8001584e1c0a0580c2c713a8838020a0580c11813a7838140b018582a813a140414050580c2a8b009c38020b018562a8138700414230580c4381387004140b01ab42a8001584e1c010500c5f71387005950a0580c2a8
  | 8, 0, 7 => 0x1380828160306cde2a813c5004140b018de2a81387004140b01b2e2a813afc0414050580c2a80e00950140b018482a813871a4140b018582a81387004ac0a0580c2a813a7804140b019122a82b09c38020a2542c06813e5838020a0580c2a8138702816c0818582a813a2004140b018562a80009c38530a0580c2a70e008281603094482a813871a4020a018be2a81387004140b01a602a8
  | 8, 0, 8 => 0xc89c2a020a0580c2a85289c38020a0584a2a82b2184e1c010502c0681387004660b018562a81387004e40a0584a2a82b09c3840010502c068138733a020a0580c2a813e7038020a0580c2a81387004140b01b362a813e6838020a0580c2a813ac838020a0580c2a8138700414051182c0680e008281603093322a8138700414800580c2a83a89c04140b018de2a813e6038020a0580c2a8
  | 8, 0, 9 => 0x2b09d3c1c010502c0681387004140b094482a85289c38020a0580c11813808280a0b0184a2a813808cc140b018de2a81387004660a0580c7a80009c380254058fc2a713ac838020a1182c068138700414801182c0681387004140b094de2a8138733c020a0580c2a81387004140b01a3a2a813a8838140b018582a8001d480020a0580c2a70007004140b018482a713a783802380580c2a8
  | 8, 0, 10 => 0x1387004140b018481181387004140b1a80c2a80e008281603093442a81387242020a0580c2a8000700414230580c247138095014050580c2a81387004140b01a402a81387004140b018de1181387004660a1180c2a80e11004140b018482a81387004140b01b422a81387004140b01b402a80c89c38020a0580c2a8138700414271182c0681387004140b01b3e2a81387004140b019362a8
  | 8, 0, 11 => 0x1387005690b018562a81387004140b01b4c2a8d289c38020a0580c2a813808280a0b018502a8138082816031f8de2a80009c0414050580c2a7138702a020a0580c2a80c89c38020a1182c068138700414960580c2a80989c38020a0580c2a8138700414620580c2a80009c38020a0580cc971387004140b018522a813e9038020a0580c2a81387346020a0580c2a8138700416031f8562a8
  | 8, 0, 12 => 0x989c38020a1182c068138700414230580c2c8138700414318580c2a85289c38140b018582a81387004140b01a622a81387004140b019a02a81387004140317cde2a81387354020a0580c2a813870041a0a0584a2a813870041423058d4068138700414d48580c2a8d409c38020a0580c2a81387004145b0580c2a85289c38020a018be2a81387004ab0a0580c2a81387004140b01b4e2a8
  | 8, 0, 13 => 0x138700414748580c2a80009c38020b094562a73a87004140b018482a8138702816030b0de2a813808d214050580c2a813870041a0a0580c1180009c0414051182c06713b2c38020a0584a2a81387004140317c482a81387004140b01b0a2a82b09d441c010502c068d609c38020a0580c2a8139100414050580c2a81387266020a0580c2a81387005ab0a0580c2a80009c04ac0a0580c2a7
  | 8, 0, 14 => 0x1387004e80a0580c2a813808281603224de2a8d789c38020a0580c2a813870044c0a0584a2a81387004142f1182c0680009c04140b094de2a713870e6020a0584a2a80009c38020b01856117d709c38020a0580c2a81387004140b019b82a813afc38020a0580c2a8138082816031bcf22a81387005ad0a0580c2a81387005340a0584a2a813870041603224562a8138702816030b0482a8
  | 8, 0, 15 => 0x1387004140b019b62a8139ccd0020a0580c2a813afc38020a1182c0681387004720a0580c2a813870044c0a0580c11813870041a0a018be2a80009c04140b018de11713870e6020a0580c118138702816030b3102a81387004140b54c0c2a813a7838020a059122a813ac8384c0a0580c2a81387004140b10c4a2a8d889c38020b018562a80e008cc140b018482a81380829b00b018de2a8
  | 8, 1, 0 => 0x9c383f0a0580c2a72b2944e1c010502c068138082816030acde2a813b2c38020a018be2a81380829b3050580c2a8d889c38d2010502c068d889c04140b018de2a80009c04140b018522a71387004140b018861181387004140b0184a2a83a89c0414050580c2a813808280a0b018362a813870e614270580c2a80e1cc6c020a0580c2a81387364020a0580c2a813808280a060580c2a8
  | 8, 1, 1 => 0x1387004fb0a0580c2a80e0082816031f8482a80009c04145b0580c2a7db09c38020a0580c2a81387005340a018be2a82b09c38020a0580c6f813b2c38140b018582a81387004140b019462a81387004140b01b322a84307080020a0580c2a81387004140b019762a8138702816030b36a2a813ed038020a0580c2a80009c2a020a0580c2a71387004a80a0580c2a80009c38020317c562a7
  | 8, 1, 2 => 0x1387004140b018502a813ee038020a0580c2a81387004a80a1182c06813a7838490a0580c2a813a893c020a0580c2a81387268140b018582a813870044c0a018be2a80009c04140317cde2a713870e6020a018be2a813808cc14050580c2a82b09c38020a0580c2481387004140b01aa42a8db89c38020a0580c2a8138700414230580c2580009c3816030ac582a7138700414050584a2a8
  | 8, 1, 3 => 0x1387088020a0580c2a8138082816031be262a81387004140b01b742a813a2038020b018562a8138700414380580c2a813808ccac0a0580c2a813ac838020a0584a2a81387004140b01a962a81387004950b018562a81387004140b01b722a80009c2816030b0de2a70009c3802500580c2a71387004140310cbe2a813870e6140b018582a8138700414050580c118138700414230580cbb8
  | 8, 1, 4 => 0x13808280a0b018fc2a80029438022f0580c2a71387004142305a0406813ac838020a0580c1181387004140b01b782a81387004140b01b442a81387004690a0580c2a81380828950b018de2a8138700414230584a2a81387376020a0580c2a8138710a4c0a0580c2a813afc3802050580c2a8138700414270584a2a813870047c0a0580c2a81387080020b018562a813d1838020a0580c2a8
  | 8, 1, 5 => 0x138700416030ad482a84309c04140b018de2a80007004140b018481171387088020a1182c06813870041405018be2a8138700414270580c118138737a020a0580c2a81390004140b018de2a80009d3c020a059122a70009d644c0a0580c2a71387222020a0580c2a80e008281603224482a8138700414408580c2a82b09c38020d0502c0680007004140b094482a74309c38020b018562a8
  | 8, 1, 6 => 0xe009c38020a0580c2a80e0082816030ac482a80c89c38020a0580c118d887004140b018482a80009c38020a058d4067df89c38020a0580c2a80709c0414050580c2a813870280a0b018582a8001584e1c010580c2b7138737c020a0580c2a8b009c38020a0580c2a813b8c38020a0580c2a80009c3802330508c06713a7838020b018562a80c89c38020a0584a2a83a89c383f0a0580c2a8
  | 8, 1, 7 => 0x1387004140b6984a2a813871a4020b018562a80009c0414050584a2a75289d20020a0580c2a83a89c38020a0580c2a82b09c3802260502c0681387004140b01af42a813870046d0a0580c2a81387228020a0580c2a8001584e020a0580c6f72b09c3873010502c0680989c38020a0584a2a8138700416c0818562a81387004140b094582a813ac838020a018be2a813a7804140b018de2a8
  | 8, 1, 8 => 0x138700414230580c1b813b4804140b018de2a81387028460b018582a80009c0414050580c1171387004142305984068138082816c0818de2a80989c38020a0580c1180007004140317c482a7138710a020a0584a2a81387004140b018581182b09c38020a0580c43813808280a0b019122a813870041427018be2a813870057c0a0580c2a813ac838140b018582a8138700414d98580c2a8
  | 8, 1, 9 => 0x13ce038020a0580c2a80c89c38020a018be2a813870057c0a1182c068d889c0414050580c2a813a8838020b018562a8138710a020a0580c1180009d10020b018562a78489c38020a0580c2a81387004140b01b842a81387004140b019922b81387004142f0584a2a81387005590a0580c2a81387004140b019fa2a8000702816030b0482a71387004140b01b822a83a89c38020a1182c068
  | 8, 1, 10 => 0x2b09c38020a0282c0684309c3885010500c2a800064381a0a0580c2a70e00828950b018482a813afc38020a0584a2a813870d0020a0580c2a80c89c38140b018582a81387004142f0580c11813870e6020a0580cb3813f1038020a0580c2a80009d7e02050580c2a713808280a0b018562a8138710a14270580c2a8e189c38020a0580c2a80c87004140b018362a8138700414748584a2a8
  | 8, 1, 11 => 0xc89c38850a0580c2a813afc38020a0580c1181387004140b0195c2a81387004140b019ce2a813a7996020a0580c2a80009c041405018be2a713900044c0a0580c2a80009c3802740502c06713ce038020a1182c0680987004140b018362a80989c38020a018be2a8139ac38020a0580c2a81387004140317c582a81387004140b01a142a8138738a020a0580c2a813a8804140b018de2a8
  | 8, 1, 12 => 0x138700414b48580c2a82b09c38020a1382c06813a78044c0a0580c2a8e389c38020a0580c2a81387004142f018be2a81387088140b018862a8138710a140b018582a85289c38020a0580c8c82b09d641c010502c0680009c280a0b018582a70009c3802390502c0674307004140b018482a81387004140b018fc2a80989c38140b018582a813809506d0a0580c2a8e309c38020a0580c2a8
  | 8, 1, 13 => 0xe008281603093902a8138700416030acde2a813afc38020a018be2a81387004140b0184a11813870285e0b018582a80709c38020a0580c2a8138700414230580c7e85289c38020b018562a80015838020a0580c2471387206020a0580c2a80009c38020a0580cbb713808280a4a8580c2a81387004140b01ace2a81387004a80a0584a2a80009c046d0a0580c2a74f07004140b018482a8
  | 8, 1, 14 => 0x13f2438020a0580c2a80e34804140b018482a81387206020a1182c068000cc38020a0580c2a74309c0414050580c2a813afc38140b018582a80009c38020a0584a2a7138700416030ac482a82b0644e1c010502c0680e00950350a0580c2a85289c04140b018de2a80e0082816c0818482a8138700414110580c2a81387004a80a0580c118139000414050580c2a81387004140b018f22a8
  | 8, 1, 15 => 0x706c020a0580c2a713dc438020a0580c2a813870041403094be2a81387088020a0584a2a80007004350a0580c2a70009cd0020a0580c2a713870041603324562a813a780414050580c2a82b04c4e1c010502c0680989c38020a22c0c2a82b09c38020a0580c2c8138082816031bc482a81387004140b01b942a8138700466050580c2a8138700414d80580c2a81387004140b019122a8
  | 8, 2, 0 => 0x13808280a0b6040c2a813870041a0b018562a81387088020a0580c1181387004140b01b982a81387222020a0584a2a81387004140b018562a82b09c3885010502c0681387004a80a018be2a813870281603094582a81387004140b01b962a8138700414230580c8985107004140b018482a80009cd6020a0580c2a70009c38020a1182c2577c09c04140b018de2a8001584e020a0282c067
  | 8, 2, 1 => 0x1387004140b01ba02a81387004140b019c42a8138700414230580c2b85289c38530a0580c2a81380834140b018de2a813e0038020a0580c2a813b2c38020b018562a8d889c38020a1182c068138739e020a0580c2a813b8c38020a0584a2a813b480414050580c2a82b09c38020a1782c06813870040a0b018fc2a81387150140b018582a81387004140b01b9c2a8138700414e68580c2a8
  | 8, 2, 2 => 0x13870044c0b018562a80009c0416030acde2a713870e6020b018562a81387088020a018be2a813a880414050580c2a83a89c38020a0584a2a813b2c38d2010502c0681387004140b06c4a2a813b2c04140b018de2a813f4838020a0580c2a80009c38140b018582a71387005340b018562a82b09d7e1c010502c0680009c3873270580c2a713873a2020a0580c2a81387004169b018562a8
  | 8, 2, 3 => 0x4e1c01050060661380898140b018de2a8139cc04140b018de2a813a2038020a0580c2a80009c3814230580c2c7138700414c20580c2a81387004140b01b062a83a89c38020a0580c1185287004140b018482a81387004160310c562a81387004140b018361181387088140b018582a8138700414618580c2a81380a68140b018de2a8138702816030b3742a80009c04140b018f22a7
  | 8, 2, 4 => 0x1387004140b01bac2a80009c3812010500c2a72b09c3802540502c0680009c3802050580c117ea89c38020a0580c2a8138710a440a0580c2a81380828160310cde2a813872c8020b018562a80e008281603093a82a813f4c38020a0580c2a81387004660a0584a2a88489c38020a0584a2a813a7838020a2dc0c2a82b09c38020a0580c2580e0082816031bc482a80009c0466050580c2a7
  | 8, 2, 5 => 0x138081e14050580c2a813a7838020a0580c2a83a89c38020a018be2a81387004140b019482a81387004140306cbe2a81387080020a1182c06813870040a0b018562a813873b0020a0580c2a8138e00414050580c2a8138700414eb8580c2a81387004660a0580c1180009c3802380580c2a7138700416030aebe2a81387004a80a0580cc881380828160364cde2a85912c38020a0580c2a8
  | 8, 2, 6 => 0x2b09c3844010502c06813a7838020a1182c06813808280a0b018482a81387004a80a058fc2a813ac838020b018562a81387004140b096202a81387120020a0580c2a80ca1838020a0580c2a81387005d90a0580c2a813808280a0b018de2a81387004140b01b902a83a89c38140b018582a81387004140b1f84a2a81387028160306c582a80009c040a0b018fc2a75289c0414050580c2a8
  | 8, 2, 7 => 0x9c38020a00c2c0671387004142305b02068138700416030ae3a2a81387004a80a2700c2a813870cc140b018582a8000700416030ac482a713ac804140b018de2a8138702816030b3842a84304c38020a0580c2a81387004460b018562a86587004140b018482a8ed09c38020a0580c2a813870044e0b018562a80004c38020a058362a71387004140b096ce2a81387004140b018fc118
  | 8, 2, 8 => 0x138083414050580c2a81387004140b2244a2a80009c38440a058862a70e00898140b018482a80c89c38020b018562a81387024020a0580c2a8000082816031bc482a70e1cc04140b018482a8138700466540580c2a8138700414ee0580c2a813871a4020a1182c0681380828460b018de2a80009d10020a0580c2a713808284e0b018de2a80e00a68140b018482a813873b6020a0580c2a8
  | 8, 2, 9 => 0x13b2c0414050580c2a813b6838020a0580c2a81387004140b01912118138702816031f8582a8138700416030ac582a82b1d44e1c010502c0682b09c38020a0580c1b80c89c04140b018de2a8138700416030aec62a80009c38020b019922b70009c38020a0584a1170e00828160310c482a8000004e02050580c116138700414031f8be2a84307004142f0580c2a81387004140b01bba2a8
  | 8, 2, 10 => 0x138089814050580c2a8139cc0414050580c2a80989c04140b018de2a8138710a020b018562a8138082816030b0de2a81380a6814050580c2a81387004a80b018fc2a81387004140b094562a813873c2020a0580c2a813873c0020a0580c2a813873be020a0580c2a813a7838020a0580cd48ef09c38020a0580c2a80009c040a0b018562a7d889c38020a0584a2a80989c38020b018562a8
  | 8, 2, 11 => 0x13870041403224be2a81387004140b095c42a813808280a0f0580c2a85289c38020a0580c2a813808280a0b018862a813a1404140b018de2a81387004140b01bc42a813870040f0a0580c2a80009c38020a094be2a71387004e40a0580c2a813870045e0b018562a80e008280a0b018482a82b09c3802330502c0681387004140b018561181387070020a0580c2a80009d20020a0580c2a7
  | 8, 2, 12 => 0x7c09c38020a0580c2a8d889c38020a018be2a80009c38140b018581175289c38020a1182c0681387004140b01bca2a85907004140b018482a813870281603224582a80009c38020a018be11713afc38020b018562a813f9038020a0580c2a813808285e0b018de2a81387004140b018de2a81387004140b01ab62a80009c38140b094582a71387004140b096102a8f189c38020a0580c2a8
  | 8, 2, 13 => 0x138700414230580c2481387004140b019922a8d889c38140b018582a89c89c38020a0580c2a8138700414230580c6f8f309c38020a0580c2a81387004140317c562a80009c38490a0580c2a70e00828460b018482a813afc04140b018de2a80e008284e0b018482a82b09c38020a0580c7e81387004144a8584a2a8
  | 9, 0, 0 => 0x989c38020a0580c2a81387004140b018582a80c89c38020a0580c2a80007004140b018482a7138700414230580c2a8138700414270580c2a813ac838020a0580c2a8138700414050580c2a81387004140b018862a813870044c0a0580c2a80009c04140b018de2a713870e6020a0580c2a81387005340a0580c2a80009c38020b018562a713b2c38020a0580c2a813870041a0a0580c2a8
  | 9, 0, 1 => 0x9c38020a0580c1171387004140b019122a80009c38020a0584a2a71387004140b018fc2a81387004660a0580c2a83a89c38020a0580c2a81387004140b018362a80009c38020a1182c0671387088020a0580c2a80009c38020a0580c2a71387004a80a0580c2a81387004140b0184a2a813afc38020a0580c2a81387004142f0580c2a8138710a020a0580c2a80009c0414050580c2a7
  | 9, 0, 2 => 0x1387004140b018482a81387004140b018de2a85289c38020a0580c2a813a8838020a0580c2a813871a4020a0580c2a81387004140b6040c2a8001584e1c010502c06713a7838020a0580c2a84309c38020a0580c2a81387080020a0580c2a81387004144a8580c2a80009c38140b018582a70009c38020a018be2a71387004140b018562a8d889c38020a0580c2a8
  | 10, 0, 0 => 0x9c38020a0580c2a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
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
  | 0, 0 => 0xa968a09761400afe2880972914015e5d7de27affd7875dfde3dbefff23f04b521480f48bf12b5293503fffffdeb7afffffffffdebdbeffedfefbdffff7fcb772edcbd7caffc8fc13f487f83d22fc4bf4a7fe0ffffffb7f5480fffffffb7f93503b7fbed6b7adff2ddcbb52b5b2bf
  | 0, 1 => 0xfffffffffffffffffffffffffffffffffedfd5203ffffffedfe4d40fb7fa42240080ffebf922200210280a0025485002920a00254a4500ffffffff61fe0fffffffff29ff82a5a2825fd5002bf8a2025fe450057975f789ebff5e1d77f68d6ebffffffffffffffffffffffaf5faff
  | 0, 2 => 0x45965b589eb7f4a1526d48d6caff32cb272e2e4d709dcb372e5e2b7ffe8a0ff61400fffe880ff291402a5f3ca5fd796abf8f3e25fe7f1cffffff7adebfffffffff7af6fbfffaff37ae2e6d7dbfff7fae5eaf7a97cf297f5e5a090002000404023fffffccb50203ffffffccbc0c40
  | 0, 3 => 0xfffffffffffffffffffffffffffea5a2800900002bf8a2000800000fb7ff6b7f5edafd8bf3220406123ffa283fffd003fffa203fffc50057975f20000805e1d77f20002103c8fc108000203d22fc488000840ffffffff61fe0fffffffff29ff83fffffc89002037dfdffc8800840
  | 0, 4 => 0xffffff2240080fffffff22002103defd7ff6ffffffa7fdfff7fffffa868a08761400a1e28808709040000000376ffdfc000000377ff7bfffffffffffffffffffffebd7ebfea5f3ca5d87902bf8f3e25ca7f00edfefb0240000cb772ed02000003fffffffd87f83fffffffac07ae0
  | 0, 5 => 0x14032147464a090002014685423b7fbef7fffdff2ddcbb72f5f2bfedfefbdffff7fcb772edcbd7cafc3703ec0b7807c2dd03b40b5801f56830d680a1a5501c3076806038fffffffffffffc2400080010100856975f680abff501d77f6806ebfc0400004250000380000043c0400
  | 0, 6 => 0xa968a097f5400afe288097f91403edffd88900203ffaffe88800840ffffff2240080fffffff22002103b7a2837ffd003bfda2037ffc500ffffff2240080fffffff22002103b7fbef7fffdffbfdfbf72f5fabf00175f009ebff000177f00d6ebffb7fbef7fffdffbfdebb77fff7bf
  | 0, 7 => 0xf23f04fd21480f48bf12fd293503ffa282dfd5003fffa202dfe4500ffffffffffffffffffffebd7ebffb7fbef7fffdff2ddcbb52b5b2bf12010420000803488d123428350380f8037487d83000c80324072a0ffffff2240080fffffff22002103edfe93ffd7f83ffafe4bffe7fe0
  | 0, 8 => 0x57975f789ebff5e1d77f78f6fbfffffffffffffff2ddcbb72f5f2bffffffffffffffcb772edcbd7caffdefd7ff6ffffffa7fdfff7fffff5217047800be054097127820fb83fffffdeb7afffffffffdab5baffedfefbdffff7feff7aeddfffdeffffa2808900003fffa2008800000
  | 0, 9 => 0xfffffffffffffdf7f7fffbf7fbfe80f0025487902920f04254a7f00ffffffb761480fffffffb7293503c8a003f485003d22a003f4a4500ffffa42240080fffff9222002102a5f3ca5fd5002bf8f3e25fe4d00f23f04fd21fe0f48bf12fd29ff83b7fbef7fffdff2ddcbb72f5f2bf
  | 0, 10 => 0xedfefbdbdfb7fcb772edcbd7cafc0000000000003dbfff7ffefeff7f7bf5ffdbfffffe9ff7ffdffffffb7fbef7fffdff2ddcbb72f5f2bff23f04b521ec0f48bf12b529fd02a5f3ca5fd796abf8e3a25fe771cedfefbdffff7fcb772edcbd7caffc8fc13f487f83d22fc4bf4a7fe0
  | 0, 11 => 0x334d3634746ca3d88d3234687522a5f3c80900002bf8f3e00800800edfefbdffff7fcb772edcbd7caffb7fbef7fffdffbfdebb77fff7bfa968a097f54008b6208083d10003b7fbef7fffdff2ddcbb72f5f2bff23f04fd21fe0f48bf12fd29ff83fffffc8900203ffffffc8800840
  | 0, 12 => 0xfffffffffffffcb772edcbd7caffb7fbef7fffdffbfdfbf77ffffbfffe8a0ffff400fffe880ffff1403fffffdeb7afff2ddcbb52b5b2bfa97ca097f5e40afe3c9097f9fc02a5f3ca5fd796ab60a08255a5508a97cf297f5e5aafe3cf897f97423b7a2837ffd0032dd82032f5c000
  | 0, 13 => 0x175f0000bff000177f0000ebfc00016f76ffdfc00001b777ff7bfffe8a0ffff400fffe880ffff1403fffbefffffdfffffebb7ffff7bfffffffffff480fffffffffff3502a5f3ca5fd796a2d8c3a20f4721cedfae9dfffd35eff7acddfff9edfeda283ffd5003ffaa203ffe4500
  | 0, 14 => 0xf23f04209e09ff48bf1220d6217ffffbefffffdff2ddcbb72f5f2bfffffffffff480fffffffffff3503fff3cbffff96824000800101008fb7ff6fff5ffaffebffafff9fff3ffffffffffffff62a083f5a5508fb7ff6b7f5eda090002000404022a5f3ca5fd796abf8f3e25fe7f1c
  | 0, 15 => 0x114521094a5a0e0147810f0f870045148425296838051e043c3e1cfffcf2ffffe5a090002000404022a5fffe5fd7ffebf8fffe5fe7ffffebfcd2200080f6fffdf22002103b7fbef7fffdfc240008001010080014520000a5a00014780000e872a5f3ca5fd796abf8a2825fe5508
  | 1, 0 => 0xfffefbfffff7f090002000404023ffffffaf2e6d7fffffffae5eaf7febfcdffabff5f6fffdfffbfffdd5a0c35a028695d273c5df0b8de35a57a47a40be055697927a20fb83fff3cbffff96824000800101008a97cf297f5400afe3cf897f93402a5f3ca5fd796abf8e3a25fe771c
  | 1, 1 => 0xa97cf24a4a125afe3cf84a06228ea5f3ca5fd796ab60f0c00101808f23f04e9019a0f48bf12e901ab83fffffedfd7b6824000800101008ccb2c94a8a935c2772cd4a968adffffffdeb7affc24000800101008578000789e0005e1c00078f61003ffaeb7fffd697fffae1ffffc5e3
  | 1, 2 => 0xa97cf212d4a5a09000200040402292f02654af916925f05654bff03dfb7dffb9fbffde7f7fffbf7fbfea5f3ca5fd796abf8f3e25fe7f1ca97cf297f5e5a090002000404023fffbefffffdfffffebb7ffff7bfccb2c9cb8b935c2772cdcb978adfffa282dfd5003fffa202dfe4500
  | 1, 3 => 0xffe8a0ffff400cb76080cbd70003fffffffffffffffffffffffffffecbec9dfabf75e6f7edddfbffedf32cb272e2e4d709dcb372e5e2b745965b589eb7f4e1567d58f6fafd5e5d7e94852017875dfe9424940fb7cf2fff5e5afd8a820fd695422a5f3ca5fd796abf8e3a25fe771c
  | 1, 4 => 0xa96bad97f55a5afe2b8797f9178fffa2808902dfffffa20088032bfffffffb7f5edafffffffb7f9fd715a0001a0280014070001a0180001201042000080100810220000103ffeba7ffff4d7fffeb37fffe7b7a97cf297f5e5aafe28a097f95422a5f3ca5fd796abf8a2825fe5508
  | 1, 5 => 0xecbac9dfabd35e6f7acddfbf9edc000000027807c0000000035801ffffcf2b7f5e5a090002000404023b7a2837ffd003bfda2037ffc500ffe8a0ffff400fd8a800fd691402a1fffe1d87ffe878fffe1c27bffffffffffffffffd8bf32fd697523fffffffffffffffffffffffffff
  | 1, 6 => 0xccb2c9cb8b935c2772cdcb978adfffa283fffd002bf8a2025fe4500ffffffb7f5edafffffffb7f9fd73fff3cbffff96b2ddc3a32f5f21cfb7ff6fff5ffa090002000404023fffe93fffff83ffffe4bfffffe0ffe8a0ffff400eff6880dfff1403fbaeb7bdad697c7fae1fbc3c1e3
  | 1, 7 => 0xfffcf2ffffe5affffcf8fffffc715a5149a02a96940751e1a01ba1c0dc0fb02deb7f0b740ed02d6cafea5e3825fd7042bf8e3225fe671400000000000003488d1234283503b7fbef7fffdffbfdfbf77ffffbfffffff2240080df7f7ff220021015e5d7de27affd28549b5235b2bf
  | 1, 8 => 0xfffffffffffffa982820854944215e0001e2780017870001e3d8400fb7cf2fff5e5a090002000404022a0f3025e879429b8f3625ee7f14cdb6dbdb9fb7fce776fddbf7fafffffffc89002032ddcbb4080000057975f789ebff5e1d77f68d6ebffc8a16ff48507fd22a1b7f4a451f
  | 1, 9 => 0xa97cf297f5e5aafe3cf897f9fc73ffa282dd85003fffa202dca4500fffffffffffffffffaedffffdefea5f3ca5fd796abf8f3e25fe7f1cffffffffffffffffe8a0ffff5423ffffffffffffd6470081a119008fffffffffffff591c327684643afffffffffffffc24000800101008
  | 1, 10 => 0xffebadffff480fffeb87ffff1503ffa283fffd07ffffa203fffc51fffe8a0ffff400fffe880ffff1403ffffffffffffc24000800101008a97cf297f5e5aafe3cf897f97423ffffffffffffff62fccbf5a7fe8ecbac9cfabd35e2f7acdcf9f8edd5e5d7de27affd7870081e3d9408
  | 1, 11 => 0xccb2c9cfabd35c2772cdcf9f8edc005d7c0002f800005dfc0003ae0ccb2c9cb8b935e6f7edddfbfbedc000000000000000000000000000a87fff8761fffa1e3fff8709effffff3cadfd796bffff3e2dfe7f1cffe8a0ffff400fffe880ffff14000000000000003dbfff7edee6f54
  | 1, 12 => 0x2a5f3ca5fd796abf8f3e25fe7f1c0000000000000e6f7edddfbfbedea5f3ca5fd796abf8f3e25fe7f1cffe8a0ffff400fffe880ffff1402a1a2821d85002878a2021c2410056830d680a1a5501c00068060003ffa283fffd003ffaa203ffe4500
  | 1, 13 => 0xffe8a0ffff400fffe880ffff1403c8fc13f487fffd22fc4bf4a7fffa97cf212d4a5aafe3cf812f0f873e9fe908900203d7afe488800840ffffff22de09ffffffff22d6217fffffffffffffffffebb7ffff7bfecfae9cfebd35e3f7acdcf9f8edfffffffffffffff62fcc88101848
  | 1, 14 => 0x175f0000080000177f00002103ffa283ffd5003fffa203ffe45000000000000000a6e3cd897b9bc5224d34a4e5696a398d3e24fc7e1c00165b0000b7f000167d0000eaffffae93fffd683fffae0bfffc5e0a97cf297f5e5aad83c309569fc23ffa283fffd497fffa203fffc5a3
  | 1, 15 => 0x2480c1014283400005d7c0002ffc0005dfc0003aff56974d788abf5561d75f78b6fbdfffa283fffd003fffa202dfe4500edfefbcbcb935eff7efdcb97aadffffffffffffff6dfcfbfaf5f2fffffffffffffff09140250046402ffffffc8902fffffffffc8803aff
  | 2, 0 => 0x56830d680a1a5501c3076806038ffffffc8928217ffffffc8818843ffe8a0ffff400fffe880ffff14000000000002dfc000000000032bfffffffffffffffffffffffffffffc8fc13f487f83000c80324072a0feebadef6b5a5f1feb87ef0f078ffffffffffffff7dfdfffefdfeff
  | 2, 1 => 0xfffffffffffffad828209569542332cb272e2e4d709dcb372e5e2b712175f2000bff100977f2000ebfc0000000000003dbfff7ffefeff7000000000000002740cddfbf9edd5e4925e27a4d57874935e3da6b7ffffffa761480fffffffa7092502a1a2800900002878a2000800000
  | 2, 2 => 0xffffffffffdb5fffffffffffbfdfffa283fffd003fffa203fda4500f23f04fd21fe0f48bf12fd29ff83c8fd7ff487fffd22fdfff4a7fff0017040000be000017120000eb82a5f3ca5fd796abf8f2c25fe7f08fa7fa4ff61fe0f5ebf92ff29ff8280a0021485002820a0021424100
  | 2, 3 => 0xdc0fb02de01f0b740ed02d6007c3703ec0b7807c2dd03b40b5801f56830d680a1a5501c3076806038c0000000000003dbfff7deadaef7000000ddb5f7a0000000ddf9def3fffffc8900203ffffffc8800840a97cf297f5e5aafe3cf897f9fc73e9a283fd85003d7aa203fca4500
  | 2, 4 => 0xffffffffffffffffe8a0ffff5423ffffffffffffd6470c9da1190ebfffffffffffff591c32720404122a5fffe5fd7ffc24000800101008ffe8fbffff41ffffe8edffff147ffffffe9d85203ffffffe9c24940fb7ff6b7f5edaffebffab7f9fd70000c3400006940000c1c00000e3
  | 2, 5 => 0xffffff224009ffffffff2200217ea5f3ca5fd796abf8f3e25da7f08ffe9a4ffff480fffe982ffff1502a5f3ca5fd796abf8f3e00901808fffffffffffff090002000404020cd34d8d1d1b28f6234c8d1a1d480017560000bfa000177a0000ebf0005d7c0002b680005dfc0003a5c
  | 2, 6 => 0x57975f789ebff5e1d77f78f6fbfd5e5d7de27affd7875dfde3dbeffffffffb7f5edacb772ed83d1c873ffffffffffffebf8f3e25fe7f1cfb7cf2fff5e5affebcf8fff9fc73c8fc13f485203d22fc4bf4a4d40a97cf297f5e5a0f0147810f0f8715e5d7da22a6d57875dfda25aaf7
  | 2, 7 => 0xffebadffff5a5fffeb87ffff178fffa283fffd003fffa203fffc500000000480a12500000004806028feda282dfd5003ffaa202dfe4500a97cf297f5e5aafe3cf897f9fc73ffa283fffd003fffae1ffffc5e3ffffffffffffffffffffebd7ebffffffffffffffffffebb7ffff7bf
  | 2, 8 => 0xfb7ff6fff5ffacb632e8cbd1caf3fffbefffffdffffffbf7fffffbf334d3634746ca3d88d32346875203703ec0b500682dd03b40b4001c000000ddbff7f0000000ddffdefd5a0c35a0286954075d7da01aaf7ffe8a0ffff400fffe880ffff1403ffffffffffffc240008121190ab
  | 2, 9 => 0xffffff2240080fffffff2200210332cb272e2e4d709dcb372e5e2b7a968a097f5400afe288097f914000000000000003dbaff6bfee6ff400005b000001f000006d0000007c005d7c0002ffc00051e00003a1cfb68a0fff5400ffea880fff91403ffa2a7fffd017fffa217fffc503
  | 2, 10 => 0xffffff2240080fffffff220021015e5d7c8002ffd7875dfc8003afffffffffffffffcb772edcbd7cafd5e5d7de27affd7875dfde3dbeff57975f789ebff5e1d77f78f6fbfc005d7c0002ffc0005dfc0003aff000000852140000000008509040000000376ffd80000000377ff7a0
  | 2, 11 => 0x56830d2000080501c30720000100005d7c0002ffc0005dfc0003aff000000000000002757df0296abdc0000000000003dbfff7ffefeff757975f789e0805e1d77f78f63100120024002801400500140018003fffcf2ffffe5affffcf8fffffc73ffa283fffd003fffa203fffc500
  | 2, 12 => 0xa868a08761400a1e288087090403ffa283fffd003fffa203fffc500fffffffffffff090002000404023dafc37f4aff97d27fc5ff4bffe352030468001a0500830268000383ffffffffffffc2400c9c01010eba97cf297f5e5a090002000404023fffffda928697ffffffda8188e3
  | 2, 13 => 0xa97cf297f5e5aafe3fff97f9ffffffffffffffffc24000821525108000000ddbff7f0000000ddffdefc3703ec0b780002dd03b40b58000334d3630542ca3d88d3230607123fffffffd85203ffffffffca4d40deb3cdeb8b9b5d27f3cfeb978bdfffa283ffad003fffa203fefc500
  | 2, 14 => 0xfffffffffffff190812220404123ffa283fffd003fffa203fffc50000175f480abff000177f4806ebfc005d7c0002ffd4075dfda01bafffffffffffffff090002000404020125d7c002affc0055dfc001bafffffcf2ffffe5affffcf8fffffc73fffffffffffffffffffffffdd48
  | 2, 15 => 0xf6ffcd8ffbfbc53c8fc13f4aff97d22fc4bf4bffe356830d680a1a5501c3076806038ffffffffffffffbfdfbf77ffffbf57975f789ebff5e1d77f78f6fbfc210280090000005802000800000fffffffffffff5908322684043a3eda283fd85003ffaa203fca4500
  | 3, 0 => 0xffffa4fffffe0fffff92ffffff83c8fc13f487f83d22fc4bf4a7fe00000000000b7f00000000000cafe84f14a56d796aba0f1e257e7f1c579452789ea5a5e1d47878f6f872a5f3ca5fd796abf8f3e25fe7f1cfffffffffffff5f1d77f78f6fbfffffe93fd87f83ffffe4bfca7fe0
  | 3, 1 => 0xfffffffbdfbffffffffffbf7fbff7ecb27ee7e4d779fcb37efde6b7ffffffffffffffffffffffffffff7adf37ee2efd759fdf7feedfef7f7bf5ffdbfffffe9ff7ffdfffffc0014580000b2800014c80001848ffffff7adebfffffffff7af6fbfc16016c027807c28501b4035801f
  | 3, 2 => 0x5317567894bfa5e0977a78f0fbf3fff283ffff903ffff243fffff00f7bf5ffdbfffffe9ff7ffdfffffea5f3ca0f06042bf8f3e20e46a14fffffffffffff090177f0040ebfc0000000000002838a2021c24100ffffedffffff5fffffdfffffffdc00000000000000005d7c0002af7
  | 3, 3 => 0x579704789ebe05e1d71278f6fb83dea003f6fd003fa7a003f7fc500febac9ffabd35f6ffacdffbf9edffffffffffffffffffffffffffff000000143464a000000014685423fffffffffffffffffffffffffff000000589eb7f000000058f6daffffeba7af2e4d7fffeb37ae5e2b7
  | 3, 4 => 0xddbf9edfffffffffffffea78a2821d25108fffffffff5ffaffffffffff9fff3fffe93fffd203ffffe4bfffcd40ffbfdfffbfffffeffffffffffffc00000376fd000000000377fc50057975f789ebff5c097327860fba000000000000014070c1da0180e3
  | 3, 5 => 0xffffffffffffffffffffb7f9fd73fffffffffffffffffffffda7fe8fffffffffffffffffffffffffffffffffde902f83ffffffde883ee0ffffffffffffffffffffffffffffffffffffffffffffa2808901008dfa080fb9f000de7e080fbf71003ffffffffaffd7ffffffffeffff7
  | 3, 6 => 0xffffffffffdb5fffffffffffbfdffffffffffffffffffffffffffff0dc0fb02400000b740ed02000003fffffdeb7afffffffffdebdbefffffffffffffffafe28a097f95423ffa283af2c003fffa203ae5c000ffffffffffffffffffff2240612332df7f2e2efff09ddfff2e5faff
  | 3, 7 => 0xffffffffffffffffffffffffffffffffffffffffffe7fdfff7fffffffe8a0ffff400fffe880224000000500c8015002824000800100008f7bf5f789ebfffe9ff7f78f6fbfc3702800b780002dd02000b5800057975f3094ada5e1d77f30f0f973fff3cbfffd003ffff3e3fffcd00
  | 3, 8 => 0xfffffffffffe0fffffffffffff83fffffedd87b03ffffffedca7f40ffe8a07ade000fffe8807af61003fffffffffffffffffffffffffffffffffffffffffffffff7af6fbfc2503c80b500682d803a00b4001c57975f789ebff5e1d77f20406123fffffffffffffffffffffffffff
  | 3, 9 => 0xf7bf5ffd21fe0fe9ff7ffd29ff80812080118100086020001020100dfb7dfeb8b9b5de7f7ffeb97abdfffffffffffffd7425cc9e183ee8000000000000002740cd0296005fffffffffffffd7c75dfc8101848fffff6ffffffaffffffafffffff000000256d7968000000257e771c
  | 3, 10 => 0xfffffffffffffafe3cf8024060215e5d7de27affc38051e043c3e1cffffffffffffffffffffffff75200000037487d80000000374a77a0fffffffffffffffffffffffffffffffffffffffffffff3e3fffff1cfb7ff6ff61fe0ffebffaff29ff83ffa283fffd0017c70001e3d8400
  | 3, 11 => 0xfffffffffffffffffffffffffffffffffccb52b6bffffffccbc3e5cfffffffffffff0f0147810f0f873ffffffffffffeb60f0c255a7f08f7bf04fdbffe0fe9ff12fdffff83ffffffffffffffffffffffffffffb7ff6fff5ffaffebffafff9fff3fffffffffffffffaffebffe7ffc
  | 3, 12 => 0x3fffffdeb78203ffffffdebd8c40fffffffffffff5f1c02078f65023fffffffffffffffffecbfffffe8ffffffffffedaffffffffffffd715e5d7de002f817875dfde083ee0fea880ffab400f6fe880ffbf1403ccfd5bf6d7febfa2fdebf7e7ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0000000000000e001ce01838c38300ece1c9e6df03f000000000f003f00000000000e001ce01838c3f300ece1c9e6dcc3ef8c3f9f1cc0332c4c385824bc0fc03f007f83c00fc03f007fe003800703f00000fcc03b03f8000330fbe0000000300ccb100000000
  | 0, 1 => 0x380073bf60e30fcc03b3bfa79b7fffffc0fc0003ffffffc0fe0000f03f000000000ffc3f0000000000000000000000000000000000000fc3ff8fc01fe0f033fc4fc01ff800000000fc00003f000000fe000003800700000000e0c03b00000003f0ffe30fe7c73c0cff130e16092
  | 0, 2 => 0x330cb230e2645300ccb130e16092ffc000fc00000fffc000fc00000000f3c00fc78603f0f3e00fe7f1cffffff38060e3fffffff387279b7f0ff230e26453c0cff130e16092003cf003f1e18000000000000003fffffc0000003ffffffc01c0000
  | 0, 3 => 0xfc3ff8fff9ffcf033fc4ff85ffc800000000000003f000000000000f03ff003f1e18f003f0000000003ff0003fff8003fff0003fff800003800700000000e0c03b00000003c0fc000000003c00fc000000000fffffffc01fe0ffffffffc01ff833efbfc000000338fcbfc0000000
  | 0, 4 => 0xffffff0000000fffffff00000003c0fc03f007f83c00fc03f007fe0fc7ff8c7f9f1cf1f3fc4c78d8648000003ffffffc0000003fffffffffffffc3f9f1cfffffffc385824800f3c000078003f0f3e00007f00cc3ef80000000c0332c400000003ffffff0007c03fffffff0006080
  | 0, 5 => 0x3c0373c766eb0fcc03b3c7a7db7f1ffe31fe7c7300ccb130e16092cc0000c3f8000c030000c38400003f03fc0ff807c3ff03fc0ff801fffc30ffc0e1e7f03c307fc06038fffffffffffffc00000000000000fffffffc0fffff03fffffc07fffc0000000000000380000001c0000
  | 0, 6 => 0x3f0000000000003800003c0ffc00000003ff0ffe0000000003bcf700000000fcfcfb000000000000000fc00003f000000fe0000ffc0070000000fffc03b0000000330fbe30fe7c7300cfb130e16092003fff03fffff0003fff03ffffff30fbe30fe7c7300ccb130e16092
  | 0, 7 => 0xf03f00fc00000f003f00fc0000000e00000fc00003f300000fe0000ffffffffffffff033fc4c385824b30fbe00fc786300ccb10000000033c1073c060e33fccd3b3c7a7db700f8030007c03000c803000608003800700000000fcc03b00000003c0fc03ffc7f83ff0fc03ffe7fe0
  | 0, 8 => 0x38000e0000000038007983fffffffffffff00ccb130e16092fc3ff8c3f9f1cc0332c4c385824bcefc1ff01ff8ff83fceff1cffed00000038000e0000000038007983fffffc0000003ffffffc000000000000003f00000fc000003f80003ff00000000003fff00000000000
  | 0, 9 => 0xcfbefffbfffffce3f2fffbf7fbfc00f0000007800000f0000007f00ffffff0000000fffffff00000003c00003f000003c000003f000000ffff000000000fffff00000000000000000fc00003f000e00fe0000f00000fc000e0f000000fc00798330f3c30fe786300c00030e10000
  | 0, 10 => 0xcc3ef8c389914c0332c4c38582480000000000003ffffffffffffff03800738060e30e0c03b387279b400f3c00fc7860000c3000e06010f03f000001e00f003f000001fc000000000fc00003f000000fe000000000003f000000000000380000000f000e007b80000f000e007f60
  | 0, 11 => 0x33cd373c766eb3fccd3b3c7a7db400f3c000000003f0f3e00000000003cf003f1e1800000000380000330fbe30fe7c733fccb130ff609200000003f000000000000380000330cb230fe645300ccb130e1609200000038000e0000000038007983f0ffe00000003c0cff100000000
  | 0, 12 => 0x3bcf73bf7efb00030c00381804330fbe30fe7c733fcfbf30ff7f9efc0000fff8000f030000ff840003fffffce01838f00ccb100000000003c0003f1e000fc3c0003f9fc0000f3c00fc78600000000000000000000003f00000fc003803f800033000030fe000300c00030e10000
  | 0, 13 => 0x3fff0001fff0003fff0001fffc0003ffffffffc00003fffffffff0380003bf60000fcc0003bfa0003ff0003fff8003fff0003fff8000ffc007fffe000fffc03bfffe000000f3c00fc7860000c3000e06010cc32c8c3f9914cff32c4c3fd824bc00003ffc0003ff00003ffe0000
  | 0, 14 => 0xf03f0003fe01ff003f0003fe007ffffbe3ffffc7300ccb130e16092fffffffffe000ffffffffffe00000ef3c0efdf86000000000000000f03ff0fff1ff8ffc3ff8fff9fff3fffffffffffffc000003f000000f03ff003f1e180000000000000000000000fc00003f000e00fe1e0c
  | 0, 15 => 0xfc4308c408104fe3033cc4747a38000000000000038000e001c1e0cfffcf0ffffe1800000000000000000fffc0fc7ffc3f0fffc0fe7ffffc3fc80000000f033fc40000000330fbe30fe7c7000000000000000003cf00001e180003cf80001fc7000f3c00fc786000000000e00000
  | 1, 0 => 0xfffef8fffff1c000000000000003ffffff0e26453fffffff0e16092fc3fc8ff89ff4f033fc4ff85ffcbff0c3ff03879ffff3cfff1f9fef0c40f83bf80fc01f00c43b8c79cbff0003fff800000000000000000003cf003f00000fc3cf803f8000000f3c00fc78603f0c3000fe6010
  | 1, 1 => 0x3cf0fc0e1e70fc3cf8fc06038c00f3c00fc7860000f0000000000f03f00c001900f003f00c0018203fffffc0fc786000000000000000cc32c80000000c0332c400000003fffffce01838c0000000000000003800038060000e0c00038720003ff0c3ffff879ffff0c1ffff80e3
  | 1, 2 => 0x3cf000000000000000000000003ff03c003f81c00ff01c001ff03cfb2cffb8f9f7ce3f2fffbf7fbfc00f3c00fc7860000f3000e07f10fc7ff8c7f9f1c000000000000003fffbe3ffffc73fffcb13fffe0920000000380000000000003800003ff00000fc0003fff00000fe0000
  | 1, 3 => 0xffc000fffe000c030000c3840003ff001ffff838ffff00effff9e6dcc3ec8c389f14c033ec4c385fe4800c3000e06040000c3000e0601000000000000000e00038007078300e001f1fe7c7038300ef1e36192f03cf0fff1e18f000000fc00000000f3c00fc7860000c3000e06010
  | 1, 4 => 0x30f03f01e70fc030703f8038fff00000007ffffff00000007fffffffff03f1e18fffffff03f9fc73ff0003f038003c0f0003f01800033c1073c060e3300c1033c020187ffcb23fffe453fffcb13fffe09200000003f00000fc000003f8000000f3c00fc78603f000000fe0000
  | 1, 5 => 0xcc32c8c389914c0332c4c38582480000000ff807c00000000ff801ffffcf003f1e180000000000000033000030fe00033fc00030ff0000ffc000fffe000f000000fc000003f1001f1fe038fc7c00ef1e31e6dffffffffffffff003f00fc0000000ef3dcefdfbec3f3f3ecefeff7d
  | 1, 6 => 0xcc0000c388000c030000c3840003ff0003fff80003f000000fe000003bcf703f1e180fcfcfb03f9fc73fff3c3ffff86300cc3030e16010f03ff0fff1ff8000000000000003fffc03fffff83ffffc03fffffe0ffc000fffe000cff0000c3fc00000ef3dcefdfbec073f30cee2e171
  | 1, 7 => 0xfffcf0ffffe18ffffcf8fffffc73fff3c3f03f863c0ff3e3f01ff1c0fc0ff03fffff0ffc0ff03fffffc00c3000fc60403f0c3000fe601000000000000003fccd3b3c7a7db400f3c00fc78603f0f3e00fe7f1cffffff0000000ce3f2ff000000000e001ce01838c00000000000000
  | 1, 8 => 0xffffffffffffff003f00c40186000effe0e01fc70383ff10e1ce192f03cf0fff1e1800000000000000000f3000e07840000f3000e07f10cc32c8c389914ce332fcc3f5fa7bfffffc000000300ccb10000000003800738060e30e0c03b00000003c003fff00007fc0003fff00001f
  | 1, 9 => 0x3cf003f1e180fc003803f87833ff00000000003fff00000000000ffffffffffffff0332c4ff85824800ffe00fc7c703f0fff00fe7f9effffffffffffffffc000fffe0003fffffffffffffc0f0003f018000ffffffffffffff03c307fc06038c0ef3dcefdfbec00000000000000
  | 1, 10 => 0xffc30ffffe000fffc307fffe0003ff0003fff807ffff0003fff801fffc308fffe104fffc304fffe020bff001ffff838c00000000000000003cf003f1e180fc3cf803f80003fffffffffffffc00fc03f007fe0fc3fc8c789f14f033fc4c78586480e001ce01838c3830000e1c8000
  | 1, 11 => 0xcc32c8c7f9f1cc0332c4c78d864800fffc0007f80000fffc0007fe0cc32c8c389914cff3efcc3fdfe7bf10c231020413c0c0c131010082fc7fffc7f9ffff1f3fffc78dfffffff3c00fc7863ffff3e00fe7f1cffc0003bf6000fffc0003bfa00000000000000003ffffffc0fe7f1c
  | 1, 12 => 0x3ff80001f1c0003fc40001864800f0000fc78003f0f0e00fe7f0c0000000000000cff3efcc3fdfe7bf1ffe31fe7c73ffcfff31ff7f9efffff8fffff1cfffffc4ffff864bf100031fe0003c7c00031e30000ffc30ffc0e1e7f03c000fc060003ff0003fff8003ff00003ffe0000
  | 1, 13 => 0xffc000fc06000fffc000fc720003c0fc03f007fffc00fc03f007fff003cf000000000fc3cf800707833f1ffe00000003c7cff100000000ffffff0006003fffffff00720037ff001ffff838ffff0003fff8000fc7ff8c7f9f1cf1f3fc4c78d864bfffffffffffffc00fc000000000
  | 1, 14 => 0x3fff00000000003fff00000003ff0003ffc0003fff0003ffe000000000000000000fc3cf803f9fc7000c3000e06040380c3e00fc7e1c003ef80001f1c0003efc0001fe7bff0c03fff8783fff0c03fff80e0003cf003f1e180003c000001fc03ff0003fff879ffff0003fff80e3
  | 1, 15 => 0xfc0c3800787c3000f3dc0007bec000f3ec0007f7d00000038000e0000000038007983ff0003fff8003fff00000fe0000cc3ef8c389914cff3efcc385824bfffffffffffffc0fcf1ffe1e0f3fffffffffffff003c0070006000ffffffc0007fffffffffc0007fff
  | 2, 0 => 0xfffffffc0fffff03ffc7fc0787cffffffc003801fffffffc0018003fc0000fff8000fff0000fffc000000ffe00007ffc000ff100007fffffffffffffffff033fc4ff85ffcbc0fc03f007f83000c8030006080ffffffffffffff1fffc7ff8f87cffffffffffffff38fcbffefdfeff
  | 2, 1 => 0xfffffffffffff000000000000003f1cf231e26453c0ccf131e1609233ffff3c07fff300ffff3c03fffc0000000000003fff00effff9e6d00000000000000ffc0fffffffffc0e0000e0180003830000e1c8000ffffffc7f9f1cfffffffc78d864bf1ffe00000003c7cff100000000
  | 2, 2 => 0xffc007fffe000fffc03bfffe0003ff0003fff8003fff0003f000000f03ff8fc01ffcf003fc4fc01ffcbc0fffff007fffc00fffff007fff003f000001fe00003f000001ff8000f3c00fc78603f0f0000fe7f00fc7ff8fff9ffcf1f3fc4ff8dffcbc0fc031007c03c00fc031006180
  | 2, 3 => 0x380f703f601b0fcc0fb03fa00743f001c0ff800c3ff00ec0ff800d03800738060e3000c003380201840000000000003ffffffce1c9e6d000000fff1ff80000000fff9fff3fffffc0000003c0cff100000000003cf00001e000fc3cf80071fc33f10003ffe0003c7c0003fe30000
  | 2, 4 => 0xffffffffffffff030000ff840003ffffffffffffc003000ce008061ffffffffffffff03c3070000000000fffc0fc7ffc00000000000000ffc007fffe003fffc03bfffe0037ffffff1007c03fffffff1006180f03ff003f1e18ffc3ff803f9fc70000c3c000079c0000c1c00000e3
  | 2, 5 => 0xffffff000001ffffffff0000007c00f3c00fc78603f0f3e00007f00ffc107fffe0e3fffc103fffe018400f3c00fc78603f0f3e00000000ffffffffffffff030304c4040208cf001cf1d838cff300ecf1e9e6d003ff00001ff80003ff80001fff000fffc0007860000fffc0007f1c
  | 2, 6 => 0x38000e00e00038387079b3ff0c3ff03879ff8f0cfff1d9eefffffff03f1e18c0332c403818043ffffffffffffc3f0f3e00fe7f1cf03cf0fff1e18ffc3cf8fff9fc73c00003f000003c000003f000000003cf003f1e180e00038007078300e001c000000038300ec0000000
  | 2, 7 => 0xffc007fffe0e3fffc003fffe0187ff00030fe0003fff00030ff0000000000fc0e1e70000000fc06038fc000000fc0003ff000000fe00000030c003f18100fc30f803f9f873ff0003fff8003fff0c1ffff80e3ffffffffffffffffffffc385824bffffffffffffffffcb13fffe092
  | 2, 8 => 0xf03ff0fff1ff8c0032c0c3818243fffbe3ffffc73ffffbf3fffff9e038c3738766eb0fccc3b387a7db43f03fc0fc00603ff03fc0fe001c0000003bf7efb00000003bfbfdf7ff0c3ff03879fc0ffffff01fffff38000fff6000ffcc000fffa0003ffffffffffffc0000003f0180e3
  | 2, 9 => 0xffffff0001f1cfffffff0001864b30ffe30e27c7300cff130e16192fc4000c7f8000fff0000c7fc00000000000000003ff0ffe3ffe7ffc0000ff000001f00000ff0000007c00fffc0007ffc000f3e00007f1c0000003bf00000fc00003bf80003ff003ffff801ffff001ffff8003
  | 2, 10 => 0xffffffc408104fffffffc40402080efffc0007ffc383fffc0007fffffc007fffe0e3c030000c38400000e001ce01838c0000000e001e6003bfff3807fff0e0ffff3873fffc00001c000038c00000ec0001e6d000000c7f9f1c0000000c78d8648000003fffff800000003fffffe0
  | 2, 11 => 0xffc30f0000000f03c30700000003f1ffff1027fffc0cffff1017fff00000000000000ffffff03fffffc00000000000003f3f3ecefeff7d03800738060000e0c03b387200003f003c003801c00f001c001800303bcf03bf7e180fcfcf83bfbfc733e0003eff80033ff0003eff8000
  | 2, 12 => 0x3cf003f1e1801c3cc003898443ff0003fff8003c0c0003fe10000fffffffffffff0003fc40001864bfffc3ff03ff9fc0ffc1ff01ffe3f00300fc001e0f000300fc000383ffffffffffffc0000c1c00000e300000003f0000000000000000003fffffff03879fffffffff0180e3
  | 2, 13 => 0x3cf003f1e180fc3fff03f9ffffffffffffffffc00000031e36192000000fffe0e30000000fffe79b43f03fc0ff80003ff03fc0ff800033cd3738060e33fccd3b387279b7fffffff000003ffffffff000000fff3cfff8f9f7f03f3c7ff8783cfff0003fe20003fff0003fe10000
  | 2, 14 => 0xfffffffffffff300c1033c020187ff0003fff80003f30000efe8000003ffffc0ffff0003ffffc07fffc00fffc0007fffc0ffffff01ffff0380073bf60e30000000000000003ffffc003fffc00ffffc001ffffffc000fffe000fffc038fffe7833ff001ffff838ffff00effff8000
  | 2, 15 => 0xffffcf8fffffc73c0fc03f03ff9fc00fc03f01ffe3ffc007fc0e0e3f03c003fc060187fffffffffffff3fcfbf30ff7f9e03800700000000e0c03b007078303103e00fe007007c03100e30012ffffffffffffff000300fc000383c00003f000003ff00003f000000
  | 3, 0 => 0xffc000fffe0e0fffc000fffe7983f1fc23f027f93c0cfc13f017fe20000000001fff00000000001fffc00f0000007800380f0e001c7f0c03800038060000e0c0383872783000f3c00fc00003f0f3e00fe1e0cfffffffffffff0e0c03b387279b7fffc03f007f83ffffc03f007fe0
  | 3, 1 => 0xfffffffb8f9f7ffffffffbf7fbff3ecb23ee3e45338fcb13efde092fc3ff8fff9ffcfff3ffcfffdfffb30cb23ee267d300ccb13ee17ef2f38007fc060e3fe0c03bfc7279b40034dc0001bac00034ec0001f6d03bcf738060e30fcfcfb387279b40e001c001800c38300ec01c800d
  | 3, 2 => 0x38000e00e00038387079b3fff003ffff803ffff003fffff0003bc073807ee30e0fc3b3873fdb400f3c00e060403f0f3e00e06010fffffffffffff0003fff0001fffc0000000000003c7cff131e36192ffffc8ffffff4fffffc4ffffffc80000000000000000fffc0007fff
  | 3, 3 => 0x3800038060e00e0c00038727983ce0003f018003f830003f1c8000fc32c8ff89914f0332c4ff85824bfffc1ffffff8fffffceffffffed0000003c766eb00000003c7a7db7ffffffffffffffff00effff9e6d00000038060e30000000387279b7ffcb230e26453fffcb130e16092
  | 3, 4 => 0xfffffffffffffffffffffc7cff131e36192fffffffff1ff8ffffffffff9fff3fffc03fff8003ffffc03fff8000ffbfcfff8fff7fe3fffffff7fffc000003fff80000000003fff800003800738060e30000000380079800000000000003c0f0c1ff0180e3
  | 3, 5 => 0xffffffffffffffffffff03f9fc73fffffffffffffffffffff007fe0cfbefffbfffffcfffefffbfffffffffffce000383ffffffce001e60fffffffffffff0fcfcfb3bfbfdf7ffffffffffffffff00000000000cf8000fb8e000ce3c000fbf60003fffffffe27fd3ffffffffe17ff2
  | 3, 6 => 0xffffffffff914fffffffffff824bfffffffff838fffffffffff9e6d0fc0ff00000000ffc0ff00000003ff001ce01838ffff00ece1c9e6dfffffffffffff0fc000003f80003ff00030e20003fff00030e10000ffffffffffffffffffff0000000330ffff0e27fff00cffff0e17fff
  | 3, 7 => 0xffffff3bf7efbfffffff3bfbfdf7ffffffffffffff83fceff1cffedffc000fffe000fffc000000000000f00dc01d802c3f300ec01e800df3bf0738060e3fe0ff3b387279b43f00000ff80003ff00000ff800003800700000000e0c03b00707833fff3c3fff8003ffff3e3fff8000
  | 3, 8 => 0xfffffffffffe0fffffffffffff83fffffc0007803ffffffc0007f00ffc0003806000fffc00038720003fff3dfffffbefffff3effffff7dffffffffffffffffffff387279b40003c00fc00603f003e00fe001c03800738060e30e0c03b00000003fffffff01ff8fffffffff1cffed
  | 3, 9 => 0xf3bf07fc01fe0fe0ff3bfc01ff80c134c011c1820c7034001020100cfb2cfc389914ce3f2ffc385824bffffffffffffc0000000e001e6000000000000000ffc0ff03fe007fffffffffffffc38300ec0000000fffff0ffffff8ffffff8fffffff00000000fc786000000000fe7f1c
  | 3, 10 => 0xfffffffffffff0fc3cf8000000000e001ce01838c38000e001c1e0cfffffffffffffffffffffffe0000000003f007f800000003f007fe0fff2cfffff9f7ffff2fffffffbfffffffffffffffffff3e3fffff1cf03ff0fc01fe0ffc3ff8fc01ff83ff0003fff80003830000e1c8000
  | 3, 11 => 0xf3bff7fff7ffbffcfffbfffbfff7fffffc0000003ffffffc01c1e0cfffffffffffff0e0003800707833ffffffffffffc000f0000007f00f3bf00fc07fe0fe0ff00fc73ff83ffffff0fe7c73fffffff0ff7f9e003cf03bf1ef80fc3cf83bf9fdf3fffffffffffffff0ffe3ffe7ffc
  | 3, 12 => 0x3fffffce018003ffffffce1c8000fffffffffffff0e0c00038720003fffffffffffffffffc03fffffe0ffffffffffe18ffffffffffffc700e001ce00038038300ece001e60fc0000ff88000f030000ff840003c0fc03f007f83f80fce3f1c7fec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 487 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 487 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 487 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 487 then wireAt i else 0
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
  | 6 => 70
  | 7 => 464
  | 8 => 433
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe2087a22dfb0da9bdb9cf177cf71805bce2b89f5cd3ea18cc66b6c2fc1653676bfe93d49ba8226c1b2d330b8b10683b1b0ce5a43b008fd80aee602b4a15f1da8a03ff2909cc28a52955f0ad094b1bd11928963b091ddd28b8e3bd6d58dfea32a8a5ca77488864e977fdaa9ec7b779fb07a1415af77d5a3fa74948bee706e2e006d964d2e6aa68ec26a2dd5db6609be1d65def1ef5dbe5cb95747c93b562ae1f554e4eb8f5105bc2e4d0acf874bf458cc4baeaf564624709c436f75aa4318d84b3fc4af1a3e7eb8b43e46e85f359f644e1f3931731b94d8a51652035215eb7b8512add9aa10fb50760b2470f10782753b06fd25fd03a6c6b1028aeb83011c0bc3
  | 6, 1 => 0xfeb44f2ef8a4f0d0f272cf45ef8b0171ec6dc339e8758632
  | 7, 0 => 0x20c57e8d2095c482205e06a1200418631de7cc691dc54bbf1d821bb21cbc460c1caf01861c03dfa61b0b40491aadfcf61a8af6b41a64ce491a1f54ee19f6988819a37236195744361815d58d17e67a60175861371720c066171fe5ec16d9da46165ad6cc146ac20b14643699137d159a12d7441512373fbc120d0f3e11b81b06111e5a78107773cd1011f15b0f41c54a0e470e660b1c73410ac438320a6e173a09d1cbb009a77f17097e2e0f09380fd40891d3ec079bf34c07986884072f7f9a0630f1ee060a6a3f05adbcb60587632c04c274a20447ca1b02dd727602d6b59702ca03600293f7c901e3fbdb01c0a2e701a834d5014e016300e34541002734cd
  | 7, 1 => 0x46ccef2a46163cbf45ec0c4145553f88454369484519501c44904b1443f8c4b3428ebcaa421dfd19415bbfbe4128b85840f555e2407c8821402ec0493ffabab13fc6596c3f2839c23e46e85f3e06d4c33e02b9c43d46296d3c1464d73bdd40a63aa4eca93a70d5d03a3fb75d3948963038d0a8e53698b3b8368252be3620ed9c35bb7e10352f18a335136af333153461311ab77930f8a76830e893b330c1874830be6335305d900f2f3605002df7d7e62dd621082cd3970b2c5edd722be8b1b12a8cd91e29e9060229e3487528ab577928a985ec283f36f8274327e32604191425b8ea7e24696cbc23283cb822ee679722776461224177ba2124176820d44a15
  | 7, 2 => 0x6cf2899a6bf320536af397156a61d7f469d70fb969374aad6834ef7c677801c765e238a965a07173652f891864e7d4c5641bf16463e0daa363d7187c6333ab206310ce0162981dbd61c56d4a61c4ca09601628c45f57bf115ee1b02f5daf1a3d5d81b6995c09abb45be9bf4c5bc1c96e5b8cfa695b5bdba75a85d80d59f28e575934d812577cac46570c7eb15686611a5660ed8c56389f9c558e6c9d54b7c9be5476faa353e2c5295374f071532dee845281be2b51b27c0b50ba9a0d50067e114fc1aa684f5434884efcab694e2db7b74dfe51f14deb8f024cafc42b4c30b8a94c1affd44bad496e4b301cca4aa6d8864a068c1348eba98648a6f85547ae6e9e
  | 7, 3 => 0x91c1bc8d918535209113a2ba8ff1716e8f9538d68f53e3b98eaf71d78e44e05a8d4a67ca8d025f3b8ce6d8c18c7e9dfa8b5e6f088b313f378ad0161b88a16e7e888863b087ef607b867edc2c85ad787d847892e4846c584a84067a3e83b5fb248246e36e816145a2815d8ac98159c9f080761e007f0541c27eea365f7ebd748f7e0913087d50c4187cfd474b7c0430ef7b92d5907b6994847b4e07a079d81bbe79ce184377f6ef0277dab3ce77afc25d777d850977564bb975b65fd375ae762f75904a58758df98c75899eb27543476573691db57262529b71f1757271ed2488709007b36f8829106ef2e0c96e72fe5f6e21c6c16e1219f96dc9ac696cf2dada
  | 7, 4 => 0xb710088cb6f5ea46b6b87180b6595b28b655174ab5ffd66bb5f12616b5c738d6b5a40fa5b5422f97b49c2ff2b398956eb2754e97b2650039b207ac94b17be717b0f637fbb03607c1b023b70cafe962b7ad21e1a6acf8a133ac5bd2c7ac2c6002ac013418ab3b19a6aa9ffc77aa6898b7aa1d5a1ca923d7a4a8f8ae34a8d2b317a890d603a84b2bf3a7a3524ca6b5c5a1a68b9523a610798ba5b70c88a50f9bf6a2d26115a1dd5d1fa1c4a1e3a19575cda18c6aafa18251f9a13bc272a0d8e4b1a000a7f39f0023059dede79d9d65f69e9c0371299a9a9c9d9a5ced4f9a1ae87b99a96ef6979656a29766296995a3c70c94f64d1293f49b5c929de29c9250f5f5
  | 7, 5 => 0xdb78bcafdb57c61adae355f5dad51e53da7d8061d9c529f5d972d370d91e700dd823e535d72e01d5d70669b1d70629ebd633f60ad5669d3bd5253127d4a27a0dd17908cbd130158dd02833bacfa78bf2cf945f77cf1ff9efcefcf6b9ced50b03ce143b7dcdf4cdc0cdd53e1bcd679067cd3d5fe9cd12eb77cbeeca11c978e55dc926dd4dc8975266c83e3575c829e1b2c70e0684c5c05a0ac5aea574c5786091c55a2346c522a6e1c4e5a92bc4552337c3376a2fc2931cfdc25b0dedc1669fadc1653676c1281a43c10e3cb7c0dd8786bf9f4a40bf8a0a7fbe31eb63be107cd2bd939097bd280bd1ba9b00b4b9eb58bbb7df36a2b7ae08a2b7a1f54db777c4cf
  | 7, 6 => 0xf8a68622f85763bff69ecdfdf5c9ffdaf55246cef52c5ff9f4c756c1f494a606f3bf6d37f19545e5f17fe4c9f0c94cbff0980234f0759afdee9f484bee9ac4e2ee5c41c7ee587d50edbd5e8ced10be9eea86bbdde9a9c4c8e97b7a11e92d4776e89c7ef3e85b1d81e69c1567e668c321e5e7e021e5d3c32de58bbf71e57126d2e53031e4e52a800ee4cb9d88e42b306ce3f6a68ee3d9d697e3bc4c74e3803fc6e32ee5ede290784ce2465c03e2405347e214a690e2087a22e184f547e1693461e13de105e02ea024e0277a65dfc005fcdf752a01dedfcd84dec62d1ede8551abde2370f6ddf1c139ddb2d0bcdda7b50cdd6e58b8dcd3cf97dbf4f892dbef145f
  | 7, 7 => 0xffd7375eff8fe190fe3e28e3fdac0e7dfd9c6aa0fcead502fc9314b4fc59ec52fc5112cdfbdf11d5faa06856fa227f4ff982b92ff920c278f905cab7f8db926f
  | 8, 0 => 0x1f1de2f31d6cc1251cca14431c4f9d401bfa5e071b87837d1b097c1b1aea0a4d1adbd03c1a8a871e19d93785194af0fa17f80b7217beeb92179e92531795e897165c071915d5932115c9f8f4153db50e1526407d143b447a13e03d401383d22813753dcd13741cbf12859ef01203cd3d11f56dd8118dea881133706110fb98ac0ff8af050fb337cb0ebf39420dcb36fc0d85f2960c0d30c80bfe0a830a944c7d0a79ceff0a39349c09b19a3509362f25090539cd089092cb087bdfb40833f08107c4f17b068a02260630f1ee0542e9eb04d926380449746d03c2c1ef0335e21d02ca036002364b0c0207384501f78271019a688e01203cb5011ae94c00e490f2
  | 8, 1 => 0x4464ac9d4328eb0143007ac441a5e6104127055140f5ba42404bf199402ec0493ff68f7c3f2081f13eaffdf93ea9d6383e8e344a3e70b6583e5b36bf3e5133443d4653de3d421e443cecc7523c82caf53c5a87423c4fa66a3c32dd5e3c1a0eb13bef7fd43ab9038339dce9fb3958a0f338e1339038b59803378e462f36e56d9c36b8da2f3674907336703f8936650291360b263134f24128343d60ba340a2dc33380ffa73375fbca326090e231caa44b315793513011811f2efa42272eaf12402e8161812e4d59812e1d54c32dc2dfc42d85324f2b6edaf12b61d08527b71d742603f20d23c8f7f12337f35b224177ba21eb7d3521973671209f67771f6c42e5
  | 8, 2 => 0x6ffb47d66fdeeb236efb5b9c6ecbe70b6db13d6a6d7021b16ce1db266bffd0086bf320536992b6f76990f250698745fb696c7d4d6905f1de687be4eb67226952670c27f96633c4bb661c891c65a9e554657e3cb1653f8376650d0185649c97a1640b0b2163e0daa3632cf89862e4a82462c0d36d619d587e615fcb71611f4c955d220a4f5cd9d4965b642e405ad971495ab1743c5a85d80d5a659f5158d9d4175843cc145709eed657071c3856bc14ea55ca6f1f52d9dbb35288adbf5259d3f65169f3c250a5f51e4f47666b4e2db7b74d654bd94d24897f4d1f0d0a4b3b30b14a46c81348729a87475dbbe84732c7a14719203d46710d20454e054245189047
  | 8, 3 => 0x93ed392e92e93b1e92e0a5cc92b76c1d92271bc392251e7690bdf752904481bd8fd5b8278eae66458dfc005e8dbb17a38d7050208cf5db518ca08ee28a31c075887fc31787eccaff87d44ae6878bfb77873abcfc85e9baae85d2e5c485ab354485618e778245fc6c8216ab9881a96b4a81825f16815d8ac980f86743805cdfa17fd0a08c7f4e6f717eb1fcf27d7af2fe7c5139427bf5a68f7b9511f57b34b1e67a915ed17a7d51517a73dcc5791f4af378cb407b78bbf1df789c2ad678684b4e781bbe88775fe21d76f5200b76e81b3a769239d87656ba3b75835276757993917506df3b744b2fc67432ac4a73f5bfea73d6544571a4fca7716e180b709f29e0
  | 8, 4 => 0xbe137c31bd29a123bc493651bbec2fc5bbe65413bbaadb1ebb73ec4ebb055daabac7e909ba84f501b94a71c2b91526ddb8d96746b873dd03b6c6f64cb3a73663b398956eb359fd8cb2f317fab270e6dfb229dd29b1b9b89cb1835a13b12b8a76aec60e88ace7e354aba72f48ab8343f3aa8f5ebaaa83b7faaa179779a9dcb0daa8c3cb96a854886da7b45779a7451c10a6c36e48a68b9523a50f9bf6a4219285a2856c09a1f93924a19575cda02f27be9ea809f79e7fde839e2ebeaa9d99e6009d74f3089d31aa1e9c702a6a9c2db8489a6fb15599e605dd99563c299953801d9856c76d97e95e7b973ed5bb95f6170295cf9faa95beaa3695a5e4029575775e
  | 8, 5 => 0xe086faa7e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35def13f23dec9a6b6de2301cdddcd7784dcae7700db78bcafdb22e5a3da67937eda3bba91d9ce1a0cd8a178c2d76bca8ad64c5e49d5a17579d5785759d56e1b5dd54d50f2d5437129d51ac2fbd4950c5cd2cc32a8d292fa8ed220727dd12c9509cf1ff9efcee4c0d7ce88a557cdfdc547cd80cb62cd75390ecd3d5fe9cd12eb77cd087d4bcc868f95cbf8a2e1cad798a1cacc134fc93813c2c88e04d1c8056c20c7b2b977c74fc98cc71712cac665ab70c625c1e1c56e85b2c4fea445c2f82f95c28895cfc25b793ec25433c9c24a4dcbc1da9248c1a17268c1162fb5bf203be4
  | 8, 6 => 0xff42f187fef3f0d1fea82cddfdcbb131fdae81a5fbb07c3ffad91c3efa8ae9a3fa15893bf98822def9305a69f8213c27f7e6f7f4f6ba45b7f65a6128f59dd27af59485d0f50052a3f3b5d1abf3481209f1585dc2f11ca230f0cb414af0ca0198f023cf4bef308c18ee43f5cfed4cb68ced407379ed2e727aecc251f9ec49cb77e98d012ee90c618ae8ec87bde7919837e7484ecae6dbec66e6c9add1e6b6c017e682d354e5dfbd34e548998ee3e7eb29e3db6be9e39c45fae2699555e1b418c1e1693461
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6cd087d4bb2f317faaa179779904481bd6992b6f73f2081f1343d60ba31caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x42a1040600000000a862100150c4200002182050942080c348410183908203072104070801880ca862100150c420000000004004304080086080950c4200012104060242080c1484101c200e203012104061a42080ca8621000000000000218204004304082c84101c201620384a1040654310801882a10000000000
  | 6, 1 => 0x84102406001504000086081059082038402c4065431080000860808000000342a1040654310800a862100150c42000021820400310402100b101e050820384202406543108000086080950c42002a1884000e42080e100710181908203032104061a42080ca86210000908203002182050800880c008608106908203
  | 6, 2 => 0x10a84101950c42002a188400004304090a84101b1054200
  | 7, 0 => 0x188200001504010a841018000a1000000000200000004000000100002103000000060000000c006208000012100000242060015040000000008000a10000000006000084000000000000000030001c2060000840c00000000000a103000000060042040c000000080000002000000060042040c000308180000001
  | 7, 1 => 0x84a104060042040c0000001000000010000000600000004008408180006100000042060042040c000b0818000e10300000006000000080007080000000020000c2000000000800620800000000100000006000000040000001800000000001c200000000080003080000021030000000200038400000708000054100
  | 7, 2 => 0xc2000000000400000000000e1032a1884000000000400090800000e103000242000000000c0003081800021000000c20600000008000000100000000000a82000042040c0007081801081030001c20054310800000b08180006103000000040042040c0000000800061000001c2000000000c00840818000e103
  | 7, 3 => 0x400310400006208000000001000000020000000c000000000108103000000020000840c008408180012100000000060000000800000018000210300188200000084000084081800000000000000200000008000308000000002002102060042040c0000001000c41000002420000430408000000100108103
  | 7, 4 => 0xa82000001840c002a080150c42000001c2060031040000050800001210300000004000000080084081801081030000c206000000000084081800c41000001c2005431080000050818001610000188200000000080007080000000010000000000000008a862100000000000000c2000000840c0000001800c4100
  | 7, 5 => 0x2c206000000000001080000541000001c2000000000c000000180000000000000060042040c0084081800021000000c20000000000000000080000000000000000000000000000018000e100000000060004840c0084081800000010000000400018400000000100016100000000020003840c000000000000002
  | 7, 6 => 0x2c20600310400000000180000000000000040004840c0005080150c420000210206003404040000001150c4200000000020015040000000008000a1030000000400000008002a080000121030002c2060042040d008410185908203000000040002840c0084081800121000000000600000004000000080000002
  | 7, 7 => 0xa820000000008000b0800000a100000000020031040000000010000000200000000000000000084081800000030000420600000008000000000108103000242000002840c000000000000003000242060000000c008408180000000002102060000000800000018000a100000242000015040000000018000a103
  | 7, 8 => 0x40042040c0000000800541000000000600000004000b080001081030021020600000004000708180000000002102060002840c00010800000000000000002000000080005080000000010000000200000004000000080016103000000060000840c0062080000c4100000000000005840c000000080000002
  | 7, 9 => 0x6001504000000001000c4100000000000000000800090818000000000000000000000040084081800000000000000254310800008408180002100000242060002840c0007080000000000021020600150400000b08180108103000000000002840c0000000800061000000c20600008400008408180000001
  | 7, 10 => 0xc008408180054100000a820000000008008408180000001000000020000000400840818010810300000006000000040000001800c4100000000060042040c000000000000001000000020002840000000008690820300210206001504000000000000000030000000000008400000508000000002
  | 7, 11 => 0x600000008008408180054100000000040002840c000000000000003002182020000000c0000000800000010000c2000000000c000000000016103000000040000000c0003080000161030002c2000000000c00840818001210000014200000000000000001000161000002c200000000000086081000c4100
  | 7, 12 => 0x40000000800030800010810300000002000584000001081801081030021820400000000000000100908203000000020042040c000000100000000002102060004840000000010000000100000004000000040001080001081030000000000000008006208000016100001882000000000c00000010000e100
  | 7, 13 => 0x72104060000000400050818000000100000004000284021003101800121000000000600000000000000180002100000000040000000400000010000000200004206000000080000001800000020001c200000584000000000000000000000000200000000000000100000001000000040004840c000000100108103
  | 7, 14 => 0x6000000040000001801081030002420600000004148410180012103002102060000000800090800000e1030000000600150400000508180002100
  | 8, 0 => 0x188200001504000000001800000000021020600000000000908000000000000000060000840000000008000000100000002000000000000001800000000000000600028400000000180000002000000000000000000000000000000300000006000000000000000800000000000000000000004000908000000002
  | 8, 1 => 0x20000000c000108180016100000042060000000c002a08000000002001882000000000c000000180000002000000060004840c00000018000000000000002000000080000001800000030000000000000004000000180000001000000060005840000000010000a103000000000000000c000000000000002
  | 8, 2 => 0x42000000000c000b081800161000000000600000004000000000000003000000060000000c00070818000000300000004000000080000000000000020000c20600008400000000100000000000000000000000c00000018000000000000006000000080000000000000030000000600000004000508000000001
  | 8, 3 => 0x60000000000000018000000000000000000000080000000000000030000000400000000000000100000003000000060004840c002a0800000000300000000000000080000000000000020000000000000000002a08000000002000000060000000c000000180000002000042000002840c000000000000003
  | 8, 4 => 0x2c2060000000400030800000000200000004000000000000001800000020001c2000000840c0000000000000030000000000000008000308000000001000000060000840c000508000000003000000040000000c00050800000000000000004000000040000000800000000000c20000000000008408180000000
  | 8, 5 => 0x200000004000108180000001000000060003840c000000100108103000000000000000c00030818000a10300000004000000040000001800000020001c2060005840c0000001000000020000000400000008000b080000000000000000000000000000308180016100000000020000000400000010000e100
  | 8, 6 => 0x2420000000004000000000000000000042000000000400000008000e10000000006000000000000001000000030000000000000004000b080000000010000000600000008000908000054100000000000000000c0000001800061000000000400000000000000180000000000000060000000c000108000000000
  | 8, 7 => 0xa100000000060003840c0000000000000030000000200310400000000000000000000000020004840c000000080000003000000060042040c00050800000000000014206000000000062080000000030001c206000000080000001800000020000c2060000000c000708000000001
  | 8, 8 => 0x1882000000000c000708000000001000042060000000c0084081800061000000000600018400000000000000002000000000000000c0000000800161000000000600000004000908180000000000000040004840000000018000000300000006000000040000001800000020000000000000008000000000000002
  | 8, 9 => 0x3840c0000001800000020001420600000000000000100000000000000040042040c00030818000000200000000000000040000000800000010000000000000008000000000000001000000000000000c0000000800000030000000200310400000b08180000002000000060000000c00000000000e100
  | 8, 10 => 0x600000004000000100000001000000000000840c000000180000000000000000042040c000000000000000000000060000000c00090800001210300000000000000040000001800121000000000000000000000000000000001000000000000000c00000008000a103000000060004840c000000180000003
  | 8, 11 => 0x60005840c000000180006103000242060000000c000000180000003000000040000000c0000000800000000000c2000000000c000508000000001000142060000000c0000001000c410000000006000000000000001000121000000000600310400000000000000003000000000000000c000000080000000
  | 8, 12 => 0x1000000000000000c000000000002100002102060000000c0007080000000000000000600150400000000080000002000000040000000c0003080000021000000000600000004000b08180000000000000000000000c00000018000e1030000000400038400000000100000000
  | 8, 13 => 0x2000000060005840c00000000000a100000000000000000000000000000000000000000000000080000000800000010000000400000008002a08000108103
  | 9, 0 => 0xc000000000000000000000000000000c000000180000000000000000000000c000000180000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 107 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 107 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 335 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 335 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 967 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 960 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 967 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960))))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 733 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 720 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 733 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352))))) (range_split (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432))) (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split z8_496 (range_split z8_512 z8_528)))) (range_split (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split z8_592 (range_split z8_608 z8_624))) (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split z8_688 (range_split z8_704 z8_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (6684216956872756357084650285150205815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95932__k11_aux

theorem PEqualNP.Outside.V_meta_95932__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6684216956872756357084650285150205815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6684216956872756357084650285150205815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95932__k11_aux.upper, PEqualNP.Outside.V_meta_95932__k11_aux.lower⟩
