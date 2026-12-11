prologues := 3;
outputtemplate := "%j-%c.mps";

% ---------- shared settings ----------
ahlength := 4pt;
ahangle := 30;
pi := 3.14159;

% calligraphic pen for curves
def nib = pencircle xscaled 1.1pt yscaled 0.35pt rotated 40 enddef;

% thin axes
def drawaxes(expr xa, xb, ya, yb) =
  drawarrow (xa*u,0)--(xb*u,0) withpen pencircle scaled 0.4pt;
  drawarrow (0,ya*u)--(0,yb*u) withpen pencircle scaled 0.4pt;
enddef;

% 45-degree hatching clipped to a region
def hatch(expr r, spacing) =
  begingroup
    save h; picture h;
    h := image(for i = -80 upto 80:
      draw (i*spacing, -5u)--(i*spacing + 10u, 5u) withpen pencircle scaled 0.3pt;
    endfor);
    clip h to r;
    draw h;
  endgroup
enddef;


% ========== FIGURE 1: area under y = x^2 ==========
beginfig(1);
  u := 2cm;
  path curve, region;
  curve := (-1.5u, 2.25u) for i = -14 upto 15: .. ((i/10)*u, (i/10)*(i/10)*u) endfor;
  region := buildcycle(curve, (u,0)--(u,3u), (-2u,0)--(2u,0), (0,0)--(0,3u));

  hatch(region, 0.1u);
  drawaxes(-1.8, 1.8, -0.3, 2.5);
  draw (u,u)--(u,0) dashed evenly withpen pencircle scaled 0.4pt;
  draw curve withpen nib;

  label.bot(btex $x$ etex, (1.8u,0));
  label.lft(btex $y$ etex, (0,2.5u));
  label.llft(btex $O$ etex, (0,0));
  label.bot(btex $1$ etex, (u,0));
  label.urt(btex $y = x^2$ etex, (1.5u, 2.25u));
endfig;


% ========== FIGURE 2: altitude and median of a triangle ==========
beginfig(2);
  u := 1cm;
  z1 = (0,0);            % A
  z2 = (5u,0);           % B
  z3 = (1.4u,3u);        % C

  % H = foot of the altitude from C (solved by MetaPost)
  z4 = whatever[z1,z2];
  (z3-z4) dotprod (z2-z1) = 0;

  % M = midpoint of AB
  z5 = 1/2[z1,z2];

  fill z1--z2--z3--cycle withcolor 0.92white;
  draw z1--z2--z3--cycle withpen pencircle scaled 0.6pt;
  draw z3--z4 dashed evenly withpen pencircle scaled 0.4pt;
  draw z3--z5 withpen pencircle scaled 0.4pt;

  % right-angle mark at H
  draw ((1,0)--(1,1)--(0,1)) zscaled (5pt*unitvector(z2-z1)) shifted z4
    withpen pencircle scaled 0.4pt;

  drawdot z4 withpen pencircle scaled 3pt;
  drawdot z5 withpen pencircle scaled 3pt;

  label.llft(btex $A$ etex, z1);
  label.lrt(btex $B$ etex, z2);
  label.top(btex $C$ etex, z3);
  label.bot(btex $H$ etex, z4);
  label.bot(btex $M$ etex, z5);
  label.lft(btex $h$ etex, 1/2[z3,z4]);
endfig;


% ========== FIGURE 3: signed area of sin x ==========
beginfig(3);
  u := 1cm;
  uy := 1.5cm;
  path s, pos, neg;
  s := (0,0) for i = 1 upto 40: .. (i*pi/20*u, sind(i*9)*uy) endfor;
  pos := subpath (0,20) of s -- cycle;
  neg := subpath (20,40) of s -- cycle;

  fill pos withcolor 0.85white;
  hatch(neg, 0.12u);

  drawarrow (-0.5u,0)--(7u,0) withpen pencircle scaled 0.4pt;
  drawarrow (0,-1.4uy)--(0,1.5uy) withpen pencircle scaled 0.4pt;
  draw s withpen nib;

  for k = 1 upto 4:
    draw (k*pi/2*u, -2pt)--(k*pi/2*u, 2pt) withpen pencircle scaled 0.4pt;
  endfor

  label.bot(btex $x$ etex, (7u,0));
  label.lft(btex $y$ etex, (0,1.5uy));
  label.llft(btex $O$ etex, (0,0));
  label.bot(btex $\pi/2$ etex, (pi/2*u, -2pt));
  label.llft(btex $\pi$ etex, (pi*u, 0));
  label.top(btex $3\pi/2$ etex, (3pi/2*u, 2pt));
  label.bot(btex $2\pi$ etex, (2pi*u, -2pt));
  label.top(btex $y = \sin x$ etex, (pi/2*u, uy));
  label(btex $+$ etex, (pi/2*u, 0.4uy));
  label(btex $-$ etex, (3pi/2*u, -0.4uy));
endfig;


% ========== FIGURE 4: left Riemann sum ==========
beginfig(4);
  u := 1.5cm;
  vardef f(expr x) = 1 + x - x*x/4 enddef;
  path curve, r;

  for k = 0 upto 7:
    r := unitsquare xscaled (0.5u) yscaled (f(k/2)*u) shifted ((k/2)*u, 0);
    fill r withcolor 0.88white;
    draw r withpen pencircle scaled 0.4pt;
  endfor

  curve := (0, f(0)*u) for i = 1 upto 40: .. ((i/10)*u, f(i/10)*u) endfor;

  drawaxes(-0.3, 4.6, -0.3, 2.5);
  draw curve withpen nib;

  label.bot(btex $x$ etex, (4.6u,0));
  label.lft(btex $y$ etex, (0,2.5u));
  label.bot(btex $a$ etex, (0,0));
  label.bot(btex $b$ etex, (4u,0));
  label.rt(btex $y = f(x)$ etex, point infinity of curve);
endfig;

end